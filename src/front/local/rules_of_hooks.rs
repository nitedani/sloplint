//! A React hook called where it may not run on every render, or outside a component or hook:
//! React matches hook state by call order, so the order must be the same each time. A hook is a
//! `use*` call, unless it resolves to a function of the program that calls no hook; a helper of the
//! program that calls a hook counts as one when a component calls it conditionally.

use crate::finding::{Finding, Span};
use crate::flow::interp;
use crate::model::{CalleeRef, Effects, FileFacts, FileKind, FlowBody, FunctionId, Op, Owner, Program, Term, Trust};
use crate::rules::lexicon::is_hook;
use crate::rules::{Category, Lane, Priority, Rule, Run};

pub static RULE: Rule = Rule {
    id: "rules-of-hooks",
    summary: "`useX()` inside an `if`, loop, `switch`, `?:`, `&&`, after an early `return`, in a callback, or in a function that is neither a component nor a hook",
    help: "call hooks unconditionally at the top of a component or a `use*` function, and branch on their results instead",
    profile: None,
    priority: Priority::P1,
    category: Category::Lifecycle,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

/// Calls that take a component written as a function literal.
const WRAPPERS: &[&str] = &["memo", "forwardRef", "observer"];

fn run(program: &Program, out: &mut Vec<Finding>) {
    for id in 0..program.calls.functions.len() {
        let (file, _) = program.calls.functions[id];
        let facts = &program.files[file];
        if facts.kind != FileKind::Source || facts.path.as_str().contains(".stories.") || !uses_react(facts) {
            continue;
        }
        let Some(cx) = interp::Cx::new(program, &program.summaries, id) else { continue };
        if cx.body.opaque {
            continue;
        }
        let text = program.snapshot.text(&facts.path).map_or("", |t| &t[..]);
        let function = cx.function;
        let name = function.name.as_deref().filter(|n| *n != "default");
        let top = name.is_some_and(|n| is_hook(n) || is_component(n)) || function.inline && wrapped(text, function.span.start);
        for (at, op) in cx.body.ops.iter().enumerate() {
            let Op::Call { callee: CalleeRef::Site(site), .. } = op else { continue };
            let Some((hook, helper)) = hook(program, id, *site as usize) else { continue };
            let span = cx.body.spans[at];
            let message = if top {
                match skippable(cx.body, at as u32, span) {
                    Some(place) if helper => {
                        format!("`{hook}` calls a hook and is called {place}, so its hooks may not run on every render")
                    }
                    Some(place) => format!("`{hook}` is called {place}, so it may not run on every render"),
                    None => continue,
                }
            } else if helper {
                continue;
            } else if function.inline {
                format!("`{hook}` is called inside a callback; call it at the top level of the component or hook")
            } else if let Some(name) = name {
                format!("`{hook}` is called in `{name}`, which is neither a component nor a `use*` hook")
            } else {
                continue;
            };
            out.push(Finding::new(&RULE, &facts.path, span, &function.anchor, hook, message));
        }
    }
}

/// The hook the call at `site` of function `id` makes, and whether it is a helper of the program
/// that calls one rather than a `use*` call.
fn hook(program: &Program, id: FunctionId, site: usize) -> Option<(&str, bool)> {
    let call = &program.function(id).calls[site];
    let target = program.calls.targets[id][site].map(|t| &program.summaries[t]);
    let proved = |hooks: bool| target.is_some_and(|s| s.trust == Trust::Exact && s.effects.has(Effects::HOOKS) == hooks);
    let plain = call.receiver == Owner::NoReceiver || call.root.as_deref() == Some("React");
    if plain && is_hook(&call.name) {
        // A `use*` function of the program that calls no hook is an ordinary function.
        return (!proved(false)).then_some((call.name.as_str(), false));
    }
    proved(true).then_some((call.name.as_str(), true))
}

/// Where the call at `ops[at]` may be skipped: some path from the function's entry to a `return`
/// does not pass its block. A path that throws instead ends the render.
fn skippable(body: &FlowBody, at: u32, span: Span) -> Option<&'static str> {
    let block = body.blocks.iter().position(|b| b.ops.contains(&at))?;
    let mut seen = vec![false; body.blocks.len()];
    let mut stack = vec![0usize];
    let mut early = None;
    while let Some(b) = stack.pop() {
        if b == block || std::mem::replace(&mut seen[b], true) {
            continue;
        }
        if let Term::Return(_) = body.blocks[b].term {
            let before = body.blocks[b].span.end <= span.start;
            early = Some(early.unwrap_or(false) || before);
        }
        stack.extend(body.successors(b as u32).map(|s| s as usize));
    }
    early.map(|before| if before { "after an early `return`" } else { "conditionally, inside a branch or a loop" })
}

/// A file with JSX or an import from React, Preact or a React binding: elsewhere `useFirst()` is
/// an ordinary function.
fn uses_react(facts: &FileFacts) -> bool {
    let jsx =
        facts.flows.iter().flatten().flat_map(|b| &b.ops).any(|op| matches!(op, Op::Alloc { kind: crate::model::AllocKind::Jsx, .. }));
    jsx || facts.imports.iter().any(|i| {
        let s = i.specifier.as_str();
        s.starts_with("react") || s.starts_with("preact") || s.contains("/react")
    })
}

fn is_component(name: &str) -> bool {
    name.chars().next().is_some_and(|c| c.is_ascii_uppercase())
}

/// Whether the function literal at `start` is the first argument of `memo`, `forwardRef` or
/// `observer`, or of a higher-order component whose result names a component:
/// `const Movies = withFallback(() => …)`, `export default withAuth(() => …)`.
fn wrapped(text: &str, start: u32) -> bool {
    let mut at = start as usize;
    loop {
        let before = text[..at].trim_end();
        let Some(before) = before.strip_suffix('(') else { return false };
        let before = skip_type_arguments(before.trim_end());
        let callee_start = before.rfind(|c: char| !(c.is_alphanumeric() || c == '_' || c == '$' || c == '.')).map_or(0, |i| i + 1);
        let callee = before[callee_start..].rsplit('.').next().unwrap_or_default();
        if callee.is_empty() || is_hook(callee) {
            return false;
        }
        if WRAPPERS.contains(&callee) {
            return true;
        }
        let outside = before[..callee_start].trim_end();
        if outside.ends_with('(') {
            at = callee_start;
            continue;
        }
        if let Some(binding) = outside.strip_suffix('=').filter(|b| !b.ends_with(['=', '!', '<', '>'])) {
            let binding = binding.trim_end();
            let binding =
                binding.rsplit_once(':').filter(|(name, _)| !name.contains(['(', '{'])).map_or(binding, |(name, _)| name).trim_end();
            let name = binding.rsplit(|c: char| !(c.is_alphanumeric() || c == '_' || c == '$')).next().unwrap_or_default();
            return is_component(name);
        }
        return outside.ends_with("export default") && callee.starts_with("with");
    }
}

/// `text` without the `<…>` type arguments it ends with.
fn skip_type_arguments(text: &str) -> &str {
    if !text.ends_with('>') {
        return text;
    }
    let mut depth = 0i32;
    for (i, c) in text.char_indices().rev() {
        depth += match c {
            '>' => 1,
            '<' => -1,
            _ => 0,
        };
        if depth == 0 {
            return text[..i].trim_end();
        }
    }
    text
}
