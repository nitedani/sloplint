//! A function that changes what its caller handed it: `options.timeout = 0`, `items.push(x)`, a
//! `{ headers }` it destructures and pushes to, or the same through a function it calls. The caller
//! still holds that object, and nothing in the function's name tells it to expect a change.
//!
//! A module's own helpers hand its records between each other, so a function no other module can
//! call is reported only for what it changes through a parameter it destructures: `headers` reads as
//! a local, and is the caller's.

use super::words;
use crate::finding::{Finding, Span, TraceStep};
use crate::model::{Callee, FileFacts, FileId, FileKind, Function, MutationKind, Origin, Program};
use crate::rules::{Category, Lane, Priority, Rule, Run};

pub static RULE: Rule = Rule {
    id: "param-mutation",
    summary: "A function that changes a parameter's properties or elements, under a name that does not say it changes anything",
    help: "return a changed copy, or name the function for the change it makes (`apply*`, `update*`, `register*`)",
    profile: None,
    priority: Priority::P2,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

/// First words of a name that says the function changes what it is given.
const MUTATING_VERBS: &[&str] = &[
    "accumulate",
    "add",
    "append",
    "apply",
    "assign",
    "attach",
    "augment",
    "bind",
    "capture",
    "change",
    "clear",
    "close",
    "collect",
    "commit",
    "configure",
    "decorate",
    "define",
    "delete",
    "dispose",
    "drain",
    "drop",
    "enhance",
    "ensure",
    "extend",
    "fill",
    "flush",
    "forget",
    "freeze",
    "handle",
    "hydrate",
    "init",
    "inject",
    "insert",
    "install",
    "instrument",
    "mark",
    "merge",
    "mutate",
    "normalize",
    "on",
    "patch",
    "populate",
    "push",
    "record",
    "register",
    "release",
    "remove",
    "replace",
    "reset",
    "set",
    "settle",
    "sort",
    "swap",
    "track",
    "update",
    "visit",
    "walk",
    "wrap",
    "write",
];

/// First words of a name that says the function returns a new value.
const COPY_VERBS: &[&str] = &["clone", "copy", "to", "with"];

/// Last words of a parameter that exists to be written: a hook's context, a visited set, an output.
const WRITABLE_PARAMETERS: &[&str] = &["acc", "cache", "context", "ctx", "memo", "out", "seen", "target", "visited"];

fn run(program: &Program, out: &mut Vec<Finding>) {
    for (id, &(file, index)) in program.calls.functions.iter().enumerate() {
        let facts = &program.files[file];
        let function = &facts.functions[index];
        // A callback's parameter is an element it was handed, not its caller's argument.
        if facts.kind != FileKind::Source || function.inline {
            continue;
        }
        let Some(name) = function.name.as_deref() else { continue };
        // `objectAssign`, `objectReplace`: a helper named after the `Object` method it wraps.
        let named = words(name);
        let verb = named.iter().find(|word| *word != "object");
        // `getOrCreate`, `findOrInsert`: a lookup that fills in what it misses.
        let fills = named.windows(2).any(|w| w[0] == "or" && (w[1] == "create" || MUTATING_VERBS.contains(&w[1].as_str())));
        if fills || verb.is_some_and(|verb| MUTATING_VERBS.contains(&verb.as_str())) {
            continue;
        }
        let text = program.snapshot.text(&facts.path).map_or("", |t| &t[..]);
        let public = public(facts, function);
        let summary = &program.summaries[id];
        for (i, fact) in summary.params.iter().enumerate() {
            // Changing a parameter and returning it is the function's contract, unless its name
            // promises a new value the way `Array.prototype.with` and `toSorted` do.
            if summary.ret.origin == Origin::Param(i as u8) && !verb.is_some_and(|verb| COPY_VERBS.contains(&verb.as_str())) {
                continue;
            }
            let mutation = &fact.mutates;
            // A React ref's `ref.current = …` is what a ref is for.
            let Some(span) = mutation.span.filter(|_| mutation.kind != MutationKind::None && mutation.path != ["current"]) else {
                continue;
            };
            let declared = function.params.get(i).and_then(|p| p.name.as_deref());
            if !public && declared.is_some() {
                continue;
            }
            let label = declared.or_else(|| receiver(text, span));
            if label.is_some_and(|l| words(l).last().is_some_and(|last| WRITABLE_PARAMETERS.contains(&last.as_str()))) {
                continue;
            }
            let message = match (declared, label) {
                (Some(param), _) => format!("`{name}` changes its parameter `{param}`, which its caller still holds"),
                (None, Some(part)) => format!("`{name}` changes `{part}`, which it destructures from a parameter its caller still holds"),
                (None, None) => format!("`{name}` changes part of a parameter it destructures, which its caller still holds"),
            };
            let subject = format!("{name}:{i}");
            let mut finding = Finding::new(&RULE, &facts.path, span, &function.anchor, &subject, message);
            finding.trace = library_trace(program, file, function, span);
            out.push(finding);
        }
    }
}

/// Whether another module can call the function: an export, or a method of an exported class that
/// is not private.
fn public(facts: &FileFacts, function: &Function) -> bool {
    let Some(class) = &function.class else { return !function.exported_as.is_empty() };
    let name = function.name.as_deref().unwrap_or_default();
    let decl = facts.types.iter().find(|t| &t.name == class && !t.exported_as.is_empty());
    decl.is_some_and(|t| !name.starts_with('#') && !t.private_members.iter().any(|m| m.name == name))
}

/// What a change at `span` is made to, when it names it: `headers` in `headers.push(…)`, `a.b` in
/// `a.b = 1`; `None` for a call that changes it inside another function.
fn receiver(text: &str, span: Span) -> Option<&str> {
    let at = text.get(span.start as usize..span.end as usize)?;
    let at = at.strip_prefix("delete ").unwrap_or(at);
    let end = at.find(|c: char| !(c.is_alphanumeric() || c == '_' || c == '$' || c == '.')).unwrap_or(at.len());
    let path = &at[..end];
    match at[end..].starts_with('(') {
        true => path.rsplit_once('.').map(|(object, _)| object),
        false => Some(path).filter(|p| !p.is_empty()),
    }
}

/// When `span` calls a summarized `node_modules` export that mutates an argument, return the
/// two-step trace through that library call so callers can see why the parameter changes.
fn library_trace(program: &Program, file: FileId, function: &Function, span: Span) -> Vec<TraceStep> {
    let Some(call) = function.calls.iter().find(|c| c.span == span) else { return Vec::new() };
    let Callee::Import { import, name } = &call.callee else { return Vec::new() };
    let Some(&lib_id) = program.installed.library.entries.get(&(file, *import)).and_then(|m| m.get(name)) else { return Vec::new() };
    let Some(&(lib_file, lib_index)) = program.installed.library.functions.get(lib_id) else { return Vec::new() };
    let Some(lib_facts) = program.installed.library.files.get(lib_file) else { return Vec::new() };
    let Some(lib_fn) = lib_facts.functions.get(lib_index) else { return Vec::new() };
    let lib_span = program
        .installed
        .library
        .summaries
        .get(lib_id)
        .and_then(|s| s.params.iter().find_map(|p| (p.mutates.kind != MutationKind::None).then_some(p.mutates.span).flatten()))
        .unwrap_or(lib_fn.span);
    vec![
        TraceStep { path: program.files[file].path.clone(), span, note: "passed to the library call here".to_string() },
        TraceStep { path: lib_facts.path.clone(), span: lib_span, note: format!("`{}` changes it here", lib_fn.label()) },
    ]
}
