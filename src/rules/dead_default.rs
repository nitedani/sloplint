//! `function connect(url, retries = 3)` where every call passes `retries` as a literal or an object:
//! the default is a branch no call takes.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Span, Witness};
use crate::model::{ArgShape, FileKind, Function, FunctionId, Param, Program};

pub static RULE: Rule = Rule {
    id: "dead-default",
    summary: "A parameter default that never applies: every call passes a value",
    help: "remove the default and make the parameter required",
    profile: None,
    priority: Priority::P4,
    category: Category::Contracts,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

const MIN_SITES: usize = 2;
const WITNESSES: usize = 6;

fn run(program: &Program, out: &mut Vec<Finding>) {
    for id in 0..program.calls.functions.len() {
        let sites = &program.demand.callers[id];
        if !reportable(program, id) || sites.len() < MIN_SITES {
            continue;
        }
        let function = program.function(id);
        let Some(text) = program.snapshot.text(program.function_path(id)) else { continue };
        for (position, param) in function.params.iter().enumerate() {
            let Some(name) = param.name.as_deref().filter(|_| defaulted(param, text, function)) else { continue };
            // Only a literal or an object literal is known to be defined; any other argument may be `undefined`.
            let defined = |(caller, call): &(FunctionId, usize)| {
                matches!(program.function(*caller).calls[*call].shapes.get(position), Some(ArgShape::Literal(_) | ArgShape::Object { .. }))
            };
            if !sites.iter().all(defined) {
                continue;
            }
            let message = format!("all {} calls pass `{name}`, so its default never applies", sites.len());
            let mut finding = super::at_function(&RULE, program, id, message);
            finding.content = xxhash_rust::xxh3::xxh3_64(format!("{}\n{name}", function.content).as_bytes());
            finding.measure = sites.len() as u32;
            finding.witness = sites
                .iter()
                .take(WITNESSES)
                .map(|(caller, call)| Witness {
                    path: program.function_path(*caller).clone(),
                    span: program.function(*caller).calls[*call].span,
                    note: format!("passes `{name}`"),
                })
                .collect();
            out.push(finding);
        }
    }
}

/// A closed function of production code that only calls reach.
fn reportable(program: &Program, id: FunctionId) -> bool {
    let file = program.calls.functions[id].0;
    program.frontier.closed[id] && program.files[file].kind == FileKind::Source && program.demand.renders[id].is_empty()
}

/// `name = value`, not `name?: T`: the model marks both optional, the source tells them apart.
fn defaulted(param: &Param, text: &str, function: &Function) -> bool {
    if !param.optional || param.rest {
        return false;
    }
    if param.default.is_some() {
        return true;
    }
    let Some(name) = param.name.as_deref() else { return false };
    let Span { start, end, .. } = function.span;
    let Some(source) = text.get(start as usize..end as usize) else { return false };
    let Some(params) = source.find('(').map(|open| &source[open..]) else { return false };
    let word = |c: char| c.is_alphanumeric() || c == '_' || c == '$';
    let mut from = 0;
    while let Some(found) = params[from..].find(name).map(|at| from + at) {
        let after = &params[found + name.len()..];
        let whole = !params[..found].ends_with(word) && !after.starts_with(word);
        if whole {
            return !after.trim_start().starts_with('?');
        }
        from = found + name.len();
    }
    false
}
