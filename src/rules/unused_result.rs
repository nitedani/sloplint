//! `removeAccount(name, path)` returns the accounts left, and none of its calls reads them: the
//! value is work nobody asked for, or every caller forgot it.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{FileKind, FunctionId, Program};

pub static RULE: Rule = Rule {
    id: "unused-result",
    summary: "A function whose three or more calls all throw away what it returns",
    help: "return nothing, or use the value where it is called",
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

const MIN_SITES: usize = 3;
const WITNESSES: usize = 6;

fn run(program: &Program, out: &mut Vec<Finding>) {
    for id in 0..program.calls.functions.len() {
        let function = program.function(id);
        let sites = &program.demand.callers[id];
        if !reportable(program, id) || sites.len() < MIN_SITES {
            continue;
        }
        let gives = function.returns.as_deref().is_some_and(gives_value);
        let discarded = sites.iter().all(|(caller, call)| program.function(*caller).calls[*call].discarded);
        if !gives || !discarded || returns_argument(program, id) {
            continue;
        }
        let message = format!("{} calls, none uses what it returns", sites.len());
        let mut finding = super::at_function(&RULE, program, id, message);
        finding.measure = sites.len() as u32;
        finding.witness = sites
            .iter()
            .take(WITNESSES)
            .map(|(caller, call)| Witness {
                path: program.function_path(*caller).clone(),
                span: program.function(*caller).calls[*call].span,
                note: "throws the result away".to_string(),
            })
            .collect();
        out.push(finding);
    }
}

/// A closed function of production code that only calls reach.
fn reportable(program: &Program, id: FunctionId) -> bool {
    let file = program.calls.functions[id].0;
    program.frontier.closed[id] && program.files[file].kind == FileKind::Source && program.demand.renders[id].is_empty()
}

/// A declared return type that holds a value: not `void`, `this`, an assertion or nothing.
fn gives_value(returns: &str) -> bool {
    let nothing = ["void", "undefined", "never", "this", "Promise<void>", "Promise<undefined>", "PromiseLike<void>", "Promise<never>"];
    !nothing.contains(&returns) && !returns.starts_with("asserts")
}

/// A fluent function hands back what it was given (`return rows`), so dropping it is the idiom.
fn returns_argument(program: &Program, id: FunctionId) -> bool {
    let function = program.function(id);
    let Some(text) = program.snapshot.text(program.function_path(id)) else { return false };
    let Some(source) = text.get(function.span.start as usize..function.span.end as usize) else { return false };
    function.params.iter().filter_map(|p| p.name.as_deref()).any(|name| {
        let statement = format!("return {name}");
        let ends = |rest: &str| rest.trim_start_matches([' ', '\t']).chars().next().is_none_or(|c| matches!(c, ';' | '\n' | '\r' | '}'));
        source.match_indices(&statement).any(|(at, _)| ends(&source[at + statement.len()..]))
    })
}
