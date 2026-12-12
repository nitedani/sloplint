//! The same two calls, in the same order, at three or more call sites: a protocol every caller
//! repeats by hand instead of one function that owns it.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};

pub static RULE: Rule = Rule {
    id: "call-site-ritual",
    summary: "The same two calls of this repository, one after the other, in three or more functions: a ritual every caller repeats",
    help: "give the sequence one function that callers use",
    profile: None,
    priority: Priority::P2,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};
use crate::model::{FileKind, FunctionId, Program};
use std::collections::BTreeMap;

const MIN_SITES: usize = 3;

fn run(program: &Program, out: &mut Vec<Finding>) {
    let mut sites: BTreeMap<(FunctionId, FunctionId), Vec<(FunctionId, usize)>> = BTreeMap::new();
    for caller in 0..program.calls.functions.len() {
        let (file, _) = program.calls.functions[caller];
        if program.files[file].kind != FileKind::Source {
            continue;
        }
        // A ritual is steps, one statement after the other: `f(g())`, `a() && b()` and `<A x={b()} />` compose.
        let calls = &program.function(caller).calls;
        let steps: Vec<(usize, Option<FunctionId>)> =
            program.calls.targets[caller].iter().enumerate().filter(|(i, _)| calls[*i].step).map(|(i, t)| (i, *t)).collect();
        let mut pairs: Vec<(FunctionId, FunctionId, usize)> = Vec::new();
        for pair in steps.windows(2) {
            let [(at, Some(a)), (_, Some(b))] = *pair else { continue };
            if !hook(program, a)
                && !hook(program, b)
                && a != b
                && a != caller
                && b != caller
                && !checks(program, a)
                && !checks(program, b)
                && !pairs.iter().any(|p| (p.0, p.1) == (a, b))
            {
                pairs.push((a, b, at));
            }
        }
        for (a, b, at) in pairs {
            sites.entry((a, b)).or_default().push((caller, at));
        }
    }
    for ((a, b), callers) in sites {
        if callers.len() < MIN_SITES {
            continue;
        }
        let (first, at) = callers[0];
        let (name_a, name_b) = (program.function(a).label(), program.function(b).label());
        let message = format!("`{name_a}` then `{name_b}` is repeated in {} functions", callers.len());
        let call = &program.function(first).calls[at];
        let mut finding = Finding::new(
            &RULE,
            program.function_path(first),
            call.span,
            &program.function(first).anchor,
            &format!("{name_a}>{name_b}"),
            message,
        );
        finding.measure = callers.len() as u32;
        for (caller, at) in &callers[1..] {
            let span = program.function(*caller).calls[*at].span;
            finding.witness.push(Witness { path: program.function_path(*caller).clone(), span, note: "the same two calls".to_string() });
        }
        out.push(finding);
    }
}

/// A React hook: components compose hooks by calling them in a row.
fn hook(program: &Program, id: FunctionId) -> bool {
    program.function(id).label().strip_prefix("use").is_some_and(|rest| rest.starts_with(char::is_uppercase))
}

/// A check such as `assert(…)`: repeating it is what checks are for.
fn checks(program: &Program, id: FunctionId) -> bool {
    let name = program.function(id).label();
    name == "invariant" || name.starts_with("assert") || name.starts_with("expect")
}
