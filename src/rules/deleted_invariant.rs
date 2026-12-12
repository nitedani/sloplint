//! A production function that loses an `assert(…)` or `invariant(…)` and gains no other check or
//! `throw` in its place: a contract quietly dropped during a cleanup.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{AssertCall, Program};

pub static RULE: Rule = Rule {
    id: "deleted-invariant",
    summary: "A production function that loses an `assert(…)`, `assertUsage(…)` or `invariant(…)` with no other check or `throw` in its place",
    help: "restore the check, or move it to where the condition is now guaranteed",
    profile: None,
    priority: Priority::P1,
    category: Category::Integrity,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Delta(run),
    rewitness: None,
};

fn run(head: &Program, base: &Program, out: &mut Vec<Finding>) {
    for (path, function, before) in super::same_functions(head, base) {
        let checks = |invariants: &[AssertCall], throws: u32| invariants.len() + throws as usize;
        if checks(&function.invariants, function.throws) >= checks(&before.invariants, before.throws) {
            continue;
        }
        let mut kept: Vec<u64> = function.invariants.iter().map(|a| a.content).collect();
        let mut removed = Vec::new();
        for check in &before.invariants {
            match kept.iter().position(|c| *c == check.content) {
                Some(i) => drop(kept.swap_remove(i)),
                None => removed.push(check),
            }
        }
        if removed.is_empty() {
            continue;
        }
        let callees: Vec<&str> = removed.iter().map(|a| a.callee.as_str()).collect();
        let message = format!("`{}` lost {} check(s) with nothing in their place: {}", function.label(), removed.len(), callees.join(", "));
        let mut finding = Finding::new(&RULE, path, function.span, &function.anchor, &callees.join(","), message);
        finding.measure = removed.len() as u32;
        finding.witness =
            removed.iter().map(|a| Witness { path: path.clone(), span: a.span, note: format!("`{}` at base", a.callee) }).collect();
        out.push(finding);
    }
}
