//! A production function that throws less and logs or returns empty more: a failure the caller
//! used to see now passes as success.

use super::{Category, Lane, Priority, Rule, Run};
use crate::correspondence::Correspondence;
use crate::finding::{Finding, Witness};

pub static RULE: Rule = Rule {
    id: "softened-failure",
    summary: "A production function that drops a `throw` and adds a `console.warn`/`console.error` or an empty `return` instead: the failure now reads as success",
    help: "keep throwing, or return a result type the callers must handle",
    profile: None,
    priority: Priority::P1,
    category: Category::Errors,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Delta(run),
    rewitness: None,
};

fn run(places: &Correspondence, out: &mut Vec<Finding>) {
    for super::Continued { path, function, base_path, before, .. } in super::same_functions(places) {
        if function.throws >= before.throws {
            continue;
        }
        let instead = match () {
            _ if function.warnings > before.warnings => "logs a warning",
            _ if function.empty_returns > before.empty_returns => "returns nothing",
            _ => continue,
        };
        let message = format!("`{}` throws {} time(s) less and {instead} instead", function.label(), before.throws - function.throws);
        let mut finding = Finding::new(&RULE, path, function.span, &function.anchor, instead, message);
        finding.measure = before.throws - function.throws;
        finding.witness.push(Witness {
            path: base_path.clone(),
            span: before.span,
            note: format!("threw {} time(s) at base", before.throws),
        });
        out.push(finding);
    }
}
