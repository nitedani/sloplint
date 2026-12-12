//! An exported function that turned `async`: a caller that does not await it now gets a promise
//! where it read a value.

use super::{Category, Lane, Priority, Rule, Run};
use crate::correspondence::Correspondence;
use crate::finding::{Finding, Witness};

pub static RULE: Rule = Rule {
    id: "sync-to-async",
    summary: "An exported function that was synchronous at base and is `async` now: callers that do not `await` it read a promise",
    help: "update every caller in the same change, or add an async variant beside the synchronous one",
    profile: None,
    priority: Priority::P2,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Delta(run),
    rewitness: None,
};

fn run(places: &Correspondence, out: &mut Vec<Finding>) {
    for super::Continued { path, function, base_path, before, .. } in super::same_functions(places) {
        let promised = before.returns.as_deref().is_some_and(|r| r.starts_with("Promise<"));
        if function.exported_as.is_empty() || before.exported_as.is_empty() || before.is_async || promised || !function.is_async {
            continue;
        }
        let message = format!("`{}` is `async` now; it returned its value directly at base", function.label());
        let mut finding = Finding::new(&RULE, path, function.span, &function.anchor, "", message);
        finding.witness.push(Witness { path: base_path.clone(), span: before.span, note: "synchronous at base".to_string() });
        out.push(finding);
    }
}
