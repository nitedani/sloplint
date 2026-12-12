use super::{Category, Lane, Priority, Rule, Run};
use crate::correspondence::Correspondence;
use crate::finding::{Finding, Witness};
use crate::model::{AssertCall, FunctionId, Program};

pub static RULE: Rule = Rule {
    id: "deleted-assertion",
    summary: "A test that keeps running but checks less: assertions removed and not replaced",
    help: "restore the assertions, or delete the test if what it checked is gone",
    profile: None,
    priority: Priority::P2,
    category: Category::Tests,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Delta(run),
    rewitness: None,
};

/// Every assertion in test `id` and in its callbacks.
fn assertions(program: &Program, id: FunctionId) -> Vec<&AssertCall> {
    program.calls.inner[id].iter().flat_map(|f| &program.function(*f).asserts_calls).collect()
}

fn run(places: &Correspondence, out: &mut Vec<Finding>) {
    let (head, base) = (places.after(), places.before());
    let mut tests: Vec<(FunctionId, FunctionId)> = places.functions().map(|(a, b)| (b, a)).collect();
    tests.sort_unstable();
    for (id, base_id) in tests {
        let (function, base_path) = (head.function(id), base.function_path(base_id));
        let (Some(title), Some(_)) = (&function.test, &base.function(base_id).test) else { continue };
        let (assertions, before) = (assertions(head, id), assertions(base, base_id));
        if assertions.len() >= before.len() {
            continue;
        }
        let mut kept: Vec<u64> = assertions.iter().map(|a| a.content).collect();
        let mut removed = Vec::new();
        for assertion in &before {
            match kept.iter().position(|c| *c == assertion.content) {
                Some(i) => drop(kept.swap_remove(i)),
                None => removed.push(*assertion),
            }
        }
        let count = before.len() - assertions.len();
        let message = format!("the test {title} lost {count} of its {} assertions", before.len());
        let mut finding = Finding::new(&RULE, head.function_path(id), function.span, &function.anchor, title, message);
        finding.measure = count as u32;
        finding.witness =
            removed.iter().map(|a| Witness { path: base_path.clone(), span: a.span, note: format!("`{}` at base", a.callee) }).collect();
        out.push(finding);
    }
}
