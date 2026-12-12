use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{AssertCall, FunctionId, Program, RepoPath};
use std::collections::BTreeMap;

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

/// A test and every assertion in it and in its callbacks; `None` when two tests share the title.
type Test<'p> = Option<(FunctionId, Vec<&'p AssertCall>)>;

/// Each test by file and title.
fn tests(program: &Program) -> BTreeMap<(&RepoPath, &str), Test<'_>> {
    let mut out: BTreeMap<(&RepoPath, &str), Test<'_>> = BTreeMap::new();
    for id in 0..program.calls.functions.len() {
        let Some(title) = &program.function(id).test else { continue };
        let path = program.function_path(id);
        let assertions = program.calls.inner[id].iter().flat_map(|f| &program.function(*f).asserts_calls).collect();
        out.entry((path, title.as_str())).and_modify(|t| *t = None).or_insert(Some((id, assertions)));
    }
    out
}

fn run(head: &Program, base: &Program, out: &mut Vec<Finding>) {
    let base_tests = tests(base);
    for ((path, title), test) in tests(head) {
        let Some((id, assertions)) = test else { continue };
        let Some(Some((_, before))) = base_tests.get(&(path, title)) else { continue };
        if assertions.len() >= before.len() {
            continue;
        }
        let mut kept: Vec<u64> = assertions.iter().map(|a| a.content).collect();
        let mut removed = Vec::new();
        for assertion in before {
            match kept.iter().position(|c| *c == assertion.content) {
                Some(i) => drop(kept.swap_remove(i)),
                None => removed.push(*assertion),
            }
        }
        let count = before.len() - assertions.len();
        let function = head.function(id);
        let message = format!("the test {title} lost {count} of its {} assertions", before.len());
        let mut finding = Finding::new(&RULE, path, function.span, &function.anchor, title, message);
        finding.measure = count as u32;
        finding.witness =
            removed.iter().map(|a| Witness { path: path.clone(), span: a.span, note: format!("`{}` at base", a.callee) }).collect();
        out.push(finding);
    }
}
