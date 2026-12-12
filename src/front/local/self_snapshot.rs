use super::{Cx, assertion};
use crate::finding::{Finding, Level};
use crate::rules::{Category, Priority, Rule, Run};
use oxc_ast::AstKind;

pub static RULE: Rule = Rule {
    id: "self-snapshot",
    summary: "A unit test snapshotting a computed value, which records whatever the code returns today",
    help: "assert the values that matter; keep snapshots for rendered output reviewed by eye",
    default: [Level::Warn; 2],
    priority: Priority::P3,
    category: Category::Tests,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if !cx.is_test() || cx.path().as_str().split('/').any(|d| d.starts_with("e2e")) {
        return;
    }
    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Some(a) = assertion(call) else { continue };
        if matches!(a.matcher, "toMatchSnapshot" | "toMatchInlineSnapshot")
            && a.subject.is_some_and(|s| !s.get_inner_expression().is_literal())
        {
            out.push(cx.finding(&RULE, node.id(), "this snapshot records the code's own output".to_string()));
        }
    }
}
