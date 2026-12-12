use super::{Cx, callee_chain};
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;

pub static RULE: Rule = Rule {
    id: "unawaited-async-assertion",
    summary: "`expect(…).resolves`, `expect(…).rejects` or `assert.rejects(…)` neither awaited nor returned: the test ends before it checks anything",
    help: "`await` the assertion, or return it from the test",
    profile: None,
    priority: Priority::P1,
    category: Category::Tests,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if !cx.is_test() {
        return;
    }
    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let chain = callee_chain(&call.callee);
        let asynchronous = match chain.first() {
            Some(&"expect") => chain.iter().any(|m| matches!(*m, "resolves" | "rejects")),
            Some(&"assert") => matches!(chain.get(1), Some(&("rejects" | "doesNotReject"))) && chain.len() == 2,
            _ => false,
        };
        if asynchronous && matches!(cx.parent(node.id()).1, AstKind::ExpressionStatement(_)) {
            let message = "this asynchronous assertion is not awaited, so the test passes before it runs".to_string();
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}
