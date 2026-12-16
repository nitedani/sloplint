use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{Argument, Expression};
use oxc_ast::{AstKind, AstType};

pub static RULE: Rule = Rule {
    id: "unstable-store-args",
    summary: "An inline or ternary-picked function passed to `useSyncExternalStore`, which resubscribes on every render",
    help: "pass functions defined once, outside the component or in `useCallback`",
    profile: None,
    priority: Priority::P2,
    category: Category::Lifecycle,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        if super::callee_name(&call.callee) != Some("useSyncExternalStore") {
            continue;
        }
        let unstable = call.arguments.first().and_then(Argument::as_expression).is_some_and(|e| match e.get_inner_expression() {
            Expression::ConditionalExpression(_) => true,
            e => e.is_function(),
        });
        if unstable {
            out.push(cx.finding(&RULE, node.id(), "this store subscription changes on every render".to_string()));
        }
    }
}
