use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::{AstKind, AstType};

pub static RULE: Rule = Rule {
    id: "uncleared-interval",
    summary: "`setInterval(..)` whose handle is thrown away, directly or by a wrapper that hands it back (`unrefTimer(setInterval(…))`), so nothing can ever stop it",
    help: "keep the handle and `clearInterval` it when its owner goes away",
    profile: None,
    priority: Priority::P1,
    category: Category::Lifecycle,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::LocalAndProgram(check, crate::rules::uncleared_interval::wrapped),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.of_kind(AstType::CallExpression) {
        if let AstKind::CallExpression(call) = node.kind()
            && super::callee_name(&call.callee) == Some("setInterval")
            && matches!(cx.parent(node.id()).1, AstKind::ExpressionStatement(_))
        {
            out.push(cx.finding(&RULE, node.id(), "this interval can never be cleared".to_string()));
        }
    }
}
