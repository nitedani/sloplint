use super::Cx;
use crate::finding::{Finding, Level};
use crate::rules::{Category, Priority, Rule, Run};
use oxc_ast::AstKind;

pub static RULE: Rule = Rule {
    id: "uncleared-interval",
    summary: "`setInterval(..)` whose handle is thrown away, so nothing can ever stop it",
    help: "keep the handle and `clearInterval` it when its owner goes away",
    default: [Level::Warn, Level::Error],
    priority: Priority::P1,
    category: Category::Lifecycle,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        if let AstKind::CallExpression(call) = node.kind()
            && super::callee_name(&call.callee) == Some("setInterval")
            && matches!(cx.parent(node.id()).1, AstKind::ExpressionStatement(_))
        {
            out.push(cx.finding(&RULE, node.id(), "this interval can never be cleared".to_string()));
        }
    }
}
