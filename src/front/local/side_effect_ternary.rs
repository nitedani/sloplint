use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;

pub static RULE: Rule = Rule {
    id: "side-effect-ternary",
    summary: "A conditional expression used as a statement, run only for its side effects",
    help: "write an `if`/`else`",
    profile: None,
    priority: Priority::P3,
    category: Category::Readability,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        if let AstKind::ConditionalExpression(_) = node.kind()
            && let (_, AstKind::ExpressionStatement(_)) = cx.parent(node.id())
        {
            let message = "this ternary is a statement; its value is thrown away".to_string();
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}
