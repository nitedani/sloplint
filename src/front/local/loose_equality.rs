use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::{AstKind, AstType};

pub static RULE: Rule = Rule {
    id: "loose-equality",
    summary: "`==` or `!=`, which converts types before comparing; `x == null` and `typeof x == 'string'` aside",
    help: "use `===` or `!==`",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};
use oxc_ast::ast::{BinaryOperator, Expression, UnaryOperator};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.of_kind(AstType::BinaryExpression) {
        let AstKind::BinaryExpression(b) = node.kind() else { continue };
        if !matches!(b.operator, BinaryOperator::Equality | BinaryOperator::Inequality) {
            continue;
        }
        let exempt = |e: &Expression| match e.get_inner_expression() {
            Expression::NullLiteral(_) => true,
            Expression::Identifier(id) => id.name == "undefined",
            Expression::UnaryExpression(u) => u.operator == UnaryOperator::Typeof,
            _ => false,
        };
        if !exempt(&b.left) && !exempt(&b.right) {
            let strict = if b.operator == BinaryOperator::Equality { "===" } else { "!==" };
            out.push(cx.finding(&RULE, node.id(), format!("`{}` converts types before comparing; use `{strict}`", b.operator.as_str())));
        }
    }
}
