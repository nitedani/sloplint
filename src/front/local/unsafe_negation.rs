//! `!key in object` and `!value instanceof Class`: `!` binds tighter, so the left operand is negated
//! first and the test compares a boolean.

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{BinaryOperator, Expression, UnaryOperator};
use oxc_ast::{AstKind, AstType};
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "unsafe-negation",
    summary: "`!key in object` or `!value instanceof Class`: the `!` applies to the left operand only, so the test asks whether a boolean is in the object",
    help: "negate the whole test: `!(key in object)`, `!(value instanceof Class)`",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.of_kind(AstType::BinaryExpression) {
        let AstKind::BinaryExpression(b) = node.kind() else { continue };
        if !matches!(b.operator, BinaryOperator::In | BinaryOperator::Instanceof) {
            continue;
        }
        let Expression::UnaryExpression(negation) = &b.left else { continue };
        if negation.operator != UnaryOperator::LogicalNot {
            continue;
        }
        let operator = b.operator.as_str();
        let operand = negation.argument.span().source_text(cx.text());
        let message = format!("`!` negates `{operand}` before `{operator}` runs; write `!({operand} {operator} …)`");
        out.push(cx.finding(&RULE, node.id(), message));
    }
}
