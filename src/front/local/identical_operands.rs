//! The same expression on both sides of a comparison or arithmetic operator.

use super::Cx;
use crate::finding::Finding;
use crate::front::fingerprint;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{BinaryOperator, Expression};
use oxc_ast::{AstKind, AstType};
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "identical-operands",
    summary: "`a === a`, `x.id < x.id`, `n - n`, `flags & flags`: the same expression on both sides of a comparison or arithmetic operator; `x !== x` as a NaN test included",
    help: "compare or combine the two values that were meant; test NaN with `Number.isNaN(x)`",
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
        let operator = b.operator;
        if !operator.is_equality()
            && !operator.is_compare()
            && !matches!(
                operator,
                BinaryOperator::Subtraction
                    | BinaryOperator::Division
                    | BinaryOperator::Remainder
                    | BinaryOperator::BitwiseXOR
                    | BinaryOperator::BitwiseAnd
                    | BinaryOperator::BitwiseOR
            )
        {
            continue;
        }
        let (left, right) = (b.left.get_inner_expression(), b.right.get_inner_expression());
        if is_number(left) && is_number(right) {
            continue;
        }
        let same = fingerprint::content(cx.semantic, left.node_id()) == fingerprint::content(cx.semantic, right.node_id())
            && left.span().source_text(cx.text()) == right.span().source_text(cx.text());
        if !same || !super::is_pure(cx, left) {
            continue;
        }
        // A test that reads a property twice and compares the reads is testing that its getter is stable.
        if operator.is_equality() && cx.is_test() && is_member_read(left) {
            continue;
        }
        let text = left.span().source_text(cx.text());
        let message = match operator {
            BinaryOperator::StrictInequality | BinaryOperator::Inequality => {
                format!("`{text}` is compared with itself, which is true only for NaN; write `Number.isNaN({text})`")
            }
            _ => format!("both sides of `{}` are `{text}`", operator.as_str()),
        };
        out.push(cx.finding(&RULE, node.id(), message));
    }
}

fn is_number(e: &Expression) -> bool {
    matches!(e, Expression::NumericLiteral(_))
}

fn is_member_read(e: &Expression) -> bool {
    match e {
        Expression::ChainExpression(c) => c.expression.as_member_expression().is_some(),
        _ => e.as_member_expression().is_some(),
    }
}
