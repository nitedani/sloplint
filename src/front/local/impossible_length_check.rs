//! A `.length` or `.size` compared with zero in a way that never changes: neither is ever negative.

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{BinaryOperator, Expression};
use oxc_ast::{AstKind, AstType};

pub static RULE: Rule = Rule {
    id: "impossible-length-check",
    summary: "`xs.length < 0`, `xs.length >= 0`, or `0 > seen.size` on a `new Set` or `new Map`: a count compared with zero in a way that is always false or always true",
    help: "test what was meant: `xs.length === 0` for empty, `xs.length > 0` for non-empty",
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
        let (count, operator) = match (counted(cx, &b.left), counted(cx, &b.right)) {
            (Some(name), None) if is_zero(&b.right) => (name, b.operator),
            (None, Some(name)) if is_zero(&b.left) => (name, mirror(b.operator)),
            _ => continue,
        };
        let outcome = match operator {
            BinaryOperator::LessThan => "always false",
            BinaryOperator::GreaterEqualThan => "always true",
            _ => continue,
        };
        let message = format!("a `.{count}` is never negative, so this test is {outcome}");
        out.push(cx.finding(&RULE, node.id(), message));
    }
}

/// `length` in `xs.length`, or `size` in `set.size` of a `new Set` or `new Map`: another object's
/// `size` may use -1 for unknown.
fn counted<'a>(cx: &Cx<'_, 'a>, e: &Expression<'a>) -> Option<&'a str> {
    let Expression::StaticMemberExpression(m) = e.get_inner_expression() else { return None };
    match m.property.name.as_str() {
        "length" => Some("length"),
        "size" if is_collection(cx, &m.object) => Some("size"),
        _ => None,
    }
}

fn is_collection(cx: &Cx, e: &Expression) -> bool {
    let Expression::Identifier(id) = e.get_inner_expression() else { return false };
    let scoping = cx.semantic.scoping();
    let Some(symbol) = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { return false };
    let AstKind::VariableDeclarator(d) = cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)) else { return false };
    matches!(
        d.init.as_ref().map(Expression::get_inner_expression),
        Some(Expression::NewExpression(n)) if matches!(&n.callee, Expression::Identifier(c) if c.name == "Set" || c.name == "Map")
    )
}

fn is_zero(e: &Expression) -> bool {
    matches!(e.get_inner_expression(), Expression::NumericLiteral(n) if n.value == 0.0)
}

/// The operator with its operands swapped: `0 > n` is `n < 0`.
fn mirror(operator: BinaryOperator) -> BinaryOperator {
    match operator {
        BinaryOperator::GreaterThan => BinaryOperator::LessThan,
        BinaryOperator::LessEqualThan => BinaryOperator::GreaterEqualThan,
        BinaryOperator::LessThan => BinaryOperator::GreaterThan,
        BinaryOperator::GreaterEqualThan => BinaryOperator::LessEqualThan,
        other => other,
    }
}
