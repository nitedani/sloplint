//! A comparison or logical expression whose outcome is fixed by how one operand is written.

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{BinaryOperator, Expression, LogicalOperator, UnaryOperator};

pub static RULE: Rule = Rule {
    id: "constant-binary-expression",
    summary: "`x === {}`, `!a === null`, `typeof x === 'strng'`, `a + b ?? 0`, `null ?? x`, `opts.on || true`: a comparison or `&&`/`||`/`??` whose outcome never depends on the other operand",
    help: "compare with what was meant: a field, `Array.isArray(x)`, `x === null`, a valid `typeof` name, or parenthesize the `!` or `??` operand",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &["unnecessary-condition"],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const TYPEOF_NAMES: &[&str] = &["undefined", "object", "boolean", "number", "bigint", "string", "symbol", "function"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        let message = match node.kind() {
            AstKind::BinaryExpression(b) if b.operator.is_equality() => {
                let strict = matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::StrictInequality);
                let outcome =
                    if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) { "false" } else { "true" };
                let (left, right) = (b.left.get_inner_expression(), b.right.get_inner_expression());
                if (strict && (is_fresh(left) || is_fresh(right))) || (is_fresh(left) && is_fresh(right)) {
                    format!("a value written here is a new object, equal to nothing else, so this is always {outcome}")
                } else if strict && ((is_negation(left) && is_non_boolean(right)) || (is_negation(right) && is_non_boolean(left))) {
                    format!(
                        "`!` makes a boolean, which never equals this value, so this is always {outcome}; parenthesize what `!` should negate"
                    )
                } else if let Some(name) = unknown_typeof(left, right).or_else(|| unknown_typeof(right, left)) {
                    format!("`typeof` never returns '{name}', so this is always {outcome}")
                } else {
                    continue;
                }
            }
            AstKind::LogicalExpression(l) => {
                let left = l.left.get_inner_expression();
                match l.operator {
                    LogicalOperator::Coalesce if is_nullish(left) => {
                        "the left side is always `null` or `undefined`, so `??` always gives the right side".to_string()
                    }
                    LogicalOperator::Coalesce if never_nullish(left) => {
                        "the left side is never `null` or `undefined`, so the right side of `??` never applies".to_string()
                    }
                    LogicalOperator::Or | LogicalOperator::And if is_fresh(left) => {
                        format!(
                            "the left side is a new object, always truthy, so `{}` never depends on the right side",
                            l.operator.as_str()
                        )
                    }
                    LogicalOperator::Or if is_boolean(&l.right, true) => "`|| true` makes this always truthy".to_string(),
                    LogicalOperator::And if is_boolean(&l.right, false) => "`&& false` makes this always falsy".to_string(),
                    _ => continue,
                }
            }
            _ => continue,
        };
        out.push(cx.finding(&RULE, node.id(), message));
    }
}

/// An expression that builds a new object each time it runs.
fn is_fresh(e: &Expression) -> bool {
    matches!(
        e.get_inner_expression(),
        Expression::ObjectExpression(_)
            | Expression::ArrayExpression(_)
            | Expression::ArrowFunctionExpression(_)
            | Expression::FunctionExpression(_)
            | Expression::ClassExpression(_)
            | Expression::RegExpLiteral(_)
            | Expression::NewExpression(_)
    )
}

/// `!x`.
fn is_negation(e: &Expression) -> bool {
    matches!(e, Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot)
}

/// A literal that is not a boolean.
fn is_non_boolean(e: &Expression) -> bool {
    match e {
        Expression::NullLiteral(_) | Expression::NumericLiteral(_) | Expression::StringLiteral(_) | Expression::TemplateLiteral(_) => true,
        Expression::Identifier(id) => id.name == "undefined",
        e => is_fresh(e),
    }
}

/// The string `typeof x` is compared with, when `typeof` never returns it.
fn unknown_typeof<'a>(side: &Expression<'a>, other: &Expression<'a>) -> Option<&'a str> {
    let Expression::UnaryExpression(u) = side else { return None };
    let Expression::StringLiteral(name) = other else { return None };
    let name = name.value.as_str()?;
    (u.operator == UnaryOperator::Typeof && !TYPEOF_NAMES.contains(&name)).then_some(name)
}

fn is_nullish(e: &Expression) -> bool {
    match e {
        Expression::NullLiteral(_) => true,
        Expression::Identifier(id) => id.name == "undefined",
        Expression::UnaryExpression(u) => u.operator == UnaryOperator::Void,
        _ => false,
    }
}

/// An expression whose value is never `null` or `undefined`: a literal, a new object, a template,
/// arithmetic, a comparison, `!x` or `typeof x`.
fn never_nullish(e: &Expression) -> bool {
    match e {
        Expression::BooleanLiteral(_)
        | Expression::NumericLiteral(_)
        | Expression::BigIntLiteral(_)
        | Expression::StringLiteral(_)
        | Expression::TemplateLiteral(_)
        | Expression::BinaryExpression(_) => true,
        Expression::UnaryExpression(u) => u.operator != UnaryOperator::Void,
        e => is_fresh(e),
    }
}

fn is_boolean(e: &Expression, value: bool) -> bool {
    matches!(e.get_inner_expression(), Expression::BooleanLiteral(b) if b.value == value)
}
