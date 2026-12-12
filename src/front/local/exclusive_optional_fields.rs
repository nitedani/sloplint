//! Two optional fields of one object asserted never to be set together: a union of two shapes
//! modeled as one shape with checks.

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, BinaryOperator, CallExpression, Expression, LogicalOperator, Statement, UnaryOperator};
use oxc_semantic::NodeId;
use oxc_span::GetSpan;
use std::collections::BTreeSet;

pub static RULE: Rule = Rule {
    id: "exclusive-optional-fields",
    summary: "`assert(!(o.a && o.b))`, `if (o.a && o.b) throw …`, or `if (o.a) assert(!o.b)` with its mirror: two optional fields that must never be set together, kept apart by checks instead of by the type",
    help: "model the two cases as a discriminated union (`{ kind: 'a'; a: A } | { kind: 'b'; b: B }`), so the type rules out both being set",
    profile: None,
    priority: Priority::P3,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

/// `o.a` as the object's text and the field.
type Field<'a> = (&'a str, &'a str);

/// Parsed command lines, requests and environments: their shape comes from the parser, not from a
/// type this code declares.
const PARSED: &[&str] = &["values", "argv", "args", "flags", "query", "body", "params", "searchParams", "env"];

fn check<'a>(cx: &Cx<'_, 'a>, out: &mut Vec<Finding>) {
    let mut halves: BTreeSet<(&'a str, &'a str, &'a str)> = BTreeSet::new();
    let mut reported: BTreeSet<(&'a str, &'a str, &'a str)> = BTreeSet::new();
    let mut report = |object: &'a str, a: &'a str, b: &'a str, node: NodeId, out: &mut Vec<Finding>| {
        let (first, second) = if a < b { (a, b) } else { (b, a) };
        if reported.insert((object, first, second)) {
            let message =
                format!("`{object}.{first}` and `{object}.{second}` are checked never to be set together: make them two cases of a union");
            out.push(cx.finding(&RULE, node, message));
        }
    };
    for node in cx.nodes() {
        match node.kind() {
            AstKind::CallExpression(call) => {
                let Some(argument) = asserted(call) else { continue };
                let Expression::UnaryExpression(not) = argument.get_inner_expression() else { continue };
                if not.operator == UnaryOperator::LogicalNot
                    && let Some(((object, a), (_, b))) = both(cx, &not.argument)
                {
                    report(object, a, b, node.id(), out);
                }
            }
            AstKind::IfStatement(s) => {
                if let Some(((object, a), (_, b))) = both(cx, &s.test)
                    && throws(&s.consequent)
                {
                    report(object, a, b, node.id(), out);
                    continue;
                }
                let Some((object, a)) = field(cx, &s.test) else { continue };
                let Some((other, b)) = excluded(cx, &s.consequent) else { continue };
                if other != object || a == b {
                    continue;
                }
                if halves.contains(&(object, b, a)) {
                    report(object, a, b, node.id(), out);
                } else {
                    halves.insert((object, a, b));
                }
            }
            _ => {}
        }
    }
}

/// The condition an `assert(…)`, `assert.ok(…)`, `invariant(…)` or `console.assert(…)` call checks.
fn asserted<'b, 'a>(call: &'b CallExpression<'a>) -> Option<&'b Expression<'a>> {
    let chain = super::callee_chain(&call.callee);
    let assertion = chain.iter().any(|n| n.starts_with("assert") || *n == "invariant");
    if assertion { call.arguments.first().and_then(Argument::as_expression) } else { None }
}

/// `o.a && o.b`: two fields of one object.
fn both<'a>(cx: &Cx<'_, 'a>, e: &Expression<'a>) -> Option<(Field<'a>, Field<'a>)> {
    let Expression::LogicalExpression(l) = e.get_inner_expression() else { return None };
    if l.operator != LogicalOperator::And {
        return None;
    }
    let (left, right) = (field(cx, &l.left)?, field(cx, &l.right)?);
    (left.0 == right.0 && left.1 != right.1).then_some((left, right))
}

/// `o.a`, `o.a != null` or `o.a !== undefined`: a test that a field is set.
fn field<'a>(cx: &Cx<'_, 'a>, e: &Expression<'a>) -> Option<Field<'a>> {
    match e.get_inner_expression() {
        Expression::StaticMemberExpression(m) if !super::root_name(&m.object).is_some_and(|r| PARSED.contains(&r)) => {
            Some((m.object.span().source_text(cx.text()), m.property.name.as_str()))
        }
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::Inequality | BinaryOperator::StrictInequality) => {
            let nullish = matches!(b.right.get_inner_expression(), Expression::NullLiteral(_))
                || matches!(b.right.get_inner_expression(), Expression::Identifier(id) if id.name == "undefined");
            if nullish { field(cx, &b.left) } else { None }
        }
        _ => None,
    }
}

/// The field a branch asserts is unset: `assert(!o.b)` or `if (o.b) throw …` as its first statement.
fn excluded<'a>(cx: &Cx<'_, 'a>, branch: &Statement<'a>) -> Option<Field<'a>> {
    let first = match branch {
        Statement::BlockStatement(b) => b.body.first()?,
        s => s,
    };
    match first {
        Statement::ExpressionStatement(s) => {
            let Expression::CallExpression(call) = s.expression.get_inner_expression() else { return None };
            let Expression::UnaryExpression(not) = asserted(call)?.get_inner_expression() else { return None };
            if not.operator == UnaryOperator::LogicalNot { field(cx, &not.argument) } else { None }
        }
        Statement::IfStatement(inner) if throws(&inner.consequent) => field(cx, &inner.test),
        _ => None,
    }
}

fn throws(branch: &Statement) -> bool {
    match branch {
        Statement::ThrowStatement(_) => true,
        Statement::BlockStatement(b) => matches!(b.body.first(), Some(Statement::ThrowStatement(_))),
        _ => false,
    }
}
