//! A guard that quietly leaves when a value is missing: `if (!x) return`. Either the case is
//! reachable and deserves a comment, or it is an invariant and deserves an assertion.

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Expression, IfStatement, Statement, TSType};
use oxc_semantic::NodeId;
use oxc_syntax::operator::{LogicalOperator, UnaryOperator};

pub static RULE: Rule = Rule {
    id: "silent-guard",
    summary: "A bare `return`, `return null` or `continue` under a nullish or `typeof` test, with no comment saying why the case happens",
    help: "assert the invariant, or say in a comment which caller reaches this case",
    profile: None,
    priority: Priority::P3,
    category: Category::Errors,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const BOUNDARY_PREFIXES: &[&str] = &["parse", "validate", "is"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        let AstKind::IfStatement(statement) = node.kind() else { continue };
        if statement.alternate.is_some() || !is_silent_exit(&statement.consequent) || !tests_presence(cx, &statement.test) {
            continue;
        }
        if commented(cx, statement) || in_boundary(cx, node.id()) {
            continue;
        }
        let message = "this guard leaves silently when the value is missing".to_string();
        out.push(cx.finding(&RULE, node.id(), message));
    }
}

fn is_silent_exit(statement: &Statement) -> bool {
    match statement {
        Statement::BlockStatement(block) => matches!(block.body.as_slice(), [only] if is_silent_exit(only)),
        Statement::ContinueStatement(c) => c.label.is_none(),
        Statement::ReturnStatement(r) => r.argument.as_ref().is_none_or(|a| a.get_inner_expression().is_null_or_undefined()),
        _ => false,
    }
}

/// `!x`, `x == null`, `x === undefined`, `typeof x !== 'string'`, or an `||` of them, on a value
/// not typed `unknown`.
fn tests_presence(cx: &Cx, test: &Expression) -> bool {
    match test.get_inner_expression() {
        Expression::LogicalExpression(e) if e.operator == LogicalOperator::Or => {
            tests_presence(cx, &e.left) && tests_presence(cx, &e.right)
        }
        Expression::UnaryExpression(e) if e.operator == UnaryOperator::LogicalNot => is_known(cx, &e.argument),
        Expression::BinaryExpression(e) if e.operator.is_equality() => {
            let subject = if e.right.get_inner_expression().is_null_or_undefined() {
                &e.left
            } else if e.left.get_inner_expression().is_null_or_undefined() {
                &e.right
            } else if let Some(operand) = typeof_operand(&e.left, &e.right).or_else(|| typeof_operand(&e.right, &e.left)) {
                operand
            } else {
                return false;
            };
            is_known(cx, subject)
        }
        _ => false,
    }
}

/// `x` in `typeof x === 'string'`.
fn typeof_operand<'b, 'a>(test: &'b Expression<'a>, other: &Expression) -> Option<&'b Expression<'a>> {
    match (test.get_inner_expression(), other.get_inner_expression()) {
        (Expression::UnaryExpression(t), Expression::StringLiteral(_)) if t.operator == UnaryOperator::Typeof => Some(&t.argument),
        _ => None,
    }
}

/// A value whose type is not `unknown`: an `unknown` input is what a guard is for.
fn is_known(cx: &Cx, subject: &Expression) -> bool {
    let Expression::Identifier(id) = subject.get_inner_expression() else { return true };
    let scoping = cx.semantic.scoping();
    let Some(symbol) = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { return true };
    let annotation = match cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)) {
        AstKind::FormalParameter(p) => p.type_annotation.as_ref(),
        AstKind::VariableDeclarator(d) => d.type_annotation.as_ref(),
        _ => None,
    };
    !annotation.is_some_and(|a| matches!(a.type_annotation, TSType::TSUnknownKeyword(_)))
}

/// A comment inside the guard, or ending on the line just above it.
fn commented(cx: &Cx, statement: &IfStatement) -> bool {
    let text = cx.text();
    let line_start = text[..statement.span.start as usize].rfind('\n').map_or(0, |i| i + 1);
    let above = text[..line_start.saturating_sub(1)].rfind('\n').map_or(0, |i| i + 1) as u32;
    cx.semantic.comments().iter().any(|c| {
        let inside = statement.span.start <= c.span.start && c.span.end <= statement.span.end;
        let before = c.span.end <= statement.span.start
            && c.span.end >= above
            && text[c.span.end as usize..statement.span.start as usize].trim().is_empty();
        inside || before
    })
}

/// Inside a parser, a validator or a predicate, rejecting input is the job.
fn in_boundary(cx: &Cx, node: NodeId) -> bool {
    let Some(function) = cx.enclosing_function(node) else { return false };
    let named = std::iter::once(function).chain(cx.ancestors(function).filter(|(_, k)| super::is_function(k)).map(|(id, _)| id));
    named.filter_map(|f| cx.function_name(f)).take(1).any(|name| {
        BOUNDARY_PREFIXES
            .iter()
            .any(|p| name.strip_prefix(p).is_some_and(|rest| rest.chars().next().is_none_or(|c| c.is_uppercase() || c == '_')))
    })
}
