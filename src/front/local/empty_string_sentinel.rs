//! `''` standing in for "failed" or "missing": `catch { return '' }`, `if (!user) return ''`. A
//! caller cannot tell it from a real empty string, so the absence travels on as data.

use super::{Cx, words};
use crate::finding::Finding;
use crate::model::FileKind;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{Expression, Statement};
use oxc_ast::{AstKind, AstType};
use oxc_semantic::NodeId;
use oxc_span::GetSpan;
use oxc_syntax::operator::{LogicalOperator, UnaryOperator};

pub static RULE: Rule = Rule {
    id: "empty-string-sentinel",
    summary: "`return ''` in a `catch` or under a missing-value guard, where `''` means failed or absent",
    help: "return `undefined` (or let the error through) so the caller can tell absence from an empty string",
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

/// First words of a function that builds text, where empty input rightly gives empty output.
const FORMATTING: &[&str] = &[
    "decode",
    "encode",
    "escape",
    "format",
    "indent",
    "join",
    "pad",
    "prefix",
    "render",
    "sanitize",
    "serialize",
    "strip",
    "stringify",
    "suffix",
    "to",
    "trim",
];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.kind != FileKind::Source {
        return;
    }
    for node in cx.of_kind(AstType::ReturnStatement) {
        let AstKind::ReturnStatement(statement) = node.kind() else { continue };
        if !statement.argument.as_ref().is_some_and(is_empty_string) || formats_text(cx, node.id()) {
            continue;
        }
        let message = if in_catch(cx, node.id()) {
            "`''` stands in for an error here; return `undefined` or let the error through"
        } else if under_missing_guard(cx, node.id()) {
            "`''` stands in for a missing value here; return `undefined` so the caller can tell"
        } else {
            continue;
        };
        out.push(cx.finding(&RULE, node.id(), message.to_string()));
    }
}

fn is_empty_string(e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::StringLiteral(s) => s.value.is_empty(),
        Expression::TemplateLiteral(t) => t.expressions.is_empty() && t.quasis.iter().all(|q| q.value.raw.is_empty()),
        _ => false,
    }
}

/// Inside a `catch` block of the same function.
fn in_catch(cx: &Cx, node: NodeId) -> bool {
    cx.ancestors(node).take_while(|(_, kind)| !super::is_function(kind)).any(|(_, kind)| matches!(kind, AstKind::CatchClause(_)))
}

/// The only statement of an `if` whose test checks that a value is missing: `!x`, `x == null`.
fn under_missing_guard(cx: &Cx, node: NodeId) -> bool {
    let (parent, mut kind) = cx.parent(node);
    if let AstKind::BlockStatement(block) = kind {
        if block.body.len() != 1 {
            return false;
        }
        kind = cx.parent(parent).1;
    }
    let AstKind::IfStatement(guard) = kind else { return false };
    let span = cx.semantic.nodes().kind(node).span();
    let consequent = match &guard.consequent {
        Statement::BlockStatement(block) => block.body.first().map(GetSpan::span),
        statement => Some(statement.span()),
    };
    consequent == Some(span) && tests_missing(&guard.test)
}

fn tests_missing(test: &Expression) -> bool {
    match test.get_inner_expression() {
        Expression::LogicalExpression(e) if e.operator == LogicalOperator::Or => tests_missing(&e.left) || tests_missing(&e.right),
        Expression::UnaryExpression(e) => e.operator == UnaryOperator::LogicalNot,
        Expression::BinaryExpression(e) if e.operator.is_equality() => {
            e.left.get_inner_expression().is_null_or_undefined() || e.right.get_inner_expression().is_null_or_undefined()
        }
        _ => false,
    }
}

/// The nearest named function around `node` builds text.
fn formats_text(cx: &Cx, node: NodeId) -> bool {
    let functions = cx.ancestors(node).filter(|(_, kind)| super::is_function(kind));
    functions
        .filter_map(|(id, _)| cx.function_name(id))
        .take(1)
        .any(|name| name == "toString" || words(name).first().is_some_and(|first| FORMATTING.contains(&first.as_str())))
}
