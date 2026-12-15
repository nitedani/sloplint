//! A callback whose result an array method reads, with a path that returns no value.

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{Argument, ArrowFunctionBody, Expression, Statement};
use oxc_ast::{AstKind, AstType};
use oxc_semantic::NodeId;
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "array-callback-return",
    summary: "A `.filter`, `.find`, `.some`, `.every`, `.reduce`, `.flatMap` or `.sort` callback with a block body where some path ends without returning a value",
    help: "return a value on every path, or end with the value for the case left out",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &["inconsistent-return"],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

/// Array methods that read what their callback returns.
const READS_RESULT: &[&str] = &[
    "map",
    "filter",
    "find",
    "findIndex",
    "findLast",
    "findLastIndex",
    "some",
    "every",
    "reduce",
    "reduceRight",
    "flatMap",
    "sort",
    "toSorted",
];

/// A function passed first to an array method that reads what it returns.
pub(super) struct Callback<'a> {
    pub call: NodeId,
    pub method: &'a str,
    /// The statements of a block body, unless the function is `async` or a generator.
    pub body: Option<&'a [Statement<'a>]>,
    /// Its `return`s with a value.
    pub with_value: u32,
    /// Its `return`s without one.
    pub bare: u32,
}

pub(super) fn callbacks<'a>(cx: &Cx<'_, 'a>) -> Vec<Callback<'a>> {
    let mut returns: BTreeMap<NodeId, (u32, u32)> = BTreeMap::new();
    for node in cx.of_kind(AstType::ReturnStatement) {
        if let AstKind::ReturnStatement(r) = node.kind()
            && let Some(function) = cx.enclosing_function(node.id())
        {
            let entry = returns.entry(function).or_default();
            if r.argument.is_some() { entry.0 += 1 } else { entry.1 += 1 }
        }
    }
    let mut out = Vec::new();
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Expression::StaticMemberExpression(member) = call.callee.get_inner_expression() else { continue };
        let method = member.property.name.as_str();
        if !READS_RESULT.contains(&method) {
            continue;
        }
        let (body, function) = match call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression) {
            Some(Expression::ArrowFunctionExpression(f)) => match &f.body {
                ArrowFunctionBody::FunctionBody(b) if !f.r#async => (Some(&b.statements[..]), f.node_id.get()),
                _ => (None, f.node_id.get()),
            },
            Some(Expression::FunctionExpression(f)) => match &f.body {
                Some(b) if !f.r#async && !f.generator => (Some(&b.statements[..]), f.node_id.get()),
                _ => (None, f.node_id.get()),
            },
            _ => continue,
        };
        let (with_value, bare) = returns.get(&function).copied().unwrap_or_default();
        out.push(Callback { call: node.id(), method, body, with_value, bare });
    }
    out
}

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for callback in callbacks(cx) {
        let (Some(statements), method) = (callback.body, callback.method) else { continue };
        if method == "map" {
            continue;
        }
        let falls_off = super::can_complete(statements);
        let message = if callback.bare > 0 {
            format!("a bare `return` in this `.{method}` callback gives `.{method}` `undefined`")
        } else if callback.with_value > 0 && falls_off {
            format!("a path through this `.{method}` callback reaches its end without returning a value")
        } else if callback.with_value == 0 && falls_off && !statements.is_empty() && matches!(method, "sort" | "toSorted") {
            format!("this `.{method}` comparator returns nothing, so `.{method}` leaves the order as it was")
        } else {
            continue;
        };
        out.push(cx.finding(&RULE, callback.call, message));
    }
}
