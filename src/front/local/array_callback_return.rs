//! A callback whose result an array method reads, with a path that returns no value.

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, ArrowFunctionBody, Expression};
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

/// Array methods that read what their callback returns; `.map` is `map-without-return`'s.
const READS_RESULT: &[&str] =
    &["filter", "find", "findIndex", "findLast", "findLastIndex", "some", "every", "reduce", "reduceRight", "flatMap", "sort", "toSorted"];

#[derive(Default)]
struct Returns {
    with_value: u32,
    bare: u32,
}

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let mut returns: BTreeMap<NodeId, Returns> = BTreeMap::new();
    for node in cx.nodes() {
        if let AstKind::ReturnStatement(r) = node.kind()
            && let Some(function) = cx.enclosing_function(node.id())
        {
            let entry = returns.entry(function).or_default();
            if r.argument.is_some() { entry.with_value += 1 } else { entry.bare += 1 }
        }
    }
    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Expression::StaticMemberExpression(member) = call.callee.get_inner_expression() else { continue };
        let method = member.property.name.as_str();
        if !READS_RESULT.contains(&method) {
            continue;
        }
        let (statements, function) = match call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression) {
            Some(Expression::ArrowFunctionExpression(f)) if !f.r#async => match &f.body {
                ArrowFunctionBody::FunctionBody(b) => (&b.statements, f.node_id.get()),
                _ => continue,
            },
            Some(Expression::FunctionExpression(f)) if !f.r#async && !f.generator => match &f.body {
                Some(b) => (&b.statements, f.node_id.get()),
                None => continue,
            },
            _ => continue,
        };
        let counts = returns.get(&function);
        let with_value = counts.map_or(0, |r| r.with_value);
        let bare = counts.map_or(0, |r| r.bare);
        let falls_off = super::can_complete(statements);
        let message = if bare > 0 {
            format!("a bare `return` in this `.{method}` callback gives `.{method}` `undefined`")
        } else if with_value > 0 && falls_off {
            format!("a path through this `.{method}` callback reaches its end without returning a value")
        } else if with_value == 0 && falls_off && !statements.is_empty() && matches!(method, "sort" | "toSorted") {
            format!("this `.{method}` comparator returns nothing, so `.{method}` leaves the order as it was")
        } else {
            continue;
        };
        out.push(cx.finding(&RULE, node.id(), message));
    }
}
