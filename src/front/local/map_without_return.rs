use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, ArrowFunctionBody, Expression, Statement};
use oxc_semantic::NodeId;
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "map-without-return",
    summary: "A `.map`, `.filter`, `.find`, `.some`, `.every`, `.flatMap` or `.reduce` callback with a block body that returns nothing, or a `.map` whose result is thrown away",
    help: "return the value from the callback, or use `for…of` when nothing is built",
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

/// Array methods that read what their callback returns.
const READS_RESULT: &[&str] =
    &["map", "filter", "flatMap", "reduce", "reduceRight", "some", "every", "find", "findIndex", "findLast", "findLastIndex"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let mut returns: BTreeMap<NodeId, u32> = BTreeMap::new();
    for node in cx.nodes() {
        if let AstKind::ReturnStatement(_) = node.kind()
            && let Some(function) = cx.enclosing_function(node.id())
        {
            *returns.entry(function).or_default() += 1;
        }
    }
    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Expression::StaticMemberExpression(member) = call.callee.get_inner_expression() else { continue };
        let method = member.property.name.as_str();
        let Some(callback) = call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression) else {
            continue;
        };
        if !matches!(callback, Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_))
            || !READS_RESULT.contains(&method)
        {
            continue;
        }
        if method == "map" && matches!(cx.parent(node.id()).1, AstKind::ExpressionStatement(_)) {
            let message = "the array this `.map` builds is thrown away".to_string();
            out.push(cx.finding(&RULE, node.id(), message));
            continue;
        }
        let (statements, function) = match callback {
            Expression::ArrowFunctionExpression(f) if !f.r#async => match &f.body {
                ArrowFunctionBody::FunctionBody(b) => (&b.statements, f.node_id.get()),
                _ => continue,
            },
            Expression::FunctionExpression(f) if !f.r#async && !f.generator => match &f.body {
                Some(b) => (&b.statements, f.node_id.get()),
                None => continue,
            },
            _ => continue,
        };
        if statements.is_empty() || matches!(statements.last(), Some(Statement::ThrowStatement(_))) {
            continue;
        }
        if !returns.contains_key(&function) {
            let message = format!("this `.{method}` callback returns nothing, so `.{method}` reads `undefined`");
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}
