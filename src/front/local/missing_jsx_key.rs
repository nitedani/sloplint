//! A JSX element built for each item of `.map` without a `key`: React cannot tell the items apart
//! when the list changes, so state moves to the wrong row.

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, ArrowFunctionBody, Expression, JSXAttributeItem, JSXAttributeName};
use oxc_semantic::NodeId;
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "missing-jsx-key",
    summary: "`items.map(item => <Row …/>)` without a `key` prop, or a `<>…</>` fragment returned from `.map`, which cannot take one",
    help: "give each element a stable `key` from its item (`key={item.id}`); use `<Fragment key={…}>` instead of `<>`",
    profile: None,
    priority: Priority::P2,
    category: Category::Lifecycle,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check<'a>(cx: &Cx<'_, 'a>, out: &mut Vec<Finding>) {
    if !cx.nodes().any(|n| matches!(n.kind(), AstKind::JSXElement(_) | AstKind::JSXFragment(_))) {
        return;
    }
    let mut returned: BTreeMap<NodeId, Vec<&'a Expression<'a>>> = BTreeMap::new();
    for node in cx.nodes() {
        if let AstKind::ReturnStatement(r) = node.kind()
            && let Some(argument) = &r.argument
            && let Some(function) = cx.enclosing_function(node.id())
        {
            returned.entry(function).or_default().push(argument);
        }
    }
    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        if !matches!(super::callee_name(&call.callee), Some("map" | "flatMap")) || !call.callee.is_member_expression() {
            continue;
        }
        let results: Vec<&Expression> = match call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression)
        {
            Some(Expression::ArrowFunctionExpression(f)) => match &f.body {
                ArrowFunctionBody::FunctionBody(_) => returned.get(&f.node_id.get()).cloned().unwrap_or_default(),
                body => body.as_expression().into_iter().collect(),
            },
            Some(Expression::FunctionExpression(f)) => returned.get(&f.node_id.get()).cloned().unwrap_or_default(),
            _ => continue,
        };
        for result in results {
            unkeyed(cx, result, out);
        }
    }
}

/// Reports each element `e` evaluates to that has no `key`, through `?:`, `&&` and `||`.
fn unkeyed(cx: &Cx, e: &Expression, out: &mut Vec<Finding>) {
    match e.get_inner_expression() {
        Expression::ConditionalExpression(c) => {
            unkeyed(cx, &c.consequent, out);
            unkeyed(cx, &c.alternate, out);
        }
        Expression::LogicalExpression(l) => unkeyed(cx, &l.right, out),
        Expression::JSXFragment(f) => {
            let message = "a `<>` fragment cannot take a `key`; use `<Fragment key={…}>`".to_string();
            out.push(cx.finding(&RULE, f.node_id.get(), message));
        }
        Expression::JSXElement(element) => {
            let keyed = element.opening_element.attributes.iter().any(|a| match a {
                JSXAttributeItem::Attribute(a) => matches!(&a.name, JSXAttributeName::Identifier(id) if id.name == "key"),
                JSXAttributeItem::SpreadAttribute(_) => true,
            });
            if !keyed {
                let message = "this element is built once per item but has no `key`".to_string();
                out.push(cx.finding(&RULE, element.node_id.get(), message));
            }
        }
        _ => {}
    }
}
