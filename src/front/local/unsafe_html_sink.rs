//! Markup built from values written into the page as HTML: a value holding `<script>` or an
//! `onerror` attribute runs in the page.

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, AssignmentTarget, Expression, JSXAttributeName, JSXAttributeValue, ObjectPropertyKind};

pub static RULE: Rule = Rule {
    id: "unsafe-html-sink",
    summary: "`el.innerHTML = `<p>${text}</p>``, `document.write(value)`, `insertAdjacentHTML` or `dangerouslySetInnerHTML={{ __html: body }}` with markup from a parameter, a prop, `location` or a response body that no sanitizer has passed",
    help: "set `textContent` or render the value as text; when markup is needed, pass it through `DOMPurify.sanitize` or an escaping function first",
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

/// Words in a function or value name that say the markup was cleaned or escaped.
const CLEAN: &[&str] = &["sanitiz", "escape", "purif", "encode", "safe", "trusted"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    for node in cx.nodes() {
        let (sink, value) = match node.kind() {
            AstKind::AssignmentExpression(a) => match &a.left {
                AssignmentTarget::StaticMemberExpression(m) if matches!(m.property.name.as_str(), "innerHTML" | "outerHTML") => {
                    (m.property.name.as_str(), &a.right)
                }
                _ => continue,
            },
            AstKind::CallExpression(call) => {
                let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { continue };
                let index = match m.property.name.as_str() {
                    "write" | "writeln" if matches!(&m.object, Expression::Identifier(d) if d.name == "document") => 0,
                    "insertAdjacentHTML" => 1,
                    _ => continue,
                };
                let Some(value) = call.arguments.get(index).and_then(Argument::as_expression) else { continue };
                (m.property.name.as_str(), value)
            }
            AstKind::JSXAttribute(a) => {
                let JSXAttributeName::Identifier(name) = &a.name else { continue };
                let Some(JSXAttributeValue::ExpressionContainer(c)) = &a.value else { continue };
                let Some(Expression::ObjectExpression(o)) = c.expression.as_expression().map(Expression::get_inner_expression) else {
                    continue;
                };
                let html = o.properties.iter().find_map(|p| match p {
                    ObjectPropertyKind::ObjectProperty(p) if super::key_name(&p.key) == Some("__html") => Some(&p.value),
                    _ => None,
                });
                let (true, Some(value)) = (name.name == "dangerouslySetInnerHTML", html) else { continue };
                ("dangerouslySetInnerHTML", value)
            }
            _ => continue,
        };
        if tainted(cx, value) {
            let message =
                format!("`{sink}` receives markup built from a value its caller or the network controls, and no sanitizer has passed it");
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}

/// Whether markup carries a value from outside this code: a parameter or prop, `location`, or a
/// response body. A sanitizing or escaping call, or a name that says the value is clean, stops it.
fn tainted(cx: &Cx, e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::TemplateLiteral(t) => t.expressions.iter().any(|e| tainted(cx, e)),
        Expression::BinaryExpression(b) => tainted(cx, &b.left) || tainted(cx, &b.right),
        Expression::LogicalExpression(l) => tainted(cx, &l.left) || tainted(cx, &l.right),
        Expression::ConditionalExpression(c) => tainted(cx, &c.consequent) || tainted(cx, &c.alternate),
        Expression::AwaitExpression(a) => tainted(cx, &a.argument),
        Expression::CallExpression(c) => {
            if super::callee_chain(&c.callee).iter().any(|n| says_clean(n)) {
                return false;
            }
            match c.callee.get_inner_expression() {
                Expression::StaticMemberExpression(m) => matches!(m.property.name.as_str(), "text" | "json") || tainted(cx, &m.object),
                _ => false,
            }
        }
        Expression::StaticMemberExpression(m) => {
            let name = m.property.name.as_str();
            !says_clean(name) && (name == "location" || tainted(cx, &m.object))
        }
        Expression::ComputedMemberExpression(m) => tainted(cx, &m.object),
        Expression::Identifier(id) => {
            let symbol = id.reference_id.get().and_then(|r| cx.semantic.scoping().get_reference(r).symbol_id());
            !says_clean(id.name.as_str())
                && match symbol {
                    Some(symbol) => super::is_parameter(cx, symbol),
                    None => id.name == "location",
                }
        }
        _ => false,
    }
}

fn says_clean(name: &str) -> bool {
    let name = name.to_ascii_lowercase();
    CLEAN.iter().any(|word| name.contains(word))
}
