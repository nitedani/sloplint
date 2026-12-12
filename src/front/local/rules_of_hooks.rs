//! A React hook called where it may not run on every render, or outside a component or hook:
//! React matches hook state by call order, so the order must be the same each time.

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::Expression;
use oxc_semantic::NodeId;
use oxc_span::GetSpan;
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "rules-of-hooks",
    summary: "`useX()` inside an `if`, loop, `switch`, `?:`, `&&`, `try`, after an early `return`, in a callback, or in a function that is neither a component nor a hook",
    help: "call hooks unconditionally at the top of a component or a `use*` function, and branch on their results instead",
    profile: None,
    priority: Priority::P1,
    category: Category::Lifecycle,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

/// Calls that take a component written as a function literal.
const WRAPPERS: &[&str] = &["memo", "forwardRef", "observer"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() || cx.path().as_str().contains(".stories.") || !uses_react(cx) {
        return;
    }
    let mut returns: BTreeMap<NodeId, Vec<u32>> = BTreeMap::new();
    for node in cx.nodes() {
        if let AstKind::ReturnStatement(r) = node.kind()
            && let Some(function) = cx.enclosing_function(node.id())
        {
            returns.entry(function).or_default().push(r.span.end);
        }
    }
    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Some(hook) = hook_name(&call.callee) else { continue };
        let Some(function) = cx.enclosing_function(node.id()) else { continue };
        let name = cx.function_name(function);
        let message = if name.is_some_and(is_component_or_hook) || wrapped(cx, function) {
            if let Some(place) = conditional(cx, node.id(), function) {
                format!("`{hook}` is called {place}, so it may not run on every render")
            } else if returns.get(&function).is_some_and(|ends| ends.iter().any(|end| *end <= call.span.start)) {
                format!("`{hook}` is called after an early `return`, so it may not run on every render")
            } else {
                continue;
            }
        } else if cx.is_callback(function) {
            format!("`{hook}` is called inside a callback; call it at the top level of the component or hook")
        } else if let Some(name) = name {
            format!("`{hook}` is called in `{name}`, which is neither a component nor a `use*` hook")
        } else {
            continue;
        };
        out.push(cx.finding(&RULE, node.id(), message));
    }
}

/// A file with JSX or an import from React, Preact or a React binding: elsewhere `useFirst()` is
/// an ordinary function.
fn uses_react(cx: &Cx) -> bool {
    cx.nodes().any(|n| match n.kind() {
        AstKind::JSXElement(_) | AstKind::JSXFragment(_) => true,
        AstKind::ImportDeclaration(d) => {
            d.source.value.as_str().is_some_and(|s| s.starts_with("react") || s.starts_with("preact") || s.contains("/react"))
        }
        _ => false,
    })
}

/// `useState` in `useState()` or `React.useState()`; `use()` itself may be called conditionally.
fn hook_name<'a>(callee: &Expression<'a>) -> Option<&'a str> {
    let name = match callee.get_inner_expression() {
        Expression::Identifier(id) => id.name.as_str(),
        Expression::StaticMemberExpression(m) if matches!(&m.object, Expression::Identifier(o) if o.name == "React") => {
            m.property.name.as_str()
        }
        _ => return None,
    };
    is_hook(name).then_some(name)
}

fn is_hook(name: &str) -> bool {
    name.strip_prefix("use").and_then(|rest| rest.chars().next()).is_some_and(|c| c.is_ascii_uppercase())
}

fn is_component_or_hook(name: &str) -> bool {
    is_hook(name) || is_component_name(name)
}

fn is_component_name(name: &str) -> bool {
    name.chars().next().is_some_and(|c| c.is_ascii_uppercase())
}

/// A function literal passed to `memo`, `forwardRef` or `observer`, or to a higher-order component
/// whose result names a component: `const Movies = withFallback(() => …)`, `export default withAuth(() => …)`.
fn wrapped(cx: &Cx, function: NodeId) -> bool {
    let mut argument = function;
    while cx.is_callback(argument) {
        let (call, AstKind::CallExpression(c)) = cx.parent(argument) else { return false };
        let Some(callee) = super::callee_name(&c.callee).filter(|n| !is_hook(n)) else { return false };
        if WRAPPERS.contains(&callee) {
            return true;
        }
        match cx.parent(call).1 {
            AstKind::VariableDeclarator(d) => return d.id.get_binding_identifier().is_some_and(|id| is_component_name(&id.name)),
            AstKind::ExportDefaultDeclaration(_) => return callee.starts_with("with"),
            _ => argument = call,
        }
    }
    false
}

/// Where between `function` and the call a branch, loop or `try` decides whether the call runs.
fn conditional(cx: &Cx, call: NodeId, function: NodeId) -> Option<&'static str> {
    let mut child = cx.semantic.nodes().kind(call).span();
    for (id, kind) in cx.ancestors(call) {
        if id == function {
            return None;
        }
        let place = match kind {
            AstKind::IfStatement(s) if s.test.span() != child => Some("inside an `if`"),
            AstKind::ConditionalExpression(e) if e.test.span() != child => Some("in a branch of `?:`"),
            AstKind::LogicalExpression(l) if l.right.span() == child => Some("on the right of a short-circuit operator"),
            AstKind::SwitchCase(_) => Some("inside a `switch` case"),
            AstKind::ForStatement(_)
            | AstKind::ForInStatement(_)
            | AstKind::ForOfStatement(_)
            | AstKind::WhileStatement(_)
            | AstKind::DoWhileStatement(_) => Some("inside a loop"),
            AstKind::TryStatement(_) => Some("inside `try`"),
            _ => None,
        };
        if place.is_some() {
            return place;
        }
        child = kind.span();
    }
    None
}
