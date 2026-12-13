use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run, lexicon};
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, Expression, ObjectPropertyKind};
use oxc_semantic::NodeId;
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "leaked-listener",
    summary: "A listener added with an inline handler inside a function, with no `signal`, no `once` and no returned disposer",
    help: "pass `{ signal }` or `{ once: true }`, or return a function that removes it",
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

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let bin = cx.is_bin();
    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Expression::StaticMemberExpression(callee) = &call.callee else { continue };
        if !lexicon::LISTENS.contains(&callee.property.name.as_str()) {
            continue;
        }
        let inline = matches!(call.arguments.get(1), Some(Argument::ArrowFunctionExpression(_) | Argument::FunctionExpression(_)));
        let Some(function) = cx.enclosing_function(node.id()) else { continue };
        if !inline || bounded(call.arguments.get(2)) || is_local(cx, &callee.object, function, bin) || returns_disposer(cx, function) {
            continue;
        }
        out.push(cx.finding(&RULE, node.id(), "this listener can never be removed".to_string()));
    }
}

/// `{ signal }` or `{ once: true }`.
fn bounded(options: Option<&Argument>) -> bool {
    let Some(Expression::ObjectExpression(o)) = options.and_then(Argument::as_expression).map(|e| e.get_inner_expression()) else {
        return false;
    };
    o.properties.iter().any(|p| match p {
        ObjectPropertyKind::ObjectProperty(p) => match super::key_name(&p.key) {
            Some("signal") => true,
            Some("once") => matches!(p.value, Expression::BooleanLiteral(ref b) if b.value),
            _ => false,
        },
        ObjectPropertyKind::SpreadProperty(_) => true,
        ObjectPropertyKind::MethodProperty(_) => false,
    })
}

/// A function that returns a function, as an effect's cleanup does.
fn returns_disposer(cx: &Cx, function: NodeId) -> bool {
    if let AstKind::ArrowFunctionExpression(f) = cx.semantic.nodes().kind(function)
        && let Some(body) = f.body.as_expression()
    {
        return body.get_inner_expression().is_function();
    }
    let span = cx.semantic.nodes().kind(function).span();
    cx.nodes().any(|n| match n.kind() {
        AstKind::ReturnStatement(r) => {
            span.contains_inclusive(r.span)
                && r.argument.as_ref().is_some_and(|a| a.get_inner_expression().is_function())
                && cx.enclosing_function(n.id()) == Some(function)
        }
        _ => false,
    })
}

/// A target created in the same function lives and dies with it, and so does one an emitter
/// hands to a callback, such as a request's `req` and `res`.
fn is_local(cx: &Cx, target: &Expression, function: NodeId, bin: bool) -> bool {
    let id = match target.get_inner_expression() {
        Expression::StaticMemberExpression(m) => return is_local(cx, &m.object, function, bin),
        Expression::ComputedMemberExpression(m) => return is_local(cx, &m.object, function, bin),
        Expression::ChainExpression(c) => match &c.expression {
            oxc_ast::ast::ChainElement::StaticMemberExpression(m) => return is_local(cx, &m.object, function, bin),
            oxc_ast::ast::ChainElement::ComputedMemberExpression(m) => return is_local(cx, &m.object, function, bin),
            _ => return false,
        },
        Expression::Identifier(id) => id,
        _ => return false,
    };
    let scoping = cx.semantic.scoping();
    let Some(symbol) = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else {
        return id.name == "process" && bin;
    };
    let declaration = scoping.symbol_declaration(symbol);
    match cx.semantic.nodes().kind(declaration) {
        AstKind::VariableDeclarator(_) => cx.enclosing_function(declaration) == Some(function),
        AstKind::FormalParameter(_) => {
            cx.enclosing_function(declaration) == Some(function)
                && (cx.is_callback(function) || matches!(id.name.as_str(), "req" | "res" | "socket" | "stream" | "child" | "page" | "proc"))
        }
        AstKind::ImportDefaultSpecifier(_) | AstKind::ImportNamespaceSpecifier(_) => {
            matches!(cx.parent(declaration).1, AstKind::ImportDeclaration(d) if matches!(d.source.value.as_str(), Some("node:process" | "process")))
                && bin
        }
        _ => false,
    }
}
