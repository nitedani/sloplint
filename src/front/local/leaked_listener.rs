use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run, lexicon};
use oxc_ast::ast::{Argument, Expression, ObjectPropertyKind};
use oxc_ast::{AstKind, AstType};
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
    for node in cx.of_kind(AstType::CallExpression) {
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
    cx.in_span(span).any(|n| match n.kind() {
        AstKind::ReturnStatement(r) => {
            r.argument.as_ref().is_some_and(|a| a.get_inner_expression().is_function()) && cx.enclosing_function(n.id()) == Some(function)
        }
        _ => false,
    })
}

/// A target created in the same function lives and dies with it, and so does one an emitter
/// hands to a callback, such as a request's `req` and `res`.
fn is_local(cx: &Cx, target: &Expression, function: NodeId, bin: bool) -> bool {
    let id = match target.get_inner_expression() {
        Expression::CallExpression(_) | Expression::NewExpression(_) => return true,
        Expression::StaticMemberExpression(m) => return is_local(cx, &m.object, function, bin),
        Expression::ComputedMemberExpression(m) => return is_local(cx, &m.object, function, bin),
        Expression::ChainExpression(c) => match &c.expression {
            oxc_ast::ast::ChainElement::CallExpression(_) => return true,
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
    let in_enclosing_fn = |decl_fn: Option<NodeId>| {
        let Some(decl_fn) = decl_fn else { return false };
        decl_fn == function || cx.ancestors(function).any(|(anc, _)| anc == decl_fn)
    };
    match cx.semantic.nodes().kind(declaration) {
        AstKind::VariableDeclarator(_) => in_enclosing_fn(cx.enclosing_function(declaration)),
        AstKind::FormalParameter(_) => {
            cx.enclosing_function(declaration) == Some(function)
                && (cx.is_callback(function)
                    || matches!(id.name.as_str(), "req" | "res" | "socket" | "stream" | "child" | "page" | "proc")
                    || helper_takes_local_emitter(cx, function, declaration))
        }
        AstKind::ImportDefaultSpecifier(_) | AstKind::ImportNamespaceSpecifier(_) => {
            matches!(cx.parent(declaration).1, AstKind::ImportDeclaration(d) if matches!(d.source.value.as_str(), Some("node:process" | "process")))
                && bin
        }
        _ => false,
    }
}

/// A non-exported helper function whose parameter at `param_node` is only ever called in this file
/// with a locally-created variable (e.g. `recordAttempts(commands)` where `commands = redis.duplicate(...)`).
fn helper_takes_local_emitter(cx: &Cx, function: NodeId, param_node: NodeId) -> bool {
    let AstKind::Function(f) = cx.semantic.nodes().kind(function) else { return false };
    let Some(fn_id) = &f.id else { return false };
    if matches!(cx.parent(function).1, AstKind::ExportNamedDeclaration(_) | AstKind::ExportDefaultDeclaration(_)) {
        return false;
    }
    let Some(param_idx) = f.params.items.iter().position(|p| p.span == cx.semantic.nodes().kind(param_node).span()) else {
        return false;
    };
    let scoping = cx.semantic.scoping();
    let Some(fn_sym) = fn_id.symbol_id.get() else { return false };
    let mut saw_call = false;
    for reference in scoping.get_resolved_references(fn_sym) {
        let ref_node = reference.node_id();
        let (parent_id, parent_kind) = cx.parent(ref_node);
        let AstKind::CallExpression(call) = parent_kind else { return false };
        if !matches!(call.callee.get_inner_expression(), Expression::Identifier(id) if id.span == cx.semantic.nodes().kind(ref_node).span())
        {
            return false;
        }
        let Some(arg) = call.arguments.get(param_idx).and_then(|a| a.as_expression()) else { return false };
        let Some(caller_fn) = cx.enclosing_function(parent_id) else { return false };
        let arg_is_local = match arg.get_inner_expression() {
            Expression::NewExpression(_) | Expression::CallExpression(_) => true,
            Expression::Identifier(arg_id) => {
                arg_id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()).is_some_and(|sym| {
                    let decl = scoping.symbol_declaration(sym);
                    matches!(cx.semantic.nodes().kind(decl), AstKind::VariableDeclarator(_))
                        && cx.enclosing_function(decl) == Some(caller_fn)
                })
            }
            _ => false,
        };
        if !arg_is_local {
            return false;
        }
        saw_call = true;
    }
    saw_call
}
