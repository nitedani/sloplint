//! A function that changes what its caller handed it: `options.timeout = 0`, `items.push(x)`. The
//! caller still holds that object, and nothing in the function's name tells it to expect a change.

use super::{Cx, callee_chain, words};
use crate::finding::Finding;
use crate::model::FileKind;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, BindingIdentifier, BindingPattern, FormalParameters, PropertyKey, TSAccessibility};
use oxc_semantic::{NodeId, SymbolId};
use oxc_span::GetSpan;
use oxc_syntax::operator::UnaryOperator;
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "param-mutation",
    summary: "A function that changes a parameter's properties or elements, under a name that does not say it changes anything",
    help: "return a changed copy, or name the function for the change it makes (`apply*`, `update*`, `register*`)",
    profile: None,
    priority: Priority::P2,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

/// First words of a name that says the function changes what it is given.
const MUTATING_VERBS: &[&str] = &[
    "accumulate",
    "add",
    "append",
    "apply",
    "assign",
    "attach",
    "clear",
    "close",
    "collect",
    "commit",
    "configure",
    "decorate",
    "delete",
    "dispose",
    "drain",
    "enhance",
    "fill",
    "flush",
    "forget",
    "handle",
    "init",
    "inject",
    "insert",
    "install",
    "mark",
    "merge",
    "mutate",
    "normalize",
    "on",
    "patch",
    "populate",
    "push",
    "record",
    "register",
    "release",
    "remove",
    "reset",
    "set",
    "settle",
    "sort",
    "track",
    "update",
    "visit",
    "walk",
    "write",
];

/// Last words of a parameter that exists to be written: a hook's context, a visited set, an output.
const WRITABLE_PARAMETERS: &[&str] = &["acc", "cache", "context", "ctx", "memo", "out", "seen", "target", "visited"];

/// Methods that change an array, a `Map` or a `Set` in place.
const MUTATORS: &[&str] =
    &["push", "pop", "splice", "shift", "unshift", "sort", "reverse", "fill", "copyWithin", "set", "add", "delete", "clear"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.kind != FileKind::Source {
        return;
    }
    let exported = crate::front::functions::exported_symbols(cx);
    for node in cx.nodes() {
        let params = match node.kind() {
            AstKind::Function(f) if f.body.is_some() => &f.params,
            AstKind::ArrowFunctionExpression(a) => &a.params,
            _ => continue,
        };
        if cx.is_callback(node.id()) || !public(cx, node.id(), &exported) {
            continue;
        }
        let Some(name) = cx.function_name(node.id()) else { continue };
        if words(name).first().is_some_and(|first| MUTATING_VERBS.contains(&first.as_str())) {
            continue;
        }
        for (param, symbol) in parameters(params) {
            if words(param).last().is_some_and(|last| WRITABLE_PARAMETERS.contains(&last.as_str())) {
                continue;
            }
            let scoping = cx.semantic.scoping();
            if scoping.get_resolved_references(symbol).any(|r| r.is_write()) {
                continue;
            }
            let Some(at) = scoping.get_resolved_references(symbol).find_map(|r| mutation(cx, r.node_id())) else { continue };
            let message = format!("`{name}` changes its parameter `{param}`, which its caller still holds");
            out.push(cx.finding(&RULE, at, message));
        }
    }
}

/// Whether a caller outside the file can reach the function: an export, or a method of an exported
/// class that is not private. A module's own helpers hand its records between each other.
fn public(cx: &Cx, function: NodeId, exported: &BTreeMap<SymbolId, Vec<String>>) -> bool {
    let is_exported = |id: Option<&BindingIdentifier>| id.and_then(|id| id.symbol_id.get()).is_some_and(|s| exported.contains_key(&s));
    if let AstKind::Function(f) = cx.semantic.nodes().kind(function)
        && f.id.is_some()
    {
        return is_exported(f.id.as_ref()) || matches!(cx.parent(function).1, AstKind::ExportDefaultDeclaration(_));
    }
    let (parent, kind) = cx.parent(function);
    match kind {
        AstKind::VariableDeclarator(d) => is_exported(d.id.get_binding_identifier()),
        AstKind::ExportDefaultDeclaration(_) => true,
        AstKind::MethodDefinition(m) => {
            let private = m.accessibility == Some(TSAccessibility::Private)
                || matches!(m.key, PropertyKey::PrivateIdentifier(_))
                || super::key_name(&m.key).is_some_and(|name| name.starts_with('_'));
            let (class, _) = cx.parent(cx.parent(parent).0);
            let (_, holder) = cx.parent(class);
            let class_exported = match cx.semantic.nodes().kind(class) {
                AstKind::Class(c) => is_exported(c.id.as_ref()) || matches!(holder, AstKind::ExportDefaultDeclaration(_)),
                _ => false,
            };
            !private && class_exported
        }
        _ => false,
    }
}

/// `await settings.set(..)`, `return settings.set(..)`, `(k, v) => settings.set(k, v)`: a store's
/// method whose answer the caller wants. No array, `Map` or `Set` method returns a promise, and
/// their `set`, `add`, `delete` and `clear` are statements.
fn service_call(cx: &Cx, call: NodeId, method: Option<&str>) -> bool {
    match cx.parent(call).1 {
        AstKind::AwaitExpression(_) => true,
        AstKind::ReturnStatement(_) | AstKind::ArrowFunctionExpression(_) => matches!(method, Some("set" | "add" | "delete" | "clear")),
        _ => false,
    }
}

fn parameters<'b, 'a>(params: &'b FormalParameters<'a>) -> impl Iterator<Item = (&'a str, SymbolId)> + 'b {
    params.items.iter().filter_map(|p| match &p.pattern {
        BindingPattern::BindingIdentifier(id) => Some((id.name.as_str(), id.symbol_id.get()?)),
        _ => None,
    })
}

/// The write a read of a parameter starts: `p.x = …`, `p.a.b++`, `delete p[k]`, `p.items.push(…)`,
/// `Object.assign(p, …)`. A React ref's `p.current = …` is what a ref is for.
fn mutation(cx: &Cx, reference: NodeId) -> Option<NodeId> {
    let nodes = cx.semantic.nodes();
    let mut current = reference;
    loop {
        let (parent, kind) = cx.parent(current);
        match kind.as_member_expression_kind() {
            Some(member) if member.object().get_inner_expression().span() == nodes.kind(current).span() => current = parent,
            _ => break,
        }
    }
    let (parent, kind) = cx.parent(current);
    if current == reference {
        let AstKind::CallExpression(call) = kind else { return None };
        let first = call.arguments.first().and_then(Argument::as_expression).map(|a| a.get_inner_expression().span());
        return (callee_chain(&call.callee) == ["Object", "assign"] && first == Some(nodes.kind(reference).span())).then_some(parent);
    }
    let member = nodes.kind(current).as_member_expression_kind()?;
    let property = member.static_property_name();
    let changed = match kind {
        AstKind::UnaryExpression(unary) => unary.operator == UnaryOperator::Delete,
        AstKind::CallExpression(call) => {
            let method = property.and_then(|p| p.as_str());
            call.callee.span() == member.span() && method.is_some_and(|m| MUTATORS.contains(&m)) && !service_call(cx, parent, method)
        }
        kind => member.is_assigned_to_in_parent(&kind) && property.is_none_or(|p| p.as_str() != Some("current")),
    };
    changed.then_some(current)
}
