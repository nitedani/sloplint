//! A stream reader, `tee()` branch or `Request`/`Response` `clone()` acquired into a binding, with a
//! path to a normal return that never releases it. Walks the control-flow graph; a `throw` path is
//! not counted.

use super::{Cx, is_function};
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{BindingPattern, Expression, Statement, TSType};
use oxc_ast::{AstKind, AstType};
use oxc_cfg::graph::Direction;
use oxc_cfg::graph::visit::EdgeRef;
use oxc_cfg::{BlockNodeId, EdgeType, InstructionKind};
use oxc_semantic::{NodeId, SymbolId};
use oxc_span::{GetSpan, Span};
use std::collections::BTreeSet;

pub static RULE: Rule = Rule {
    id: "unreleased-reader",
    summary: "A `getReader()`, `tee()` or `Request`/`Response` `clone()` with a normal exit path that never releases or reads it",
    help: "release it in a `finally` (`releaseLock()` or `cancel()`), or read the branch on every path",
    profile: None,
    priority: Priority::P3,
    category: Category::Lifecycle,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

/// Calls that hand the stream back or drain it.
const RELEASES: &[&str] =
    &["releaseLock", "cancel", "json", "text", "arrayBuffer", "blob", "formData", "bytes", "pipeTo", "pipeThrough", "getReader"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    for node in cx.of_kind(AstType::VariableDeclarator) {
        let AstKind::VariableDeclarator(d) = node.kind() else { continue };
        let Some(Expression::CallExpression(call)) = d.init.as_ref().map(|e| e.get_inner_expression()) else { continue };
        let Some(method) = super::callee_name(&call.callee).filter(|m| matches!(*m, "getReader" | "tee" | "clone")) else { continue };
        let Expression::StaticMemberExpression(callee) = &call.callee else { continue };
        if method == "clone" && !is_fetch_body(cx, &callee.object) {
            continue;
        }
        let symbols: Vec<SymbolId> = match &d.id {
            BindingPattern::BindingIdentifier(id) => id.symbol_id.get().into_iter().collect(),
            BindingPattern::ArrayPattern(p) => {
                p.elements.iter().filter_map(|e| e.as_binding_pattern()?.get_binding_identifier()?.symbol_id.get()).collect()
            }
            _ => continue,
        };
        let leaked = symbols.iter().find(|s| !escapes(cx, node.id(), **s) && leaks(cx, node.id(), **s));
        if let Some(symbol) = leaked {
            let name = cx.semantic.scoping().symbol_name(*symbol);
            out.push(cx.finding(&RULE, node.id(), format!("a path returns without releasing `{name}` from `{method}()`")));
        }
    }
}

/// A `Request` or `Response` by its declared type or its name (`res`, `upstreamResponse`).
fn is_fetch_body(cx: &Cx, receiver: &Expression) -> bool {
    let name = match receiver.get_inner_expression() {
        Expression::Identifier(id) => {
            let scoping = cx.semantic.scoping();
            let symbol = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id());
            let annotation = symbol.and_then(|s| match cx.semantic.nodes().kind(scoping.symbol_declaration(s)) {
                AstKind::FormalParameter(p) => p.type_annotation.as_ref(),
                AstKind::VariableDeclarator(d) => d.type_annotation.as_ref(),
                _ => None,
            });
            if let Some(TSType::TSTypeReference(r)) = annotation.map(|a| &a.type_annotation)
                && matches!(
                    r.type_name.span().source_text(cx.text()),
                    "Request" | "Response" | "globalThis.Request" | "globalThis.Response"
                )
            {
                return true;
            }
            id.name.as_str()
        }
        Expression::StaticMemberExpression(m) => m.property.name.as_str(),
        _ => return false,
    };
    let lower = name.to_ascii_lowercase();
    ["req", "request", "res", "resp", "response"].iter().any(|word| {
        lower
            .strip_suffix(word)
            .is_some_and(|rest| rest.is_empty() || rest.ends_with('_') || name[rest.len()..].starts_with(char::is_uppercase))
    })
}

/// Returned, passed on, stored or captured by a closure: the binding's owner is elsewhere.
fn escapes(cx: &Cx, declarator: NodeId, symbol: SymbolId) -> bool {
    let owner = cx.enclosing_function(declarator);
    cx.semantic.scoping().get_resolved_references(symbol).any(|r| {
        in_closure(cx, r.node_id(), owner)
            || !matches!(
                cx.parent(r.node_id()).1,
                AstKind::StaticMemberExpression(_) | AstKind::ExpressionStatement(_) | AstKind::AwaitExpression(_)
            )
    })
}

/// Inside a function nested in `owner` that is not called on the spot, as an iterator's `next`.
fn in_closure(cx: &Cx, reference: NodeId, owner: Option<NodeId>) -> bool {
    let closure = cx.ancestors(reference).take_while(|(id, _)| Some(*id) != owner).filter(|(_, kind)| is_function(kind)).last();
    closure.is_some_and(|(function, _)| {
        let span = cx.semantic.nodes().kind(function).span();
        !matches!(cx.parent(function).1, AstKind::CallExpression(call) if call.callee.get_inner_expression().span() == span)
    })
}

fn release_sites(cx: &Cx, symbol: SymbolId) -> BTreeSet<BlockNodeId> {
    let nodes = cx.semantic.nodes();
    cx.semantic
        .scoping()
        .get_resolved_references(symbol)
        .filter_map(|r| {
            let (member, AstKind::StaticMemberExpression(m)) = cx.parent(r.node_id()) else { return None };
            if RELEASES.contains(&m.property.name.as_str()) {
                return Some(nodes.cfg_id(r.node_id()));
            }
            let exit = (m.property.name == "read").then(|| drained_exit(cx, member)).flatten()?;
            Some(nodes.cfg_id(exit))
        })
        .collect()
}

/// Only the branch where a read says `done` counts as consumption.
fn drained_exit(cx: &Cx, member: NodeId) -> Option<NodeId> {
    let (call, AstKind::CallExpression(_)) = cx.parent(member) else { return None };
    let (awaited, AstKind::AwaitExpression(_)) = cx.parent(call) else { return None };
    let (declaration, AstKind::VariableDeclarator(d)) = cx.parent(awaited) else { return None };
    let BindingPattern::ObjectPattern(pattern) = &d.id else { return None };
    let done = pattern
        .properties
        .iter()
        .find_map(|p| (super::key_name(&p.key) == Some("done")).then(|| p.value.get_binding_identifier()?.symbol_id.get()).flatten())?;
    let (declaration, AstKind::VariableDeclaration(_)) = cx.parent(declaration) else { return None };
    let (block, AstKind::BlockStatement(block_stmt)) = cx.parent(declaration) else { return None };
    if !matches!(cx.parent(block).1, AstKind::WhileStatement(_) | AstKind::ForStatement(_)) {
        return None;
    }
    let index = block_stmt.body.iter().position(|s| s.node_id() == declaration)?;
    let Statement::IfStatement(test) = block_stmt.body.get(index + 1)? else { return None };
    let Expression::Identifier(id) = test.test.get_inner_expression() else { return None };
    let scoping = cx.semantic.scoping();
    if scoping.get_reference(id.reference_id.get()?).symbol_id() != Some(done) {
        return None;
    }
    let body = match &test.consequent {
        Statement::BlockStatement(b) => match b.body.as_slice() {
            [only] => only,
            _ => return None,
        },
        body => body,
    };
    match body {
        Statement::BreakStatement(b) if b.label.is_none() => Some(b.node_id.get()),
        _ => None,
    }
}

/// Bodies of `try` statements whose `finally` releases the binding: a `return` inside one
/// runs the release on its way out.
fn finally_guarded(cx: &Cx, symbol: SymbolId) -> Vec<Span> {
    let releases: Vec<Span> =
        cx.semantic.scoping().get_resolved_references(symbol).map(|r| cx.semantic.nodes().kind(r.node_id()).span()).collect();
    cx.of_kind(AstType::TryStatement)
        .filter_map(|n| match n.kind() {
            AstKind::TryStatement(t) => {
                let finalizer = t.finalizer.as_ref()?.span;
                releases.iter().any(|r| finalizer.contains_inclusive(*r)).then_some(t.block.span)
            }
            _ => None,
        })
        .collect()
}

fn leaks(cx: &Cx, declarator: NodeId, symbol: SymbolId) -> bool {
    let Some(cfg) = cx.semantic.cfg() else { return false };
    let released = release_sites(cx, symbol);
    let guarded = finally_guarded(cx, symbol);
    let in_guarded_try = |node: Option<NodeId>| {
        node.is_some_and(|id| {
            let span = cx.semantic.nodes().kind(id).span();
            guarded.iter().any(|g| g.contains_inclusive(span))
        })
    };
    let start = cx.semantic.nodes().cfg_id(declarator);
    let mut seen = BTreeSet::from([start]);
    let mut stack = vec![start];
    while let Some(block_id) = stack.pop() {
        if released.contains(&block_id) {
            continue;
        }
        let block = cfg.basic_block(block_id);
        if block.is_unreachable() {
            continue;
        }
        let mut settled = false;
        for instruction in block.instructions() {
            match instruction.kind {
                InstructionKind::Throw => settled = true,
                InstructionKind::Return(_) if in_guarded_try(instruction.node_id) => settled = true,
                InstructionKind::Return(_) | InstructionKind::ImplicitReturn if !settled => return true,
                _ => {}
            }
        }
        if settled {
            continue;
        }
        // `while (true)` and `for (;;)` leave only through a `break`, never by their test.
        let endless = block.instructions().iter().any(|i| {
            matches!(i.kind, InstructionKind::Condition)
                && i.node_id.is_some_and(|id| {
                    matches!(cx.semantic.nodes().kind(id), AstKind::BooleanLiteral(b) if b.value)
                        && matches!(cx.parent(id).1, AstKind::WhileStatement(_))
                })
        }) || cfg.graph().edges_directed(block_id, Direction::Outgoing).any(|e| matches!(e.weight(), EdgeType::Backedge))
            && block.instructions().iter().all(|i| !matches!(i.kind, InstructionKind::Condition));
        let successors = cfg
            .graph()
            .edges_directed(block_id, Direction::Outgoing)
            .filter(|e| match e.weight() {
                EdgeType::Normal => !endless,
                EdgeType::Jump | EdgeType::Backedge | EdgeType::Finalize | EdgeType::Join => true,
                _ => false,
            })
            .map(|e| e.target());
        for next in successors {
            if seen.insert(next) {
                stack.push(next);
            }
        }
    }
    false
}
