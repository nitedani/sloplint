//! Guards, catches, fallbacks and branches in function bodies, hashed so they match across revisions.

use super::fingerprint;
use super::local::Cx;
use crate::model::{Decision, DecisionKind, Function};
use oxc_ast::AstKind;
use oxc_ast::ast::Statement;
use oxc_semantic::NodeId;
use oxc_span::GetSpan;
use oxc_syntax::operator::{AssignmentOperator, LogicalOperator};
use std::collections::BTreeMap;
use xxhash_rust::xxh3::Xxh3;

/// A guard's block holds at most this many statements, the exit included.
const GUARD_STATEMENTS: usize = 3;

pub fn decisions(cx: &Cx, functions: &[Function]) -> Vec<Decision> {
    let anchors: BTreeMap<u32, &str> = functions.iter().map(|f| (f.span.start, f.anchor.as_str())).collect();
    let mut out = Vec::new();
    for node in cx.nodes() {
        let id = node.id();
        let Some((kind, hashed, exit)) = decision(cx, id, node.kind()) else { continue };
        let Some(function) = cx.enclosing_function(id) else { continue };
        let Some(anchor) = anchors.get(&cx.semantic.nodes().kind(function).span().start) else { continue };
        let mut hasher = Xxh3::new();
        hasher.update(&[kind as u8, exit]);
        hasher.update(&fingerprint::content(cx.semantic, hashed).to_le_bytes());
        let span = node.kind().span();
        out.push(Decision { kind, hash: hasher.digest(), span: cx.span(span.start, span.end), anchor: anchor.to_string() });
    }
    out
}

/// The kind of decision `node` is, the node its hash reads, and how a guard exits.
fn decision(cx: &Cx, node: NodeId, kind: AstKind) -> Option<(DecisionKind, NodeId, u8)> {
    match kind {
        AstKind::IfStatement(s) => match s.alternate.is_none().then(|| exit(&s.consequent)).flatten() {
            Some(exit) => Some((DecisionKind::Guard, s.test.node_id(), exit)),
            None => Some((DecisionKind::Branch, s.test.node_id(), 0)),
        },
        AstKind::SwitchCase(case) => case.test.as_ref().map(|test| (DecisionKind::Branch, test.node_id(), 0)),
        AstKind::ConditionalExpression(e) => Some((DecisionKind::Branch, e.test.node_id(), 0)),
        AstKind::CatchClause(_) => Some((DecisionKind::Catch, node, 0)),
        AstKind::ReturnStatement(_) if in_catch(cx, node) => Some((DecisionKind::Fallback, node, 0)),
        AstKind::LogicalExpression(e) if is_default(cx, node, e.operator) => Some((DecisionKind::Fallback, node, 0)),
        AstKind::AssignmentExpression(e) if matches!(e.operator, AssignmentOperator::LogicalNullish | AssignmentOperator::LogicalOr) => {
            Some((DecisionKind::Fallback, node, 0))
        }
        _ => None,
    }
}

/// How a guard's consequent leaves: `return`, `throw`, `continue` or `break`, alone or ending a short block.
fn exit(consequent: &Statement) -> Option<u8> {
    match consequent {
        Statement::ReturnStatement(_) => Some(1),
        Statement::ThrowStatement(_) => Some(2),
        Statement::ContinueStatement(_) => Some(3),
        Statement::BreakStatement(_) => Some(4),
        Statement::BlockStatement(b) if b.body.len() <= GUARD_STATEMENTS => b.body.last().and_then(exit),
        _ => None,
    }
}

/// A `return` inside a `catch` clause of its own function.
fn in_catch(cx: &Cx, node: NodeId) -> bool {
    cx.ancestors(node).take_while(|(_, kind)| !super::local::is_function(kind)).any(|(_, kind)| matches!(kind, AstKind::CatchClause(_)))
}

/// The outermost `a ?? b`, or an `a || b` whose value is used rather than tested.
fn is_default(cx: &Cx, node: NodeId, operator: LogicalOperator) -> bool {
    let span = cx.semantic.nodes().kind(node).span();
    match cx.parent(node).1 {
        AstKind::LogicalExpression(_) => false,
        _ if operator == LogicalOperator::Coalesce => true,
        _ if operator != LogicalOperator::Or => false,
        AstKind::IfStatement(s) => s.test.get_inner_expression().span() != span,
        AstKind::ConditionalExpression(e) => e.test.get_inner_expression().span() != span,
        AstKind::WhileStatement(_) | AstKind::DoWhileStatement(_) | AstKind::ForStatement(_) | AstKind::UnaryExpression(_) => false,
        _ => true,
    }
}
