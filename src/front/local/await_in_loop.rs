use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{AssignmentTarget, SimpleAssignmentTarget};
use oxc_semantic::NodeId;
use oxc_span::{GetSpan, Span};

pub static RULE: Rule = Rule {
    id: "await-in-loop",
    summary: "An `await` in a `for..of` body whose iterations share no value: they run one after another for nothing",
    help: "map the items to promises and `await Promise.all(..)`",
    profile: None,
    priority: Priority::P3,
    category: Category::Async,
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
    for node in cx.nodes() {
        let AstKind::ForOfStatement(loop_) = node.kind() else { continue };
        if loop_.r#await {
            continue;
        }
        let body = loop_.body.span();
        let own = |id: NodeId| own_loop(cx, id) == Some(node.id());
        let first_await = cx.nodes().find(|n| matches!(n.kind(), AstKind::AwaitExpression(_)) && cx.within(n.id(), body) && own(n.id()));
        let Some(first_await) = first_await else { continue };
        if !carries_value(cx, node.id(), loop_.span, body) {
            let message = "each iteration waits for the last although they share no value".to_string();
            out.push(cx.finding(&RULE, first_await.id(), message));
        }
    }
}

/// The loop an `await` runs in, unless a function lies between them.
fn own_loop(cx: &Cx, node: NodeId) -> Option<NodeId> {
    cx.ancestors(node).find_map(|(id, kind)| match kind {
        AstKind::ForOfStatement(_) => Some(Some(id)),
        k if super::is_function(&k) => Some(None),
        _ => None,
    })?
}

/// A write to a binding declared outside the loop, or a `break`/`return` that makes the order matter.
fn carries_value(cx: &Cx, loop_id: NodeId, loop_span: Span, body: Span) -> bool {
    let scoping = cx.semantic.scoping();
    let outside = |name_ref: &oxc_ast::ast::IdentifierReference| {
        name_ref.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()).is_some_and(|s| {
            let declared = scoping.symbol_span(s);
            !loop_span.contains_inclusive(declared)
        })
    };
    cx.nodes().filter(|n| cx.within(n.id(), body)).any(|n| match n.kind() {
        AstKind::AssignmentExpression(e) => matches!(&e.left, AssignmentTarget::AssignmentTargetIdentifier(id) if outside(id)),
        AstKind::UpdateExpression(e) => matches!(&e.argument, SimpleAssignmentTarget::AssignmentTargetIdentifier(id) if outside(id)),
        AstKind::BreakStatement(_) | AstKind::ReturnStatement(_) => {
            !cx.ancestors(n.id()).take_while(|(id, _)| *id != loop_id).any(|(_, k)| super::is_function(&k))
        }
        _ => false,
    })
}
