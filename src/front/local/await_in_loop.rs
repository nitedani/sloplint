use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, AssignmentTarget, Expression, SimpleAssignmentTarget};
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
        let mut awaits = cx.nodes().filter(|n| {
            matches!(n.kind(), AstKind::AwaitExpression(_)) && cx.within(n.id(), body) && own_loop(cx, n.id()) == Some(node.id())
        });
        let Some(first_await) = awaits.next() else { continue };
        let ordered = write_target(cx, first_await.id(), loop_.span).is_some_and(|target| {
            let (statement, kind) = cx.parent(first_await.id());
            let direct = matches!(kind, AstKind::ExpressionStatement(_))
                && matches!(cx.parent(statement).1, AstKind::BlockStatement(b) if b.span == body)
                || matches!(kind, AstKind::ExpressionStatement(s) if s.span == body);
            direct && awaits.all(|n| write_target(cx, n.id(), loop_.span).is_some_and(|other| other == target))
        });
        if !ordered && !carries_value(cx, node.id(), loop_.span, body) {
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

/// A write whose destination stays fixed across iterations.
fn write_target<'a>(cx: &Cx<'_, 'a>, await_: NodeId, loop_span: Span) -> Option<&'a str> {
    let AstKind::AwaitExpression(await_) = cx.semantic.nodes().kind(await_) else { return None };
    let Expression::CallExpression(call) = await_.argument.get_inner_expression() else { return None };
    let name = super::callee_name(&call.callee)?;
    let target = match (name, call.callee.get_inner_expression()) {
        ("write" | "append", Expression::StaticMemberExpression(m)) => &m.object,
        (name, _)
            if ["write", "append"]
                .iter()
                .any(|prefix| name.strip_prefix(prefix).is_some_and(|rest| rest.is_empty() || rest.starts_with(char::is_uppercase))) =>
        {
            call.arguments.first().and_then(Argument::as_expression)?
        }
        _ => return None,
    };
    stable_target(cx, target, loop_span).then(|| target.get_inner_expression().span().source_text(cx.text()))
}

fn stable_target(cx: &Cx, target: &Expression, loop_span: Span) -> bool {
    match target.get_inner_expression() {
        Expression::StringLiteral(_) | Expression::ThisExpression(_) => true,
        Expression::StaticMemberExpression(m) => stable_target(cx, &m.object, loop_span),
        Expression::Identifier(id) => {
            let scoping = cx.semantic.scoping();
            id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()).is_some_and(|symbol| {
                !loop_span.contains_inclusive(scoping.symbol_span(symbol))
                    && !scoping.get_resolved_references(symbol).any(|r| r.is_write() && cx.within(r.node_id(), loop_span))
            })
        }
        _ => false,
    }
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
