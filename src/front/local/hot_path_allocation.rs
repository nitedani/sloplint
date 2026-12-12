//! An object built again on every pass of a loop though nothing in it changes between passes: a
//! formatter (`new Intl.NumberFormat('en')`), a `TextEncoder`, a `Set` of literals.

use super::Cx;
use crate::finding::Finding;
use crate::model::FileKind;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{ArrayExpressionElement, Expression, NewExpression};
use oxc_semantic::NodeId;
use oxc_span::{GetSpan, Span};

pub static RULE: Rule = Rule {
    id: "hot-path-allocation",
    summary: "A loop that builds the same `Intl` formatter, `TextEncoder`/`TextDecoder` or literal `Set`/`Map` on every pass",
    help: "build it once before the loop",
    profile: None,
    priority: Priority::P3,
    category: Category::Readability,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.kind != FileKind::Source {
        return;
    }
    for node in cx.nodes() {
        let AstKind::NewExpression(new) = node.kind() else { continue };
        let Some(what) = constant_allocation(cx, new) else { continue };
        let Some(looped) = enclosing_loop(cx, node.id()) else { continue };
        if reads_inside(cx, new, looped) {
            continue;
        }
        let message = format!("`new {what}(…)` is built again on every pass of the loop; build it once before the loop");
        out.push(cx.finding(&RULE, node.id(), message));
    }
}

/// `Intl.X`, `TextEncoder`, `TextDecoder`, or a `Set`/`Map` of literals only: what the allocation builds.
fn constant_allocation(cx: &Cx, new: &NewExpression) -> Option<String> {
    let literal = |e: Option<&Expression>| e.is_some_and(|e| e.get_inner_expression().is_literal());
    let entries = || match new.arguments.first().and_then(|a| a.as_expression()) {
        Some(Expression::ArrayExpression(array)) if !array.elements.is_empty() => Some(&array.elements),
        _ => None,
    };
    match new.callee.get_inner_expression() {
        Expression::StaticMemberExpression(m)
            if matches!(&m.object, Expression::Identifier(id) if id.name == "Intl") && is_global(cx, &m.object) =>
        {
            Some(format!("Intl.{}", m.property.name))
        }
        Expression::Identifier(id) if is_global(cx, &new.callee) => match id.name.as_str() {
            "TextEncoder" | "TextDecoder" => Some(id.name.to_string()),
            "Set" => entries()?.iter().all(|e| literal(e.as_expression())).then(|| "Set".to_string()),
            "Map" => entries()?
                .iter()
                .all(|e| match e {
                    ArrayExpressionElement::ArrayExpression(pair) => pair.elements.iter().all(|e| literal(e.as_expression())),
                    _ => false,
                })
                .then(|| "Map".to_string()),
            _ => None,
        },
        _ => None,
    }
}

/// A name nothing in the file declares: the platform's `Intl`, not an import called `Intl`.
fn is_global(cx: &Cx, e: &Expression) -> bool {
    let scoping = cx.semantic.scoping();
    matches!(e.get_inner_expression(), Expression::Identifier(id)
        if id.reference_id.get().is_none_or(|r| scoping.get_reference(r).symbol_id().is_none()))
}

/// The loop whose body `node` runs in, without crossing into a function written inside it.
fn enclosing_loop(cx: &Cx, node: NodeId) -> Option<Span> {
    let span = cx.semantic.nodes().kind(node).span();
    for (_, kind) in cx.ancestors(node) {
        let body = match kind {
            kind if super::is_function(&kind) => return None,
            AstKind::ForStatement(s) => s.body.span(),
            AstKind::ForInStatement(s) => s.body.span(),
            AstKind::ForOfStatement(s) => s.body.span(),
            AstKind::WhileStatement(s) => s.body.span(),
            AstKind::DoWhileStatement(s) => s.body.span(),
            _ => continue,
        };
        if body.start <= span.start && span.end <= body.end {
            return Some(kind.span());
        }
    }
    None
}

/// The allocation reads a name the loop declares, its own variable included, so each pass may
/// build a different one.
fn reads_inside(cx: &Cx, new: &NewExpression, looped: Span) -> bool {
    let scoping = cx.semantic.scoping();
    cx.nodes().any(|n| {
        let AstKind::IdentifierReference(id) = n.kind() else { return false };
        let inside_new = new.span.start <= id.span.start && id.span.end <= new.span.end;
        let declared = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id());
        inside_new
            && declared.is_some_and(|s| {
                let at = scoping.symbol_span(s);
                looped.start <= at.start && at.end <= looped.end
            })
    })
}
