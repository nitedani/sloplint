use super::{Cx, is_function};
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{AssignmentTarget, Expression, Statement};
use oxc_semantic::SymbolId;
use oxc_span::{GetSpan, Span};

pub static RULE: Rule = Rule {
    id: "catch-falls-through",
    summary: "A `try` that sets a variable declared without a value, a `catch` that neither leaves nor sets it, and code after both that reads it unchecked",
    help: "return, throw or set a fallback in the `catch`, or check the variable before reading it",
    profile: None,
    priority: Priority::P1,
    category: Category::Errors,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let scoping = cx.semantic.scoping();
    let nodes = cx.semantic.nodes();
    for node in cx.nodes() {
        let AstKind::TryStatement(t) = node.kind() else { continue };
        let Some(handler) = &t.handler else { continue };
        // A `catch` that records the failure in another variable leaves the check to the code after it.
        let records = cx.nodes().any(|n| matches!(n.kind(), AstKind::AssignmentExpression(e) if handler.span.contains_inclusive(e.span)));
        if records || handler.body.body.iter().any(leaves) {
            continue;
        }
        let function = cx.enclosing_function(node.id());
        let mut reported = false;
        for inner in cx.nodes() {
            let AstKind::AssignmentExpression(e) = inner.kind() else { continue };
            let AssignmentTarget::AssignmentTargetIdentifier(id) = &e.left else { continue };
            if reported || !t.block.span.contains_inclusive(e.span) || cx.enclosing_function(inner.id()) != function {
                continue;
            }
            let Some(symbol) = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { continue };
            let declaration = scoping.symbol_declaration(symbol);
            let declared_empty =
                matches!(nodes.kind(declaration), AstKind::VariableDeclarator(d) if d.init.is_none() && !may_be_absent(cx, d.span));
            if !declared_empty || t.span.contains_inclusive(nodes.kind(declaration).span()) || written(cx, symbol, handler.span) {
                continue;
            }
            let has_type_annotation = matches!(
                nodes.kind(declaration),
                AstKind::VariableDeclarator(d) if d.type_annotation.is_some()
            );
            if let Some(read) =
                unchecked_read_after(cx, symbol, t.span, has_type_annotation).filter(|read| reached_directly(cx, node.id(), *read))
            {
                let line = cx.span(read.start, read.end).line;
                let message = format!("`{}` is read on line {line}, but this `catch` neither leaves nor sets it", id.name);
                out.push(cx.text_finding(&RULE, handler.span.start, handler.span.end, &id.name, message));
                reported = true;
            }
        }
    }
}

/// A declaration whose type admits no value: `let x: string | undefined`, `let x: unknown`.
fn may_be_absent(cx: &Cx, declarator: Span) -> bool {
    let text = declarator.source_text(cx.text());
    text.split_once(':').is_some_and(|(_, ty)| ["undefined", "null", "unknown", "any"].iter().any(|w| super::has_phrase(ty, w)))
}

/// Whether the read is a statement of its own after the `try`, with no statement between them that
/// can leave: a `return` on the error path guards the read.
fn reached_directly(cx: &Cx, try_node: oxc_semantic::NodeId, read: Span) -> bool {
    let Some(siblings) = cx.sibling_statements(try_node) else { return false };
    let at = cx.semantic.nodes().kind(try_node).span();
    let Some(index) = siblings.iter().position(|s| s.span() == at) else { return false };
    for sibling in &siblings[index + 1..] {
        if sibling.span().contains_inclusive(read) {
            return matches!(
                sibling,
                Statement::ExpressionStatement(_) | Statement::ReturnStatement(_) | Statement::VariableDeclaration(_)
            );
        }
        let text = sibling.span().source_text(cx.text());
        if super::has_phrase(text, "return") || super::has_phrase(text, "throw") {
            return false;
        }
    }
    false
}

/// A statement that leaves the `catch` on every path.
fn leaves(statement: &Statement) -> bool {
    match statement {
        Statement::ExpressionStatement(e) => fails(&e.expression),
        Statement::ReturnStatement(_) | Statement::ThrowStatement(_) | Statement::BreakStatement(_) | Statement::ContinueStatement(_) => {
            true
        }
        Statement::IfStatement(i) => i.alternate.as_ref().is_some_and(|a| leaves(&i.consequent) && leaves(a)),
        Statement::BlockStatement(b) => b.body.iter().any(leaves),
        _ => false,
    }
}

fn written(cx: &Cx, symbol: SymbolId, within: Span) -> bool {
    let nodes = cx.semantic.nodes();
    cx.semantic.scoping().get_resolved_references(symbol).any(|r| r.is_write() && within.contains_inclusive(nodes.kind(r.node_id()).span()))
}

/// The first read of `symbol` after `after`, unless a write or a check of it comes first.
fn unchecked_read_after(cx: &Cx, symbol: SymbolId, after: Span, has_type_annotation: bool) -> Option<Span> {
    let nodes = cx.semantic.nodes();
    let first = cx
        .semantic
        .scoping()
        .get_resolved_references(symbol)
        .filter(|r| !r.is_type() && nodes.kind(r.node_id()).span().start > after.end)
        .min_by_key(|r| nodes.kind(r.node_id()).span().start)?;
    let span = nodes.kind(first.node_id()).span();
    if first.is_write() {
        return None;
    }
    // `let x; try { x = probe() } catch {} return x` with no non-nullable type annotation intentionally
    // returns `T | undefined` rather than dereferencing `x`.
    if !has_type_annotation
        && matches!(
            nodes.parent_kind(first.node_id()),
            AstKind::ReturnStatement(r) if r.argument.as_ref().is_some_and(|a| a.span() == span)
        )
    {
        return None;
    }
    let statement = |k: &AstKind| {
        is_function(k)
            || matches!(
                k,
                AstKind::ExpressionStatement(_)
                    | AstKind::ReturnStatement(_)
                    | AstKind::VariableDeclaration(_)
                    | AstKind::BlockStatement(_)
            )
    };
    let checked = cx.ancestors(first.node_id()).take_while(|(_, k)| !statement(k)).any(|(_, kind)| match kind {
        AstKind::IfStatement(s) => s.test.span().contains_inclusive(span),
        AstKind::ConditionalExpression(e) => e.test.span().contains_inclusive(span),
        AstKind::LogicalExpression(_) | AstKind::ChainExpression(_) => true,
        AstKind::BinaryExpression(e) => e.operator.is_equality(),
        AstKind::UnaryExpression(_) => true,
        _ => false,
    });
    (!checked).then_some(span)
}

/// `assert(false, …)`, `invariant(false)`, `process.exit(1)`: a call that never returns.
fn fails(e: &Expression) -> bool {
    let Expression::CallExpression(call) = e.get_inner_expression() else { return false };
    let first_is_false = matches!(call.arguments.first().and_then(|a| a.as_expression()).map(Expression::get_inner_expression), Some(Expression::BooleanLiteral(b)) if !b.value);
    match super::callee_name(&call.callee) {
        Some(name) if name == "invariant" || name.starts_with("assert") => first_is_false,
        Some("exit") => super::root_name(&call.callee) == Some("process"),
        _ => false,
    }
}
