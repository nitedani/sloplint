use super::Cx;
use crate::finding::{Finding, Witness};
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{ArrowFunctionBody, Expression, Statement};
use oxc_semantic::{NodeId, SymbolId};
use oxc_span::{GetSpan, Span};
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "micro-helper-fragmentation",
    summary: "A function that calls five or more one-line helpers in a row, each used only there",
    help: "write the steps inline, in order, and keep a helper only where its name says more than its body",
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

const HELPERS: usize = 5;

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let helpers: BTreeMap<SymbolId, NodeId> = cx
        .nodes()
        .filter(|n| super::is_function(&n.kind()) && is_micro(cx, n.id()))
        .filter_map(|n| Some((cx.function_symbol(n.id())?, n.id())))
        .filter(|(symbol, _)| cx.only_calls(*symbol).is_some_and(|calls| calls.len() == 1))
        .collect();
    for node in cx.nodes() {
        let Some(statements) = super::function_statements(&node.kind()) else { continue };
        let mut called: Vec<(SymbolId, Span)> = Vec::new();
        for statement in statements {
            let Some(call) = called_symbol(cx, statement) else { continue };
            if helpers.contains_key(&call.0) && !called.iter().any(|(s, _)| *s == call.0) {
                called.push(call);
            }
        }
        if called.len() < HELPERS {
            continue;
        }
        let scoping = cx.semantic.scoping();
        let mut finding =
            cx.finding(&RULE, node.id(), format!("this calls {} one-line helpers in a row, each used only here", called.len()));
        for (symbol, span) in called {
            let note = format!("`{}`", scoping.symbol_name(symbol));
            finding.witness.push(Witness { path: cx.path().clone(), span: cx.span(span.start, span.end), note });
        }
        out.push(finding);
    }
}

/// The function a statement calls: `f(..)`, `const x = f(..)`, `return f(..)`, `await f(..)`.
fn called_symbol(cx: &Cx, statement: &Statement) -> Option<(SymbolId, Span)> {
    let expression = match statement {
        Statement::ExpressionStatement(s) => &s.expression,
        Statement::ReturnStatement(r) => r.argument.as_ref()?,
        Statement::VariableDeclaration(v) => v.declarations.first()?.init.as_ref()?,
        _ => return None,
    };
    let expression = match expression.without_parentheses() {
        Expression::AwaitExpression(a) => &a.argument,
        other => other,
    };
    let Expression::CallExpression(call) = expression.without_parentheses() else { return None };
    let Expression::Identifier(callee) = &call.callee else { return None };
    let symbol = cx.semantic.scoping().get_reference(callee.reference_id.get()?).symbol_id()?;
    Some((symbol, call.span))
}

/// A helper of one to three straight-line statements on at most three lines: no branch, loop,
/// `try`, `await`, `throw` or recursion, and not a hook.
fn is_micro(cx: &Cx, function: NodeId) -> bool {
    let kind = cx.semantic.nodes().kind(function);
    let span = kind.span();
    let statements = match kind {
        AstKind::ArrowFunctionExpression(f) => match &f.body {
            ArrowFunctionBody::FunctionBody(b) => b.statements.len(),
            _ => 1,
        },
        AstKind::Function(f) => f.body.as_ref().map_or(0, |b| b.statements.len()),
        _ => 0,
    };
    let lines = cx.span(span.end, span.end).line - cx.span(span.start, span.start).line + 1;
    let name = cx.function_name(function).unwrap_or_default();
    let symbol = cx.function_symbol(function);
    let busy = cx.nodes().any(|n| {
        let inside = n.id() != function && span.contains_inclusive(n.kind().span());
        inside
            && match n.kind() {
                AstKind::IfStatement(_)
                | AstKind::ConditionalExpression(_)
                | AstKind::LogicalExpression(_)
                | AstKind::ForStatement(_)
                | AstKind::ForInStatement(_)
                | AstKind::ForOfStatement(_)
                | AstKind::WhileStatement(_)
                | AstKind::DoWhileStatement(_)
                | AstKind::SwitchStatement(_)
                | AstKind::TryStatement(_)
                | AstKind::AwaitExpression(_)
                | AstKind::ThrowStatement(_)
                | AstKind::Function(_)
                | AstKind::ArrowFunctionExpression(_) => true,
                AstKind::IdentifierReference(r) => {
                    symbol.is_some() && r.reference_id.get().and_then(|id| cx.semantic.scoping().get_reference(id).symbol_id()) == symbol
                }
                _ => false,
            }
    });
    (1..=3).contains(&statements) && lines <= 3 && !busy && !name.starts_with("use") && !cx.is_callback(function)
}
