use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::{AstKind, AstType};

pub static RULE: Rule = Rule {
    id: "duplicate-settlement",
    summary: "A `new Promise` executor that calls `resolve` or `reject` and goes on to another `resolve` or `reject` on the same path: the second call is silently ignored",
    help: "return right after settling, or use `else`",
    profile: None,
    priority: Priority::P2,
    category: Category::Async,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};
use oxc_ast::ast::{Argument, Expression, Statement};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.of_kind(AstType::NewExpression) {
        let AstKind::NewExpression(new) = node.kind() else { continue };
        if !matches!(new.callee.get_inner_expression(), Expression::Identifier(id) if id.name == "Promise") {
            continue;
        }
        let (params, executor) = match new.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression) {
            Some(Expression::ArrowFunctionExpression(f)) => (&f.params, f.node_id.get()),
            Some(Expression::FunctionExpression(f)) => (&f.params, f.node_id.get()),
            _ => continue,
        };
        let settlers: Vec<&str> =
            params.items.iter().take(2).filter_map(|p| p.pattern.get_binding_identifier()).map(|id| id.name.as_str()).collect();
        for inner in cx.of_kinds([AstType::BlockStatement, AstType::FunctionBody]) {
            let statements: &[Statement] = match inner.kind() {
                AstKind::BlockStatement(b) => &b.body,
                AstKind::FunctionBody(b) => &b.statements,
                _ => continue,
            };
            let in_executor = match inner.kind() {
                AstKind::FunctionBody(_) => cx.parent(inner.id()).0 == executor,
                _ => cx.enclosing_function(inner.id()) == Some(executor),
            };
            if !in_executor {
                continue;
            }
            let mut settled = false;
            for statement in statements {
                if settled && let Some(call) = settles(statement, &settlers) {
                    let message = format!("`{call}` runs after the promise already settled on this path");
                    out.push(cx.text_finding(&RULE, statement_span(statement).start, statement_span(statement).end, call, message));
                    break;
                }
                settled |= match statement {
                    Statement::IfStatement(i) => i.alternate.is_none() && falls_through_settled(&i.consequent, &settlers),
                    s => settles(s, &settlers).is_some(),
                };
            }
        }
    }
}

fn statement_span(statement: &Statement) -> oxc_span::Span {
    oxc_span::GetSpan::span(statement)
}

/// `resolve(x)` or `reject(e)` as a statement: the settler it calls.
fn settles<'a>(statement: &Statement<'a>, settlers: &[&str]) -> Option<&'a str> {
    let Statement::ExpressionStatement(s) = statement else { return None };
    let Expression::CallExpression(call) = s.expression.get_inner_expression() else { return None };
    match call.callee.get_inner_expression() {
        Expression::Identifier(id) if settlers.contains(&id.name.as_str()) => Some(id.name.as_str()),
        _ => None,
    }
}

/// A branch that settles and then carries on past the `if`.
fn falls_through_settled(branch: &Statement, settlers: &[&str]) -> bool {
    match branch {
        Statement::BlockStatement(b) => {
            b.body.iter().any(|s| settles(s, settlers).is_some())
                && !b.body.iter().any(|s| matches!(s, Statement::ReturnStatement(_) | Statement::ThrowStatement(_)))
        }
        s => settles(s, settlers).is_some(),
    }
}
