use super::Cx;
use super::mixed_positional_options::own_params;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, Expression, Statement, TSType};
use oxc_span::{GetSpan, Span};
use std::collections::BTreeSet;

pub static RULE: Rule = Rule {
    id: "flag-parameter",
    summary: "A boolean parameter whose only use picks between two different things the function does",
    help: "split it into two functions, one per behavior, and call the one you mean",
    profile: None,
    priority: Priority::P3,
    category: Category::Contracts,
    lane: Lane::Shape,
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
    let scoping = cx.semantic.scoping();
    let nodes = cx.semantic.nodes();
    for node in cx.nodes() {
        let Some(params) = own_params(&node.kind()) else { continue };
        let Some(calls) = cx.function_symbol(node.id()).and_then(|s| cx.only_calls(s)) else { continue };
        let Some(statements) = super::function_statements(&node.kind()) else { continue };
        for (index, param) in params.items.iter().enumerate() {
            let boolean = param.type_annotation.as_ref().is_some_and(|a| matches!(a.type_annotation, TSType::TSBooleanKeyword(_)));
            let Some(id) = param.pattern.get_binding_identifier() else { continue };
            let Some(symbol) = id.symbol_id.get() else { continue };
            if !boolean || param.optional || param.initializer.is_some() {
                continue;
            }
            let [reference] = scoping.get_resolved_references(symbol).collect::<Vec<_>>()[..] else { continue };
            let read = nodes.kind(reference.node_id()).span();
            let Some((then, otherwise)) = statements.iter().find_map(|s| branches(s, read)) else { continue };
            let (a, b) = (callees(cx, then), callees(cx, otherwise));
            let passed: BTreeSet<bool> = calls
                .iter()
                .filter_map(|call| match call.arguments.get(index) {
                    Some(Argument::BooleanLiteral(b)) => Some(b.value),
                    _ => None,
                })
                .collect();
            if !a.is_empty() && !b.is_empty() && a.is_disjoint(&b) && passed.len() == 2 {
                let message = format!("`{}` picks between two behaviors, `{}()` and `{}()`", id.name, first(&a), first(&b));
                let mut finding = cx.finding(&RULE, node.id(), message);
                finding.content = xxhash_rust::xxh3::xxh3_64(format!("{}::{}", finding.anchor, id.name).as_bytes());
                finding.span = cx.span(param.span.start, param.span.end);
                out.push(finding);
            }
        }
    }
}

/// The two arms a top-level statement picks between when `test` is its whole condition.
fn branches(statement: &Statement, test: Span) -> Option<(Span, Span)> {
    match statement {
        Statement::IfStatement(s) if s.test.without_parentheses().span() == test => {
            Some((s.consequent.span(), s.alternate.as_ref()?.span()))
        }
        Statement::ReturnStatement(r) => match r.argument.as_ref()?.without_parentheses() {
            Expression::ConditionalExpression(c) if c.test.without_parentheses().span() == test => {
                Some((c.consequent.span(), c.alternate.span()))
            }
            _ => None,
        },
        _ => None,
    }
}

/// The names of the functions called inside `span`.
fn callees<'a>(cx: &Cx<'_, 'a>, span: Span) -> BTreeSet<&'a str> {
    cx.nodes()
        .filter_map(|n| match n.kind() {
            AstKind::CallExpression(call) if span.contains_inclusive(call.span) => super::callee_name(&call.callee),
            _ => None,
        })
        .collect()
}

fn first<'x>(names: &BTreeSet<&'x str>) -> &'x str {
    names.iter().next().copied().unwrap_or_default()
}
