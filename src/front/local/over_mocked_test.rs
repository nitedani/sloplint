use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{Argument, Expression};
use oxc_ast::{AstKind, AstType};
use oxc_span::GetSpan;
use std::collections::BTreeSet;

pub static RULE: Rule = Rule {
    id: "over-mocked-test",
    summary: "A test with three or more modules of this repository mocked that asserts only what the mocks were called with",
    help: "run the real modules and assert on what the code returns or changes; mock only what leaves the process",
    profile: None,
    priority: Priority::P3,
    category: Category::Tests,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const MOCKS: usize = 3;
const CALL_MATCHERS: &[&str] = &[
    "toHaveBeenCalled",
    "toHaveBeenCalledWith",
    "toHaveBeenCalledTimes",
    "toHaveBeenLastCalledWith",
    "toHaveBeenNthCalledWith",
    "toBeCalled",
    "toBeCalledWith",
    "toBeCalledTimes",
];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if !cx.is_test() {
        return;
    }
    let mocked: BTreeSet<&str> = cx
        .nodes()
        .filter_map(|n| match n.kind() {
            AstKind::CallExpression(call) if matches!(super::callee_chain(&call.callee).as_slice(), ["vi" | "jest", "mock"]) => {
                match call.arguments.first() {
                    Some(Argument::StringLiteral(s)) => s.value.as_str().filter(|v| is_own(v)),
                    _ => None,
                }
            }
            _ => None,
        })
        .collect();
    if mocked.len() < MOCKS {
        return;
    }
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(test) = node.kind() else { continue };
        let Some(body) = test.arguments.iter().rev().find_map(|a| match a.as_expression() {
            Some(Expression::ArrowFunctionExpression(f)) => Some(f.span),
            Some(Expression::FunctionExpression(f)) => Some(f.span),
            _ => None,
        }) else {
            continue;
        };
        if !super::is_test_call(test) {
            continue;
        }
        let matchers: Vec<&str> = cx
            .nodes()
            .filter_map(|n| match n.kind() {
                AstKind::CallExpression(call) if body.contains_inclusive(call.span()) => super::assertion(call).map(|a| a.matcher),
                _ => None,
            })
            .collect();
        if !matchers.is_empty() && matchers.iter().all(|m| CALL_MATCHERS.contains(m)) {
            let message = format!("this test mocks {} modules of this repository and asserts only how the mocks were called", mocked.len());
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}

/// A specifier of this repository's own code: relative, or a `@/` or `~/` alias.
fn is_own(specifier: &str) -> bool {
    specifier.starts_with('.') || specifier.starts_with("@/") || specifier.starts_with("~/")
}
