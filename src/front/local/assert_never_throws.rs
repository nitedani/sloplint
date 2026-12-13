use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;

pub static RULE: Rule = Rule {
    id: "assert-never-throws",
    summary: "A function named `assert*` (or an `ensure*` declared `asserts x`) that never throws and calls no other check: callers trust a guard that does nothing",
    help: "throw when the condition fails, or rename the function after what it does",
    profile: None,
    priority: Priority::P2,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};
use super::{function_statements, is_function};
use oxc_ast::ast::TSType;
use oxc_span::GetSpan;

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let mut throws = std::collections::BTreeSet::new();
    for node in cx.nodes() {
        let leaves = match node.kind() {
            AstKind::ThrowStatement(_) => true,
            // `new Uint8Array(data)` as a statement: built only for the error it throws.
            AstKind::ExpressionStatement(s) => matches!(s.expression.get_inner_expression(), oxc_ast::ast::Expression::NewExpression(_)),
            AstKind::CallExpression(c) => super::callee_name(&c.callee).is_some_and(|n| {
                n == "invariant" || n == "expect" || ["assert", "fail", "throw", "panic", "abort", "exit"].iter().any(|p| n.starts_with(p))
            }),
            _ => false,
        };
        if leaves && let Some(f) = cx.enclosing_function(node.id()) {
            throws.insert(f);
        }
    }
    // Propagate throwing/asserting inside inline callbacks (e.g. `items.forEach(() => assertUsage(...))`)
    // up to their enclosing helper function before inter-function call propagation.
    for node in cx.nodes() {
        let kind = node.kind();
        if !is_function(&kind) || throws.contains(&node.id()) {
            continue;
        }
        let has_throwing_nested = cx.nodes().any(|n| {
            is_function(&n.kind()) && n.id() != node.id() && kind.span().contains_inclusive(n.kind().span()) && throws.contains(&n.id())
        });
        if has_throwing_nested {
            throws.insert(node.id());
        }
    }
    // A function of this file that calls one that throws checks through it: `assertX() { checkY() }`.
    loop {
        let throwing: std::collections::BTreeSet<&str> = throws.iter().filter_map(|f| cx.function_name(*f)).collect();
        let before = throws.len();
        for node in cx.nodes() {
            if let AstKind::CallExpression(c) = node.kind()
                && super::callee_name(&c.callee).is_some_and(|n| throwing.contains(n))
                && let Some(f) = cx.enclosing_function(node.id())
            {
                throws.insert(f);
            }
        }
        if throws.len() == before {
            break;
        }
    }
    for node in cx.nodes() {
        let kind = node.kind();
        if !is_function(&kind) || throws.contains(&node.id()) || function_statements(&kind).is_none_or(<[_]>::is_empty) {
            continue;
        }
        let Some(name) = cx.function_name(node.id()) else { continue };
        let asserts_signature = match &kind {
            AstKind::Function(f) => {
                f.return_type.as_ref().is_some_and(|t| matches!(&t.type_annotation, TSType::TSTypePredicate(p) if p.asserts))
            }
            AstKind::ArrowFunctionExpression(f) => {
                f.return_type.as_ref().is_some_and(|t| matches!(&t.type_annotation, TSType::TSTypePredicate(p) if p.asserts))
            }
            _ => false,
        };
        let named = |prefix: &str| name.strip_prefix(prefix).is_some_and(|rest| rest.is_empty() || rest.starts_with(char::is_uppercase));
        let inner_helpers = cx.nodes().any(|n| {
            matches!(n.kind(), AstKind::Function(_) | AstKind::ArrowFunctionExpression(_))
                && n.id() != node.id()
                && kind.span().contains_inclusive(n.kind().span())
                && throws.contains(&n.id())
        });
        // `assertWarning`, `assertInfo`: by convention these log.
        let logs = ["Warning", "Warn", "Info", "Log"].iter().any(|w| name.ends_with(w));
        if (named("assert") || named("ensure") && asserts_signature) && !inner_helpers && !logs {
            out.push(cx.finding(&RULE, node.id(), format!("`{name}` never throws, so it checks nothing")));
        }
    }
}
