use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::{AstKind, AstType};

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
use std::collections::{BTreeMap, BTreeSet};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let mut throws = BTreeSet::new();
    for node in cx.of_kinds([AstType::ThrowStatement, AstType::ExpressionStatement, AstType::CallExpression]) {
        let leaves = match node.kind() {
            AstKind::ThrowStatement(_) => true,
            // `new Uint8Array(data)` as a statement: built only for the error it throws.
            AstKind::ExpressionStatement(s) => matches!(s.expression.get_inner_expression(), oxc_ast::ast::Expression::NewExpression(_)),
            AstKind::CallExpression(c) => super::callee_name(&c.callee).is_some_and(|n| {
                n == "invariant" || n == "expect" || ["assert", "fail", "throw", "panic", "abort", "exit"].iter().any(|p| n.starts_with(p))
            }),
            _ => false,
        };
        // A direct check in a nested callback also guards its enclosing helpers.
        if leaves {
            throws.extend(cx.ancestors(node.id()).filter_map(|(id, kind)| is_function(&kind).then_some(id)));
        }
    }
    // A function of this file that calls one that throws checks through it: `assertX() { checkY() }`.
    if !throws.is_empty() {
        let mut callers = BTreeMap::<_, Vec<_>>::new();
        for node in cx.of_kind(AstType::CallExpression) {
            if let AstKind::CallExpression(c) = node.kind()
                && let Some(name) = super::callee_name(&c.callee)
                && let Some(f) = cx.enclosing_function(node.id())
            {
                callers.entry(name).or_default().push(f);
            }
        }
        let mut work: Vec<_> = throws.iter().copied().collect();
        while let Some(f) = work.pop() {
            if let Some(name) = cx.function_name(f)
                && let Some(users) = callers.remove(name)
            {
                work.extend(users.into_iter().filter(|id| throws.insert(*id)));
            }
        }
    }
    for node in cx.functions() {
        let kind = node.kind();
        if throws.contains(&node.id()) || function_statements(&kind).is_none_or(<[_]>::is_empty) {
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
        // `assertWarning`, `assertInfo`: by convention these log.
        let logs = ["Warning", "Warn", "Info", "Log"].iter().any(|w| name.ends_with(w));
        if (named("assert") || named("ensure") && asserts_signature) && !logs && !cx.in_span(kind.span()).any(|n| throws.contains(&n.id()))
        {
            out.push(cx.finding(&RULE, node.id(), format!("`{name}` never throws, so it checks nothing")));
        }
    }
}
