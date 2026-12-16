use super::{Cx, assertion, is_test_call};
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::Expression;
use oxc_ast::{AstKind, AstType};
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "weak-assertions",
    summary: "A test whose every assertion is weak: `toBeTruthy`, `toBeDefined`, `not.toThrow`, a bare `toHaveBeenCalled()`",
    help: "assert the exact value or the arguments the code produced",
    profile: None,
    priority: Priority::P4,
    category: Category::Tests,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn is_dom_query_subject(subject: Option<&Expression>) -> bool {
    let Some(mut expr) = subject.map(Expression::get_inner_expression) else { return false };
    if let Expression::AwaitExpression(a) = expr {
        expr = a.argument.get_inner_expression();
    }
    let Expression::CallExpression(call) = expr else { return false };
    let Some(name) = super::callee_name(&call.callee) else { return false };
    name.starts_with("getBy")
        || name.starts_with("findBy")
        || name.starts_with("getAllBy")
        || name.starts_with("findAllBy")
        || matches!(name, "querySelector" | "querySelectorAll")
}

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if !cx.is_test() {
        return;
    }
    // Per test block: (its node, assertions, weak ones).
    let mut tests: BTreeMap<usize, (oxc_semantic::NodeId, usize, usize)> = BTreeMap::new();
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Some(a) = assertion(call) else { continue };
        let test = cx.ancestors(node.id()).find(|(_, k)| matches!(k, AstKind::CallExpression(c) if is_test_call(c)));
        let Some((test, _)) = test else { continue };
        let weak = match a.matcher {
            "toBeTruthy" | "toBeDefined" => !a.negated && !is_dom_query_subject(a.subject),
            "toThrow" => a.negated,
            "toHaveBeenCalled" => !a.negated && a.arguments.is_empty(),
            _ => false,
        };
        let entry = tests.entry(test.index()).or_insert((test, 0, 0));
        entry.1 += 1;
        entry.2 += usize::from(weak);
    }
    for (test, total, weak) in tests.into_values() {
        if total == weak {
            out.push(cx.finding(&RULE, test, format!("all {total} assertions of this test are weak")));
        }
    }
}
