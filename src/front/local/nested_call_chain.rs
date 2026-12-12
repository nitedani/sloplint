use super::Cx;
use crate::finding::{Finding, Level};
use crate::rules::{Category, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_span::GetSpan;
use std::collections::BTreeSet;

pub static RULE: Rule = Rule {
    id: "nested-call-chain",
    summary: "A call argument that is itself a call with three or more arguments containing calls",
    help: "compute the inner call into a named `const` first",
    default: [Level::Warn; 2],
    priority: Priority::P3,
    category: Category::Readability,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const MIN_ARGUMENTS: usize = 3;

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let with_inner_calls = calls_with_calls_in_arguments(cx);
    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        if call.arguments.len() < MIN_ARGUMENTS || !with_inner_calls.contains(&node.id().index()) {
            continue;
        }
        if let AstKind::CallExpression(outer) = cx.parent(node.id()).1
            && outer.callee.span() != call.span
        {
            let message = format!("this call of {} arguments with calls inside is an argument of another call", call.arguments.len());
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}

/// Calls with a call somewhere in their arguments: each call marks the nearest call whose
/// arguments hold it.
fn calls_with_calls_in_arguments(cx: &Cx) -> BTreeSet<usize> {
    let mut marked = BTreeSet::new();
    for node in cx.nodes().filter(|n| matches!(n.kind(), AstKind::CallExpression(_))) {
        let span = node.kind().span();
        let holder = cx.ancestors(node.id()).find_map(|(id, kind)| match kind {
            AstKind::CallExpression(c) if !c.callee.span().contains_inclusive(span) => Some(id),
            _ => None,
        });
        marked.extend(holder.map(|id| id.index()));
    }
    marked
}
