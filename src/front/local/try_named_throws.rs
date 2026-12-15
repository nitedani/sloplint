use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::{AstKind, AstType};

pub static RULE: Rule = Rule {
    id: "try-named-throws",
    summary: "A function named `try*` that throws itself: callers of a `try` function expect it to report failure without throwing",
    help: "return a result or `undefined` on failure, or drop the `try` from the name",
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
use super::is_function;

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.of_kind(AstType::ThrowStatement) {
        let AstKind::ThrowStatement(_) = node.kind() else { continue };
        let Some(function) = cx.enclosing_function(node.id()) else { continue };
        let span = cx.semantic.nodes().kind(node.id());
        let caught = cx
            .ancestors(node.id())
            .take_while(|(id, _)| *id != function)
            .any(|(_, k)| matches!(k, AstKind::TryStatement(t) if t.block.span.contains_inclusive(oxc_span::GetSpan::span(&span))));
        let Some(name) = cx.function_name(function) else { continue };
        let try_named = name.strip_prefix("try").is_some_and(|rest| rest.starts_with(char::is_uppercase));
        if try_named && !caught && is_function(&cx.semantic.nodes().kind(function)) {
            out.push(cx.finding(&RULE, node.id(), format!("`{name}` is named like it never throws, but throws here")));
        }
    }
}
