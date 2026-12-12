use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;

pub static RULE: Rule = Rule {
    id: "sync-named-async",
    summary: "A function named `*Sync` that is `async` or returns a `Promise`",
    help: "drop `Sync` from the name, or make it synchronous",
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
    for node in cx.nodes() {
        let kind = node.kind();
        if !is_function(&kind) {
            continue;
        }
        let (is_async, returns) = match &kind {
            AstKind::Function(f) => (f.r#async, f.return_type.as_ref().map(|t| oxc_span::GetSpan::span(&t.type_annotation))),
            AstKind::ArrowFunctionExpression(f) => (f.r#async, f.return_type.as_ref().map(|t| oxc_span::GetSpan::span(&t.type_annotation))),
            _ => continue,
        };
        let promise = returns.is_some_and(|span| span.source_text(cx.text()).starts_with("Promise<"));
        let Some(name) = cx.function_name(node.id()) else { continue };
        if name.len() > 4 && name.ends_with("Sync") && (is_async || promise) {
            out.push(cx.finding(&RULE, node.id(), format!("`{name}` says synchronous but returns a promise")));
        }
    }
}
