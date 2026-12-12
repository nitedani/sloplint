use super::{Cx, is_function};
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "finally-overrides-error",
    summary: "A `return`, `throw`, `break` or `continue` that leaves a `finally` block, discarding the error or result of the `try`",
    help: "leave `finally` to cleanup only, and return or throw from the `try` or the `catch`",
    profile: None,
    priority: Priority::P1,
    category: Category::Errors,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        let (word, loop_ends_it, switch_ends_it) = match node.kind() {
            AstKind::ReturnStatement(_) | AstKind::ThrowStatement(_) => {
                (if matches!(node.kind(), AstKind::ReturnStatement(_)) { "return" } else { "throw" }, false, false)
            }
            AstKind::BreakStatement(b) if b.label.is_none() => ("break", true, true),
            AstKind::ContinueStatement(c) if c.label.is_none() => ("continue", true, false),
            _ => continue,
        };
        let span = node.kind().span();
        let throws = word == "throw";
        for (_, kind) in cx.ancestors(node.id()) {
            match kind {
                kind if is_function(&kind) => break,
                AstKind::ForStatement(_)
                | AstKind::ForInStatement(_)
                | AstKind::ForOfStatement(_)
                | AstKind::WhileStatement(_)
                | AstKind::DoWhileStatement(_)
                    if loop_ends_it =>
                {
                    break;
                }
                AstKind::SwitchStatement(_) if switch_ends_it => break,
                AstKind::TryStatement(t) if t.finalizer.as_ref().is_some_and(|f| f.span.contains_inclusive(span)) => {
                    let message = format!("this `{word}` leaves the `finally`, so an error thrown in the `try` is lost");
                    out.push(cx.finding(&RULE, node.id(), message));
                    break;
                }
                AstKind::TryStatement(t) if throws && t.block.span.contains_inclusive(span) => break,
                _ => {}
            }
        }
    }
}
