use super::{Cx, has_phrase};
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::Comment;
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "alibi-comment",
    summary: "A guard, `catch` or fallback excused as \"just in case\", \"to be safe\" or \"defensive\"",
    help: "name the case that reaches it, or replace the guard with an assertion",
    profile: None,
    priority: Priority::P3,
    category: Category::Comments,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const PHRASES: &[&str] = &[
    "just in case",
    "to be safe",
    "to be on the safe side",
    "for safety",
    "just to be sure",
    "for good measure",
    "defensive",
    "defensively",
];
const FALLBACKS: &[&str] = &["??", "||", "?.", "catch"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for (comment, body) in cx.prose() {
        let lower = body.to_lowercase();
        let Some(phrase) = PHRASES.iter().find(|p| has_phrase(&lower, p)) else { continue };
        if guards(cx, comment) {
            let message = format!("this comment excuses a guard as `{phrase}`");
            out.push(cx.comment_finding(&RULE, comment, message));
        }
    }
}

/// The comment sits on an `if`, a `return`, a `try`, a `catch`, or a line with a fallback operator.
fn guards(cx: &Cx, comment: &Comment) -> bool {
    let text = cx.text();
    let in_catch = cx.nodes().any(|n| matches!(n.kind(), AstKind::CatchClause(c) if c.span.contains_inclusive(comment.span)));
    if in_catch {
        return true;
    }
    if !cx.stands_alone(comment) {
        let line_start = text[..comment.span.start as usize].rfind('\n').map_or(0, |i| i + 1);
        let code = &text[line_start..comment.span.start as usize];
        return code.contains("if ") || code.contains("if(") || code.contains("return") || FALLBACKS.iter().any(|f| code.contains(f));
    }
    let Some(node) = cx.commented_node(comment) else { return false };
    match cx.semantic.nodes().kind(node) {
        AstKind::IfStatement(_) | AstKind::ReturnStatement(_) | AstKind::TryStatement(_) => true,
        kind => {
            let span = kind.span();
            let code = &text[span.start as usize..span.end as usize];
            FALLBACKS.iter().any(|f| code.contains(f))
        }
    }
}
