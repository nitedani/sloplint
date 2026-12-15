//! A `switch` case with statements that runs on into the next case.

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::Statement;
use oxc_ast::{AstKind, AstType};
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "switch-fallthrough",
    summary: "A `case` with statements that can run on into the next case: no `break`, `return`, `throw` or `continue` ends it, and no `// falls through` comment says it is meant",
    help: "end the case with `break` or `return`, or write `// falls through` before the next case when it is meant",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.of_kind(AstType::SwitchStatement) {
        let AstKind::SwitchStatement(s) = node.kind() else { continue };
        for pair in s.cases.windows(2) {
            let (case, next) = (&pair[0], &pair[1]);
            let runs = case.consequent.iter().any(|s| !matches!(s, Statement::EmptyStatement(_)));
            if !runs || !super::can_complete(&case.consequent) || marked(cx, case.span.start, next.span.start) {
                continue;
            }
            let label = case.test.as_ref().map_or("default".to_string(), |t| format!("case {}", t.span().source_text(cx.text())));
            let message = format!("`{label}` runs on into the next case; end it, or write `// falls through` when that is meant");
            out.push(cx.text_finding(&RULE, case.span.start, case.span.end, &label, message));
        }
    }
}

/// A comment saying the fall-through is meant, inside the case or just before the next one.
fn marked(cx: &Cx, start: u32, end: u32) -> bool {
    cx.prose().any(|(comment, text)| {
        let text = text.to_lowercase().replace(['-', ' '], "");
        start <= comment.span.start && comment.span.end <= end && (text.contains("fallthrough") || text.contains("fallsthrough"))
    })
}
