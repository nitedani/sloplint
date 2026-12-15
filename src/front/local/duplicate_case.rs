//! A `switch` case label repeated: the second case can never be reached.

use super::Cx;
use crate::finding::Finding;
use crate::front::fingerprint;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::{AstKind, AstType};
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "duplicate-case",
    summary: "Two `case` labels of one `switch` with the same test: the later case never runs",
    help: "remove the repeated case, or test the value that was meant there",
    profile: None,
    priority: Priority::P1,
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
        let mut seen: Vec<(u64, &str, u32)> = Vec::new();
        for case in &s.cases {
            let Some(test) = &case.test else { continue };
            let test = test.get_inner_expression();
            let text = test.span().source_text(cx.text());
            let hash = fingerprint::content(cx.semantic, test.node_id());
            match seen.iter().find(|(h, t, _)| *h == hash && *t == text) {
                Some((_, _, line)) if super::is_pure(cx, test) => {
                    let message = format!("`case {text}` is already handled on line {line}, so this case never runs");
                    out.push(cx.text_finding(&RULE, case.span.start, case.span.end, text, message));
                }
                Some(_) => {}
                None => seen.push((hash, text, cx.span(case.span.start, case.span.end).line)),
            }
        }
    }
}
