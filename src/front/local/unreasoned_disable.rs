use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};

pub static RULE: Rule = Rule {
    id: "unreasoned-disable",
    summary: "An `eslint-disable`, `oxlint-disable` or `biome-ignore` comment that gives no reason",
    help: "fix the finding, or give the reason: `-- <why>` (ESLint, oxlint) or `: <why>` (Biome)",
    profile: None,
    priority: Priority::P2,
    category: Category::Integrity,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let mut previous = None;
    for (comment, body) in cx.comments() {
        let above = previous.replace((comment, body));
        let directive = body.trim_start_matches(|c: char| c == '*' || c.is_whitespace());
        if format_directive(directive) {
            continue;
        }
        let reasoned = if directive.starts_with("eslint-disable") || directive.starts_with("oxlint-disable") {
            directive.split_once("--").is_some_and(|(_, why)| !why.trim().trim_end_matches('*').trim().is_empty())
        } else if directive.starts_with("biome-ignore") {
            directive.split_once(':').is_some_and(|(_, why)| !why.trim().is_empty())
        } else {
            continue;
        };
        let explained_above = above.is_some_and(|(previous, body)| {
            let between = &cx.text()[previous.span.end as usize..comment.span.start as usize];
            let body = body.trim_start_matches(|c: char| c == '*' || c.is_whitespace());
            let trailing_same_next_line = !cx.stands_alone(comment)
                && between.bytes().filter(|b| *b == b'\n').count() == 1
                && between.split_once('\n').is_some_and(|(before_nl, _)| before_nl.trim().is_empty());
            cx.stands_alone(previous)
                && ((between.trim().is_empty() && between.bytes().filter(|b| *b == b'\n').count() == 1) || trailing_same_next_line)
                && body.chars().any(char::is_alphabetic)
                && !["eslint-", "oxlint-", "biome-", "prettier-", "slopzero-"].iter().any(|p| body.starts_with(p))
        });
        if !reasoned && !explained_above {
            let tool = directive.split(|c: char| c.is_whitespace() || c == ':').next().unwrap_or(directive);
            out.push(cx.comment_finding(&RULE, comment, format!("`{tool}` gives no reason")));
        }
    }
}

fn format_directive(directive: &str) -> bool {
    let mut words = directive.split(|c: char| c.is_whitespace() || c == ':').filter(|w| !w.is_empty());
    match words.next() {
        Some("prettier-ignore") => true,
        Some("biome-ignore") => words.next() == Some("format"),
        _ => false,
    }
}
