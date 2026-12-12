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
    for (comment, body) in cx.comments() {
        let directive = body.trim_start_matches(|c: char| c == '*' || c.is_whitespace());
        let reasoned = if directive.starts_with("eslint-disable") || directive.starts_with("oxlint-disable") {
            directive.split_once("--").is_some_and(|(_, why)| !why.trim().trim_end_matches('*').trim().is_empty())
        } else if directive.starts_with("biome-ignore") {
            directive.split_once(':').is_some_and(|(_, why)| !why.trim().is_empty())
        } else {
            continue;
        };
        if !reasoned {
            let tool = directive.split(|c: char| c.is_whitespace() || c == ':').next().unwrap_or(directive);
            out.push(cx.comment_finding(&RULE, comment, format!("`{tool}` gives no reason")));
        }
    }
}
