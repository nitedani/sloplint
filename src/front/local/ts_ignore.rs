use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};

pub static RULE: Rule = Rule {
    id: "ts-ignore",
    summary: "`@ts-ignore`, `@ts-nocheck`, or `@ts-expect-error` with no reason",
    help: "fix the type error; when the error is expected, use `@ts-expect-error <why>`",
    profile: None,
    priority: Priority::P2,
    category: Category::Types,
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
        let message = if let Some(word) = ["@ts-ignore", "@ts-nocheck"].into_iter().find(|d| starts_word(directive, d)) {
            format!("`{word}` hides type errors")
        } else if let Some(rest) =
            directive.strip_prefix("@ts-expect-error").filter(|r| r.chars().next().is_none_or(|c| !c.is_alphanumeric() && c != '-'))
        {
            let reason = rest.trim_start_matches(|c: char| c.is_whitespace() || c == '-' || c == ':' || c == '*').trim();
            if !reason.is_empty() {
                continue;
            }
            "`@ts-expect-error` gives no reason".to_string()
        } else {
            continue;
        };
        out.push(cx.comment_finding(&RULE, comment, message));
    }
}

fn starts_word(text: &str, word: &str) -> bool {
    text.strip_prefix(word).is_some_and(|rest| rest.chars().next().is_none_or(|c| !c.is_alphanumeric() && c != '-'))
}
