use super::{Cx, has_phrase};
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};

pub static RULE: Rule = Rule {
    id: "history-comment",
    summary: "A comment that tells the code's history (`previously`, `no longer`, `this PR`) instead of what it does",
    help: "say what the code does and why; history belongs in the commit message",
    profile: None,
    priority: Priority::P4,
    category: Category::Comments,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const PHRASES: &[&str] = &[
    "previously",
    "no longer",
    "was renamed",
    "was moved",
    "was changed",
    "this pr",
    "in this pr",
    "in this commit",
    "we now",
    "we changed",
];
/// `is used to` describes a purpose, not a past.
const PURPOSE: &[&str] = &["is", "are", "be", "been", "being", "get", "gets", "got", "was", "were"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for (comment, body) in cx.prose() {
        if comment.is_legal() || super::has_url(&body) {
            continue;
        }
        let lower = body.to_lowercase();
        let found = PHRASES.iter().copied().find(|p| has_phrase(&lower, p)).or_else(|| used_to(&lower));
        if let Some(found) = found {
            let message = format!("this comment tells history (`{found}`); say what the code does now");
            out.push(cx.comment_finding(&RULE, comment, message));
        }
    }
}

fn used_to(lower: &str) -> Option<&'static str> {
    lower
        .match_indices("used to")
        .any(|(i, _)| {
            let previous = lower[..i].split_whitespace().next_back();
            has_phrase(&lower[i..], "used to") && !previous.is_some_and(|w| PURPOSE.contains(&w))
        })
        .then_some("used to")
}
