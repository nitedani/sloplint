use super::{Cx, has_phrase};
use crate::finding::{Finding, Level};
use crate::rules::{Rule, Run};

pub static RULE: Rule = Rule {
    id: "history-comment",
    summary: "A comment that tells the code's history (`previously`, `no longer`, `this PR`, a version number) instead of what it does",
    help: "say what the code does and why; history belongs in the commit message",
    default: [Level::Error; 2],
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
        let found = PHRASES.iter().copied().find(|p| has_phrase(&lower, p)).or_else(|| used_to(&lower)).or_else(|| version(&lower));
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

/// A version number such as `0.3.1` or `v2.0.0`; not an IPv4 address or a section of a
/// specification (`RFC 9110 §15.5.1`, `section 4.2.1`).
fn version(lower: &str) -> Option<&'static str> {
    let bytes = lower.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let starts = bytes[i].is_ascii_digit()
            && (i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() && bytes[i - 1] != b'v') && bytes[i - 1] != b'.');
        if starts {
            let mut parts = Vec::new();
            let mut j = i;
            loop {
                let digits = bytes[j..].iter().take_while(|b| b.is_ascii_digit()).count();
                if digits == 0 {
                    break;
                }
                parts.push(&lower[j..j + digits]);
                j += digits;
                if bytes.get(j) == Some(&b'.') && bytes.get(j + 1).is_some_and(|b| b.is_ascii_digit()) {
                    j += 1;
                } else {
                    break;
                }
            }
            let ipv4 = parts.len() == 4 && parts.iter().all(|p| p.parse::<u16>().is_ok_and(|n| n <= 255));
            if parts.len() >= 3 && !ipv4 && !cites_a_standard(&lower[..i]) {
                return Some("a version number");
            }
            i = j.max(i + 1);
        } else {
            i += 1;
        }
    }
    None
}

/// Whether the text before a number makes it a section number: `§`, `rfc 9110 `, `section `, `sec. `.
fn cites_a_standard(before: &str) -> bool {
    if before.trim_end().ends_with('§') {
        return true;
    }
    let mut words = before.split_whitespace().rev().map(|w| w.trim_matches(|c: char| !c.is_alphanumeric()));
    let last = words.next().unwrap_or("");
    let rfc = words.next() == Some("rfc") && last.bytes().all(|b| b.is_ascii_digit());
    rfc || matches!(last, "rfc" | "section" | "sections" | "sec")
}
