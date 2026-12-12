use super::{Cx, has_phrase};
use crate::finding::{Finding, Level};
use crate::rules::{Category, Priority, Rule, Run};

pub static RULE: Rule = Rule {
    id: "ai-prose-comment",
    summary: "A comment in generated-sounding prose: `ensure`, `robust`, `seamless`, `comprehensive`, `leverage`, `Note that`",
    help: "say the constraint plainly in one line, or delete the comment",
    default: [Level::Warn; 2],
    priority: Priority::P4,
    category: Category::Comments,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const WORDS: &[&str] = &[
    "ensure",
    "ensures",
    "ensuring",
    "robust",
    "robustly",
    "seamless",
    "seamlessly",
    "comprehensive",
    "comprehensively",
    "leverage",
    "leverages",
    "leveraging",
    "note that",
];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for (comment, body) in cx.prose() {
        if comment.is_legal() {
            continue;
        }
        let lower = body.to_lowercase();
        if let Some(word) = WORDS.iter().find(|w| has_phrase(&lower, w)) {
            let message = format!("this comment reads as generated prose (`{word}`)");
            out.push(cx.comment_finding(&RULE, comment, message));
        }
    }
}
