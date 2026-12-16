use super::{Cx, words};
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};

pub static RULE: Rule = Rule {
    id: "narration-comment",
    summary: "A comment that narrates the code: \"This function…\", \"Here we…\", or the next line's words again",
    help: "delete it; keep only a why the code cannot show",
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

const OPENERS: &[&str] = &["this function", "this method", "this helper", "here we", "now we"];
const STOPWORDS: &[&str] = &[
    "the", "a", "an", "of", "to", "and", "or", "in", "on", "for", "with", "is", "it", "we", "then", "this", "that", "be", "by", "from",
    "as", "at", "into",
];
const OVERLAP: f64 = 0.7;
/// Two words overlap a line by chance too often to mean anything.
const MIN_WORDS: usize = 3;

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let text = cx.text();
    let mut prev_end: Option<u32> = None;
    for (comment, body) in cx.prose() {
        let preceded_by_comment = prev_end.is_some_and(|end| {
            let between = text.get(end as usize..comment.span.start as usize).unwrap_or("");
            between.trim().is_empty() && between.bytes().filter(|&b| b == b'\n').count() == 1
        });
        prev_end = Some(comment.span.end);
        if comment.is_jsdoc() || comment.is_legal() || !cx.stands_alone(comment) {
            continue;
        }
        let lower = body.trim().to_lowercase();
        let opener = OPENERS.iter().find(|o| lower.starts_with(*o));
        let message = match opener {
            Some(opener) => Some(format!("this comment narrates (`{opener}`…)")),
            None if !body.contains('\n') && !preceded_by_comment => restates(body, next_line(text, comment.span.end as usize))
                .then(|| "this comment repeats the next line in words".to_string()),
            None => None,
        };
        if let Some(message) = message {
            out.push(cx.comment_finding(&RULE, comment, message));
        }
    }
}

fn next_line(text: &str, from: usize) -> &str {
    let rest = &text[from..];
    let rest = rest.split_once('\n').map_or("", |(_, after)| after);
    rest.lines().next().unwrap_or("").trim()
}

fn restates(comment: &str, line: &str) -> bool {
    if line.is_empty() || line.starts_with("//") || line.starts_with("/*") || line.starts_with('*') {
        return false;
    }
    let said: Vec<String> =
        comment.split(|c: char| !c.is_alphanumeric()).flat_map(words).filter(|w| w.len() > 1 && !STOPWORDS.contains(&w.as_str())).collect();
    let code: Vec<String> = line.split(|c: char| !c.is_alphanumeric() && c != '_').flat_map(words).collect();
    let shared = said.iter().filter(|w| code.contains(w)).count();
    said.len() >= MIN_WORDS && shared as f64 >= OVERLAP * said.len() as f64
}
