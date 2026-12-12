//! Citation and tool markers a chat assistant leaves in text it writes, pasted along with it.

use super::Cx;
use crate::finding::Finding;
use crate::markdown::{self, Kind, Markdown};
use crate::rules::{Category, Lane, Priority, Rule, Run};

pub static RULE: Rule = Rule {
    id: "ai-artifact-leak",
    summary: "A citation or tool marker an AI chat assistant left in the text: `oaicite`, `:contentReference[`, `turn0search3`, `grok_card`, `utm_source=chatgpt.com`",
    help: "delete the marker, and check that the text around it says what you mean",
    profile: None,
    priority: Priority::P1,
    category: Category::Integrity,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::LocalAndMarkdown(check, check_markdown),
    rewitness: None,
};

const MARKERS: &[&str] = &["oaicite", ":contentReference[", "grok_card", "utm_source=chatgpt.com"];
/// `turn0search3`, `turn2fetch0`: a chat assistant's reference to one of its own tool calls.
const TOOL_CALLS: &[&str] = &["search", "fetch", "news", "view", "image"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let mut start = 0;
    for line in cx.text().split_inclusive('\n') {
        if let Some((at, marker)) = first_marker(line) {
            let at = (start + at) as u32;
            out.push(cx.text_finding(&RULE, at, at + marker.len() as u32, marker, message(marker)));
        }
        start += line.len();
    }
}

fn check_markdown(doc: &Markdown, out: &mut Vec<Finding>) {
    for (i, line) in doc.lines.iter().enumerate().filter(|(_, l)| !matches!(l.kind, Kind::Code | Kind::Comment)) {
        let text = markdown::without_code(line.text);
        if let Some((at, marker)) = first_marker(&text) {
            out.push(doc.finding(&RULE, i, at, at + marker.len(), marker, message(marker)));
        }
    }
}

fn message(marker: &str) -> String {
    format!("`{marker}` is a marker an AI chat assistant left in the text")
}

/// The first marker on a line, with its offset: one leak often holds several.
fn first_marker(text: &str) -> Option<(usize, &str)> {
    let mut found: Vec<(usize, &str)> = MARKERS.iter().flat_map(|m| text.match_indices(m)).collect();
    for (at, _) in text.match_indices("turn") {
        let rest = &text[at + 4..];
        let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
        let Some(kind) = TOOL_CALLS.iter().find(|k| digits > 0 && rest[digits..].starts_with(*k)) else { continue };
        let end = at + 4 + digits + kind.len();
        let index = text[end..].bytes().take_while(u8::is_ascii_digit).count();
        found.push((at, &text[at..end + index]));
    }
    found.into_iter().min()
}
