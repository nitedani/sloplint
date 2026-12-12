//! Markdown in the shape chat assistants write: emoji-led bullets, bold lead-in lists, headings
//! written as headlines and prose strung together with em-dashes.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::markdown::{self, Kind, Markdown};

pub static RULE: Rule = Rule {
    id: "ai-markdown-slop",
    summary: "Markdown in a generated shape: bullets led by emoji, three `- **Lead-in.** text` bullets in a row, a headline heading (`The Hidden …`, `The … Trap`), em-dashes in prose",
    help: "write plain list items and headings that name the topic; use a comma, colon or parentheses instead of `—`",
    profile: None,
    priority: Priority::P4,
    category: Category::Comments,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Markdown(check),
    rewitness: None,
};

const MIN_EMOJI_ITEMS: usize = 2;
const MIN_LEAD_INS: usize = 3;
const MIN_EM_DASHES: usize = 2;
const HEADLINE_OPENERS: &[&str] = &["the hidden ", "the silent ", "the secret ", "the dirty ", "the dark side "];
const HEADLINE_ENDINGS: &[&str] = &[" trap", " killer", " nightmare"];
const RUIN_VERBS: &[&str] = &[" destroys ", " kills ", " ruins ", " breaks "];

fn check(doc: &Markdown, out: &mut Vec<Finding>) {
    lists(doc, out);
    let mut em_dashes = Vec::new();
    for (i, line) in doc.lines.iter().enumerate() {
        let text = markdown::prose(line.text);
        let dashes = text.match_indices('\u{2014}').map(|(at, _)| (i, at));
        match line.kind {
            Kind::Heading => {
                if let Some((_, at)) = dashes.clone().next() {
                    out.push(doc.finding(&RULE, i, at, at + 3, line.text.trim(), "an em-dash in a heading".to_string()));
                }
                if is_headline(&text) {
                    let message = "this heading is written as a headline; name the topic plainly".to_string();
                    out.push(doc.finding(&RULE, i, 0, line.text.len(), line.text.trim(), message));
                }
            }
            Kind::Prose | Kind::Item => em_dashes.extend(dashes),
            _ => {}
        }
    }
    if let Some(&(i, at)) = em_dashes.first().filter(|_| em_dashes.len() >= MIN_EM_DASHES) {
        let mut finding = doc.file_finding(&RULE, i, at, format!("{} em-dashes in this file's prose", em_dashes.len()));
        finding.measure = em_dashes.len() as u32;
        out.push(finding);
    }
}

fn is_headline(heading: &str) -> bool {
    let lower = heading.trim().trim_matches('#').trim().trim_end_matches(['.', '!', '?', ':']).to_ascii_lowercase();
    HEADLINE_OPENERS.iter().any(|o| lower.starts_with(o))
        || lower.starts_with("the ") && HEADLINE_ENDINGS.iter().any(|e| lower.ends_with(e))
        || lower.starts_with("why ") && lower.ends_with(" everything") && RUIN_VERBS.iter().any(|v| lower.contains(v))
        || lower.contains("nobody talks about")
}

/// Per list: its items led by emoji, and each run of bullets that open with a bold lead-in.
fn lists(doc: &Markdown, out: &mut Vec<Finding>) {
    let mut emoji = Vec::new();
    let mut lead_ins = Vec::new();
    for (i, line) in doc.lines.iter().enumerate() {
        let continues = match line.kind {
            Kind::Item => true,
            Kind::Blank | Kind::Comment => !emoji.is_empty() || !lead_ins.is_empty(),
            Kind::Prose => line.text.starts_with([' ', '\t']),
            _ => false,
        };
        let content = markdown::item_content(line.text).filter(|_| line.kind == Kind::Item);
        if !continues || content.is_some_and(|c| !is_lead_in(c) || !markdown::is_bullet(line.text)) {
            report_lead_ins(doc, &lead_ins, out);
            lead_ins.clear();
        }
        if !continues {
            report_emoji(doc, &emoji, out);
            emoji.clear();
            continue;
        }
        let Some(content) = content else { continue };
        if content.trim_start_matches(['[', ' ', 'x', ']']).chars().next().is_some_and(is_emoji) {
            emoji.push(i);
        }
        if is_lead_in(content) && markdown::is_bullet(line.text) {
            lead_ins.push(i);
        }
    }
    report_lead_ins(doc, &lead_ins, out);
    report_emoji(doc, &emoji, out);
}

fn report_emoji(doc: &Markdown, items: &[usize], out: &mut Vec<Finding>) {
    if items.len() >= MIN_EMOJI_ITEMS {
        let message = format!("{} items of this list start with an emoji", items.len());
        out.push(list_finding(doc, items, message));
    }
}

fn report_lead_ins(doc: &Markdown, items: &[usize], out: &mut Vec<Finding>) {
    if items.len() >= MIN_LEAD_INS {
        let message = format!("{} bullets in a row open with a bold lead-in", items.len());
        out.push(list_finding(doc, items, message));
    }
}

fn list_finding(doc: &Markdown, items: &[usize], message: String) -> Finding {
    let first = &doc.lines[items[0]];
    let mut finding = doc.finding(&RULE, items[0], 0, first.text.len(), first.text.trim(), message);
    finding.measure = items.len() as u32;
    finding
}

/// `**Fast.** Text`, `**Fast:** text`, `**Fast**: text` or `**Fast** — text`.
fn is_lead_in(content: &str) -> bool {
    let Some(rest) = content.strip_prefix("**").or_else(|| content.strip_prefix("__")) else { return false };
    let Some(close) = rest.find(&content[..2]) else { return false };
    let (lead, after) = (rest[..close].trim_end(), &rest[close + 2..]);
    let punctuated = lead.ends_with(['.', ':', '!', '?'])
        || after.starts_with([':', '.'])
        || after.trim_start().starts_with(['\u{2014}', '\u{2013}', '-']);
    !lead.is_empty() && punctuated && !after.trim_start_matches([':', '.', '\u{2014}', '\u{2013}', '-']).trim().is_empty()
}

fn is_emoji(c: char) -> bool {
    matches!(c as u32, 0x1F000..=0x1FAFF | 0x2600..=0x27BF | 0x2B00..=0x2BFF | 0x2300..=0x23FF)
}
