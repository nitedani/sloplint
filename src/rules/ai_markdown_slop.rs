//! Markdown in the shape chat assistants write: bullets led by decorative emoji, walls of bold
//! lead-in bullets, em-dashes packed into the prose, sentences cast from one template, and a
//! closing recap whose bullets restate the sections above it.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::markdown::{self, Kind, Markdown, Paragraph};

pub static RULE: Rule = Rule {
    id: "ai-markdown-slop",
    summary: "Markdown in a generated shape: bullets led by decorative emoji, three `- **Lead-in.** text` bullets in a row, em-dashes packed into the prose, three sentences or bullets opening the same way (`This ensures …`), a closing recap that restates the sections",
    help: "write plain list items and sentences that say different things; use a comma, colon or parentheses for most `—`; end without a recap",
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
/// A file's prose is dashed when it holds this many em-dashes, two in one sentence or one for
/// every [`WORDS_PER_EM_DASH`] words.
const MIN_EM_DASHES: usize = 4;
const WORDS_PER_EM_DASH: usize = 120;
/// A term an item defines before its `—` is at most this many words.
const MAX_TERM_WORDS: usize = 4;
const MIN_TEMPLATE_RUN: usize = 3;
/// The first word of `This ensures …`, `It provides …`, `By leveraging …`: a sentence that leans
/// on the one before it instead of naming its subject.
const TEMPLATE_OPENERS: &[&str] = &["this", "it", "by", "these", "they", "which"];
/// Headings of a closing section that sums up the document.
const RECAP_HEADINGS: &[&str] = &[
    "summary",
    "in summary",
    "conclusion",
    "in conclusion",
    "key takeaways",
    "takeaways",
    "final thoughts",
    "wrapping up",
    "recap",
    "to sum up",
    "tl;dr",
    "tldr",
];
const MIN_RECAP_ITEMS: usize = 3;
/// Words a bullet shares with a heading by accident.
const COMMON_WORDS: &[&str] =
    &["about", "after", "before", "their", "there", "these", "those", "which", "while", "where", "using", "other", "every"];

fn check(doc: &Markdown, out: &mut Vec<Finding>) {
    lists(doc, out);
    let paragraphs = doc.paragraphs();
    em_dashes(doc, &paragraphs, out);
    templates(doc, &paragraphs, out);
    recap(doc, out);
}

/// Per list: its items led by decorative emoji, and each run of bullets that open with a bold lead-in.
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
        let lead = content.filter(|_| markdown::is_bullet(line.text)).and_then(lead_in);
        if !continues || content.is_some() && lead.is_none() {
            report_lead_ins(doc, &lead_ins, out);
            lead_ins.clear();
        }
        if !continues {
            report_emoji(doc, &emoji, out);
            emoji.clear();
            continue;
        }
        let Some(content) = content else { continue };
        if let Some(mark) = content.trim_start_matches(['[', ' ', 'x', ']']).chars().next().filter(|c| is_decorative(*c)) {
            emoji.push((i, mark.to_string()));
        }
        if let Some(lead) = lead {
            lead_ins.push((i, format!("**{lead}**")));
        }
    }
    report_lead_ins(doc, &lead_ins, out);
    report_emoji(doc, &emoji, out);
}

/// Two or more items led by different emoji; one repeated icon is a convention, not decoration.
fn report_emoji(doc: &Markdown, items: &[(usize, String)], out: &mut Vec<Finding>) {
    let mut marks: Vec<&str> = items.iter().map(|(_, mark)| mark.as_str()).collect();
    marks.sort_unstable();
    marks.dedup();
    if items.len() >= MIN_EMOJI_ITEMS && marks.len() >= 2 {
        let message = format!("{} items of this list start with an emoji", items.len());
        out.push(list_finding(doc, items, message));
    }
}

fn report_lead_ins(doc: &Markdown, items: &[(usize, String)], out: &mut Vec<Finding>) {
    if items.len() >= MIN_LEAD_INS {
        out.push(list_finding(doc, items, format!("{} bullets in a row open with a bold lead-in", items.len())));
    }
}

/// A finding on the first of `items`, with the others and what each holds as witnesses.
fn list_finding(doc: &Markdown, items: &[(usize, String)], message: String) -> Finding {
    let first = &doc.lines[items[0].0];
    let mut finding = doc.finding(&RULE, items[0].0, 0, first.text.len(), first.text.trim(), format!("{message}: {}", items[0].1));
    finding.measure = items.len() as u32;
    finding.witness = items[1..].iter().map(|(i, note)| doc.witness(*i, 0, doc.lines[*i].text.len(), note.clone())).collect();
    finding
}

/// `Fast` of `**Fast.** Text`, `**Fast:** text`, `**Fast**: text` or `**Fast** — text`, but not a
/// reference list's term such as ``**`--diff`**: text``.
fn lead_in(content: &str) -> Option<&str> {
    let rest = content.strip_prefix("**").or_else(|| content.strip_prefix("__"))?;
    let close = rest.find(&content[..2])?;
    let (lead, after) = (rest[..close].trim_end(), &rest[close + 2..]);
    let punctuated = lead.ends_with(['.', ':', '!', '?'])
        || after.starts_with([':', '.'])
        || after.trim_start().starts_with(['\u{2014}', '\u{2013}', '-']);
    let text = after.trim_start_matches([':', '.', '\u{2014}', '\u{2013}', '-']).trim();
    let lead = lead.trim_end_matches(['.', ':', '!', '?']);
    (!lead.is_empty() && punctuated && !text.is_empty() && !is_term(lead)).then_some(lead)
}

/// A code span, a flag, a path or an identifier: what an API, CLI or config reference lists.
fn is_term(lead: &str) -> bool {
    let camel = lead.starts_with(|c: char| c.is_lowercase()) && lead.chars().any(char::is_uppercase);
    (lead.starts_with('`') && lead.ends_with('`'))
        || !lead.contains(' ') && (lead.starts_with('-') || lead.contains(['/', '.', '_', '(', '<', '@', '`']) || camel)
}

fn is_emoji(c: char) -> bool {
    matches!(c as u32, 0x1F000..=0x1FAFF | 0x2600..=0x27BF | 0x2B00..=0x2BFF | 0x2300..=0x23FF)
}

/// Marks that say a status, as in a checklist or a support matrix: done, failed, warning, pending.
fn is_status(c: char) -> bool {
    matches!(
        c as u32,
        0x2705
            | 0x274C
            | 0x274E
            | 0x2713
            | 0x2714
            | 0x2716
            | 0x2717
            | 0x2610
            | 0x2611
            | 0x26A0
            | 0x26D4
            | 0x2753
            | 0x2757
            | 0x2B1B
            | 0x2B1C
            | 0x2B55
            | 0x23F3
            | 0x1F534
            | 0x1F535
            | 0x1F6A7
            | 0x1F6AB
            | 0x1F7E0..=0x1F7EB
    )
}

fn is_decorative(c: char) -> bool {
    is_emoji(c) && !is_status(c)
}

/// The file's em-dashes in prose, reported when there are many and they crowd a sentence or the text.
fn em_dashes(doc: &Markdown, paragraphs: &[Paragraph], out: &mut Vec<Finding>) {
    let prose: Vec<&Paragraph> = paragraphs.iter().filter(|p| matches!(doc.lines[p.lines.start].kind, Kind::Prose | Kind::Item)).collect();
    let words: usize = prose.iter().map(|p| markdown::words(&p.text)).sum();
    let mut dashes = Vec::new();
    let (mut crowded, mut crowded_at) = (0, (0, 0));
    for p in &prose {
        let mut own: Vec<usize> = p.text.match_indices('\u{2014}').map(|(at, _)| at).collect();
        let item = doc.lines[p.lines.start].kind == Kind::Item;
        if item && own.first().is_some_and(|at| markdown::words(&p.text[..*at]) <= MAX_TERM_WORDS) {
            own.remove(0);
        }
        for (start, sentence) in sentences(&p.text) {
            let inside: Vec<&usize> = own.iter().filter(|at| (start..start + sentence.len()).contains(*at)).collect();
            if inside.len() > crowded {
                (crowded, crowded_at) = (inside.len(), p.locate(*inside[0]));
            }
        }
        dashes.extend(own.into_iter().map(|at| p.locate(at)));
    }
    let Some(&(line, column)) = dashes.first() else { return };
    if dashes.len() < MIN_EM_DASHES || crowded < 2 && dashes.len() * WORDS_PER_EM_DASH < words {
        return;
    }
    let mut message = format!("{} em-dashes in this file's prose, one every {} words", dashes.len(), words / dashes.len());
    let mut finding = doc.file_finding(&RULE, line, column, String::new());
    if crowded >= 2 {
        message += &format!(", {crowded} in one sentence");
        let (line, column) = crowded_at;
        finding.witness.push(doc.witness(line, column, column + '\u{2014}'.len_utf8(), format!("{crowded} em-dashes in this sentence")));
    }
    finding.message = message;
    finding.measure = dashes.len() as u32;
    out.push(finding);
}

/// Each sentence of `text`, trimmed, and where it starts.
fn sentences(text: &str) -> Vec<(usize, &str)> {
    let mut out = Vec::new();
    let mut start = 0;
    let mut chars = text.char_indices().peekable();
    while let Some((at, c)) = chars.next() {
        if matches!(c, '.' | '!' | '?') && chars.peek().is_none_or(|(_, next)| next.is_whitespace()) {
            out.push((start, &text[start..at + 1]));
            start = at + 1;
        }
    }
    out.push((start, &text[start..]));
    out.into_iter().filter(|(_, s)| !s.trim().is_empty()).map(|(at, s)| (at + s.len() - s.trim_start().len(), s.trim())).collect()
}

/// Runs of bullets in one list, or of sentences in one paragraph, that open with the same two words.
fn templates(doc: &Markdown, paragraphs: &[Paragraph], out: &mut Vec<Finding>) {
    let mut bullets: Vec<(Option<String>, (usize, usize))> = Vec::new();
    let mut list_end = 0;
    for p in paragraphs {
        let first = &doc.lines[p.lines.start];
        let raw = doc.lines[p.lines.clone()].iter().map(|l| l.text).collect::<Vec<_>>().join(" ");
        match first.kind {
            Kind::Item if markdown::is_bullet(first.text) => {
                if !doc.lines[list_end..p.lines.start].iter().all(|l| matches!(l.kind, Kind::Blank | Kind::Comment)) {
                    report_template(doc, &bullets, "bullets", out);
                    bullets.clear();
                }
                let marker = first.text.len() - markdown::item_content(first.text).map_or(0, str::len);
                bullets.push((opener(&raw[marker..]), p.locate(marker)));
                list_end = p.lines.end;
            }
            Kind::Prose => {
                let openers: Vec<_> = sentences(&raw).into_iter().map(|(at, s)| (opener(s), p.locate(at))).collect();
                report_template(doc, &openers, "sentences", out);
            }
            _ => {}
        }
    }
    report_template(doc, &bullets, "bullets", out);
}

fn report_template(doc: &Markdown, openers: &[(Option<String>, (usize, usize))], what: &str, out: &mut Vec<Finding>) {
    for run in openers.chunk_by(|a, b| a.0 == b.0) {
        let (Some(opener), (line, column)) = &run[0] else { continue };
        if run.len() >= MIN_TEMPLATE_RUN {
            let message = format!("{} {what} in a row open with `{opener} …`", run.len());
            let mut finding = doc.finding(&RULE, *line, *column, *column + opener.len(), opener, message);
            finding.measure = run.len() as u32;
            finding.witness = run[1..].iter().map(|(_, (l, c))| doc.witness(*l, *c, *c + opener.len(), format!("`{opener}`"))).collect();
            out.push(finding);
        }
    }
}

/// `This ensures` of `This ensures the cache …`: a template opener and the lower-case word after it.
fn opener(sentence: &str) -> Option<String> {
    let mut words = sentence.trim_start_matches(['*', '_', ' ']).split_whitespace();
    let (first, second) = (words.next()?, words.next()?);
    let second = second.trim_end_matches(['*', '_', ',', ';', ':']);
    let template = TEMPLATE_OPENERS.contains(&first.to_ascii_lowercase().as_str());
    (template && !second.is_empty() && second.bytes().all(|b| b.is_ascii_lowercase())).then(|| format!("{first} {second}"))
}

/// A `Summary` or `Conclusion` section whose bullets restate the headings above it.
fn recap(doc: &Markdown, out: &mut Vec<Finding>) {
    let headings: Vec<usize> = (0..doc.lines.len()).filter(|i| doc.lines[*i].kind == Kind::Heading).collect();
    for (n, &i) in headings.iter().enumerate() {
        let title = doc.lines[i].text.trim().trim_matches('#').trim().trim_end_matches(':').to_ascii_lowercase();
        if n == 0 || !RECAP_HEADINGS.contains(&title.as_str()) {
            continue;
        }
        let end = headings.get(n + 1).copied().unwrap_or(doc.lines.len());
        let section = &doc.lines[i + 1..end];
        let Some(first) = section.iter().find(|l| !matches!(l.kind, Kind::Blank | Kind::Comment)) else { continue };
        let items: Vec<usize> = (i + 1..end).filter(|l| doc.lines[*l].kind == Kind::Item).collect();
        if first.kind != Kind::Item || items.len() < MIN_RECAP_ITEMS {
            continue;
        }
        let earlier: Vec<(usize, Vec<String>)> = headings[1..n].iter().map(|h| (*h, content_words(doc.lines[*h].text))).collect();
        let restated: Vec<_> = items
            .iter()
            .filter_map(|item| {
                let words = content_words(doc.lines[*item].text);
                let (heading, _) = earlier.iter().find(|(_, h)| words.iter().any(|w| h.contains(w)))?;
                Some(doc.witness(*item, 0, doc.lines[*item].text.len(), format!("restates `{}`", doc.lines[*heading].text.trim())))
            })
            .collect();
        if restated.len() >= 2 && restated.len() * 2 >= items.len() {
            let message =
                format!("this closing `{title}` restates the sections above in {} of its {} bullets", restated.len(), items.len());
            let mut finding = doc.finding(&RULE, i, 0, doc.lines[i].text.len(), doc.lines[i].text.trim(), message);
            finding.measure = restated.len() as u32;
            finding.witness = restated;
            out.push(finding);
        }
    }
}

/// The lower-case words of five letters or more that carry meaning.
fn content_words(text: &str) -> Vec<String> {
    markdown::prose(text)
        .split(|c: char| !c.is_alphabetic())
        .filter(|w| w.len() >= 5)
        .map(str::to_lowercase)
        .filter(|w| !COMMON_WORDS.contains(&w.as_str()))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::{check, lead_in, opener, sentences};
    use crate::markdown::Markdown;
    use crate::model::RepoPath;

    fn messages(text: &str) -> Vec<String> {
        let path = RepoPath::new("a.md");
        let mut out = Vec::new();
        check(&Markdown::parse(&path, text), &mut out);
        out.into_iter().map(|f| f.message).collect()
    }

    #[test]
    fn tells_lead_ins_from_reference_terms() {
        assert_eq!(lead_in("**Zero config.** Nothing to set up."), Some("Zero config"));
        assert_eq!(lead_in("**Fast**: checks a repository in a second."), Some("Fast"));
        assert_eq!(lead_in("**`--diff`**: compares against a base."), None);
        assert_eq!(lead_in("**README.md**: the overview."), None);
        assert_eq!(lead_in("**useConfig()**: reads the config."), None);
        assert_eq!(lead_in("**Note** the cache."), None);
    }

    #[test]
    fn weighs_em_dashes_by_sentence_and_density() {
        let filler = "The parser reads one file at a time and hands it to the rules. ".repeat(40);
        let spread = format!("{filler}\n\nOne \u{2014} a.\n\nTwo \u{2014} b.\n\nThree \u{2014} c.\n\nFour \u{2014} d.\n");
        assert_eq!(messages(&spread), Vec::<String>::new());
        let crowded = format!("{filler}\n\nOne \u{2014} a \u{2014} b.\n\nThree \u{2014} c.\n\nFour \u{2014} d.\n");
        assert_eq!(messages(&crowded), ["4 em-dashes in this file's prose, one every 141 words, 2 in one sentence"]);
        let dense = "One \u{2014} a.\n\nTwo \u{2014} b.\n\nThree \u{2014} c.\n\nFour \u{2014} d.\n";
        assert_eq!(messages(dense), ["4 em-dashes in this file's prose, one every 2 words"]);
        assert_eq!(messages(&dense[..dense.rfind("\n\n").unwrap()]), Vec::<String>::new());
    }

    #[test]
    fn finds_template_openers() {
        assert_eq!(opener("This ensures the cache stays warm.").as_deref(), Some("This ensures"));
        assert_eq!(opener("**By leveraging** the cache, …").as_deref(), Some("By leveraging"));
        assert_eq!(opener("This `config` ensures …"), None);
        assert_eq!(opener("The cache stays warm."), None);
        assert_eq!(opener("It."), None);
    }

    #[test]
    fn splits_sentences() {
        let text = "One — two. Three! Four? v1.2 stays";
        let found = sentences(text);
        assert_eq!(found.iter().map(|(_, s)| *s).collect::<Vec<_>>(), ["One — two.", "Three!", "Four?", "v1.2 stays"]);
        assert_eq!(found.iter().map(|(at, _)| *at).collect::<Vec<_>>(), [0, 13, 20, 26]);
    }
}
