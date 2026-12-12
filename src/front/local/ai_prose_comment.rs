use super::Cx;
use crate::finding::Finding;
use crate::markdown::{self, Markdown};
use crate::rules::{Category, Lane, Priority, Rule, Run};

pub static RULE: Rule = Rule {
    id: "ai-prose-comment",
    summary: "A comment or Markdown paragraph in generated-sounding prose: one idiom (`it's worth noting`, `delve into`, `it's not X, it's Y`) or two buzzwords together (`robust`, `seamless`, `leverage`)",
    help: "say it plainly, or delete it",
    profile: None,
    priority: Priority::P4,
    category: Category::Comments,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::LocalAndMarkdown(check, check_markdown),
    rewitness: None,
};

/// Idioms people rarely write and generated prose leans on: one is enough.
const IDIOMS: &[&str] = &[
    "it is worth noting",
    "it's worth noting",
    "it is important to note",
    "it's important to note",
    "let's dive in",
    "here's the thing",
    "serves as a testament",
    "stands as a testament",
    "left an indelible mark",
    "watershed moment",
    "tapestry of",
    "symphony of",
    "beacon of",
    "in the realm of",
    "in the landscape of",
    "pave the way for",
    "paves the way for",
    "shed light on",
    "sheds light on",
    "delve into",
    "delves into",
    "delving into",
];
/// Words people use alone too, each with its forms: two different ones in one comment or paragraph
/// read as generated, or one beside an em-dash.
const BUZZWORDS: &[&[&str]] = &[
    &["leverage", "leverages", "leveraging", "leveraged"],
    &["utilize", "utilizes", "utilizing", "utilized", "utilise", "utilises", "utilising"],
    &["bolster", "bolsters", "bolstering"],
    &["unveil", "unveils", "unveiling"],
    &["streamline", "streamlines", "streamlined", "streamlining"],
    &["foster", "fosters", "fostering"],
    &["elucidate", "elucidates"],
    &["ascertain", "ascertains"],
    &["endeavor", "endeavors", "endeavour", "endeavours"],
    &["robust", "robustly", "robustness"],
    &["seamless", "seamlessly"],
    &["comprehensive", "comprehensively"],
    &["pivotal"],
    &["transformative"],
    &["cutting-edge"],
    &["groundbreaking"],
    &["multifaceted"],
    &["holistic"],
    &["paramount"],
    &["myriad"],
    &["plethora"],
    &["furthermore"],
    &["moreover"],
    &["notwithstanding"],
    &["underscores the"],
    &["delve", "delves", "delving"],
    &["in today's"],
    &["that being said"],
    &["at its core"],
    &["play a significant role", "plays a significant role"],
];
/// `it's not X, it's Y`: the contrast generated prose sets up to sound decisive.
const CONTRAST_OPENERS: &[&str] = &["it's not ", "it is not ", "it isn't ", "this isn't ", "this is not ", "that's not ", "that isn't "];
const CONTRAST_QUALIFIERS: &[&str] = &["just ", "only ", "about ", "merely ", "simply "];
const CONTRAST_CLOSERS: &[&str] = &["it's ", "it is ", "this is ", "that's ", "that is "];
/// How long the `X` of `it's not X, it's Y` may be, in bytes.
const MAX_CONTRAST: usize = 60;
/// How a commented-out line of code starts: a declaration, a statement or JSX.
const CODE_OPENERS: &[&str] =
    &["import ", "export ", "const ", "function ", "class ", "interface ", "if (", "for (", "while (", "switch (", "} else"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for (comment, body) in cx.prose() {
        if comment.is_legal() || is_code(&body) {
            continue;
        }
        if let Some((_, witness)) = generated(&markdown::prose(&body).to_ascii_lowercase()) {
            out.push(cx.comment_finding(&RULE, comment, format!("this comment reads as generated prose ({witness})")));
        }
    }
}

fn check_markdown(doc: &Markdown, out: &mut Vec<Finding>) {
    for paragraph in doc.paragraphs() {
        let Some((range, witness)) = generated(&paragraph.text.to_ascii_lowercase()) else { continue };
        let (line, from) = paragraph.locate(range.start);
        let to = from + range.len().min(doc.lines[line].text.len() - from);
        let message = format!("this paragraph reads as generated prose ({witness})");
        out.push(doc.finding(&RULE, line, from, to, &witness.replace('`', ""), message));
    }
}

/// What makes lower-case `text` read as generated: the first idiom or contrast, else two different
/// buzzwords or one beside an em-dash. Its bytes and the witness, in backticks.
fn generated(text: &str) -> Option<(std::ops::Range<usize>, String)> {
    let idiom = IDIOMS.iter().filter_map(|p| find(text, p).map(|at| (at..at + p.len(), p.to_string())));
    if let Some((range, idiom)) = idiom.chain(contrast(text)).min_by_key(|(range, _)| range.start) {
        return Some((range, format!("`{idiom}`")));
    }
    let mut words: Vec<(usize, &str)> =
        BUZZWORDS.iter().filter_map(|forms| forms.iter().filter_map(|f| find(text, f).map(|at| (at, *f))).min()).collect();
    words.sort_unstable();
    let &(at, first) = words.first()?;
    let witness = words.iter().map(|(_, w)| format!("`{w}`")).collect::<Vec<_>>().join(", ");
    match words.len() {
        1 if text.contains('\u{2014}') => Some((at..at + first.len(), format!("{witness} beside an em-dash"))),
        1 => None,
        _ => Some((at..at + first.len(), witness)),
    }
}

/// `it's not X, it's Y`, `this isn't just X. It's Y`, with any apostrophe.
fn contrast(text: &str) -> Option<(std::ops::Range<usize>, String)> {
    for opener in CONTRAST_OPENERS {
        let Some(at) = find(text, opener) else { continue };
        let mut rest = &text[at + opener.len()..];
        rest = CONTRAST_QUALIFIERS.iter().find_map(|q| rest.strip_prefix(q)).unwrap_or(rest);
        let Some((cut, separator)) = rest.char_indices().find(|(_, c)| matches!(c, ',' | '.' | ';' | ':' | '\u{2014}')) else { continue };
        if cut == 0 || cut > MAX_CONTRAST {
            continue;
        }
        let after = &rest[cut + separator.len_utf8()..];
        let closer = after.trim_start();
        if CONTRAST_CLOSERS.iter().any(|c| closer.starts_with(c) || closer.starts_with(&c.replace('\'', "\u{2019}"))) {
            let end = text.len() - closer.len();
            return Some((at..end, "it's not X, it's Y".to_string()));
        }
    }
    None
}

/// Where `phrase` first occurs in `text` as whole words, with `'` or `’` for its apostrophes.
fn find(text: &str, phrase: &str) -> Option<usize> {
    let curly = phrase.replace('\'', "\u{2019}");
    [phrase, curly.as_str()].iter().filter_map(|p| whole_word(text, p)).min()
}

fn whole_word(text: &str, phrase: &str) -> Option<usize> {
    let ends_in_space = phrase.ends_with(' ');
    text.match_indices(phrase).map(|(i, _)| i).find(|&i| {
        let before = text[..i].chars().next_back().is_none_or(|c| !c.is_alphanumeric());
        let after = text[i + phrase.len()..].chars().next().is_none_or(|c| !c.is_alphanumeric());
        before && (after || ends_in_space)
    })
}

/// Whether a comment holds code put out of action rather than prose: half its lines read as code.
fn is_code(body: &str) -> bool {
    let lines: Vec<&str> = body.lines().map(|l| l.trim().trim_start_matches('*').trim()).filter(|l| !l.is_empty()).collect();
    !lines.is_empty() && lines.iter().filter(|l| is_code_line(l)).count() * 2 >= lines.len()
}

fn is_code_line(line: &str) -> bool {
    let tag = line.strip_prefix('<').is_some_and(|rest| rest.starts_with(|c: char| c.is_ascii_alphabetic() || c == '/' || c == '>'));
    let call = line.split_once('(').is_some_and(|(callee, args)| {
        !callee.is_empty() && callee.chars().all(|c| c.is_alphanumeric() || matches!(c, '_' | '$' | '.')) && args.contains(')')
    });
    tag || call
        || line.starts_with(['{', '}', ')', ']'])
        || line.ends_with([';', '{', '}', '(', '['])
        || ["=>", " = ", "===", "!==", "=\"", "={"].iter().any(|s| line.contains(s))
        || CODE_OPENERS.iter().any(|o| line.starts_with(o))
}

#[cfg(test)]
mod tests {
    use super::{generated, is_code};

    fn witness(text: &str) -> Option<String> {
        generated(&text.to_ascii_lowercase()).map(|(_, w)| w)
    }

    #[test]
    fn finds_idioms_and_contrasts() {
        assert_eq!(witness("We delve into it.").as_deref(), Some("`delve into`"));
        assert_eq!(witness("It\u{2019}s worth noting the cache.").as_deref(), Some("`it's worth noting`"));
        assert_eq!(witness("It's not a linter, it's a gate.").as_deref(), Some("`it's not X, it's Y`"));
        assert_eq!(witness("This isn't just a cache. It's the source of truth.").as_deref(), Some("`it's not X, it's Y`"));
        assert_eq!(witness("It is not about speed; it is about trust.").as_deref(), Some("`it's not X, it's Y`"));
        assert_eq!(witness("It's not ready yet because the queue is full."), None);
        assert_eq!(witness("Delveable is a word nobody uses."), None);
    }

    #[test]
    fn needs_two_buzzwords_or_one_beside_an_em_dash() {
        assert_eq!(witness("A robust retry loop."), None);
        assert_eq!(witness("Seamless fallback to the cache."), None);
        assert_eq!(witness("Ensure the lock is held. Note that it is reentrant."), None);
        assert_eq!(witness("Robustly retries, robust by design."), None);
        let cluster = witness("This robust helper seamlessly streamlines comprehensive state handling.");
        assert_eq!(cluster.as_deref(), Some("`robust`, `seamlessly`, `streamlines`, `comprehensive`"));
        assert_eq!(witness("A robust cache \u{2014} fast too.").as_deref(), Some("`robust` beside an em-dash"));
    }

    #[test]
    fn tells_commented_out_code_from_prose() {
        assert!(is_code(" <SectionTitle>Powerful extensions</SectionTitle>\n<div>\n  Seamless and robust integrations.\n</div> "));
        assert!(is_code(" const robust = leverage(cache);"));
        assert!(is_code(" seamless.leverage(robust)"));
        assert!(!is_code(" This robust helper seamlessly streamlines state."));
        assert!(!is_code("*\n * The robust cache, seamless for callers.\n * @param key the key\n "));
    }
}
