use super::Cx;
use crate::finding::Finding;
use crate::markdown::{self, Kind, Markdown};
use crate::rules::{Category, Lane, Priority, Rule, Run};

pub static RULE: Rule = Rule {
    id: "ai-prose-comment",
    summary: "A comment or Markdown line in generated-sounding prose: `delve`, `leverage`, `robust`, `seamless`, `it's worth noting`, `it's not X, it's Y`",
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

/// Words and phrases generated prose leans on, matched as whole words in lower case.
const PHRASES: &[&str] = &[
    "delve",
    "delves",
    "delving",
    "leverage",
    "leverages",
    "leveraging",
    "utilize",
    "utilizes",
    "utilizing",
    "utilise",
    "bolster",
    "bolsters",
    "underscores the",
    "unveil",
    "unveils",
    "streamline",
    "streamlines",
    "foster",
    "fosters",
    "elucidate",
    "ascertain",
    "endeavor",
    "endeavour",
    "robust",
    "robustly",
    "seamless",
    "seamlessly",
    "comprehensive",
    "comprehensively",
    "pivotal",
    "transformative",
    "cutting-edge",
    "groundbreaking",
    "multifaceted",
    "holistic",
    "paramount",
    "myriad",
    "plethora",
    "tapestry of",
    "symphony of",
    "beacon of",
    "in the realm of",
    "in the landscape of",
    "in today's",
    "it is worth noting",
    "it's worth noting",
    "it's important to note",
    "that being said",
    "let's dive in",
    "here's the thing",
    "at its core",
    "serves as a testament",
    "left an indelible mark",
    "watershed moment",
    "play a significant role",
    "pave the way for",
    "shed light on",
    "furthermore",
    "moreover",
    "notwithstanding",
];
/// Plain in a document ("ensure Node 20 is installed"), filler in a comment.
const COMMENT_PHRASES: &[&str] = &["ensure", "ensures", "ensuring", "note that"];
/// `it's not X, it's Y`: the contrast generated prose sets up to sound decisive.
const CONTRAST_OPENERS: &[&str] = &["it's not ", "it is not ", "it isn't ", "this isn't ", "this is not ", "that's not ", "that isn't "];
const CONTRAST_QUALIFIERS: &[&str] = &["just ", "only ", "about ", "merely ", "simply "];
const CONTRAST_CLOSERS: &[&str] = &["it's ", "it is ", "this is ", "that's ", "that is "];
/// How long the `X` of `it's not X, it's Y` may be, in bytes.
const MAX_CONTRAST: usize = 60;

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for (comment, body) in cx.prose() {
        if comment.is_legal() {
            continue;
        }
        let text = markdown::prose(&body).to_ascii_lowercase();
        let found = generated(&text, PHRASES).or_else(|| generated(&text, COMMENT_PHRASES));
        if let Some((_, phrase)) = found {
            out.push(cx.comment_finding(&RULE, comment, format!("this comment reads as generated prose (`{phrase}`)")));
        }
    }
}

fn check_markdown(doc: &Markdown, out: &mut Vec<Finding>) {
    for (i, line) in doc.lines.iter().enumerate() {
        if !matches!(line.kind, Kind::Prose | Kind::Item | Kind::Heading | Kind::Table) {
            continue;
        }
        let Some((range, phrase)) = generated(&markdown::prose(line.text).to_ascii_lowercase(), PHRASES) else { continue };
        let message = format!("this line reads as generated prose (`{phrase}`)");
        out.push(doc.finding(&RULE, i, range.start, range.end, &phrase, message));
    }
}

/// The first of `phrases` or a contrast in `text`, lower case: its bytes and what it reads as.
fn generated(text: &str, phrases: &[&str]) -> Option<(std::ops::Range<usize>, String)> {
    let phrase = phrases.iter().filter_map(|p| find(text, p).map(|at| (at..at + p.len(), p.to_string())));
    phrase.chain(contrast(text)).min_by_key(|(range, _)| range.start)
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

#[cfg(test)]
mod tests {
    use super::{PHRASES, generated};

    fn phrase(text: &str) -> Option<String> {
        generated(&text.to_ascii_lowercase(), PHRASES).map(|(_, p)| p)
    }

    #[test]
    fn finds_phrases_and_contrasts() {
        assert_eq!(phrase("We delve into it.").as_deref(), Some("delve"));
        assert_eq!(phrase("It\u{2019}s worth noting the cache.").as_deref(), Some("it's worth noting"));
        assert_eq!(phrase("It's not a linter, it's a gate.").as_deref(), Some("it's not X, it's Y"));
        assert_eq!(phrase("This isn't just a cache. It's the source of truth.").as_deref(), Some("it's not X, it's Y"));
        assert_eq!(phrase("It is not about speed; it is about trust.").as_deref(), Some("it's not X, it's Y"));
        assert_eq!(phrase("It's not ready yet because the queue is full."), None);
        assert_eq!(phrase("Delveable is a word nobody uses."), None);
    }
}
