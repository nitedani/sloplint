//! Markdown files as lines the prose rules can trust: which lines are code, tables, headings, list
//! items, quotes or prose, with code spans, quotes and URLs blanked out of the prose.

use crate::finding::{Finding, MODULE_ANCHOR, Span, Witness};
use crate::front::parse_directive;
use crate::model::{RepoPath, Suppression};
use crate::rules::Rule;

/// Changelogs, licenses and community files hold other people's words and the project's history.
const SKIPPED_PREFIXES: &[&str] = &["changelog", "history", "license", "licence", "contributing", "code_of_conduct"];

/// Whether slopzero reads `path` as a Markdown document.
pub fn is_doc(path: &RepoPath) -> bool {
    let name = path.file_name().to_ascii_lowercase();
    name.ends_with(".md") && !SKIPPED_PREFIXES.iter().any(|p| name.starts_with(p))
}

/// What a rule that reads Markdown runs on each document.
pub type Check = fn(&Markdown, &mut Vec<Finding>);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    /// Empty, or a thematic break.
    Blank,
    /// Fenced, indented, or front matter.
    Code,
    /// Inside an HTML comment.
    Comment,
    Heading,
    Table,
    /// A list item's first line.
    Item,
    Quote,
    Prose,
}

pub struct Line<'t> {
    /// 1-based.
    pub number: u32,
    /// The byte offset of the line in the file.
    pub start: u32,
    /// Without its line break.
    pub text: &'t str,
    pub kind: Kind,
}

pub struct Markdown<'t> {
    pub path: &'t RepoPath,
    pub lines: Vec<Line<'t>>,
}

impl<'t> Markdown<'t> {
    pub fn parse(path: &'t RepoPath, text: &'t str) -> Self {
        let mut lines = Vec::new();
        let mut start = 0;
        for (i, raw) in text.split_inclusive('\n').enumerate() {
            lines.push(Line { number: i as u32 + 1, start, text: raw.trim_end_matches(['\n', '\r']), kind: Kind::Prose });
            start += raw.len() as u32;
        }
        classify(&mut lines);
        Markdown { path, lines }
    }

    /// A finding on bytes `from..to` of line `index`, keyed on `subject` under the section heading.
    pub fn finding(&self, rule: &'static Rule, index: usize, from: usize, to: usize, subject: &str, message: String) -> Finding {
        Finding::new(rule, self.path, self.span(index, from, to), self.anchor(index), subject, message)
    }

    /// A finding about the whole file, shown at byte `from` of line `index`.
    pub fn file_finding(&self, rule: &'static Rule, index: usize, from: usize, message: String) -> Finding {
        Finding::new(rule, self.path, self.span(index, from, from), MODULE_ANCHOR, self.path.as_str(), message)
    }

    /// Another place on bytes `from..to` of line `index` that a finding rests on.
    pub fn witness(&self, index: usize, from: usize, to: usize, note: String) -> Witness {
        Witness { path: self.path.clone(), span: self.span(index, from, to), note }
    }

    fn span(&self, index: usize, from: usize, to: usize) -> Span {
        let line = &self.lines[index];
        let column = line.text.get(..from).map_or(0, |s| s.chars().count()) as u32 + 1;
        Span { start: line.start + from as u32, end: line.start + to as u32, line: line.number, column }
    }

    /// The nearest heading at or above line `index`, so a key survives edits in other sections.
    fn anchor(&self, index: usize) -> &str {
        self.lines[..=index].iter().rev().find(|l| l.kind == Kind::Heading).map_or(MODULE_ANCHOR, |l| l.text.trim())
    }

    /// The document's paragraphs in its own words: runs of prose lines, each list item with its
    /// continuation lines, and each heading or table row alone. Quotes hold other people's words.
    pub fn paragraphs(&self) -> Vec<Paragraph> {
        let mut out: Vec<Paragraph> = Vec::new();
        for (i, line) in self.lines.iter().enumerate() {
            let continues = line.kind == Kind::Prose
                && out.last().is_some_and(|p| p.lines.end == i && matches!(self.lines[p.lines.start].kind, Kind::Prose | Kind::Item));
            match line.kind {
                Kind::Prose if continues => {
                    let last = out.last_mut().expect("a paragraph continues");
                    last.text.push(' ');
                    last.starts.push(last.text.len());
                    last.text.push_str(&author_text(line.text));
                    last.lines.end = i + 1;
                }
                Kind::Prose | Kind::Item | Kind::Heading | Kind::Table => {
                    out.push(Paragraph { lines: i..i + 1, text: author_text(line.text), starts: vec![0] });
                }
                _ => {}
            }
        }
        out
    }

    /// The `<!-- slopzero-ignore <rule>: <reason> -->` directives, each covering the block after it.
    pub fn directives(&self) -> Vec<Suppression> {
        let mut out = Vec::new();
        for (i, line) in self.lines.iter().enumerate() {
            let trimmed = line.text.trim();
            let Some(body) = trimmed.strip_prefix("<!--").and_then(|b| b.strip_suffix("-->")) else { continue };
            let Some((rules, reason)) = parse_directive(body) else { continue };
            let first = self.lines[i + 1..].iter().position(|l| l.kind != Kind::Blank).map(|p| i + 1 + p);
            let covers = match first {
                Some(first) => {
                    let last = self.lines[first..].iter().position(|l| l.kind == Kind::Blank).map_or(self.lines.len(), |p| first + p) - 1;
                    let end = self.lines[last].start + self.lines[last].text.len() as u32;
                    Span { end, ..self.span(first, 0, 0) }
                }
                None => self.span(i, 0, line.text.len()),
            };
            out.push(Suppression {
                span: self.span(i, 0, line.text.len()),
                rules,
                reason,
                covers,
                anchor: self.anchor(i).to_string(),
                text: body.trim().to_string(),
            });
        }
        out
    }
}

/// A paragraph's lines joined with spaces, each line's prose as [`prose`] masks it.
pub struct Paragraph {
    /// Indices into [`Markdown::lines`].
    pub lines: std::ops::Range<usize>,
    pub text: String,
    /// Where each line starts in `text`.
    starts: Vec<usize>,
}

impl Paragraph {
    /// The line index and the byte in that line of byte `at` of `text`.
    pub fn locate(&self, at: usize) -> (usize, usize) {
        let row = self.starts.partition_point(|s| *s <= at) - 1;
        (self.lines.start + row, at - self.starts[row])
    }
}

/// How many words `text` holds: runs of letters, digits, `'` and `-` with at least one letter.
pub fn words(text: &str) -> usize {
    text.split(|c: char| !(c.is_alphanumeric() || c == '\'' || c == '\u{2019}' || c == '-'))
        .filter(|w| w.chars().any(char::is_alphabetic))
        .count()
}

fn classify(lines: &mut [Line]) {
    let front_matter = match lines.first() {
        Some(first) if first.text == "---" => lines.iter().skip(1).position(|l| l.text == "---" || l.text == "..."),
        _ => None,
    };
    let mut fence: Option<(u8, usize)> = None;
    let mut comment = false;
    let mut table = false;
    let mut list = false;
    for i in 0..lines.len() {
        let text = lines[i].text;
        let trimmed = text.trim_start();
        let indent = indent(text);
        let previous = if i == 0 { Kind::Blank } else { lines[i - 1].kind };
        let kind = if front_matter.is_some_and(|end| i <= end + 1) {
            Kind::Code
        } else if let Some((marker, length)) = fence {
            if fence_of(trimmed).is_some_and(|(m, n)| m == marker && n >= length && trimmed.trim_end().bytes().all(|b| b == marker)) {
                fence = None;
            }
            Kind::Code
        } else if comment {
            comment = !text.contains("-->");
            Kind::Comment
        } else if trimmed.is_empty() || is_break(trimmed) || (previous == Kind::Heading && is_setext_underline(text)) {
            Kind::Blank
        } else if indent >= 4 && matches!(previous, Kind::Blank | Kind::Code) && !list {
            Kind::Code
        } else if let Some(open) = fence_of(trimmed).filter(|_| indent < 4) {
            fence = Some(open);
            Kind::Code
        } else if trimmed.starts_with("<!--") {
            comment = !trimmed.contains("-->");
            Kind::Comment
        } else if indent < 4 && is_heading(trimmed) {
            Kind::Heading
        } else if (table && !pipes(text).is_empty())
            || (!pipes(text).is_empty() && lines.get(i + 1).is_some_and(|l| is_delimiter_row(l.text)))
        {
            Kind::Table
        } else if trimmed.starts_with('>') && indent < 4 {
            Kind::Quote
        } else if item_content(text).is_some() {
            Kind::Item
        } else if indent < 4 && lines.get(i + 1).is_some_and(|l| is_setext_underline(l.text)) {
            Kind::Heading
        } else {
            Kind::Prose
        };
        table = kind == Kind::Table;
        list = match kind {
            Kind::Item => true,
            Kind::Blank | Kind::Comment => list,
            Kind::Prose => list && indent > 0,
            _ => false,
        };
        lines[i].kind = kind;
    }
}

fn indent(text: &str) -> usize {
    text.bytes().take_while(|b| *b == b' ' || *b == b'\t').map(|b| if b == b'\t' { 4 } else { 1 }).sum()
}

/// A fence's marker and length: three or more backticks or tildes.
fn fence_of(trimmed: &str) -> Option<(u8, usize)> {
    let marker = *trimmed.as_bytes().first()?;
    let length = trimmed.bytes().take_while(|b| *b == marker).count();
    ((marker == b'`' || marker == b'~') && length >= 3).then_some((marker, length))
}

/// `---`, `***` or `___`, spaces allowed between.
fn is_break(trimmed: &str) -> bool {
    let marks: Vec<u8> = trimmed.bytes().filter(|b| *b != b' ').collect();
    marks.len() >= 3 && b"-*_".iter().any(|m| marks.iter().all(|b| b == m))
}

fn is_heading(trimmed: &str) -> bool {
    let hashes = trimmed.bytes().take_while(|b| *b == b'#').count();
    (1..=6).contains(&hashes) && trimmed[hashes..].chars().next().is_none_or(char::is_whitespace)
}

fn is_setext_underline(text: &str) -> bool {
    let trimmed = text.trim();
    !trimmed.is_empty() && indent(text) < 4 && (trimmed.bytes().all(|b| b == b'=') || trimmed.bytes().all(|b| b == b'-'))
}

/// A list item's text after its marker: `- `, `* `, `+ `, `1. ` or `1) `.
pub fn item_content(text: &str) -> Option<&str> {
    let trimmed = text.trim_start();
    let digits = trimmed.bytes().take_while(u8::is_ascii_digit).count();
    let marker = match digits {
        0 => trimmed.as_bytes().first().filter(|b| matches!(b, b'-' | b'*' | b'+')).map(|_| 1)?,
        1..=9 => matches!(trimmed.as_bytes().get(digits), Some(b'.' | b')')).then_some(digits + 1)?,
        _ => return None,
    };
    let rest = &trimmed[marker..];
    rest.starts_with([' ', '\t']).then(|| rest.trim_start()).or_else(|| rest.is_empty().then_some(rest))
}

/// Whether the item is a bullet (`-`, `*`, `+`) rather than a numbered one.
pub fn is_bullet(text: &str) -> bool {
    text.trim_start().starts_with(['-', '*', '+'])
}

/// Byte offsets of the pipes that separate cells: not escaped with `\`. GitHub splits cells on
/// these inside code spans too.
pub fn pipes(text: &str) -> Vec<usize> {
    let bytes = text.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => i += 1,
            b'|' => out.push(i),
            _ => {}
        }
        i += 1;
    }
    out
}

/// A row's cells, without the outer pipes.
pub fn cells(text: &str) -> Vec<&str> {
    let pipes = pipes(text);
    let mut bounds: Vec<usize> = pipes.clone();
    let (start, end) = (text.len() - text.trim_start().len(), text.trim_end().len());
    let mut cells = Vec::new();
    let mut from = match pipes.first() {
        Some(first) if *first == start => {
            bounds.remove(0);
            first + 1
        }
        _ => 0,
    };
    let to = match pipes.last() {
        Some(last) if *last + 1 == end && bounds.last() == Some(last) => {
            bounds.pop();
            *last
        }
        _ => text.len(),
    };
    for pipe in bounds {
        cells.push(&text[from..pipe]);
        from = pipe + 1;
    }
    cells.push(&text[from..to]);
    cells
}

fn is_delimiter_row(text: &str) -> bool {
    text.contains('-')
        && cells(text).iter().all(|cell| {
            let cell = cell.trim().trim_start_matches(':').trim_end_matches(':');
            !cell.is_empty() && cell.bytes().all(|b| b == b'-')
        })
}

/// Whether a code span opens in `text` and never closes.
pub fn has_unclosed_code_span(text: &str) -> bool {
    let runs = backtick_runs(text);
    let mut i = 0;
    while i < runs.len() {
        let Some(close) = runs[i + 1..].iter().position(|r| r.1 == runs[i].1) else { return true };
        i += close + 2;
    }
    false
}

/// Each run of backticks not escaped with `\`: its offset and length.
fn backtick_runs(text: &str) -> Vec<(usize, usize)> {
    let bytes = text.as_bytes();
    let mut runs = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'\\' {
            i += 2;
            continue;
        }
        let length = bytes[i..].iter().take_while(|b| **b == b'`').count();
        if length > 0 {
            runs.push((i, length));
        }
        i += length.max(1);
    }
    runs
}

/// `text` with its code spans blanked to spaces, byte for byte.
pub fn without_code(text: &str) -> String {
    let mut out = text.as_bytes().to_vec();
    let runs = backtick_runs(text);
    let mut i = 0;
    while i < runs.len() {
        let Some(close) = runs[i + 1..].iter().position(|r| r.1 == runs[i].1).map(|p| i + 1 + p) else { break };
        blank(&mut out, runs[i].0, runs[close].0 + runs[close].1);
        i = close + 1;
    }
    String::from_utf8(out).expect("blanking whole characters keeps UTF-8")
}

/// `text` as the author's own prose, byte for byte: code spans, HTML tags and comments, URLs, link
/// targets and double-quoted text blanked to spaces.
pub fn prose(text: &str) -> String {
    let mut out = without_code(text).into_bytes();
    blank_between(&mut out, b"<!--", b"-->");
    let mut i = 0;
    while let Some(open) = find(&out, i, b"<") {
        let tag = out.get(open + 1).is_some_and(|b| b.is_ascii_alphabetic() || *b == b'/');
        if let Some(close) = find(&out, open, b">").filter(|_| tag) {
            blank(&mut out, open, close + 1);
        }
        i = open + 1;
    }
    blank_between(&mut out, b"](", b")");
    for scheme in [&b"https://"[..], b"http://", b"www."] {
        while let Some(start) = find(&out, 0, scheme) {
            let end = out[start..].iter().position(|b| b.is_ascii_whitespace()).map_or(out.len(), |p| start + p);
            blank(&mut out, start, end);
        }
    }
    blank_between(&mut out, b"\"", b"\"");
    blank_between(&mut out, "\u{201c}".as_bytes(), "\u{201d}".as_bytes());
    String::from_utf8(out).expect("blanking whole characters keeps UTF-8")
}

/// Mask inline syntax before splitting clauses so punctuation inside a diagnostic is inert.
pub fn author_text(text: &str) -> String {
    let mut raw = text.as_bytes().to_vec();
    let mut i = 0;
    while let Some(open) = find(&raw, i, b"[") {
        let Some(close) = find(&raw, open + 1, b"]") else { break };
        i = close + 1;
        if matches!(raw.get(i), Some(b'(' | b'[' | b':')) {
            blank(&mut raw, open, close);
        }
    }
    let mut out = prose(std::str::from_utf8(&raw).expect("ASCII delimiters")).into_bytes();
    blank_between(&mut out, "‘".as_bytes(), "’".as_bytes());
    blank_between(&mut out, "«".as_bytes(), "»".as_bytes());
    blank_between(&mut out, "„".as_bytes(), "“".as_bytes());
    let mut i = 0;
    while let Some(start) = find(&out, i, b"'") {
        i = start + 1;
        if start > 0 && out[start - 1].is_ascii_alphanumeric() {
            continue;
        }
        if let Some(end) = (i..out.len()).find(|&j| out[j] == b'\'' && !out.get(j + 1).is_some_and(u8::is_ascii_alphanumeric)) {
            blank(&mut out, start, end + 1);
            i = end + 1;
        }
    }
    String::from_utf8(out).expect("blanking whole characters keeps UTF-8")
}

pub fn clauses(text: &str) -> impl Iterator<Item = (usize, &str)> {
    text.split(['.', ';', '!', '?', '\n']).filter_map(move |part| {
        let phrase = part.trim_matches(|c: char| c.is_whitespace() || c == '*');
        (!phrase.is_empty()).then(|| (phrase.as_ptr() as usize - text.as_ptr() as usize, phrase))
    })
}

fn find(haystack: &[u8], from: usize, needle: &[u8]) -> Option<usize> {
    haystack.get(from..)?.windows(needle.len()).position(|w| w == needle).map(|p| from + p)
}

/// Blanks every `open … close` pair, delimiters included.
fn blank_between(out: &mut [u8], open: &[u8], close: &[u8]) {
    let mut i = 0;
    while let Some(start) = find(out, i, open) {
        let Some(end) = find(out, start + open.len(), close) else { return };
        blank(out, start, end + close.len());
        i = end + close.len();
    }
}

fn blank(out: &mut [u8], from: usize, to: usize) {
    out[from..to].fill(b' ');
}

#[cfg(test)]
mod tests {
    use super::{Kind, Markdown, cells, has_unclosed_code_span, prose, words};
    use crate::model::RepoPath;

    fn kinds(text: &str) -> Vec<Kind> {
        Markdown::parse(&RepoPath::new("a.md"), text).lines.iter().map(|l| l.kind).collect()
    }

    #[test]
    fn classifies_lines() {
        use Kind::*;
        let text = "---\ntitle: x\n---\n# Title\n\nSome prose.\n\n```ts\nconst a = 1\n```\n\n    indented code\n\n| a | b |\n|---|:-:|\n| 1 | 2 |\n\n- item\n  more\n> quote\n<!--\nhidden\n-->\nSetext\n======\n";
        assert_eq!(
            kinds(text),
            [
                Code, Code, Code, Heading, Blank, Prose, Blank, Code, Code, Code, Blank, Code, Blank, Table, Table, Table, Blank, Item,
                Prose, Quote, Comment, Comment, Comment, Heading, Blank
            ]
        );
    }

    #[test]
    fn splits_cells_on_unescaped_pipes() {
        assert_eq!(cells("| `a` | P4 | x \\| y |"), [" `a` ", " P4 ", " x \\| y "]);
        assert_eq!(cells("a | b"), ["a ", " b"]);
        assert_eq!(cells("| `a` | P4 | `a \\ |"), [" `a` ", " P4 ", " `a \\ "]);
        assert!(has_unclosed_code_span(" `&&`/`"));
        assert!(!has_unclosed_code_span(" `a` and ``b`c`` "));
    }

    #[test]
    fn prose_blanks_what_the_author_did_not_write() {
        let line = "Use `leverage()` as \"robust\" says, see [docs](https://x.io/delve) <b>ok</b> www.a.b";
        let masked = prose(line);
        assert_eq!(masked.len(), line.len());
        assert!(!masked.contains("leverage") && !masked.contains("robust") && !masked.contains("delve") && !masked.contains('<'));
        assert!(masked.contains("[docs") && masked.contains("ok"));
    }

    #[test]
    fn groups_paragraphs() {
        let path = RepoPath::new("a.md");
        let doc = Markdown::parse(&path, "# Title\n\nOne `x`\ntwo.\n- item\n  more\n> quote\n\n```\ncode\n```\nlast\n");
        let paragraphs = doc.paragraphs();
        let lines: Vec<_> = paragraphs.iter().map(|p| p.lines.clone()).collect();
        assert_eq!(lines, [0..1, 2..4, 4..6, 11..12]);
        assert_eq!(paragraphs[1].text, "One     two.");
        assert_eq!(paragraphs[1].locate(8), (3, 0));
        assert_eq!(paragraphs[2].locate(3), (4, 3));
    }

    #[test]
    fn counts_words() {
        assert_eq!(words("It's a cutting-edge v2 \u{2014} 42 times."), 5);
    }
}
