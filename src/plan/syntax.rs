//! Byte ranges within a declaration or list already identified by the front end.

use crate::finding::Span;
use std::ops::Range;

#[derive(Clone, Copy, Debug)]
pub(super) struct Token<'a> {
    pub text: &'a str,
    pub start: usize,
    pub end: usize,
}

pub(super) fn tokens(text: &str, r: Range<usize>) -> Vec<Token<'_>> {
    let mut at = r.start;
    let mut out = Vec::new();
    while at < r.end {
        let start = at;
        let s = &text[start..r.end];
        let c = s.chars().next().unwrap();
        at += c.len_utf8();
        if c.is_whitespace() || c == '\u{feff}' {
            continue;
        }
        if s.starts_with("//") || s.starts_with("#!") {
            at = start + s.find('\n').unwrap_or(s.len());
            continue;
        }
        if let Some(comment) = s.strip_prefix("/*") {
            at = comment.find("*/").map_or(r.end, |n| start + n + 4);
            continue;
        }
        if matches!(c, '\'' | '"' | '\x60') {
            let mut escaped = false;
            for x in s[1..].chars() {
                at += x.len_utf8();
                if !escaped && x == c {
                    break;
                }
                escaped = !escaped && x == '\\';
            }
        } else if ident(c) {
            at = start + s.find(|x| !ident(x)).unwrap_or(s.len());
        } else if let Some(op) = ["...", "=>", "?.", "==", "??", "||", "&&"].into_iter().find(|op| s.starts_with(op)) {
            at = start + op.len();
        }
        out.push(Token { text: &text[start..at], start, end: at });
    }
    out
}

fn ident(c: char) -> bool {
    c == '_' || c == '$' || c.is_alphanumeric()
}

pub(super) fn pair(t: &[Token], open: usize) -> Option<usize> {
    let close = match t.get(open)?.text {
        "(" => ")",
        "[" => "]",
        "{" => "}",
        "<" => ">",
        _ => return None,
    };
    let mut i = open + 1;
    while let Some(x) = t.get(i) {
        if x.text == close {
            return Some(i);
        }
        if matches!(x.text, "(" | "[" | "{") || (close == ">" && x.text == "<") {
            i = pair(t, i)?;
        }
        i += 1;
    }
    None
}

pub(super) fn list(t: &[Token], open: usize) -> Option<Vec<Range<usize>>> {
    let end = pair(t, open)?;
    let mut start = open + 1;
    let mut i = start;
    let mut out = Vec::new();
    while i < end {
        match t[i].text {
            "(" | "[" | "{" | "<" => i = pair(t, i)?,
            "," => {
                out.push(start..i);
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    if start < end {
        out.push(start..end);
    }
    Some(out)
}

pub(super) fn drop_item(t: &[Token], item: Range<usize>) -> Range<usize> {
    if t[item.end].text == "," {
        t[item.start].start..t[item.end].end
    } else if t[item.start - 1].text == "," {
        t[item.start - 1].start..t[item.end - 1].end
    } else {
        t[item.start].start..t[item.end - 1].end
    }
}

pub(super) fn span(text: &str, r: Range<usize>) -> Span {
    let start = r.start;
    let prefix = &text.as_bytes()[..start.min(text.len())];
    let mut line = 1u32;
    let mut line_start = 0usize;
    for (i, &b) in prefix.iter().enumerate() {
        if b == b'\n' {
            line += 1;
            line_start = i + 1;
        }
    }
    let column = text.get(line_start..start).map_or(0, |s| s.chars().count()) + 1;
    Span { start: start as u32, end: r.end as u32, line, column: column as u32 }
}

pub(super) fn parameters(t: &[Token]) -> Option<usize> {
    let mut i = 0;
    while let Some(tok) = t.get(i) {
        match tok.text {
            "(" => return Some(i),
            "<" => i = pair(t, i)?,
            "{" | "[" => return None,
            _ => {}
        }
        i += 1;
    }
    None
}
