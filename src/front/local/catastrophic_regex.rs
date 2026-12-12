//! A regex that can backtrack exponentially: a repeated group whose body can match the same text
//! in many ways, so a near-miss input like `aaaaaaaaaaaaaaaaaaaaaaaa!` hangs the thread.

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, Expression};

pub static RULE: Rule = Rule {
    id: "catastrophic-regex",
    summary: "`(a+)+`, `(\\w+\\s?)*`, `(.*)*`, `(\\w|\\d)+`, `(a|aa)+`: a repeated group whose body can match the same text in many ways, so a failing match takes exponential time",
    help: "remove the inner repetition (`a+` for `(a+)+`), or make the alternatives exclusive, so each character can be matched one way only",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        let pattern = match node.kind() {
            AstKind::RegExpLiteral(r) => r.regex.pattern.text.as_str().to_string(),
            AstKind::NewExpression(n) if matches!(&n.callee, Expression::Identifier(id) if id.name == "RegExp") => {
                match n.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression) {
                    Some(Expression::StringLiteral(s)) => match s.value.as_str() {
                        Some(text) => text.to_string(),
                        None => continue,
                    },
                    _ => continue,
                }
            }
            _ => continue,
        };
        if let Some(group) = ambiguous_repetition(&pattern) {
            let message =
                format!("`{group}` repeats a group that can match the same text in many ways; a failing match backtracks exponentially");
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}

/// The source of the first repeated group whose body is ambiguous, if any.
fn ambiguous_repetition(pattern: &str) -> Option<String> {
    let chars: Vec<char> = pattern.chars().collect();
    let mut parser = Parser { chars: &chars, at: 0, opaque: false };
    let alternatives = parser.alternatives();
    if parser.opaque || parser.at != chars.len() {
        return None;
    }
    find(&alternatives).map(|(start, end)| chars[start..end].iter().collect())
}

/// One set of characters an atom matches.
#[derive(Clone, Debug)]
enum Set {
    Any,
    Char(char),
    Class {
        parts: Vec<Part>,
        negated: bool,
    },
    /// A character the sample set cannot stand for (`\u{2028}`, `\p{L}`): overlaps nothing.
    Unknown,
}

#[derive(Clone, Debug)]
enum Part {
    Char(char),
    Range(char, char),
    Class(char),
}

#[derive(Debug)]
enum Atom {
    Set(Set),
    /// A group's alternatives and its source range, quantifier included.
    Group(Vec<Vec<Item>>, usize, usize),
    /// An anchor, a word boundary or a lookaround: matches no characters.
    Empty,
}

#[derive(Debug)]
struct Item {
    atom: Atom,
    min: u32,
    max: Option<u32>,
}

struct Parser<'c> {
    chars: &'c [char],
    at: usize,
    /// Backreferences make the analysis unsound, so a pattern with one is skipped.
    opaque: bool,
}

impl Parser<'_> {
    fn peek(&self) -> Option<char> {
        self.chars.get(self.at).copied()
    }

    fn eat(&mut self, c: char) -> bool {
        let found = self.peek() == Some(c);
        if found {
            self.at += 1;
        }
        found
    }

    fn alternatives(&mut self) -> Vec<Vec<Item>> {
        let mut out = vec![self.sequence()];
        while self.eat('|') {
            out.push(self.sequence());
        }
        out
    }

    fn sequence(&mut self) -> Vec<Item> {
        let mut items = Vec::new();
        while let Some(c) = self.peek() {
            if c == '|' || c == ')' {
                break;
            }
            let start = self.at;
            self.at += 1;
            let atom = match c {
                '(' => self.group(start),
                '[' => Atom::Set(self.class()),
                '\\' => self.escape(),
                '^' | '$' => Atom::Empty,
                '.' => Atom::Set(Set::Any),
                c => Atom::Set(Set::Char(c)),
            };
            let (min, max) = self.quantifier();
            let atom = match atom {
                Atom::Group(alternatives, start, _) => Atom::Group(alternatives, start, self.at),
                atom => atom,
            };
            items.push(Item { atom, min, max });
        }
        items
    }

    fn group(&mut self, start: usize) -> Atom {
        let mut zero_width = false;
        if self.eat('?') {
            match self.peek() {
                Some(':') => self.at += 1,
                Some('=' | '!') => {
                    self.at += 1;
                    zero_width = true;
                }
                Some('<') => {
                    self.at += 1;
                    if self.eat('=') || self.eat('!') {
                        zero_width = true;
                    } else {
                        while self.peek().is_some_and(|c| c != '>') {
                            self.at += 1;
                        }
                        self.at += 1;
                    }
                }
                _ => self.opaque = true,
            }
        }
        let alternatives = self.alternatives();
        if !self.eat(')') {
            self.opaque = true;
        }
        if zero_width { Atom::Empty } else { Atom::Group(alternatives, start, self.at) }
    }

    fn class(&mut self) -> Set {
        let negated = self.eat('^');
        let mut parts = Vec::new();
        let mut unknown = false;
        while let Some(c) = self.peek() {
            self.at += 1;
            let part = match c {
                ']' if unknown => return Set::Unknown,
                ']' => return Set::Class { parts, negated },
                '\\' => match self.class_escape() {
                    Some(part) => part,
                    None => {
                        unknown = true;
                        continue;
                    }
                },
                c => Part::Char(c),
            };
            if let Part::Char(low) = part
                && self.peek() == Some('-')
                && self.chars.get(self.at + 1).is_some_and(|c| *c != ']')
            {
                self.at += 1;
                let high = match self.peek() {
                    Some('\\') => {
                        self.at += 1;
                        match self.class_escape() {
                            Some(Part::Char(h)) => h,
                            _ => {
                                unknown = true;
                                continue;
                            }
                        }
                    }
                    Some(h) => {
                        self.at += 1;
                        h
                    }
                    None => break,
                };
                parts.push(Part::Range(low, high));
            } else {
                parts.push(part);
            }
        }
        self.opaque = true;
        Set::Class { parts, negated }
    }

    /// The escape after a `\` inside a class; `None` for one the samples cannot stand for.
    fn class_escape(&mut self) -> Option<Part> {
        let c = self.peek()?;
        self.at += 1;
        Some(match c {
            'd' | 'D' | 'w' | 'W' | 's' | 'S' => Part::Class(c),
            'n' => Part::Char('\n'),
            't' => Part::Char('\t'),
            'r' => Part::Char('\r'),
            'u' | 'x' | 'p' | 'P' | 'c' => {
                self.skip_code(c);
                return None;
            }
            c => Part::Char(c),
        })
    }

    fn escape(&mut self) -> Atom {
        let Some(c) = self.peek() else {
            self.opaque = true;
            return Atom::Empty;
        };
        self.at += 1;
        match c {
            'b' | 'B' => Atom::Empty,
            '1'..='9' | 'k' => {
                self.opaque = true;
                Atom::Empty
            }
            'd' | 'D' | 'w' | 'W' | 's' | 'S' => Atom::Set(Set::Class { parts: vec![Part::Class(c)], negated: false }),
            'n' => Atom::Set(Set::Char('\n')),
            't' => Atom::Set(Set::Char('\t')),
            'r' => Atom::Set(Set::Char('\r')),
            'u' | 'x' | 'p' | 'P' | 'c' => {
                self.skip_code(c);
                Atom::Set(Set::Unknown)
            }
            c => Atom::Set(Set::Char(c)),
        }
    }

    /// Skips the digits or braces of `\u{…}`, `\uXXXX`, `\xXX`, `\p{…}`, `\cX`.
    fn skip_code(&mut self, kind: char) {
        if self.eat('{') {
            while self.peek().is_some_and(|c| c != '}') {
                self.at += 1;
            }
            self.at += 1;
            return;
        }
        let digits = match kind {
            'u' => 4,
            'x' => 2,
            'c' => 1,
            _ => 0,
        };
        self.at = (self.at + digits).min(self.chars.len());
    }

    fn quantifier(&mut self) -> (u32, Option<u32>) {
        let bounds = match self.peek() {
            Some('*') => (0, None),
            Some('+') => (1, None),
            Some('?') => (0, Some(1)),
            Some('{') => match self.braces() {
                Some(bounds) => return self.lazy(bounds),
                None => return (1, Some(1)),
            },
            _ => return (1, Some(1)),
        };
        self.at += 1;
        self.lazy(bounds)
    }

    fn lazy(&mut self, bounds: (u32, Option<u32>)) -> (u32, Option<u32>) {
        self.eat('?');
        bounds
    }

    /// `{n}`, `{n,}` or `{n,m}`; a `{` that starts none of them is a literal.
    fn braces(&mut self) -> Option<(u32, Option<u32>)> {
        let rest: String = self.chars[self.at + 1..].iter().take_while(|c| **c != '}').collect();
        if self.chars.get(self.at + 1 + rest.chars().count()) != Some(&'}') {
            return None;
        }
        let (min, max) = match rest.split_once(',') {
            Some((min, "")) => (min.parse().ok()?, None),
            Some((min, max)) => (min.parse().ok()?, Some(max.parse().ok()?)),
            None => {
                let n = rest.parse().ok()?;
                (n, Some(n))
            }
        };
        self.at += rest.chars().count() + 2;
        Some((min, max))
    }
}

/// The source range of the first unbounded repetition of an ambiguous group.
fn find(alternatives: &[Vec<Item>]) -> Option<(usize, usize)> {
    for item in alternatives.iter().flatten() {
        let Atom::Group(inner, start, end) = &item.atom else { continue };
        if item.max.is_none() && ambiguous(inner) {
            return Some((*start, *end));
        }
        if let Some(found) = find(inner) {
            return Some(found);
        }
    }
    None
}

/// A body that one repetition can match in several ways: one unbounded repetition and nothing else
/// required (`a+`, `\w+\s?`), two alternatives that start with the same character, or one
/// alternative that is another repeated (`a|aa`).
fn ambiguous(alternatives: &[Vec<Item>]) -> bool {
    let nested = alternatives.iter().any(|sequence| {
        sequence.iter().enumerate().any(|(i, item)| {
            item.max.is_none() && !matches_empty_only(&item.atom) && sequence.iter().enumerate().all(|(j, other)| i == j || nullable(other))
        })
    });
    let overlapping = alternatives.iter().enumerate().any(|(i, a)| {
        alternatives[i + 1..].iter().any(|b| match (single_set(a), single_set(b)) {
            (Some(x), Some(y)) => overlap(x, y),
            _ => repeats(a, b) || repeats(b, a),
        })
    });
    nested || overlapping
}

fn nullable(item: &Item) -> bool {
    item.min == 0
        || match &item.atom {
            Atom::Empty => true,
            Atom::Set(_) => false,
            Atom::Group(alternatives, ..) => alternatives.iter().any(|s| s.iter().all(nullable)),
        }
}

fn matches_empty_only(atom: &Atom) -> bool {
    match atom {
        Atom::Empty => true,
        Atom::Set(_) => false,
        Atom::Group(alternatives, ..) => alternatives.iter().all(|s| s.iter().all(|i| matches_empty_only(&i.atom))),
    }
}

/// The set of an alternative that is one character exactly.
fn single_set(sequence: &[Item]) -> Option<&Set> {
    match sequence {
        [Item { atom: Atom::Set(set), min: 1, max: Some(1) }] => Some(set),
        _ => None,
    }
}

/// The literal text of an alternative made only of single characters.
fn literal(sequence: &[Item]) -> Option<String> {
    sequence
        .iter()
        .map(|item| match item {
            Item { atom: Atom::Set(Set::Char(c)), min: 1, max: Some(1) } => Some(*c),
            _ => None,
        })
        .collect()
}

/// Whether `long` is `short` written two or more times: `aa` and `a`.
fn repeats(short: &[Item], long: &[Item]) -> bool {
    match (literal(short), literal(long)) {
        (Some(short), Some(long)) => {
            !short.is_empty() && long.len() > short.len() && long.len() % short.len() == 0 && long == short.repeat(long.len() / short.len())
        }
        _ => false,
    }
}

/// Whether some character matches both sets, judged on printable ASCII and a few others.
fn overlap(a: &Set, b: &Set) -> bool {
    (' '..='~').chain(['\n', '\t', 'é']).any(|c| contains(a, c) && contains(b, c))
}

fn contains(set: &Set, c: char) -> bool {
    match set {
        Set::Any => c != '\n',
        Set::Char(x) => *x == c,
        Set::Unknown => false,
        Set::Class { parts, negated } => {
            let hit = parts.iter().any(|p| match p {
                Part::Char(x) => *x == c,
                Part::Range(low, high) => (*low..=*high).contains(&c),
                Part::Class(k) => class(*k, c),
            });
            hit != *negated
        }
    }
}

fn class(kind: char, c: char) -> bool {
    match kind {
        'd' => c.is_ascii_digit(),
        'D' => !c.is_ascii_digit(),
        'w' => c.is_ascii_alphanumeric() || c == '_',
        'W' => !(c.is_ascii_alphanumeric() || c == '_'),
        's' => c.is_whitespace(),
        'S' => !c.is_whitespace(),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::ambiguous_repetition;

    #[test]
    fn finds_ambiguous_repetitions_only() {
        for pattern in ["(a+)+$", "^(\\w+\\s?)*$", "(.*)*x", "(\\w|\\d)+!", "(a|aa)+b", "(?:[a-z]+)*;", "x(?:\\s*\\w+){2,}"] {
            assert!(ambiguous_repetition(pattern).is_some(), "{pattern} should be flagged");
        }
        for pattern in [
            "^\\d+$",
            "(?:\\.\\w+)*",
            "\"(?:[^\"\\\\]|\\\\.)*\"",
            "(?:\\s*,\\s*[a-z]+)*",
            "(a|b)+",
            "(\\d+)?",
            "(.|\\n)*",
            "(?:\\\\[0-9a-f]{1,6} ?|\\\\.|[\\w-]|[^\\x00-\\x7f])+",
            "^(\\w+)\\1+$",
            "[(+)]+",
            "a{2,3}",
            "x{",
        ] {
            assert!(ambiguous_repetition(pattern).is_none(), "{pattern} should pass");
        }
    }
}
