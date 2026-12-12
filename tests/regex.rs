//! `catastrophic-regex`'s witnesses, run for real: every input the rule prints goes through a
//! backtracking matcher written here from ECMA-262's `RepeatMatcher`, independent of the rule's
//! automaton, which must fail to match it and take steps that grow faster than its length.

mod support;

use support::{json, write};
use tempfile::tempdir;

/// Patterns with an exponential attack: two ways to read one pump, and a suffix that fails.
const EXPONENTIAL: &[&str] = &[
    r"^(a+)+$",
    r"^(\w+\s?)*$",
    r"(a|aa)+b",
    r"^(\d|\w)+$",
    r"(.*)*x",
    r"^(a|a)*$",
    r"(x+x+)+y",
    r"^([a-z0-9]+)*@",
    r"(\d+)*\.",
    r"^(([a-z])+.)+[A-Z]([a-z])+$",
    r"^(?:[a-z]+|\w+)*;",
    r"^([a-zA-Z0-9])(([\-.]|[_]+)?([a-zA-Z0-9]+))*(@){1}[a-z0-9]+[.]{1}(([a-z]{2,3})|([a-z]{2,3}[.]{1}[a-z]{2,3}))$",
];

/// Patterns with a cubic or worse attack on a parameter's text.
const POLYNOMIAL: &[&str] = &[r"^a*a*a*$", r"^\d*\d*\d*!", r"^\w*[a-z]*\d*\w*$", r"^-?\d*\.?\d*\d*\d$"];

/// Patterns a failing match runs through in linear time, or quadratic, which waits for text known
/// to be external.
const SILENT: &[&str] = &[
    r"^\d+\d+$",
    r"^\w*\d+$",
    r"^\d+$",
    r"^(?:\/[a-z]+)*$",
    r#""(?:[^"\\]|\\.)*""#,
    r"^\w+(?:\s*,\s*\w+)*$",
    r"(a|b)+",
    r"(\d+)?",
    r"(.|\n)*",
    r"^(ab)?c*$",
    r"^(\w+)\1+$",
    r"[(+)]+",
    r"a{2,3}",
];

/// An early match ends the search before any backtracking: no suffix makes these fail.
const EARLY_MATCH: &[&str] = &[r"(a+)+", r"^(a+)+", r"x(?:\s*\w+){2,}", r"(\w+\s?)*", r"(a|aa)+"];

/// Each pattern's finding message, or `None`, when the pattern is applied to a parameter.
fn reported(patterns: &[&str]) -> Vec<Option<String>> {
    let dir = tempdir().unwrap();
    let mut source = String::new();
    for (i, p) in patterns.iter().enumerate() {
        source.push_str(&format!("const R{i} = /{p}/\n"));
    }
    let tests: Vec<String> = (0..patterns.len()).map(|i| format!("R{i}.test(text)")).collect();
    source.push_str(&format!("export function run(text: string) {{\n  return [{}]\n}}\n", tests.join(", ")));
    write(dir.path(), "patterns.ts", &source);
    let (_, report) = json(dir.path(), &["--only", "catastrophic-regex", "--fail-on", "none"]);
    let mut out = vec![None; patterns.len()];
    for f in report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == "catastrophic-regex") {
        let line = f["span"]["line"].as_u64().unwrap() as usize;
        out[line - 1] = Some(f["message"].as_str().unwrap().to_string());
    }
    out
}

/// The attack input of a message, from its JavaScript expression `'p' + 'w'.repeat(n) + 's'`.
fn witness(message: &str) -> Witness {
    let expression = message.split('`').nth(3).unwrap_or_else(|| panic!("no witness in {message}"));
    let chars: Vec<char> = expression.chars().collect();
    let mut parts: Vec<(Vec<u32>, Option<usize>)> = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        assert_eq!(chars[i], '\'', "{expression}");
        i += 1;
        let mut text = Vec::new();
        while chars[i] != '\'' {
            if chars[i] == '\\' {
                i += 1;
                let c = match chars[i] {
                    'n' => 10,
                    't' => 9,
                    'r' => 13,
                    'u' if chars[i + 1] == '{' => {
                        let end = chars[i..].iter().position(|c| *c == '}').unwrap() + i;
                        let hex: String = chars[i + 2..end].iter().collect();
                        i = end;
                        u32::from_str_radix(&hex, 16).unwrap()
                    }
                    'u' => {
                        let hex: String = chars[i + 1..i + 5].iter().collect();
                        i += 4;
                        u32::from_str_radix(&hex, 16).unwrap()
                    }
                    c => c as u32,
                };
                text.push(c);
            } else {
                text.push(chars[i] as u32);
            }
            i += 1;
        }
        i += 1;
        let mut repeats = None;
        if chars[i..].starts_with(&['.', 'r', 'e', 'p', 'e', 'a', 't', '(']) {
            let rest: String = chars[i + 8..].iter().collect();
            let digits: String = rest.chars().take_while(char::is_ascii_digit).collect();
            i += 8 + digits.len() + 1;
            repeats = Some(digits.parse().unwrap());
        }
        parts.push((text, repeats));
        if chars[i..].starts_with(&[' ', '+', ' ']) {
            i += 3;
        }
    }
    let pump = parts.iter().position(|(_, r)| r.is_some()).expect("a pumped part");
    Witness {
        prefix: parts[..pump].iter().flat_map(|(t, _)| t.clone()).collect(),
        pump: parts[pump].0.clone(),
        repeats: parts[pump].1.unwrap(),
        suffix: parts[pump + 1..].iter().flat_map(|(t, _)| t.clone()).collect(),
    }
}

struct Witness {
    prefix: Vec<u32>,
    pump: Vec<u32>,
    repeats: usize,
    suffix: Vec<u32>,
}

impl Witness {
    fn input(&self, repeats: usize) -> Vec<u32> {
        [self.prefix.clone(), self.pump.repeat(repeats), self.suffix.clone()].concat()
    }
}

/// Steps a measuring run may take before the test gives up on it.
const LIMIT: u64 = 200_000_000;

/// Runs the witness through the matcher at `repeats`: whether it matched, and the steps taken.
fn run(pattern: &str, w: &Witness, repeats: usize, limit: u64) -> (bool, u64) {
    let pattern = matcher::parse(pattern);
    matcher::search(&pattern, &w.input(repeats), limit)
}

/// The witness fails to match, its steps grow faster than its length (two more pumps, or twice as
/// many), and the printed repeat count takes over a million steps.
fn assert_attack(pattern: &str, message: &str, exponential: bool) {
    let w = witness(message);
    let (small, large) = if exponential {
        let small = 8usize.div_ceil(w.pump.len());
        (small, small + 2)
    } else {
        (32, 64)
    };
    let (matched_small, steps_small) = run(pattern, &w, small, LIMIT);
    let (matched_large, steps_large) = run(pattern, &w, large, LIMIT);
    assert!(steps_large < LIMIT, "{pattern}: {large} repeats ran past {LIMIT} steps");
    assert!(!matched_small && !matched_large, "{pattern}: the witness of `{message}` matches");
    let ratio = steps_large as f64 / steps_small as f64;
    assert!(
        ratio >= 3.0,
        "{pattern}: steps grew {ratio:.2}× from {small} to {large} repeats ({steps_small} to {steps_large}), not superlinearly: {message}"
    );
    let (matched, steps) = run(pattern, &w, w.repeats, 1_000_000);
    assert!(!matched && steps >= 1_000_000, "{pattern}: {} repeats took {steps} steps: {message}", w.repeats);
}

#[test]
fn every_witness_fails_to_match_and_blows_up() {
    for (pattern, message) in EXPONENTIAL.iter().zip(reported(EXPONENTIAL)) {
        let message = message.unwrap_or_else(|| panic!("{pattern} is not reported"));
        assert!(message.contains("exponentially"), "{pattern}: {message}");
        assert_attack(pattern, &message, true);
    }
    for (pattern, message) in POLYNOMIAL.iter().zip(reported(POLYNOMIAL)) {
        let message = message.unwrap_or_else(|| panic!("{pattern} is not reported"));
        assert!(message.contains("O(n"), "{pattern}: {message}");
        assert_attack(pattern, &message, false);
    }
}

#[test]
fn linear_and_quadratic_patterns_are_silent() {
    for (pattern, message) in SILENT.iter().zip(reported(SILENT)) {
        assert_eq!(message, None, "{pattern}");
    }
}

/// A pump with no suffix that fails is no attack: the matcher stops at its first match.
#[test]
fn an_early_match_is_not_an_attack() {
    for (pattern, message) in EARLY_MATCH.iter().zip(reported(EARLY_MATCH)) {
        if let Some(message) = &message {
            let (matched, steps) = run(pattern, &witness(message), witness(message).repeats, 1_000_000);
            panic!("{pattern} is reported, but its witness matched: {matched}, in {steps} steps: {message}");
        }
    }
    // The same pumps anchored at the end do fail, so their witnesses carry the suffix that makes them.
    for pattern in [r"^(a+)+$", r"^(\w+\s?)*$", r"x(?:\s*\w+){2,}$"] {
        let message = reported(&[pattern]).remove(0).unwrap_or_else(|| panic!("{pattern} is not reported"));
        assert!(!witness(&message).suffix.is_empty(), "{pattern}: {message}");
        assert_attack(pattern, &message, true);
    }
}

/// Polynomial backtracking is only reported on a parameter's text, never on a constant.
#[test]
fn a_constant_subject_is_safe() {
    let dir = tempdir().unwrap();
    let source = "const NUMBERS = /^\\d*\\d*\\d+$/\n\nexport const fixed = () => NUMBERS.test('12345')\n\nexport function read(text: string) {\n  return '12345'.match(NUMBERS)\n}\n";
    write(dir.path(), "constant.ts", source);
    let (_, report) = json(dir.path(), &["--only", "catastrophic-regex", "--fail-on", "none"]);
    assert_eq!(report["findings"].as_array().unwrap().len(), 0, "{report}");
    write(dir.path(), "constant.ts", &source.replace("'12345'.match", "text.trim().match"));
    let (_, report) = json(dir.path(), &["--only", "catastrophic-regex", "--fail-on", "none"]);
    let findings = report["findings"].as_array().unwrap();
    assert_eq!(findings.len(), 1, "{report}");
    assert!(findings[0]["message"].as_str().unwrap().contains("O(n³)"), "{report}");
}

/// A backtracking matcher of the JavaScript regex subset the tests use, counting one step per node
/// it tries, searching from every start position as `RegExp.prototype.test` does.
mod matcher {
    const MAX: u32 = 0xFFFF;
    const TERMINATORS: [u32; 4] = [10, 13, 0x2028, 0x2029];

    pub enum Node {
        Set(Vec<(u32, u32)>, bool),
        Seq(Vec<Node>),
        Alt(Vec<Node>),
        Repeat { node: Box<Node>, min: u32, max: Option<u32>, greedy: bool },
        Start,
        End,
        Boundary(bool),
        Look { node: Box<Node>, negate: bool },
    }

    pub fn parse(pattern: &str) -> Node {
        let mut p = Parser { chars: pattern.chars().collect(), at: 0 };
        let node = p.alternation();
        assert_eq!(p.at, p.chars.len(), "unparsed tail in {pattern}");
        node
    }

    struct Parser {
        chars: Vec<char>,
        at: usize,
    }

    impl Parser {
        fn peek(&self) -> Option<char> {
            self.chars.get(self.at).copied()
        }

        fn eat(&mut self, c: char) -> bool {
            let found = self.peek() == Some(c);
            self.at += usize::from(found);
            found
        }

        fn next(&mut self) -> char {
            self.at += 1;
            self.chars[self.at - 1]
        }

        fn alternation(&mut self) -> Node {
            let mut branches = vec![self.sequence()];
            while self.eat('|') {
                branches.push(self.sequence());
            }
            if branches.len() == 1 { branches.pop().unwrap() } else { Node::Alt(branches) }
        }

        fn sequence(&mut self) -> Node {
            let mut items = Vec::new();
            while let Some(c) = self.peek() {
                if c == '|' || c == ')' {
                    break;
                }
                let atom = self.atom();
                items.push(self.quantified(atom));
            }
            Node::Seq(items)
        }

        fn quantified(&mut self, atom: Node) -> Node {
            let (min, max) = match self.peek() {
                Some('*') => (0, None),
                Some('+') => (1, None),
                Some('?') => (0, Some(1)),
                Some('{') => {
                    let body: String = self.chars[self.at + 1..].iter().take_while(|c| **c != '}').collect();
                    self.at += body.len() + 1;
                    match body.split_once(',') {
                        Some((min, "")) => (min.parse().unwrap(), None),
                        Some((min, max)) => (min.parse().unwrap(), Some(max.parse().unwrap())),
                        None => (body.parse().unwrap(), Some(body.parse().unwrap())),
                    }
                }
                _ => return atom,
            };
            self.at += 1;
            let greedy = !self.eat('?');
            Node::Repeat { node: Box::new(atom), min, max, greedy }
        }

        fn atom(&mut self) -> Node {
            match self.next() {
                '(' => {
                    let node = if self.eat('?') {
                        match self.next() {
                            ':' => self.alternation(),
                            '=' => Node::Look { node: Box::new(self.alternation()), negate: false },
                            '!' => Node::Look { node: Box::new(self.alternation()), negate: true },
                            c => panic!("unsupported group (?{c}"),
                        }
                    } else {
                        self.alternation()
                    };
                    assert!(self.eat(')'));
                    node
                }
                '[' => {
                    let negated = self.eat('^');
                    let mut ranges = Vec::new();
                    while !self.eat(']') {
                        let low = self.class_char(&mut ranges);
                        if let Some(low) = low {
                            if self.peek() == Some('-') && self.chars.get(self.at + 1) != Some(&']') {
                                self.at += 1;
                                let high = self.class_char(&mut ranges).expect("a range ends in a character");
                                ranges.push((low, high));
                            } else {
                                ranges.push((low, low));
                            }
                        }
                    }
                    Node::Set(ranges, negated)
                }
                '.' => Node::Set(TERMINATORS.iter().map(|c| (*c, *c)).collect(), true),
                '^' => Node::Start,
                '$' => Node::End,
                '\\' => match self.next() {
                    'b' => Node::Boundary(true),
                    'B' => Node::Boundary(false),
                    c => match class(c) {
                        Some((ranges, negated)) => Node::Set(ranges, negated),
                        None => Node::Set(vec![(escaped(c), escaped(c))], false),
                    },
                },
                c => Node::Set(vec![(c as u32, c as u32)], false),
            }
        }

        /// One class member: its character, or `None` after adding an escape's ranges.
        fn class_char(&mut self, ranges: &mut Vec<(u32, u32)>) -> Option<u32> {
            let c = self.next();
            if c != '\\' {
                return Some(c as u32);
            }
            let c = self.next();
            match class(c) {
                Some((set, false)) => {
                    ranges.extend(set);
                    None
                }
                Some((set, true)) => {
                    let mut next = 0;
                    for (low, high) in set {
                        ranges.push((next, low - 1));
                        next = high + 1;
                    }
                    ranges.push((next, MAX));
                    None
                }
                None => Some(escaped(c)),
            }
        }
    }

    fn escaped(c: char) -> u32 {
        match c {
            'n' => 10,
            't' => 9,
            'r' => 13,
            c => c as u32,
        }
    }

    fn class(c: char) -> Option<(Vec<(u32, u32)>, bool)> {
        let digit = vec![(48, 57)];
        let word = vec![(48, 57), (65, 90), (95, 95), (97, 122)];
        let space = vec![
            (9, 13),
            (32, 32),
            (160, 160),
            (0x1680, 0x1680),
            (0x2000, 0x200A),
            (0x2028, 0x2029),
            (0x202F, 0x202F),
            (0x205F, 0x205F),
            (0x3000, 0x3000),
            (0xFEFF, 0xFEFF),
        ];
        Some(match c {
            'd' => (digit, false),
            'D' => (digit, true),
            'w' => (word, false),
            'W' => (word, true),
            's' => (space, false),
            'S' => (space, true),
            _ => return None,
        })
    }

    struct Run<'s> {
        s: &'s [u32],
        steps: u64,
        limit: u64,
    }

    type Next<'k, 's> = &'k mut dyn FnMut(&mut Run<'s>, usize) -> bool;

    impl<'s> Run<'s> {
        fn word(&self, i: Option<usize>) -> bool {
            i.and_then(|i| self.s.get(i)).is_some_and(|c| matches!(c, 48..=57 | 65..=90 | 95 | 97..=122))
        }

        fn node(&mut self, node: &Node, i: usize, k: Next<'_, 's>) -> bool {
            if self.steps >= self.limit {
                return false;
            }
            self.steps += 1;
            match node {
                Node::Set(ranges, negated) => {
                    i < self.s.len() && ranges.iter().any(|(lo, hi)| (*lo..=*hi).contains(&self.s[i])) != *negated && k(self, i + 1)
                }
                Node::Seq(items) => self.sequence(items, i, k),
                Node::Alt(branches) => branches.iter().any(|b| self.node(b, i, k)),
                Node::Repeat { node, min, max, greedy } => self.repeat(node, *min, *max, *greedy, i, k),
                Node::Start => i == 0 && k(self, i),
                Node::End => i == self.s.len() && k(self, i),
                Node::Boundary(at) => (self.word(i.checked_sub(1)) != self.word(Some(i))) == *at && k(self, i),
                Node::Look { node, negate } => {
                    let found = self.node(node, i, &mut |_, _| true);
                    found != *negate && k(self, i)
                }
            }
        }

        fn sequence(&mut self, items: &[Node], i: usize, k: Next<'_, 's>) -> bool {
            match items.split_first() {
                None => k(self, i),
                Some((first, rest)) => self.node(first, i, &mut |r, j| r.sequence(rest, j, k)),
            }
        }

        /// ECMA-262 `RepeatMatcher`: an iteration past the minimum that consumes nothing fails.
        fn repeat(&mut self, node: &Node, min: u32, max: Option<u32>, greedy: bool, i: usize, k: Next<'_, 's>) -> bool {
            if max == Some(0) {
                return k(self, i);
            }
            let (next_min, next_max) = (min.saturating_sub(1), max.map(|m| m - 1));
            if min > 0 {
                return self.node(node, i, &mut |r, j| r.repeat(node, next_min, next_max, greedy, j, k));
            }
            if greedy {
                self.node(node, i, &mut |r, j| j != i && r.repeat(node, 0, next_max, greedy, j, k)) || k(self, i)
            } else {
                k(self, i) || self.node(node, i, &mut |r, j| j != i && r.repeat(node, 0, next_max, greedy, j, k))
            }
        }
    }

    /// Whether `pattern` matches `s` at some position, and the steps the search took, stopping at
    /// `limit` steps.
    pub fn search(pattern: &Node, s: &[u32], limit: u64) -> (bool, u64) {
        let mut run = Run { s, steps: 0, limit };
        for start in 0..=s.len() {
            if run.node(pattern, start, &mut |_, _| true) {
                return (true, run.steps);
            }
            if run.steps >= limit {
                break;
            }
        }
        (false, run.steps)
    }
}
