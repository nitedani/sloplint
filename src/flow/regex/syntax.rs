//! The pattern parser: JavaScript's regex syntax, Annex B's leniencies included without the `u` flag,
//! to a tree whose characters are already sets, and the defects a pattern shows on its face.

use super::charset::{self, LINE_TERMINATORS, Set};
use std::fmt;

#[derive(Clone, Copy, Debug, Default)]
pub struct Flags {
    pub ignore_case: bool,
    pub multiline: bool,
    pub dot_all: bool,
    /// `u` or `v`: the pattern reads code points, not code units.
    pub unicode: bool,
    pub sets: bool,
    pub global: bool,
    pub sticky: bool,
}

impl Flags {
    pub fn parse(text: &str) -> Option<Flags> {
        let mut flags = Flags::default();
        for c in text.chars() {
            match c {
                'i' => flags.ignore_case = true,
                'm' => flags.multiline = true,
                's' => flags.dot_all = true,
                'u' => flags.unicode = true,
                'v' => (flags.unicode, flags.sets) = (true, true),
                'g' => flags.global = true,
                'y' => flags.sticky = true,
                'd' => {}
                _ => return None,
            }
        }
        Some(flags)
    }

    /// The largest character a subject can hold.
    pub fn max(&self) -> u32 {
        if self.unicode { 0x10FFFF } else { 0xFFFF }
    }
}

#[derive(Clone, Debug)]
pub enum Node {
    /// One character of the set.
    Char(Set),
    Seq(Vec<Node>),
    Alt(Vec<Node>),
    Repeat {
        node: Box<Node>,
        min: u32,
        max: Option<u32>,
    },
    Assert(Anchor),
    Look {
        node: Box<Node>,
        ahead: bool,
        negate: bool,
    },
    BackRef,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Anchor {
    Start,
    End,
    Word,
    NotWord,
}

impl Node {
    /// Whether the node can match without consuming a character.
    pub fn nullable(&self) -> bool {
        match self {
            Node::Char(_) => false,
            Node::Seq(items) => items.iter().all(Node::nullable),
            Node::Alt(branches) => branches.iter().any(Node::nullable),
            Node::Repeat { node, min, .. } => *min == 0 || node.nullable(),
            Node::Assert(_) | Node::Look { .. } | Node::BackRef => true,
        }
    }
}

/// A part of a pattern that cannot do what it is written to do.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Defect {
    EmptyClass,
    DeadBackref { text: String, reason: DeadRef },
    SplitSurrogate { class: String },
    CombiningMark { class: String },
    DeadAnchor { text: String, anchor: char },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeadRef {
    /// The pattern has this many groups, fewer than the reference names.
    Missing(u32),
    Forward,
    Enclosing,
    OtherBranch,
}

impl fmt::Display for Defect {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Defect::EmptyClass => write!(f, "`[]` matches no character, so the branch holding it never matches"),
            Defect::DeadBackref { text, reason: DeadRef::Missing(groups) } => {
                write!(f, "`{text}` refers to a group the pattern does not have (it has {groups})")
            }
            Defect::DeadBackref { text, reason } => {
                let place = match reason {
                    DeadRef::Forward => "comes before the group it refers to",
                    DeadRef::Enclosing => "is inside the group it refers to",
                    _ => "is in another alternative than the group it refers to",
                };
                write!(f, "`{text}` {place}, so it always matches the empty string")
            }
            Defect::SplitSurrogate { class } => {
                write!(f, "`{class}` matches each half of a surrogate pair on its own: without the `u` flag a class reads code units")
            }
            Defect::CombiningMark { class } => {
                write!(f, "`{class}` matches a letter and its combining mark one at a time, never the character they make together")
            }
            Defect::DeadAnchor { text, anchor: '$' } => {
                write!(f, "`{text}`: nothing can follow the end of the input, so this branch never matches; escape the `$` as `\\$`")
            }
            Defect::DeadAnchor { text, .. } => {
                write!(
                    f,
                    "`{text}`: the start of the input cannot come after a character, so this branch never matches; escape the `^` as `\\^`"
                )
            }
        }
    }
}

pub struct Parsed {
    pub node: Node,
    pub defects: Vec<Defect>,
}

/// The pattern's tree, or `None` for a pattern the engine rejects or this parser does not read.
pub fn parse(pattern: &str, flags: Flags) -> Option<Parsed> {
    if pattern.len() > 10_000 {
        return None;
    }
    let chars: Vec<char> = pattern.chars().collect();
    let (groups, names) = count_groups(&chars);
    let mut p = Parser {
        chars,
        at: 0,
        flags,
        max: flags.max(),
        groups,
        names,
        seen: 0,
        open: Vec::new(),
        closed: vec![None; groups as usize + 1],
        path: Vec::new(),
        disjunctions: 0,
        refs: Vec::new(),
        defects: Vec::new(),
    };
    let node = p.disjunction()?;
    if p.at != p.chars.len() {
        return None;
    }
    p.check_refs();
    Some(Parsed { node, defects: p.defects })
}

/// The capturing groups of a pattern, and the names of the named ones with their numbers.
fn count_groups(chars: &[char]) -> (u32, Vec<(String, u32)>) {
    let (mut count, mut names, mut i, mut class) = (0, Vec::new(), 0, false);
    while i < chars.len() {
        match chars[i] {
            '\\' => i += 1,
            '[' => class = true,
            ']' => class = false,
            '(' if !class => {
                if chars.get(i + 1) != Some(&'?') {
                    count += 1;
                } else if chars.get(i + 2) == Some(&'<') && !matches!(chars.get(i + 3), Some('=' | '!')) {
                    count += 1;
                    let name: String = chars[i + 3..].iter().take_while(|c| **c != '>').collect();
                    names.push((name, count));
                }
            }
            _ => {}
        }
        i += 1;
    }
    (count, names)
}

struct Ref {
    group: u32,
    text: String,
    /// The group's path when it closed, if it had closed by the reference.
    closed: Option<Vec<(usize, usize)>>,
    open: bool,
    path: Vec<(usize, usize)>,
}

struct Parser {
    chars: Vec<char>,
    at: usize,
    flags: Flags,
    max: u32,
    groups: u32,
    names: Vec<(String, u32)>,
    seen: u32,
    open: Vec<u32>,
    /// Per group number, the disjunction branches it sits in, once it closes.
    closed: Vec<Option<Vec<(usize, usize)>>>,
    /// The enclosing disjunctions: `(id, branch)`.
    path: Vec<(usize, usize)>,
    disjunctions: usize,
    refs: Vec<Ref>,
    defects: Vec<Defect>,
}

/// One member of a class, as written.
enum Member {
    Set(Set),
    Char(u32),
}

impl Parser {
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

    fn next(&mut self) -> Option<char> {
        let c = self.peek()?;
        self.at += 1;
        Some(c)
    }

    fn text(&self, start: usize) -> String {
        self.chars[start..self.at].iter().collect()
    }

    fn set(&self, set: Set) -> Node {
        Node::Char(if self.flags.ignore_case { set.fold_case(self.max) } else { set })
    }

    fn literal(&self, c: u32) -> Node {
        match surrogates(c) {
            Some((high, low)) if !self.flags.unicode => Node::Seq(vec![self.set(Set::char(high)), self.set(Set::char(low))]),
            _ => self.set(Set::char(c)),
        }
    }

    fn disjunction(&mut self) -> Option<Node> {
        let id = self.disjunctions;
        self.disjunctions += 1;
        let mut branches = Vec::new();
        loop {
            self.path.push((id, branches.len()));
            let branch = self.sequence();
            self.path.pop();
            branches.push(branch?);
            if !self.eat('|') {
                break;
            }
        }
        Some(if branches.len() == 1 { branches.pop()? } else { Node::Alt(branches) })
    }

    fn sequence(&mut self) -> Option<Node> {
        let mut items: Vec<(Node, usize)> = Vec::new();
        while let Some(c) = self.peek() {
            if c == '|' || c == ')' {
                break;
            }
            let start = self.at;
            let atom = self.term()?;
            let atom = match self.quantifier()? {
                Some((min, max)) => {
                    if matches!(atom, Node::Assert(_)) || matches!(atom, Node::Look { ahead: false, .. }) {
                        return None;
                    }
                    Node::Repeat { node: Box::new(atom), min, max }
                }
                None => atom,
            };
            items.push((atom, start));
        }
        if !self.flags.multiline {
            self.dead_anchors(&items);
        }
        Some(if items.len() == 1 { items.pop()?.0 } else { Node::Seq(items.into_iter().map(|(node, _)| node).collect()) })
    }

    /// `$` before a character the branch requires, or `^` after one: the branch can never match.
    fn dead_anchors(&mut self, items: &[(Node, usize)]) {
        let required = |node: &Node| !node.nullable();
        let end = |i: usize| items.get(i + 1).map_or(self.at, |(_, start)| *start);
        for (i, (node, start)) in items.iter().enumerate() {
            let defect = match node {
                Node::Assert(Anchor::End) => items[i + 1..]
                    .iter()
                    .position(|(n, _)| required(n))
                    .map(|j| Defect::DeadAnchor { text: self.span(*start, end(i + 1 + j)), anchor: '$' }),
                Node::Assert(Anchor::Start) => items[..i]
                    .iter()
                    .rposition(|(n, _)| required(n))
                    .map(|j| Defect::DeadAnchor { text: self.span(items[j].1, end(i)), anchor: '^' }),
                _ => None,
            };
            if let Some(defect) = defect {
                self.defects.push(defect);
                return;
            }
        }
    }

    fn span(&self, start: usize, end: usize) -> String {
        self.chars[start..end].iter().collect()
    }

    fn term(&mut self) -> Option<Node> {
        let c = self.next()?;
        Some(match c {
            '^' => Node::Assert(Anchor::Start),
            '$' => Node::Assert(Anchor::End),
            '.' => {
                let all = Set::of([(0, self.max)]);
                Node::Char(if self.flags.dot_all { all } else { Set::of(LINE_TERMINATORS.map(|c| (c, c))).negate(self.max) })
            }
            '(' => self.group()?,
            '[' => self.class()?,
            '\\' => self.atom_escape()?,
            '*' | '+' | '?' => return None,
            '{' if self.flags.unicode || self.braces_ahead() => return None,
            ']' | '}' if self.flags.unicode => return None,
            c => self.literal(c as u32),
        })
    }

    /// Whether the `{` just read starts a valid quantifier, which has nothing to repeat here.
    fn braces_ahead(&mut self) -> bool {
        self.at -= 1;
        let found = self.braces().is_some();
        self.at += 1;
        found
    }

    /// `Some(None)` for no quantifier; `None` for a malformed one.
    fn quantifier(&mut self) -> Option<Option<(u32, Option<u32>)>> {
        let bounds = match self.peek() {
            Some('*') => (0, None),
            Some('+') => (1, None),
            Some('?') => (0, Some(1)),
            Some('{') => {
                let start = self.at;
                match self.braces() {
                    Some(bounds) => {
                        self.eat('?');
                        return Some(Some(bounds));
                    }
                    None if self.flags.unicode => return None,
                    None => {
                        self.at = start;
                        return Some(None);
                    }
                }
            }
            _ => return Some(None),
        };
        self.at += 1;
        self.eat('?');
        Some(Some(bounds))
    }

    /// `{n}`, `{n,}` or `{n,m}` at the cursor, consumed; `None`, consuming nothing, for anything else.
    fn braces(&mut self) -> Option<(u32, Option<u32>)> {
        let start = self.at;
        let found = (|| {
            if !self.eat('{') {
                return None;
            }
            let min = self.number()?;
            let max = if self.eat(',') { if self.peek() == Some('}') { None } else { Some(self.number()?) } } else { Some(min) };
            (self.eat('}') && max.is_none_or(|max| min <= max)).then_some((min, max))
        })();
        if found.is_none() {
            self.at = start;
        }
        found
    }

    fn number(&mut self) -> Option<u32> {
        let start = self.at;
        let mut n: u32 = 0;
        while let Some(d) = self.peek().and_then(|c| c.to_digit(10)) {
            n = n.saturating_mul(10).saturating_add(d);
            self.at += 1;
        }
        (self.at > start).then_some(n)
    }

    fn group(&mut self) -> Option<Node> {
        let mut capture = true;
        let mut look = None;
        if self.eat('?') {
            capture = false;
            match self.next()? {
                ':' => {}
                '=' => look = Some((true, false)),
                '!' => look = Some((true, true)),
                '<' if self.eat('=') => look = Some((false, false)),
                '<' if self.eat('!') => look = Some((false, true)),
                '<' => {
                    while self.next()? != '>' {}
                    capture = true;
                }
                _ => return None,
            }
        }
        let index = if capture {
            self.seen += 1;
            self.open.push(self.seen);
            Some(self.seen)
        } else {
            None
        };
        let body = self.disjunction()?;
        if !self.eat(')') {
            return None;
        }
        if let Some(index) = index {
            self.open.pop();
            self.closed[index as usize] = Some(self.path.clone());
        }
        Some(match look {
            Some((ahead, negate)) => Node::Look { node: Box::new(body), ahead, negate },
            None => body,
        })
    }

    fn atom_escape(&mut self) -> Option<Node> {
        let start = self.at - 1;
        let c = self.next()?;
        if let Some(set) = self.class_escape(c) {
            return Some(self.set(set));
        }
        Some(match c {
            'b' => Node::Assert(Anchor::Word),
            'B' => Node::Assert(Anchor::NotWord),
            '1'..='9' => {
                self.at -= 1;
                let group = self.number()?;
                self.reference(group, start)
            }
            'k' if self.flags.unicode || !self.names.is_empty() => {
                if !self.eat('<') {
                    return None;
                }
                let mut name = String::new();
                loop {
                    match self.next()? {
                        '>' => break,
                        c => name.push(c),
                    }
                }
                let group = self.names.iter().find(|(n, _)| *n == name).map_or(0, |(_, g)| *g);
                self.reference(group, start)
            }
            c => {
                let c = self.char_escape(c)?;
                self.literal(c)
            }
        })
    }

    fn reference(&mut self, group: u32, start: usize) -> Node {
        let closed = self.closed.get(group as usize).cloned().flatten();
        let open = self.open.contains(&group);
        self.refs.push(Ref { group, text: self.text(start), closed, open, path: self.path.clone() });
        Node::BackRef
    }

    fn check_refs(&mut self) {
        for r in &self.refs {
            let reason = if r.group == 0 || r.group > self.groups {
                Some(DeadRef::Missing(self.groups))
            } else if r.open {
                Some(DeadRef::Enclosing)
            } else if let Some(group) = &r.closed {
                let split = group.iter().zip(&r.path).take_while(|(a, b)| a.0 == b.0).any(|(a, b)| a.1 != b.1);
                split.then_some(DeadRef::OtherBranch)
            } else {
                Some(DeadRef::Forward)
            };
            if let Some(reason) = reason {
                self.defects.push(Defect::DeadBackref { text: r.text.clone(), reason });
            }
        }
    }

    /// `\d`, `\w`, `\s`, their negations and `\p{…}`.
    fn class_escape(&mut self, c: char) -> Option<Set> {
        let max = self.max;
        Some(match c {
            'd' => charset::digit(),
            'D' => charset::digit().negate(max),
            'w' => charset::word(),
            'W' => charset::word().negate(max),
            's' => charset::space(),
            'S' => charset::space().negate(max),
            'p' | 'P' if self.flags.unicode && self.peek() == Some('{') => {
                self.at += 1;
                let name: String = self.chars[self.at..].iter().take_while(|c| **c != '}').collect();
                self.at += name.chars().count() + 1;
                let set = charset::property(&name, max).unwrap_or_default();
                if c == 'P' { set.negate(max) } else { set }
            }
            _ => return None,
        })
    }

    /// The character an escape that stands for one character writes, `c` read after the backslash.
    fn char_escape(&mut self, c: char) -> Option<u32> {
        let hex = |p: &mut Parser, n: usize| -> Option<u32> {
            let digits: String = p.chars.get(p.at..p.at + n)?.iter().collect();
            let value = u32::from_str_radix(&digits, 16).ok().filter(|_| digits.chars().all(|d| d.is_ascii_hexdigit()))?;
            p.at += n;
            Some(value)
        };
        Some(match c {
            'n' => 0x0A,
            'r' => 0x0D,
            't' => 0x09,
            'v' => 0x0B,
            'f' => 0x0C,
            '0' if !self.peek().is_some_and(|d| d.is_ascii_digit()) => 0,
            '0'..='7' if !self.flags.unicode => {
                let mut value = c.to_digit(8)?;
                while value < 32
                    && let Some(d) = self.peek().and_then(|d| d.to_digit(8))
                {
                    value = value * 8 + d;
                    self.at += 1;
                }
                value
            }
            'c' => match self.peek() {
                Some(l) if l.is_ascii_alphabetic() => {
                    self.at += 1;
                    l as u32 % 32
                }
                _ if self.flags.unicode => return None,
                _ => {
                    self.at -= 1;
                    '\\' as u32
                }
            },
            'x' => match hex(self, 2) {
                Some(value) => value,
                None if self.flags.unicode => return None,
                None => 'x' as u32,
            },
            'u' => {
                if self.flags.unicode && self.eat('{') {
                    let digits: String = self.chars[self.at..].iter().take_while(|c| **c != '}').collect();
                    self.at += digits.chars().count() + 1;
                    return u32::from_str_radix(&digits, 16).ok().filter(|v| *v <= 0x10FFFF);
                }
                match hex(self, 4) {
                    Some(high @ 0xD800..=0xDBFF) if self.flags.unicode && self.chars.get(self.at..self.at + 2) == Some(&['\\', 'u']) => {
                        let back = self.at;
                        self.at += 2;
                        match hex(self, 4) {
                            Some(low @ 0xDC00..=0xDFFF) => 0x10000 + ((high - 0xD800) << 10) + (low - 0xDC00),
                            _ => {
                                self.at = back;
                                high
                            }
                        }
                    }
                    Some(value) => value,
                    None if self.flags.unicode => return None,
                    None => 'u' as u32,
                }
            }
            c => c as u32,
        })
    }

    fn class(&mut self) -> Option<Node> {
        let start = self.at - 1;
        let negated = self.eat('^');
        let mut members: Vec<Member> = Vec::new();
        loop {
            let c = self.next()?;
            if c == ']' {
                break;
            }
            if self.flags.sets && (c == '[' || (c == '&' || c == '-') && self.peek() == Some(c)) {
                return None;
            }
            let low = self.class_atom(c)?;
            if self.peek() == Some('-') && self.chars.get(self.at + 1).is_some_and(|c| *c != ']') {
                self.at += 1;
                let c = self.next()?;
                let high = self.class_atom(c)?;
                match (low, high) {
                    (Member::Char(low), Member::Char(high)) if low <= high => members.push(Member::Set(Set::of([(low, high)]))),
                    (Member::Char(_), Member::Char(_)) => return None,
                    _ if self.flags.unicode => return None,
                    (low, high) => members.extend([low, Member::Char('-' as u32), high]),
                }
            } else {
                members.push(low);
            }
        }
        let text = self.text(start);
        let mut set = Set::default();
        let mut split = false;
        let mut combining = false;
        let mut previous: Option<u32> = None;
        for member in &members {
            match member {
                Member::Set(s) => {
                    set = set.union(s);
                    previous = None;
                }
                &Member::Char(c) => {
                    let units = surrogates(c).filter(|_| !self.flags.unicode);
                    split |= units.is_some() || previous.is_some_and(|p| (0xD800..=0xDBFF).contains(&p) && (0xDC00..=0xDFFF).contains(&c));
                    combining |= is_combining(c) && previous.is_some_and(|p| !is_combining(p));
                    match units {
                        Some((high, low)) => set = set.union(&Set::of([(high, high), (low, low)])),
                        None => set = set.union(&Set::char(c)),
                    }
                    previous = Some(c);
                }
            }
        }
        if split {
            self.defects.push(Defect::SplitSurrogate { class: text.clone() });
        }
        if combining {
            self.defects.push(Defect::CombiningMark { class: text });
        }
        if members.is_empty() && !negated {
            self.defects.push(Defect::EmptyClass);
        }
        let set = if self.flags.ignore_case { set.fold_case(self.max) } else { set };
        Some(Node::Char(if negated { set.negate(self.max) } else { set }))
    }

    fn class_atom(&mut self, c: char) -> Option<Member> {
        if c != '\\' {
            return Some(Member::Char(c as u32));
        }
        let c = self.next()?;
        if let Some(set) = self.class_escape(c) {
            return Some(Member::Set(set));
        }
        Some(Member::Char(match c {
            'b' => 0x08,
            '-' => '-' as u32,
            c => self.char_escape(c)?,
        }))
    }
}

/// The UTF-16 halves of an astral code point.
fn surrogates(c: u32) -> Option<(u32, u32)> {
    (c > 0xFFFF).then(|| (0xD800 + ((c - 0x10000) >> 10), 0xDC00 + ((c - 0x10000) & 0x3FF)))
}

/// A mark, joiner or selector that combines with the character before it into one.
fn is_combining(c: u32) -> bool {
    matches!(c, 0x0300..=0x036F | 0x1AB0..=0x1AFF | 0x1DC0..=0x1DFF | 0x200D | 0x20D0..=0x20FF | 0xFE0F | 0xFE20..=0xFE2F | 0x1F3FB..=0x1F3FF)
}
