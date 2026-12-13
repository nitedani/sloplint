//! What a rule reports, and the identity that baselines, suppressions and subtraction rely on.

use crate::model::RepoPath;
use crate::rules::{RULES, Rule};
use std::fmt;

/// A registered rule. Ordered and compared by its id.
#[derive(Clone, Copy)]
pub struct RuleId(&'static Rule);

impl RuleId {
    pub fn of(rule: &'static Rule) -> Self {
        debug_assert!(RULES.iter().any(|r| std::ptr::eq(*r, rule)), "{} is not in RULES", rule.id);
        Self(rule)
    }

    pub fn parse(id: &str) -> Option<Self> {
        RULES.iter().find(|r| r.id == id).map(|r| Self(r))
    }

    pub fn name(self) -> &'static str {
        self.0.id
    }

    pub fn rule(self) -> &'static Rule {
        self.0
    }
}

impl PartialEq for RuleId {
    fn eq(&self, other: &Self) -> bool {
        self.name() == other.name()
    }
}

impl Eq for RuleId {}

impl PartialOrd for RuleId {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for RuleId {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.name().cmp(other.name())
    }
}

impl fmt::Debug for RuleId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

impl fmt::Display for RuleId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// How a head finding relates to the base in diff mode. A full scan reports everything as new.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Status {
    New,
    Worsened,
    Inherited,
    /// A base finding the change hid without changing what the code does.
    Masked,
    /// A base finding whose measure the change moved into helpers only its unit uses.
    Relocated,
}

impl Status {
    pub fn as_str(self) -> &'static str {
        match self {
            Status::New => "new",
            Status::Worsened => "worsened",
            Status::Inherited => "inherited",
            Status::Masked => "masked",
            Status::Relocated => "relocated",
        }
    }
}

/// Byte offsets into the file, plus the 1-based line and column of `start` for display.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Default)]
pub struct Span {
    pub start: u32,
    pub end: u32,
    pub line: u32,
    pub column: u32,
}

impl Span {
    pub fn contains(self, other: Span) -> bool {
        self.start <= other.start && other.end <= self.end
    }
}

/// A location that proves a finding: another cycle member, an importer at base, a clone member.
#[derive(Clone, Debug)]
pub struct Witness {
    pub path: RepoPath,
    pub span: Span,
    pub note: String,
}

/// One step of the path a flow finding proves, in source order of execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceStep {
    pub path: RepoPath,
    pub span: Span,
    pub note: String,
}

#[derive(Clone, Debug)]
pub struct Finding {
    pub rule: RuleId,
    pub path: RepoPath,
    pub span: Span,
    /// The chain of enclosing named declarations, `<module>` at top level.
    pub anchor: String,
    /// Hash of the subject the rule names: normalized code (no positions, local names numbered), a
    /// piece of text, or the path of a file the finding is about as a whole. Several findings of
    /// one rule may share a subject.
    pub content: u64,
    /// How bad the finding is when more is meaningful; 1 otherwise.
    pub measure: u32,
    pub message: String,
    pub witness: Vec<Witness>,
    /// The path a flow finding proves; empty for every other finding.
    pub trace: Vec<TraceStep>,
    pub evidence: Evidence,
}

/// Step indices refer to execution order within their own path.
#[derive(Clone, Debug, Default)]
pub struct Evidence {
    pub input: Option<String>,
    pub changes: Changes,
    pub safe: Option<Box<SafeCase>>,
    pub reason: Option<String>,
}

pub type Changes = std::collections::BTreeMap<usize, std::collections::BTreeMap<String, serde_json::Value>>;

#[derive(Clone, Debug, Default)]
pub struct SafeCase {
    pub input: Option<String>,
    pub steps: Vec<TraceStep>,
    pub changes: Changes,
}

impl Finding {
    /// A finding whose subject is a piece of text, such as a specifier or a directive.
    pub fn new(rule: &'static Rule, path: &RepoPath, span: Span, anchor: &str, subject: &str, message: String) -> Self {
        Finding {
            rule: RuleId::of(rule),
            path: path.clone(),
            span,
            anchor: anchor.to_string(),
            content: xxhash_rust::xxh3::xxh3_64(subject.as_bytes()),
            measure: 1,
            message,
            witness: Vec::new(),
            evidence: Default::default(),
            trace: Vec::new(),
        }
    }

    /// A finding about a whole file, anchored at its first byte.
    pub fn at_file(rule: &'static Rule, path: &RepoPath, message: String) -> Self {
        let span = Span { start: 0, end: 0, line: 1, column: 1 };
        Finding::new(rule, path, span, MODULE_ANCHOR, path.as_str(), message)
    }

    /// The content, or `None` for a finding about its whole file, whose content is its path's hash.
    pub fn subject(&self) -> Option<u64> {
        (self.content != xxhash_rust::xxh3::xxh3_64(self.path.as_str().as_bytes())).then_some(self.content)
    }

    pub fn key(&self) -> Key {
        Key(format!("{}:{}#{}:{:016x}", self.rule, self.path, self.anchor, self.content))
    }
}

pub const MODULE_ANCHOR: &str = "<module>";

/// `rule:path#anchor:content`. Holds no line number, so unrelated edits never re-key a finding.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Key(String);

impl Key {
    pub fn as_str(&self) -> &str {
        &self.0
    }
}
