//! The facts every stage after the parser reads. No parser type and no rule verdict appears here.

use crate::finding::Span;
use std::fmt;

/// A `/`-separated path relative to the git toplevel, or to the scan root outside git.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct RepoPath(String);

impl RepoPath {
    pub fn new(path: impl Into<String>) -> Self {
        Self(path.into())
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }

    pub fn file_name(&self) -> &str {
        self.0.rsplit_once('/').map_or(&self.0, |(_, name)| name)
    }

    /// Whether this path lies under `dir` (`""` is the root and contains everything).
    pub fn is_under(&self, dir: &str) -> bool {
        dir.is_empty() || self.0.strip_prefix(dir).is_some_and(|rest| rest.starts_with('/'))
    }
}

impl fmt::Display for RepoPath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FileKind {
    Source,
    Test,
    Story,
    Config,
    /// `.d.ts`, `.d.mts`, `.d.cts`.
    Declaration,
    /// Parsed and linked, but no rule reports inside it.
    Generated,
}

/// A module specifier written as a string literal: `import`, `export … from`, `import()`, `require()`.
#[derive(Clone, Debug)]
pub struct Import {
    pub specifier: String,
    /// The specifier's string literal.
    pub span: Span,
    pub anchor: String,
}

/// Where an import leads.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Resolution {
    /// A TypeScript or JavaScript file in the snapshot.
    File(RepoPath),
    /// Any other file in the snapshot: JSON, CSS, an image.
    Asset,
    /// A package from outside the repository, by name.
    External(String),
    /// `node:fs`, `path`.
    Builtin,
    /// A relative, absolute or alias specifier that reaches nothing.
    Unresolved,
}

/// A `sloplint-ignore` directive as written; the core decides whether it is valid.
#[derive(Clone, Debug)]
pub struct Suppression {
    pub span: Span,
    pub rules: Vec<String>,
    /// `None` when the directive gives no reason of at least two words.
    pub reason: Option<String>,
    /// The statement or declaration the directive attaches to.
    pub covers: Span,
    pub anchor: String,
    pub text: String,
}

#[derive(Clone, Debug)]
pub struct FileFacts {
    pub path: RepoPath,
    pub kind: FileKind,
    pub parsed: bool,
    pub imports: Vec<Import>,
    pub suppressions: Vec<Suppression>,
}

/// One snapshot after extraction and resolution: every analyzed file, sorted by path.
pub struct Program {
    pub files: Vec<FileFacts>,
    /// Per file, per import, in the same order.
    pub resolutions: Vec<Vec<Resolution>>,
}
