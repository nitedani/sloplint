//! The facts every stage after the parser reads. No parser type and no rule verdict appears here.

use crate::finding::Span;
use crate::workspace::Workspace;
use std::collections::{BTreeMap, BTreeSet};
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

/// Which default severities apply to a package: a library's exports are someone else's API.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Profile {
    App = 0,
    Library = 1,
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

/// An `import.meta.glob` pattern.
#[derive(Clone, Debug)]
pub struct Glob {
    pub pattern: String,
    pub span: Span,
}

/// How JSX compiles, from tsconfig `jsx`: classic needs `React` in scope.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum JsxRuntime {
    Classic,
    Automatic,
    Unknown,
}

/// An index into `Program::files`.
pub type FileId = usize;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ImportKind {
    Static,
    /// `export … from`.
    ReExport,
    /// `import()`.
    Dynamic,
    /// `require()`, `import x = require()`.
    Require,
    /// `vi.mock()`, `jest.mock()`: names a module without using it.
    Mock,
}

/// What an importing module takes from its target.
#[derive(Clone, Debug)]
pub enum Uses {
    /// `import './x'`, a re-export, a mock: no name of the target is read here.
    Nothing,
    Names(Vec<NameUse>),
    /// Every export: a namespace that escapes, `require()`, an undestructured `import()`.
    All { type_only: bool },
}

#[derive(Clone, Debug)]
pub struct NameUse {
    /// The exported name; `default` for a default import.
    pub name: String,
    /// Read as a value somewhere, not only in types.
    pub value: bool,
    pub span: Span,
}

/// A module specifier written as a string literal: `import`, `export … from`, `import()`, `require()`.
#[derive(Clone, Debug)]
pub struct Import {
    pub specifier: String,
    /// The specifier's string literal.
    pub span: Span,
    pub anchor: String,
    pub kind: ImportKind,
    /// `import type`, `export type … from`.
    pub type_only: bool,
    pub uses: Uses,
}

#[derive(Clone, Debug)]
pub enum ExportSource {
    /// Declared in this file.
    Local {
        /// The binding is also read inside this file, apart from exporting it.
        used_locally: bool,
    },
    /// `export { a as b } from './x'`, or an imported binding exported again.
    Reexport { import: usize, name: String },
    /// `export * as ns from './x'`.
    Namespace { import: usize },
}

#[derive(Clone, Debug)]
pub struct Export {
    /// `default` for a default export.
    pub name: String,
    /// `export type`, `export { type X }`, an interface or a type alias.
    pub type_only: bool,
    pub span: Span,
    pub anchor: String,
    /// The normalized hash of the export's declaration.
    pub content: u64,
    pub source: ExportSource,
    /// Decorator names on an exported class: `Controller`, `Injectable`.
    pub decorators: Vec<String>,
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
    pub exports: Vec<Export>,
    /// `export * from` imports, by index into `imports`.
    pub stars: Vec<usize>,
    pub globs: Vec<Glob>,
    /// `import()` and `require()` of a computed specifier: the directory its static prefix names
    /// (`./plugins/` in `` import(`./plugins/${name}`) ``), or `None` when nothing is static.
    pub open_imports: Vec<Option<String>>,
    /// In a tool's config file, string literals shaped like a path: `'src/sw.ts'`. A config names
    /// entry files the tool loads this way.
    pub config_paths: Vec<String>,
    pub suppressions: Vec<Suppression>,
}

/// An import that reads an export, at the import's position in the importing file; or a root
/// that exports it to the outside world, at the root's own export.
#[derive(Clone, Debug)]
pub struct Referrer {
    pub file: FileId,
    pub span: Span,
    /// A root's export to the outside world, not an import.
    pub interface: bool,
}

/// An import that runs the target module when the importer loads.
#[derive(Clone, Debug)]
pub struct Edge {
    pub to: FileId,
    pub span: Span,
    /// Through `export … from`.
    pub reexport: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Liveness {
    /// Reachable from a production root.
    Production,
    /// Reachable only from tests and stories.
    TestOnly,
    Dead,
    /// Unreachable, in a package something unreadable may import from.
    Unknown,
}

/// One snapshot, extracted, resolved and linked. Read-only once built.
pub struct Program {
    pub workspace: Workspace,
    /// Sorted by path.
    pub files: Vec<FileFacts>,
    /// Per file, per import, in the same order.
    pub resolutions: Vec<Vec<Resolution>>,
    /// Files something outside the program loads; their exports are its interface.
    pub roots: BTreeSet<FileId>,
    /// Per declaring file and export index; re-export hops included.
    pub referrers: BTreeMap<(FileId, usize), Vec<Referrer>>,
    pub liveness: Vec<Liveness>,
    /// Per file, sorted by target.
    pub runtime_edges: Vec<Vec<Edge>>,
}

impl Program {
    pub fn file(&self, path: &RepoPath) -> Option<FileId> {
        self.files.binary_search_by(|f| f.path.cmp(path)).ok()
    }

    pub fn profile(&self, path: &RepoPath) -> Profile {
        self.workspace.package_of(path).map_or(Profile::App, |p| p.profile)
    }
}
