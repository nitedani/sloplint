//! The facts every stage after the parser reads. No parser type and no rule verdict appears here.

use crate::config::Layer;
use crate::finding::Span;
use crate::snapshot::Snapshot;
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

/// Which rules check a package by default: a library's exports are someone else's API.
#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Deserialize)]
#[serde(rename_all = "lowercase")]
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
    All {
        type_only: bool,
    },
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

/// A `slopzero-ignore` directive as written; the core decides whether it is valid.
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

/// A Markdown file and its `<!-- slopzero-ignore … -->` directives.
pub struct Doc {
    pub path: RepoPath,
    pub suppressions: Vec<Suppression>,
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
    /// Every function-like node with a body, in source order.
    pub functions: Vec<Function>,
    /// Interfaces, classes and type aliases, in source order.
    pub types: Vec<TypeDecl>,
    pub shapes: Vec<TypeShape>,
    /// Reads of a member on a receiver whose type the file names.
    pub member_reads: Vec<MemberRead>,
    /// `process.env.KEY` and `import.meta.env.KEY` reads, by key.
    pub env_reads: Vec<Mention>,
    /// Identifiers a comment names in backticks: `` `loadConfig` ``.
    pub comment_refs: Vec<Mention>,
}

/// A name written at a place: an environment variable read, an identifier a comment names.
#[derive(Clone, Debug)]
pub struct Mention {
    pub name: String,
    pub span: Span,
}

/// A function declaration, arrow, method, accessor, constructor or callback.
#[derive(Clone, Debug)]
pub struct Function {
    /// Its own name, its variable's, or its method's.
    pub name: Option<String>,
    pub anchor: String,
    pub span: Span,
    /// The normalized hash of the whole function.
    pub content: u64,
    /// The class it is a member of.
    pub class: Option<String>,
    /// The function it is written in, by index.
    pub parent: Option<usize>,
    /// Passed straight to a call, or called where it is written: it runs as part of its parent.
    pub inline: bool,
    /// Declared at module level, as a function or a `const` holding one.
    pub top_level: bool,
    /// The names it is exported under from its file; `default` for a default export.
    pub exported_as: Vec<String>,
    /// Passed, stored or returned somewhere, not only called: a callback, a method, a handler.
    pub used_as_value: bool,
    /// The body of an `it`/`test` block: the block's title, as written.
    pub test: Option<String>,
    /// Statements directly in the body.
    pub statements: u32,
    /// SonarSource cognitive complexity of the body alone.
    pub cognitive: u32,
    pub is_async: bool,
    /// The return type annotation, whitespace removed.
    pub returns: Option<String>,
    pub params: Vec<Param>,
    pub body: BodyShape,
    /// Calls in its own body, nested functions aside.
    pub calls: Vec<Call>,
    /// Assignments, updates and deletes it makes to state it does not own.
    pub writes: Vec<Write>,
    /// Calls that fail a test when something is wrong, the matcher of an `expect` chain alone.
    pub asserts_calls: Vec<AssertCall>,
    /// A loop that catches errors and goes round again.
    pub retry_loop: bool,
    /// `throw` statements in its own body.
    pub throws: u32,
    /// `console.warn(…)` and `console.error(…)` calls in its own body.
    pub warnings: u32,
    /// `return`, `return null` and `return undefined` in its own body.
    pub empty_returns: u32,
    /// Its production checks of what must hold: `assert(…)`, `assertUsage(…)`, `invariant(…)`.
    pub invariants: Vec<AssertCall>,
    /// The body as the clone engine reads it; empty outside `Source` files.
    pub elements: Vec<Element>,
}

/// One statement of a body, or one place in a compound statement, for the clone engine.
#[derive(Clone, Debug)]
pub struct Element {
    /// Node kinds, operators and the names it does not declare; its own names blinded, literals
    /// reduced to their kind.
    pub hash: u64,
    /// The body's own names it reads, in order, each numbered where the body first reads it.
    pub locals: Vec<u32>,
    /// It branches, loops, calls or assigns.
    pub weighted: bool,
    pub span: Span,
}

/// An interface, a type alias or a type literal with at least four members.
#[derive(Clone, Debug)]
pub struct TypeShape {
    pub name: Option<String>,
    pub span: Span,
    pub anchor: String,
    /// Of its members' names and types, sorted.
    pub hash: u64,
    pub members: u32,
}

impl Function {
    /// Its name, for a message.
    pub fn label(&self) -> &str {
        self.name.as_deref().unwrap_or("an anonymous function")
    }
}

#[derive(Clone, Debug)]
pub struct Param {
    /// `None` for a destructuring pattern.
    pub name: Option<String>,
    /// Hash of the type annotation's text.
    pub annotation: Option<u64>,
    /// The type annotation, whitespace removed.
    pub type_text: Option<String>,
    /// `x?`, a default or a rest: callers may leave it out.
    pub optional: bool,
    /// A default written as a literal, as written: `10`, `'utf8'`, `true`.
    pub default: Option<String>,
    pub rest: bool,
    /// Its only use passes it on unchanged: argument `.1` of `calls[.0]`.
    pub forwarded: Option<(usize, usize)>,
}

#[derive(Clone, Debug)]
pub enum BodyShape {
    /// The whole body returns one call: `return f(a, b)` or `(a, b) => f(a, b)`.
    Forward {
        callee: Callee,
        /// The arguments are the parameters themselves, unchanged and in order.
        args_verbatim: bool,
    },
    Other,
}

/// What a call statically targets.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Callee {
    /// A function of the same file, by index into `functions`.
    Local(usize),
    /// A name imported by `imports[import]`, or a member `ns.name` of a namespace import.
    Import {
        import: usize,
        name: String,
    },
    /// `this.name()` inside a class.
    This(String),
    /// `x.name()` on `x = new Class(…)`, or `new Class(…).name()`.
    Method {
        class: TypeRef,
        name: String,
    },
    Unknown,
}

/// Who owns the object a method is called on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Owner {
    /// A plain call: `f()`.
    NoReceiver,
    This,
    /// A module-level binding or an import.
    Module,
    /// A binding of an enclosing function, by index.
    Captured(usize),
    Param,
    /// A binding of the calling function itself.
    Local,
    Global,
}

#[derive(Clone, Debug)]
pub struct Call {
    pub callee: Callee,
    /// The last name of the callee: `push` in `this.items.push(x)`.
    pub name: String,
    /// The first name of the callee: `expect` in `expect(x).toBe(y)`.
    pub root: Option<String>,
    /// The name each argument goes by: `width` for `width` or `box.width`; `None` for any other expression.
    pub args: Vec<Option<String>>,
    pub receiver: Owner,
    /// Inside, or after an early return on, a check of the same object: a lazy cache filling itself.
    pub memo_guarded: bool,
    /// A statement of its own: `f()`, `await f()`, `const x = f()` or `return f()`, not part of a larger expression.
    pub step: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Write {
    /// `This`, `Module`, `Captured`, `Param` or `Global`.
    pub target: Owner,
    /// The written expression's text: `this.cache`, `count`.
    pub text: String,
    /// `x ??= v`, `x || (x = v)`, inside `if (!x)` or after `if (x) return`: a lazy cache filling itself.
    pub memo_guarded: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct AssertCall {
    pub callee: String,
    pub content: u64,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TypeKind {
    Interface,
    Class { is_abstract: bool },
    Alias,
}

/// A name a declaration refers to: local, or imported (`import`, the imported name).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeRef {
    pub name: String,
    pub import: Option<(usize, String)>,
}

#[derive(Clone, Debug)]
pub struct TypeDecl {
    pub name: String,
    pub kind: TypeKind,
    pub span: Span,
    pub anchor: String,
    pub exported_as: Vec<String>,
    pub implements: Vec<TypeRef>,
    pub extends: Vec<TypeRef>,
    /// The names of an interface's or an object type alias's members.
    pub members: Vec<String>,
    /// An interface's or an object type alias's properties.
    pub fields: Vec<Field>,
    /// Members other modules should not read: `private`, `protected`, or named with a leading `_`.
    pub private_members: Vec<Member>,
}

#[derive(Clone, Debug)]
pub struct Field {
    pub name: String,
    pub optional: bool,
    /// Hash of the type annotation's text, whitespace removed.
    pub type_hash: u64,
}

#[derive(Clone, Debug)]
pub struct Member {
    pub name: String,
    pub span: Span,
}

/// `x.name` where the file says what `x` is: `x: Class`, `const x = new Class()`, or the class itself.
#[derive(Clone, Debug)]
pub struct MemberRead {
    pub receiver: TypeRef,
    pub name: String,
    /// The class the read is written in.
    pub class: Option<String>,
    pub span: Span,
    pub anchor: String,
}

/// An index into `CallGraph::functions`.
pub type FunctionId = usize;

/// Effects a function has itself or through a function it calls.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Effects(u8);

impl Effects {
    pub const ASSERTS: Effects = Effects(1);
    pub const RETRIES: Effects = Effects(2);

    pub fn has(self, other: Effects) -> bool {
        self.0 & other.0 == other.0
    }

    pub fn with(self, other: Effects) -> Effects {
        Effects(self.0 | other.0)
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Summary {
    /// What the function, the functions written inside it and every function they call do.
    pub effects: Effects,
    /// For a function whose body only forwards its parameters: where the chain of forwarders ends.
    pub forwards_to: Option<FunctionId>,
}

/// Every function of the program, its statically resolved calls and their transitive effects.
#[derive(Default)]
pub struct CallGraph {
    /// `(file, index into its functions)`.
    pub functions: Vec<(FileId, usize)>,
    /// Per function, per call in `Function::calls`, the function it resolves to.
    pub targets: Vec<Vec<Option<FunctionId>>>,
    /// Per function, itself and the functions written inside it that run as part of it.
    pub inner: Vec<Vec<FunctionId>>,
    /// Per function, the function its `BodyShape::Forward` calls.
    pub forwards: Vec<Option<FunctionId>>,
    pub summaries: Vec<Summary>,
}

/// Code that appears in several places in the same shape, up to a one-to-one renaming of locals.
#[derive(Clone, Debug)]
pub struct CloneClass {
    /// Of the members' element hashes.
    pub content: u64,
    /// Elements in each member.
    pub length: usize,
    /// Sorted by function, then position.
    pub members: Vec<CloneMember>,
}

#[derive(Clone, Debug)]
pub struct CloneMember {
    pub function: FunctionId,
    /// Where in the function's elements it starts.
    pub start: usize,
    pub span: Span,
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
    /// Per file: templates slopzero cannot read may import its exports.
    pub templated: Vec<bool>,
    /// Per file, sorted by target.
    pub runtime_edges: Vec<Vec<Edge>>,
    pub calls: CallGraph,
    /// Per interface or class, by file and index into its `types`: the classes that implement or
    /// extend it.
    pub implementers: BTreeMap<(FileId, usize), Vec<(FileId, usize)>>,
    /// Code that appears in several places in the same shape.
    pub clones: Vec<CloneClass>,
    /// Per file, per member read, the class or interface its receiver names, by file and index
    /// into its `types`.
    pub receiver_types: Vec<Vec<Option<(FileId, usize)>>>,
    /// The policy's `[[layer]]` tables, from the top layer down.
    pub layers: Vec<Layer>,
    /// The texts the program was built from.
    pub snapshot: Snapshot,
    /// The Markdown files the prose rules read, sorted by path.
    pub docs: Vec<Doc>,
}

impl Program {
    pub fn file(&self, path: &RepoPath) -> Option<FileId> {
        self.files.binary_search_by(|f| f.path.cmp(path)).ok()
    }

    pub fn function(&self, id: FunctionId) -> &Function {
        let (file, index) = self.calls.functions[id];
        &self.files[file].functions[index]
    }

    pub fn function_path(&self, id: FunctionId) -> &RepoPath {
        &self.files[self.calls.functions[id].0].path
    }

    /// Each source and Markdown file's `slopzero-ignore` directives.
    pub fn suppressions(&self) -> impl Iterator<Item = (&RepoPath, &[Suppression])> {
        let files = self.files.iter().map(|f| (&f.path, &f.suppressions[..]));
        files.chain(self.docs.iter().map(|d| (&d.path, &d.suppressions[..])))
    }

    pub fn profile(&self, path: &RepoPath) -> Profile {
        self.workspace.package_of(path).map_or(Profile::App, |p| p.profile)
    }
}
