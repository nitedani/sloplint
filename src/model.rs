//! The facts every stage after the parser reads. No parser type and no rule verdict appears here.

use crate::config::Layer;
use crate::finding::Span;
use crate::snapshot::Snapshot;
use crate::workspace::Workspace;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

// The path keeps `tests/plan_search.rs`, which mounts this file by path, from resolving `src/flow`.
#[path = "model/flow.rs"]
mod flow;
pub use flow::*;

#[path = "model/constant_dial.rs"]
mod constant_dial;
pub use constant_dial::*;

#[path = "model/wire_identity.rs"]
mod wire_identity;
pub use wire_identity::*;

#[path = "model/transaction.rs"]
mod transaction;
pub use transaction::*;

#[path = "model/listener_dispatch.rs"]
mod listener_dispatch;
pub use listener_dispatch::*;

#[path = "model/retry_protocol.rs"]
mod retry_protocol;
pub use retry_protocol::*;

#[path = "model/literal_catalog.rs"]
mod literal_catalog;
pub use literal_catalog::*;

#[path = "model/constructor_projection.rs"]
mod constructor_projection;
pub use constructor_projection::*;

#[path = "model/regexp_language.rs"]
mod regexp_language;
pub use regexp_language::*;

#[path = "model/index_policy.rs"]
mod index_policy;
pub use index_policy::*;

#[path = "model/import_emission.rs"]
mod import_emission;
pub use import_emission::*;

#[path = "model/response_encoding.rs"]
mod response_encoding;
pub use response_encoding::*;

#[path = "model/generated_encoder.rs"]
mod generated_encoder;
pub use generated_encoder::*;

#[path = "model/retry_snapshot.rs"]
mod retry_snapshot;
pub use retry_snapshot::*;

#[path = "model/issue_path.rs"]
mod issue_path;
pub use issue_path::*;

#[path = "model/length_unit.rs"]
mod length_unit;
pub use length_unit::*;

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
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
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

pub type SpanTypes = BTreeMap<(u32, u32), OracleType>;

#[derive(Clone, Debug)]
pub struct FileFacts {
    source: std::sync::Arc<SourceFacts>,
    /// By the span `[start, end)` of an expression or binding: what the TypeScript checker infers for it.
    pub oracle_types: std::sync::Arc<SpanTypes>,
}

impl From<SourceFacts> for FileFacts {
    fn from(source: SourceFacts) -> Self {
        Self { source: source.into(), oracle_types: Default::default() }
    }
}

impl FileFacts {
    /// A declaration in a different file can change a type without changing any source facts here.
    pub fn untyped(&self) -> Self {
        Self { source: self.source.clone(), oracle_types: Default::default() }
    }
}

impl std::ops::Deref for FileFacts {
    type Target = SourceFacts;

    fn deref(&self) -> &SourceFacts {
        &self.source
    }
}

impl std::ops::DerefMut for FileFacts {
    fn deref_mut(&mut self) -> &mut SourceFacts {
        std::sync::Arc::make_mut(&mut self.source)
    }
}

/// Facts derived solely from one path, source text and parsing environment.
#[derive(Clone, Debug)]
pub struct SourceFacts {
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
    /// The module's own statements as the clone engine reads a body, function bodies left out;
    /// empty outside `Source` files.
    pub statements: Vec<Element>,
    /// Interfaces, classes and type aliases, in source order.
    pub types: Vec<TypeDecl>,
    pub shapes: Vec<TypeShape>,
    /// Reads of a member on a receiver whose type the file names.
    pub member_reads: Vec<MemberRead>,
    /// `process.env.KEY` and `import.meta.env.KEY` reads, by key.
    pub env_reads: Vec<Mention>,
    /// Identifiers a comment names in backticks: `` `loadConfig` ``.
    pub comment_refs: Vec<Mention>,
    /// Guards, catches, fallbacks and branches in function bodies, in source order.
    pub decisions: Vec<Decision>,
    /// React components and custom hooks.
    pub components: Vec<Component>,
    /// Classes and the fields they hold.
    pub class_states: Vec<ClassState>,
    /// Module-level bindings the module reassigns or mutates.
    pub module_state_slots: Vec<ModuleStateSlot>,
    /// Option defaults, cast probes, strips and escapes.
    pub seams: Seams,
    /// Per async function, what it reads, writes, checks and awaits, in order.
    pub async_traces: Vec<AsyncTrace>,
    /// JSX elements naming a component, in source order.
    pub renders: Vec<Render>,
    pub names: NameUses,
    /// Type aliases whose members are all string literals.
    pub unions: Vec<UnionDecl>,
    /// Tests of a value against one string literal, in source order.
    pub literal_tests: Vec<LiteralTest>,
    /// Top-level declarations and bare statements, in source order; imports and export lists aside.
    pub decls: Vec<TopDecl>,
    /// Pieces of state with small domains and the writes that change them.
    pub machines: Vec<StateMachine>,
    pub casts: Vec<CastFact>,
    /// The executable module body, shared with the rest of the source facts.
    pub initializer: Option<FlowBody>,
    /// Per function, in the order of `functions`: its body lowered for the flow engines, or `None`
    /// where it was not lowered (a library function no demanded export reaches).
    pub flows: Vec<Option<FlowBody>>,
    /// The strings `Atom`s index: names, keys, string literals, template pieces.
    pub atoms: Vec<String>,
    /// Regex literals of function bodies, in source order, which `AllocKind::Regex` indexes; then
    /// those module-level `const`s hold.
    pub regexes: Vec<RegexLiteral>,
    /// Types imported from another file whose every value here the file follows to the object
    /// literals that build it. A type named here in a way the walk cannot follow has no entry.
    pub imported_sites: Vec<ImportedSites>,
    /// Per export, in the order of `exports`: for a type-only export the module uses itself, the
    /// exports whose declaration names it as a type outside any body or initializer.
    pub type_exposers: Vec<Vec<usize>>,
    /// How the module's top-level functions and state are used from module level.
    pub references: ModuleReferences,
    /// Code lines, blank and comment-only lines aside, and the subset that holds literal data only.
    pub lines: (usize, usize),
    /// Syntax only. Resolve the receiver and callback afresh in each linked revision.
    pub rewrites: BTreeMap<(u32, u32), ArrayPass>,
    /// Exported pure numeric-threshold functions and direct literal test assertions.
    pub constant_dial: ConstantDialFacts,
    /// Wire-protocol binary encoders, admission guards, and identity flow links.
    pub wire_identity: WireIdentityFacts,
    /// SQL transaction-token lifecycle, prepared-query sinks, and session call sites.
    pub transaction: TransactionFacts,
    /// Candidate synchronous listener-dispatch loops for cross-module consolidation.
    pub listener_dispatch: ListenerDispatchFacts,
    /// Bounded multi-attempt async storage write-retry protocol loops.
    pub retry_protocol: RetryProtocolFacts,
    /// Immutable string-literal tuple catalogs and string-literal union type aliases.
    pub literal_catalog: LiteralCatalogFacts,
    /// Repeated constructor object-literal projections and class constructor metadata.
    pub constructor_projection: ConstructorProjectionFacts,
    /// Constant extension-matcher regular expressions used solely for boolean `.test(...)`.
    pub regexp_language: RegExpLanguageFacts,
    /// Locally implemented decimal-key and canonical ECMAScript array-index recognizers.
    pub index_policy: IndexPolicyFacts,
    /// JavaScript module-specifier import-emission fragments and Oxc round-trip checks.
    pub import_emission: ImportEmissionFacts,
    /// Conditional HTTP response-body encoding sites and UTF-8 BOM preservation checks.
    pub response_encoding: ResponseEncodingFacts,
    /// Generated SQL update-set column-encoder builders, codecs, driver sites, and export reducers.
    pub generated_encoder: GeneratedEncoderFacts,
    /// Retried-transaction eager snapshot sites for dual-oracle equivalence consolidation.
    pub retry_snapshot: RetrySnapshotFacts,
    /// Schema Unicode scalar vs UTF-16 length validators, compiled templates, and JSON Schema contracts.
    pub length_unit: LengthUnitFacts,
    pub issue_paths: Vec<IssueWalk>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ArrayUse {
    Find,
    Some,
    NoneOf,
    FlatMap,
}

#[derive(Clone, Debug)]
pub struct ArrayPass {
    pub usage: ArrayUse,
    pub span: Span,
    pub owner: Option<usize>,
    pub receiver: (u32, u32),
    pub call: (u32, u32),
    pub replacement: String,
    pub anchor: String,
    pub content: u64,
}

#[derive(Clone, Debug, Default)]
pub struct ModuleReferences {
    /// Per module-level state binding, the top-level or exported functions that use it.
    pub state_users: Vec<Vec<usize>>,
    /// Per function, how many calls of it run at module level.
    pub module_calls: Vec<usize>,
}

/// A top-level declaration of a module, or a bare top-level statement.
#[derive(Clone, Debug)]
pub struct TopDecl {
    /// The names it binds; empty for a statement. `default` for an anonymous default export.
    pub names: Vec<String>,
    pub kind: DeclKind,
    pub span: Span,
    /// Indexes into the file's `exports`.
    pub exports: Vec<usize>,
    /// Index into the file's `functions` or `types`, when it is one.
    pub function: Option<usize>,
    pub type_decl: Option<usize>,
    pub init: Init,
    pub refs: Vec<DeclRef>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DeclKind {
    Function,
    Class,
    /// `const`, `using`, `export default <expression>`, `import x = …`.
    Const,
    /// `let` and `var`.
    Let,
    /// A type alias or an interface.
    Type,
    Enum,
    /// `namespace`, `module`, `declare global`.
    Namespace,
    Statement,
}

/// What evaluating the declaration at module load does.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Init {
    /// A function, a class, a type, a literal, or an object or array of those.
    Inert,
    /// Anything else: it runs code whose order may matter.
    Effect,
}

/// What a declaration references, once per target.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclRef {
    pub target: RefTarget,
    /// Read as a value somewhere, not only in types.
    pub value: bool,
    /// Read as a value while the module loads, not only inside a function body.
    pub at_load: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum RefTarget {
    /// Index into the same file's `decls`.
    Local(usize),
    /// `imports[import]`, the imported name; `*` for a namespace or a whole module.
    Import { import: usize, name: String },
}

/// One piece of state with a small domain.
#[derive(Clone, Debug)]
pub struct StateSlot {
    pub name: String,
    pub domain: SlotDomain,
    /// The values it may hold when the machine starts.
    pub start: Vec<SlotValue>,
    /// The type as written, without `null` and `undefined`.
    pub type_text: String,
    pub span: Span,
    /// Something outside the machine can write it: a setter passed as a value, a public field assigned elsewhere.
    pub open: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SlotDomain {
    Bool,
    Nullable,
    Literals(Vec<String>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SlotValue {
    False,
    True,
    Null,
    Set,
    /// Index into the domain's literals.
    Literal(usize),
    /// Any value of the domain.
    Any,
}

/// The writes one run makes before other code can read the slots.
#[derive(Clone, Debug)]
pub struct Batch {
    /// Index into the machine's `slots`, and the value written.
    pub writes: Vec<(usize, SlotValue)>,
}

#[derive(Clone, Debug)]
pub struct StateMachine {
    pub kind: MachineKind,
    pub name: String,
    pub anchor: String,
    pub span: Span,
    pub slots: Vec<StateSlot>,
    pub batches: Vec<Batch>,
    /// For `ObjectType`: each construction site's state. No batches.
    pub constructed: Vec<Vec<SlotValue>>,
    /// The path enumeration hit its limit; the batches are single writes, which is still sound.
    pub coarse: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MachineKind {
    Component,
    Class,
    Module,
    Closure,
    ObjectType,
}

/// The object literals a file builds as a type it imports.
#[derive(Clone, Debug)]
pub struct ImportedSites {
    /// Index into the file's `imports`, and the name it imports.
    pub import: usize,
    pub name: String,
    /// Each literal's fields, in source order.
    pub sites: Vec<Vec<LiteralField>>,
}

/// A field of an object literal, abstracted before the type's domains are known.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LiteralField {
    Named(String, Built),
    /// A computed key: it may set any field.
    Computed,
    /// `...value`; `copies` when the value is one of the type's own.
    Spread {
        copies: bool,
    },
}

/// What a field's value is, as far as any slot domain cares.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Built {
    Nothing,
    True,
    False,
    Text(String),
    /// A value that is never `null` or `undefined`.
    Set,
    Any,
}

impl Built {
    /// The value it stores in a slot of `domain`.
    pub fn value(&self, domain: &SlotDomain) -> SlotValue {
        match (domain, self) {
            (SlotDomain::Nullable, Built::Nothing) => SlotValue::Null,
            (SlotDomain::Nullable, Built::Any) => SlotValue::Any,
            (SlotDomain::Nullable, _) => SlotValue::Set,
            (SlotDomain::Bool, Built::True) => SlotValue::True,
            (SlotDomain::Bool, Built::False) => SlotValue::False,
            (SlotDomain::Literals(literals), Built::Text(text)) => {
                literals.iter().position(|l| l == text).map_or(SlotValue::Any, SlotValue::Literal)
            }
            _ => SlotValue::Any,
        }
    }
}

/// The state a literal with `fields` builds in an object type's `slots`; `None` when it only
/// copies a value of the type, which the copied value's own site accounts for.
pub fn site_state(fields: &[LiteralField], slots: &[StateSlot]) -> Option<Vec<SlotValue>> {
    let mut values: Vec<Option<SlotValue>> = vec![None; slots.len()];
    let mut copied: Option<Vec<bool>> = None;
    for field in fields {
        match field {
            LiteralField::Named(name, built) => {
                if let Some(i) = slots.iter().position(|s| s.name == *name) {
                    values[i] = Some(built.value(&slots[i].domain));
                    if let Some(copied) = &mut copied {
                        copied[i] = false;
                    }
                }
            }
            LiteralField::Computed => values.iter_mut().for_each(|v| *v = Some(SlotValue::Any)),
            LiteralField::Spread { copies } => {
                values.iter_mut().for_each(|v| *v = Some(SlotValue::Any));
                copied = copies.then(|| vec![true; slots.len()]);
            }
        }
    }
    if copied.is_some_and(|c| c.iter().all(|&c| c)) {
        return None;
    }
    let absent = |domain: &SlotDomain| if *domain == SlotDomain::Nullable { SlotValue::Null } else { SlotValue::Any };
    Some(values.into_iter().zip(slots).map(|(v, slot)| v.unwrap_or_else(|| absent(&slot.domain))).collect())
}

/// A cast and the type it names.
#[derive(Clone, Debug)]
pub struct CastFact {
    /// Index into the file's `functions`; `None` at module level.
    pub function: Option<usize>,
    pub target: TypeRef,
    pub span: Span,
}

/// A JSX element naming a component.
#[derive(Clone, Debug)]
pub struct Render {
    pub component: Callee,
    /// The attribute names it passes.
    pub attrs: Vec<String>,
    /// It spreads props, so its attributes are not all known.
    pub open: bool,
    pub children: bool,
    pub span: Span,
}

/// Member names a file reads, writes, mutates after construction, and writes as string literals, each sorted and unique.
#[derive(Clone, Debug, Default)]
pub struct NameUses {
    pub read: Vec<String>,
    pub written: Vec<String>,
    /// Property names mutated on an existing object (`x.m = v`, `x.m++`, `delete x.m`, `Object.assign(x, { m })`).
    pub mutated: Vec<String>,
    pub quoted: Vec<String>,
}

/// `type Status = 'open' | 'done'`.
#[derive(Clone, Debug)]
pub struct UnionDecl {
    pub name: String,
    pub members: Vec<String>,
    pub span: Span,
    pub anchor: String,
}

/// `x.status === 'done'`, `case 'done'`.
#[derive(Clone, Debug)]
pub struct LiteralTest {
    /// Index into the file's `functions`; `None` at module level.
    pub function: Option<usize>,
    /// The tested expression as written: `x.status`.
    pub tested: String,
    /// The literal's value, without quotes.
    pub literal: String,
    pub span: Span,
}

/// A guard, catch, fallback or branch in a function body.
#[derive(Clone, Debug)]
pub struct Decision {
    pub kind: DecisionKind,
    /// Of its condition and what it does, normalized, so it matches across revisions.
    pub hash: u64,
    pub span: Span,
    /// The anchor of the function it is in.
    pub anchor: String,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum DecisionKind {
    /// An early exit: `if (!x) return`, `if (bad) throw`.
    Guard,
    Catch,
    /// `a ?? b`, `a || b`, a default parameter or destructuring default.
    Fallback,
    /// `if`/`else`, `switch` case, a ternary.
    Branch,
}

/// A React component or custom hook.
#[derive(Clone, Debug)]
pub struct Component {
    /// Index into the file's `functions`.
    pub function: usize,
    /// A custom hook (`use*`), not a component.
    pub hook: bool,
    pub cells: Vec<StateCell>,
    pub effects: Vec<Effect>,
    /// `exhaustive-deps` disables on `useMemo` and `useCallback`.
    pub memo_disables: Vec<Span>,
}

/// One `useState` or `useReducer` written directly in a component or hook.
#[derive(Clone, Debug)]
pub struct StateCell {
    pub name: String,
    pub setter: Option<String>,
    /// Its initial value or type admits `null` or `undefined`.
    pub nullable: bool,
    pub span: Span,
}

/// A `useEffect` or `useLayoutEffect` call.
#[derive(Clone, Debug)]
pub struct Effect {
    pub span: Span,
    /// `None` when the effect has no dependency array.
    pub deps: Option<Vec<String>>,
    /// The setters its own run calls; those in handlers it registers aside.
    pub sets: Vec<SetCall>,
    /// It returns a cleanup.
    pub cleanup: bool,
    /// It touches something outside React: a call, a global, a ref, the DOM.
    pub outside: bool,
    /// An `await` or `.then` comes before one of its sets.
    pub awaits_before_set: bool,
    /// It cancels its async work: an ignore flag, an `AbortController` its cleanup aborts.
    pub cancels: bool,
    /// The `react-hooks/exhaustive-deps` disable on it.
    pub deps_disabled: Option<Span>,
    pub acquires: Vec<Acquire>,
}

/// A setter call: `setOpen(false)`.
#[derive(Clone, Debug)]
pub struct SetCall {
    /// The cell's name.
    pub cell: String,
    /// The value is a constant, or the cell's own initial value.
    pub value_const: bool,
    /// Behind a branch or early return inside the effect body.
    pub guarded: bool,
    pub span: Span,
}

/// A resource an effect starts: `setInterval`, `subscribe`, `addEventListener`, `new WebSocket`.
#[derive(Clone, Debug)]
pub struct Acquire {
    /// The call or constructor: `setInterval`, `addEventListener`, `WebSocket`.
    pub kind: String,
    /// The binding holding its handle, or the object it was called on.
    pub target: Option<String>,
    /// The cleanup releases it, `{ once: true }` holds, or an aborted signal ends it.
    pub released: bool,
    pub span: Span,
}

/// A class and the fields it holds.
#[derive(Clone, Debug)]
pub struct ClassState {
    pub anchor: String,
    pub span: Span,
    /// Its instance fields, declared or assigned through `this`.
    pub fields: Vec<String>,
}

/// A module-level binding its module reassigns or mutates.
#[derive(Clone, Debug)]
pub struct ModuleStateSlot {
    pub name: String,
    pub span: Span,
}

/// Facts about a file's boundaries: option defaults, cast probes, strips, escapes.
#[derive(Clone, Debug, Default)]
pub struct Seams {
    pub deps_bags: Vec<DepsBagFact>,
    pub cast_probes: Vec<CastProbeFact>,
    pub optional_spreads: Vec<OptionalSpreadFact>,
    pub dto_strips: Vec<DtoStripFact>,
    pub escapes: Vec<EscapeFact>,
    pub test_doubles: Vec<ProdTestDoubleFact>,
    pub mutable_returns: Vec<MutableReturnFact>,
    pub result_mutations: Vec<ResultMutationFact>,
}

/// `p.m ?? e` or `{ m = e } = p`, where `p` is an optional parameter, or defaults to `{}`, and `e` is not a literal.
#[derive(Clone, Debug)]
pub struct DepsBagFact {
    /// Index into the file's `functions`.
    pub function: usize,
    pub param: String,
    pub member: String,
    pub span: Span,
}

/// A cast to `Record<string, unknown>`, `any`, an index signature or an inline object type, read by member or index.
#[derive(Clone, Debug)]
pub struct CastProbeFact {
    /// Index into the file's `functions`; `None` at module level.
    pub function: Option<usize>,
    /// The probe as written: `(part as Record<string, unknown>)['type']`.
    pub text: String,
    pub span: Span,
}

/// `...(x !== undefined ? { x } : {})`, mirrored, or with `!= null`.
#[derive(Clone, Debug)]
pub struct OptionalSpreadFact {
    pub span: Span,
}

/// A destructuring with a rest element that binds properties to `_`-prefixed names.
#[derive(Clone, Debug)]
pub struct DtoStripFact {
    /// The property names it drops.
    pub dropped: Vec<String>,
    /// The annotated type of the value it destructures.
    pub source: Option<TypeRef>,
    pub span: Span,
    pub anchor: String,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EscapeKind {
    TsIgnore,
    TsExpectError,
    AsAny,
    /// `as unknown as`.
    DoubleCast,
}

/// A type escape, with the names its expression reads.
#[derive(Clone, Debug)]
pub struct EscapeFact {
    pub kind: EscapeKind,
    /// The local and imported names its expression reads, for the linker to resolve.
    pub reads: Vec<TypeRef>,
    pub span: Span,
}

/// A `'fake'`, `'mock'`, `'stub'`, `'dummy'` or `'test'` union member or property of an exported type,
/// or a read of one in a condition.
#[derive(Clone, Debug)]
pub struct ProdTestDoubleFact {
    /// The literal or property name.
    pub name: String,
    /// The exported type that declares it; `None` for a read in a condition.
    pub declared_in: Option<String>,
    pub span: Span,
    pub anchor: String,
}

/// A `return` of a module-level `Map`, `Set`, array or object, by reference.
#[derive(Clone, Debug)]
pub struct MutableReturnFact {
    /// Index into the file's `functions`.
    pub function: usize,
    /// The module-level binding it returns.
    pub binding: String,
    pub span: Span,
    pub anchor: String,
}

/// A mutation of what a call returned: a mutating method on the call or its binding, or a member assignment.
#[derive(Clone, Debug)]
pub struct ResultMutationFact {
    /// Index into the file's `functions`.
    pub function: usize,
    /// Index into that function's `calls`.
    pub call: usize,
    /// The mutating method or assigned member: `push`, `set`, `name`.
    pub member: String,
    pub span: Span,
}

/// What one async function reads, writes, checks and awaits, in order.
#[derive(Clone, Debug)]
pub struct AsyncTrace {
    /// Index into the file's `functions`.
    pub function: usize,
    pub events: Vec<AsyncEvent>,
    /// A parameter named `signal` or typed `AbortSignal`, or a `p.signal` it reads.
    pub has_signal_param: bool,
    /// The function is a callback of a lock-family callee: `lock`, `withLock`, `mutex`, `transaction`.
    pub inside_lock: bool,
}

#[derive(Clone, Debug)]
pub struct AsyncEvent {
    pub kind: AsyncEventKind,
    /// The callee's last name, or the checked member: `readFile`, `has`.
    pub callee: String,
    /// The first argument as written.
    pub key: Option<String>,
    /// Who owns the object it acts on.
    pub receiver: Owner,
    /// The binding a read's result is assigned to.
    pub binds: Option<String>,
    /// The bindings its arguments read.
    pub uses: Vec<String>,
    /// Index into the function's `calls`.
    pub call: Option<usize>,
    pub span: Span,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AsyncEventKind {
    Read,
    Write,
    /// `m.has(k)`, `m.get(k)`, `exists(p)`, `access(p)`, `stat(p)`.
    Check,
    Await,
    /// A call that takes a signal, or `fetch`.
    SignalCall {
        passes_signal: bool,
    },
}

/// The head declarations' lineages through the history window.
#[derive(Clone, Debug, Default)]
pub struct Evolution {
    /// Per file, the lineages of its head declarations the window touched.
    pub lineages: Vec<Vec<Lineage>>,
    pub blobs_read: usize,
    pub blobs_skipped: usize,
}

/// The steps of one head declaration through the window.
#[derive(Clone, Debug)]
pub struct Lineage {
    pub subject: Subject,
    /// At head.
    pub span: Span,
    /// Newest first.
    pub steps: Vec<Step>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Subject {
    Function(String),
    Component(String),
    Class(String),
    Module,
    Type(String),
}

/// What one commit added to and removed from a declaration.
#[derive(Clone, Debug)]
pub struct Step {
    /// Index into `History::commits`.
    pub commit: usize,
    pub added: Delta,
    pub removed: Delta,
    /// After the commit.
    pub statements: u32,
    /// Percent of the body's element hashes this commit replaced.
    pub turnover: u8,
}

#[derive(Clone, Debug, Default)]
pub struct Delta {
    /// State cells, class fields or module state slots.
    pub cells: Vec<String>,
    pub decisions: Vec<(DecisionKind, u64)>,
    /// Type members, and whether each is optional.
    pub members: Vec<(String, bool)>,
}

/// The program's shape as a graph: package cycles, call clusters per file, function slices.
#[derive(Clone, Debug, Default)]
pub struct Geometry {
    /// In the order of their first crossing.
    pub package_cycles: Vec<PackageCycle>,
    /// Per file, its top-level callables connected by calls or shared module bindings.
    pub clusters: Vec<Vec<Cluster>>,
    pub slices: Vec<Slice>,
}

/// An import from one workspace package into another: importing file, index into its `imports`,
/// the import's span.
pub type Crossing = (FileId, usize, Span);

/// Workspace packages that import each other at runtime, directly or through each other.
#[derive(Clone, Debug)]
pub struct PackageCycle {
    /// Indices into `Workspace::packages`, sorted.
    pub packages: Vec<usize>,
    /// The earliest crossing between two of them, by file and position.
    pub first: Crossing,
    /// The shortest cycle through them, one crossing per edge.
    pub cycle: Vec<Crossing>,
}

#[derive(Clone, Debug)]
pub struct Cluster {
    /// Up to five names.
    pub members: Vec<String>,
    pub size: usize,
}

/// A function plus the file-private helpers only it calls.
#[derive(Clone, Debug)]
pub struct Slice {
    pub root: FunctionId,
    pub members: Vec<FunctionId>,
    /// Summed over the members.
    pub cognitive: u32,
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
    /// Cognitive complexity of the body alone.
    pub cognitive: u32,
    pub is_async: bool,
    pub is_generator: bool,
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
    /// Every name and literal as written and nested function bodies left out, with `masks` taken
    /// out: two elements that differ only by masks have the same `bare`.
    pub bare: u64,
    /// What it adds that can hide a finding without changing what the code does, in source order.
    pub masks: Vec<Mask>,
}

/// Code that hides a finding without changing what the code does.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Mask {
    /// The `void` operator.
    Void,
    /// `as T`, `<T>x` or a chain of them, as written: `as unknown as Row`.
    Cast(String),
    /// A non-null `!`.
    NonNull,
    /// A `try` whose `catch` is empty, or an empty `.catch(…)` callback.
    EmptyCatch { call: bool },
    /// `@ts-ignore` or `@ts-expect-error` on the element's lines or in the comments right above it.
    TypeCheckOff(&'static str),
    /// A `slopzero-ignore` directive there, with the rules it names.
    Suppression(Vec<String>),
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
    /// The members it destructures; empty unless it is an object pattern.
    pub members: Vec<PatternMember>,
}

/// A member of a destructuring parameter: `{ timeout = 10 }`.
#[derive(Clone, Debug)]
pub struct PatternMember {
    pub name: String,
    pub span: Span,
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
    /// What it passes at each position.
    pub shapes: Vec<ArgShape>,
    /// It spreads an argument, so its positions are not all known.
    pub spreads: bool,
    /// It throws away what the callee returns.
    pub discarded: bool,
}

/// What a call passes at one position.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ArgShape {
    Undefined,
    /// As written: `10`, `'utf8'`, `true`.
    Literal(String),
    /// An object literal's keys; `open` when it spreads.
    Object {
        keys: Vec<String>,
        open: bool,
    },
    Other,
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
    pub span: Span,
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
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Effects(u32);

impl Effects {
    pub const NONE: Effects = Effects(0);
    pub const ASSERTS: Effects = Effects(1);
    pub const RETRIES: Effects = Effects(1 << 1);
    /// Assigns or mutates what it did not create: module state, `this`, a parameter.
    pub const WRITES_OUTER: Effects = Effects(1 << 2);
    /// Reads time, randomness, the environment, the network, the DOM or the console.
    pub const IO: Effects = Effects(1 << 3);
    /// Awaits or yields.
    pub const AWAITS: Effects = Effects(1 << 4);
    /// Calls something the call graph does not resolve and no allowlist names.
    pub const UNKNOWN: Effects = Effects(1 << 5);
    pub const THROWS: Effects = Effects(1 << 6);
    /// Calls a platform function that blocks the thread: `readFileSync`, `execSync`.
    pub const BLOCKS: Effects = Effects(1 << 7);
    /// Returns a promise that may reject.
    pub const REJECTS: Effects = Effects(1 << 8);
    /// Registers a callback that runs later: a timer, a listener, a `.then`.
    pub const SCHEDULES: Effects = Effects(1 << 9);
    /// Returns, or stores in outer state, a handle it must release.
    pub const ACQUIRES: Effects = Effects(1 << 10);
    /// Calls a React hook, directly or through a function that does.
    pub const HOOKS: Effects = Effects(1 << 11);
    /// Writes a module-level or captured variable: a call clobbers the slots it names.
    pub const WRITES_SLOT: Effects = Effects(1 << 12);
    /// Writes a field or element of an object it did not allocate: a parameter, `this`, outer state.
    pub const WRITES_ELEM: Effects = Effects(1 << 13);
    /// Writes a global: `globalThis`, `window`, an undeclared name.
    pub const WRITES_GLOBAL: Effects = Effects(1 << 14);
    /// Suspends at an `await` or `yield` before it settles: other code may run in between.
    pub const EPOCH_AWAIT: Effects = Effects(1 << 15);
    /// Returns an object it allocated on every path: the caller owns the result.
    pub const OWNED_RETURN: Effects = Effects(1 << 16);
    /// Awaits, or attaches a rejection handler to, a promise a parameter passes in.
    pub const HANDLES_PROMISE: Effects = Effects(1 << 17);
    /// Returns one of its parameters, unchanged.
    pub const RETURNS_ARG: Effects = Effects(1 << 18);

    /// What a call may change in the caller's state: the facts an analysis must drop across it.
    pub const CLOBBERS: Effects = Effects(Self::WRITES_SLOT.0 | Self::WRITES_ELEM.0 | Self::WRITES_GLOBAL.0 | Self::EPOCH_AWAIT.0);
    /// What a caller does because it calls the function: the bits a call passes up. A callee's
    /// suspension is not the caller's: the caller suspends at its own `await`.
    pub const TRANSITIVE: Effects = Effects(
        Self::IO.0
            | Self::BLOCKS.0
            | Self::SCHEDULES.0
            | Self::ACQUIRES.0
            | Self::HOOKS.0
            | Self::WRITES_SLOT.0
            | Self::WRITES_GLOBAL.0
            | Self::UNKNOWN.0
            | Self::THROWS.0,
    );

    pub const fn has(self, other: Effects) -> bool {
        self.0 & other.0 == other.0
    }

    pub const fn any(self, other: Effects) -> bool {
        self.0 & other.0 != 0
    }

    pub const fn with(self, other: Effects) -> Effects {
        Effects(self.0 | other.0)
    }

    pub const fn without(self, other: Effects) -> Effects {
        Effects(self.0 & !other.0)
    }

    /// The bits of `self` that `mask` names.
    pub const fn only(self, mask: Effects) -> Effects {
        Effects(self.0 & mask.0)
    }

    pub const fn bits(self) -> u32 {
        self.0
    }

    pub const fn from_bits(bits: u32) -> Effects {
        Effects(bits)
    }

    /// Changes nothing the caller can see: no write outside its own objects, no I/O, no suspension,
    /// no callback kept, no handle, nothing unknown. It may throw.
    pub fn is_pure(self) -> bool {
        !self.any(Effects(
            Self::WRITES_OUTER.0
                | Self::IO.0
                | Self::BLOCKS.0
                | Self::AWAITS.0
                | Self::SCHEDULES.0
                | Self::ACQUIRES.0
                | Self::UNKNOWN.0
                | Self::CLOBBERS.0,
        ))
    }
}

/// Every function of the program, its statically resolved calls and their transitive effects.
#[derive(Default)]
pub struct CallGraph {
    pub semantics: std::sync::Arc<crate::program::semantics::Semantics>,
    /// `(file, index into its functions)`.
    pub functions: Vec<(FileId, usize)>,
    /// Per function, per call in `Function::calls`, the function it resolves to.
    pub targets: Vec<Vec<Option<FunctionId>>>,
    /// Per function, itself and the functions written inside it that run as part of it.
    pub inner: Vec<Vec<FunctionId>>,
    /// Per function, the function its `BodyShape::Forward` calls.
    pub forwards: Vec<Option<FunctionId>>,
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

/// How an import of a program file reaches it. Each question about imports reads the kinds it is
/// about: load order reads `Load`, a runtime dependency `Load` and `Dynamic`, reachability all but `Mock`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EdgeKind {
    /// Runs the target when the importer loads: a value import, `require()`, a bare import, a
    /// re-export that passes on a value, and under `verbatimModuleSyntax` every import without `type`.
    Load,
    /// `import()`: runs the target when the call does.
    Dynamic,
    /// Takes only types, which compile away.
    Type,
    /// `vi.mock()`, `jest.mock()`: names the target without running it.
    Mock,
}

/// Every import of the program that names one of its files.
#[derive(Clone, Debug, Default)]
pub struct ImportGraph {
    /// Per file, per import: the file of the program it names, and how; `None` outside the program.
    pub edges: Vec<Vec<Option<(FileId, EdgeKind)>>>,
    /// Per file, the files its `import.meta.glob` patterns match, with the pattern's position.
    pub globs: Vec<Vec<(FileId, Span)>>,
}

impl ImportGraph {
    /// The file of the program that import `import` of `file` names.
    pub fn target(&self, file: FileId, import: usize) -> Option<FileId> {
        self.edges[file][import].map(|(to, _)| to)
    }

    /// The imports of `file` that name a program file: index, target and kind.
    pub fn of(&self, file: FileId) -> impl Iterator<Item = (usize, FileId, EdgeKind)> + '_ {
        self.edges[file].iter().enumerate().filter_map(|(import, edge)| edge.map(|(to, kind)| (import, to, kind)))
    }

    /// Whether `from` imports `to`, in any way.
    pub fn imports(&self, from: FileId, to: FileId) -> bool {
        self.of(from).any(|(_, target, _)| target == to)
    }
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
    pub(crate) local: Vec<crate::program::Local>,
    pub(crate) checker: crate::front::oracle::Projects,
    /// Distributed state participants resolved for these exact source and type bindings.
    pub machines: crate::program::relations::MachineIndex,
    /// Per file, per import, in the same order.
    pub resolutions: Vec<Vec<Resolution>>,
    pub imports: ImportGraph,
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
    pub evolution: Evolution,
    pub geometry: Geometry,
    pub frontier: Frontier,
    pub demand: Demand,
    pub symbols: SymbolGraph,
    /// Per function of `calls.functions`: what calling it does, in terms of its parameters.
    pub summaries: Vec<Summary>,
    /// The `node_modules` files the program's calls reach, and their summaries.
    pub installed: crate::program::externals::Report,
    /// What the flow engines proved.
    pub flow: FlowResults,
    /// Cached `ci-typecheck-blind-spot` findings reused across `same_ci_layout` rebuilds.
    pub(crate) ci_findings: std::sync::Arc<[crate::finding::Finding]>,
    /// Cached per-rule `Run::Program` findings reused across incremental rebuilds when the
    /// edited connected component cannot trigger a proof engine.
    pub(crate) program_rule_findings: std::sync::Arc<std::collections::BTreeMap<&'static str, std::sync::Arc<[crate::finding::Finding]>>>,
}

/// An index into `SymbolGraph::decls`.
pub type DeclId = usize;

/// Every top-level declaration of the program and what it uses, resolved across files.
#[derive(Clone, Debug, Default)]
pub struct SymbolGraph {
    /// `(file, index into its decls)`, in file order.
    pub decls: Vec<(FileId, usize)>,
    /// Per declaration, what it uses.
    pub uses: Vec<Vec<Use>>,
    /// Per declaration, the declarations that use it.
    pub users: Vec<Vec<DeclId>>,
    /// Per file, re-exports and imports that load their target whatever the file uses: edges that
    /// belong to a file, not a declaration.
    pub file_uses: Vec<Vec<Use>>,
}

/// A use of a declaration, or of a whole module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Use {
    /// The declaration reached, through any chain of re-exports; `None` for a namespace, a whole
    /// module, or a name declared outside the program.
    pub target: Option<DeclId>,
    /// The file the import statement names (a barrel, or the target's own file); the user's own
    /// file for a local use.
    pub via: FileId,
    /// The import of the user's file it goes through, by index; `None` for a local use.
    pub import: Option<usize>,
    pub value: bool,
    pub at_load: bool,
}

/// The declarations every use of which is in the program.
#[derive(Clone, Debug, Default)]
pub struct Frontier {
    /// Per function of `CallGraph::functions`.
    pub closed: Vec<bool>,
    /// Closed interfaces and object aliases, by file and index into its `types`.
    pub closed_types: BTreeSet<(FileId, usize)>,
    pub coverage: Coverage,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Coverage {
    pub functions: u32,
    pub closed_functions: u32,
    pub calls: u32,
    pub resolved_calls: u32,
    pub types: u32,
    pub closed_types: u32,
}

/// Per closed declaration, the sites that feed it.
#[derive(Clone, Debug, Default)]
pub struct Demand {
    /// Per function: the calls that target it, as (caller, index into its `calls`).
    pub callers: Vec<Vec<(FunctionId, usize)>>,
    /// Per function that is a component: the JSX sites that render it, as (file, index into its `renders`).
    pub renders: Vec<Vec<(FileId, usize)>>,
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

    /// The ids of the file's functions, in the order of its `functions`.
    pub fn functions_of(&self, file: FileId) -> std::ops::Range<FunctionId> {
        let functions = &self.calls.functions;
        functions.partition_point(|(f, _)| *f < file)..functions.partition_point(|(f, _)| *f <= file)
    }

    /// The ids of the file's top-level declarations, in the order of its `decls`.
    pub fn decls_of(&self, file: FileId) -> std::ops::Range<DeclId> {
        let decls = &self.symbols.decls;
        decls.partition_point(|(f, _)| *f < file)..decls.partition_point(|(f, _)| *f <= file)
    }

    pub fn decl(&self, id: DeclId) -> &TopDecl {
        let (file, index) = self.symbols.decls[id];
        &self.files[file].decls[index]
    }

    /// The innermost function of `path` around `span`.
    pub fn function_at(&self, path: &RepoPath, span: Span) -> Option<FunctionId> {
        let file = self.file(path)?;
        let ids = self.functions_of(file);
        // Functions are in source order, so the last one around `span` is the innermost.
        self.files[file].functions.iter().rposition(|f| f.span.contains(span)).map(|index| ids.start + index)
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
