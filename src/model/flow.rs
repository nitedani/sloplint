//! The lowered form of function bodies and what the flow engines compute from it: per-function
//! summaries, library summaries and flow findings. Names no parser type.

use super::{Callee, Effects, FileId, FunctionId};
use crate::finding::{Changes, Evidence, Finding, SafeCase, Span, TraceStep};
use std::collections::BTreeMap;
use std::ops::Range;

/// A value inside one function: parameters first, then `this`, then variables and temporaries.
pub type Local = u32;
pub type BlockId = u32;
/// An index into the file's `atoms`.
pub type Atom = u32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Accessor {
    Get,
    Set,
}

/// One function body, lowered. Block 0 is the entry.
#[derive(Clone, Debug, Default)]
pub struct FlowBody {
    pub params: u16,
    pub rest: bool,
    pub accessor: Option<Accessor>,
    /// Catch block and span of its try statement.
    pub handlers: Vec<(BlockId, Span)>,
    /// Literal arrays of known length, including holes.
    pub array_lengths: BTreeMap<Local, usize>,
    /// A module export may use a different name from its live local binding.
    pub export_bindings: BTreeMap<String, Atom>,
    pub locals: Vec<LocalInfo>,
    pub ops: Vec<Op>,
    /// Per op, the source it came from.
    pub spans: Vec<Span>,
    pub blocks: Vec<Block>,
    /// The reachable blocks in reverse postorder, loop heads (targets of a back edge) marked. Every
    /// block comes after the blocks that reach it other than through a back edge, so one pass in
    /// this order sees each loop's head before its body: the weak topological order of the
    /// structured code the lowering emits.
    pub order: Vec<(BlockId, bool)>,
    /// A `with` statement makes name resolution dynamic.
    pub opaque: bool,
}

impl FlowBody {
    /// The local holding `this`.
    pub fn this(&self) -> Local {
        Local::from(self.params)
    }

    pub fn block_ops(&self, block: BlockId) -> impl Iterator<Item = (u32, &Op)> + '_ {
        let range = self.blocks[block as usize].ops.clone();
        range.map(|i| (i, &self.ops[i as usize]))
    }

    /// The blocks control reaches from `block` without a throw.
    pub fn successors(&self, block: BlockId) -> impl Iterator<Item = BlockId> + use<> {
        let (a, b) = match self.blocks[block as usize].term {
            Term::Goto(to) => (Some(to), None),
            Term::Branch { then, otherwise, .. } => (Some(then), Some(otherwise)),
            Term::Return(_) | Term::Throw(_) | Term::Unreachable => (None, None),
        };
        a.into_iter().chain(b)
    }
}

#[derive(Clone, Debug)]
pub struct LocalInfo {
    /// The variable's name, an atom of the file; `None` for a temporary.
    pub name: Option<Atom>,
    pub span: Span,
    /// What the syntax says the value is: a literal, `new Map()`, an annotation.
    pub tag: TyTag,
    /// A closure written inside the function reads or writes it.
    pub captured: bool,
}

#[derive(Clone, Debug)]
pub struct Block {
    pub ops: Range<u32>,
    pub term: Term,
    /// Where a throw inside this block lands: the innermost `catch`, or a copy of the innermost
    /// `finally` that rethrows; `None` leaves the function.
    pub unwind: Option<BlockId>,
    /// The source of the terminator: the `return`, the branch's test, the `throw`.
    pub span: Span,
}

/// How a block ends. A `finally` is lowered once per way into it (normal completion, a throw, each
/// `return`, `break` or `continue` that crosses it), so every edge is explicit.
#[derive(Clone, Debug)]
pub enum Term {
    Goto(BlockId),
    Branch { on: Local, test: Test, then: BlockId, otherwise: BlockId },
    Return(Option<Local>),
    Throw(Local),
    Unreachable,
}

/// What a branch asks of its operand, so a domain can narrow on both edges.
#[derive(Clone, Debug, PartialEq)]
pub enum Test {
    /// `if (x)`.
    Truthy,
    /// `x == null`: holds for `null` and `undefined`.
    Nullish,
    /// `x === null`.
    Null,
    /// `x === undefined`, `typeof x === 'undefined'`.
    Undefined,
    /// `x === other`, or `x == other` when not `strict`.
    Eq {
        other: Local,
        strict: bool,
    },
    /// `typeof x === 'object'`: the atom is the string compared with.
    TypeOf(Atom),
    InstanceOf(Local),
    /// `key in x`.
    In {
        key: Local,
    },
    /// `x < other`.
    Compare(Cmp, Local),
    /// The call at `ops[i]` returned truthy and took the operand as its first argument: `Array.isArray(x)`.
    Call(u32),
    /// A `for…of` or `for…in` over the operand has another element.
    More,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cmp {
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Clone, Debug)]
pub enum Op {
    Const {
        to: Local,
        value: Const,
    },
    /// A new object, array, class, regex or JSX element: an allocation site.
    Alloc {
        to: Local,
        kind: AllocKind,
    },
    Copy {
        to: Local,
        from: Local,
    },
    Load {
        to: Local,
        base: Local,
        key: Key,
    },
    Store {
        base: Local,
        key: Key,
        from: Local,
    },
    /// `delete base[key]`.
    Delete {
        to: Local,
        base: Local,
        key: Key,
    },
    /// Module-level, captured or global state.
    LoadOuter {
        to: Local,
        slot: Slot,
    },
    StoreOuter {
        slot: Slot,
        from: Local,
    },
    Unary {
        to: Local,
        op: UnOp,
        a: Local,
    },
    Binary {
        to: Local,
        op: BinOp,
        a: Local,
        b: Local,
    },
    /// A template literal or a `+` chain with a string piece: literal pieces and holes, in order.
    Concat {
        to: Local,
        parts: Vec<Piece>,
    },
    /// Copies `from` into `to`: own enumerable properties when `shallow` (`{ ...from }`), otherwise
    /// the elements it iterates (`[...from]`).
    Spread {
        to: Local,
        from: Local,
        shallow: bool,
    },
    /// `site` is the call's byte offset: the allocation site of what `new` returns.
    Call {
        to: Local,
        callee: CalleeRef,
        this: Option<Local>,
        args: Vec<Arg>,
        new: bool,
    },
    Await {
        to: Local,
        of: Local,
    },
    Yield {
        to: Local,
        of: Option<Local>,
        delegate: bool,
    },
    /// The next element (or key, when `keys`) of a `for…of` (`for…in`) over `of`.
    Iterate {
        to: Local,
        of: Local,
        keys: bool,
    },
    /// A function value; `function` indexes the file's `functions`.
    Closure {
        to: Local,
        function: usize,
    },
    /// `x!`, `x as T`, `<T>x`, `x satisfies T`: the value is unchanged, the claim is recorded.
    Assert {
        to: Local,
        from: Local,
        claim: Claim,
    },
    /// The first op of a handler: the value the throw carried in.
    Catch {
        to: Local,
    },
}

impl Op {
    /// The local the op defines, if any.
    pub fn defines(&self) -> Option<Local> {
        match *self {
            Op::Const { to, .. }
            | Op::Alloc { to, .. }
            | Op::Copy { to, .. }
            | Op::Load { to, .. }
            | Op::Delete { to, .. }
            | Op::LoadOuter { to, .. }
            | Op::Unary { to, .. }
            | Op::Binary { to, .. }
            | Op::Concat { to, .. }
            | Op::Spread { to, .. }
            | Op::Call { to, .. }
            | Op::Await { to, .. }
            | Op::Yield { to, .. }
            | Op::Iterate { to, .. }
            | Op::Closure { to, .. }
            | Op::Assert { to, .. }
            | Op::Catch { to } => Some(to),
            Op::Store { .. } | Op::StoreOuter { .. } => None,
        }
    }

    /// The locals the op reads.
    pub fn uses(&self) -> Vec<Local> {
        let key = |key: &Key| match key {
            Key::Dynamic(k) => Some(*k),
            Key::Static(_) | Key::Index(_) => None,
        };
        match self {
            Op::Const { .. } | Op::Alloc { .. } | Op::LoadOuter { .. } | Op::Closure { .. } | Op::Catch { .. } => Vec::new(),
            Op::Copy { from, .. } | Op::Assert { from, .. } | Op::StoreOuter { from, .. } => vec![*from],
            Op::Load { base, key: k, .. } | Op::Delete { base, key: k, .. } => std::iter::once(*base).chain(key(k)).collect(),
            Op::Store { base, key: k, from } => [*base, *from].into_iter().chain(key(k)).collect(),
            Op::Unary { a, .. } => vec![*a],
            Op::Binary { a, b, .. } => vec![*a, *b],
            Op::Concat { parts, .. } => parts.iter().filter_map(|p| if let Piece::Hole(h) = p { Some(*h) } else { None }).collect(),
            Op::Spread { to, from, .. } => vec![*to, *from],
            Op::Call { callee, this, args, .. } => {
                let callee = if let CalleeRef::Value(v) = callee { Some(*v) } else { None };
                callee.into_iter().chain(*this).chain(args.iter().map(|a| a.value)).collect()
            }
            Op::Await { of, .. } | Op::Iterate { of, .. } => vec![*of],
            Op::Yield { of, .. } => of.iter().copied().collect(),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Const {
    Undefined,
    Null,
    Bool(bool),
    Number(f64),
    BigInt(Atom),
    String(Atom),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AllocKind {
    Object,
    Array,
    Class,
    /// Indexes the file's `regexes`.
    Regex(u32),
    Jsx,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    Not,
    Neg,
    Plus,
    BitNot,
    TypeOf,
    Void,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Exp,
    Shl,
    Shr,
    UShr,
    BitAnd,
    BitOr,
    BitXor,
    Eq,
    NotEq,
    StrictEq,
    StrictNotEq,
    Lt,
    Le,
    Gt,
    Ge,
    In,
    InstanceOf,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Claim {
    /// `x!`.
    NonNull,
    /// `x as T`, `<T>x`: the tag `T` names, `Unknown` when it names none.
    As(TyTag),
    /// `x as const`.
    Const,
    /// `x satisfies T`.
    Satisfies,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Key {
    /// `o.name`, `o['name']`, `o.#name`.
    Static(Atom),
    /// `o[2]`.
    Index(u32),
    Dynamic(Local),
}

/// State outside the function.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Slot {
    /// A module-level binding of the same file, by name.
    Module(Atom),
    /// A variable of an enclosing function, by its index in the file's `functions` and its local there.
    Captured { function: usize, local: Local },
    /// An undeclared name: `window`, `process`, `Math`.
    Global(Atom),
    /// A binding `imports[import]` brings in: the imported name, `*` for a namespace.
    Import { import: usize, name: Atom },
}

#[derive(Clone, Debug, PartialEq)]
pub enum CalleeRef {
    /// Index into the function's `Function::calls`, so `CallGraph::targets` resolves it.
    Site(u32),
    /// A method of a value the call graph does not record: resolved through the receiver's tag and
    /// the platform table.
    Member {
        key: Atom,
    },
    /// `new Map()`, `Symbol()`: an undeclared name, resolved through the platform table.
    Global(Atom),
    Value(Local),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Piece {
    Text(Atom),
    Hole(Local),
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Arg {
    pub value: Local,
    pub spread: bool,
}

/// What is known about a value's type without asking the checker.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub enum TyTag {
    #[default]
    Unknown,
    Undefined,
    Null,
    Bool,
    Number,
    BigInt,
    String,
    Symbol,
    Array,
    Map,
    Set,
    WeakRef,
    Promise,
    Function,
    Regex,
    Date,
    Error,
    /// A `{…}` literal or a type written as an object or `Record`: its prototype is `Object.prototype`.
    PlainObject,
    /// `Object.create(null)` or a class instance: no dictionary hazard.
    OtherObject,
    /// A handle of the platform table: `Response`, `Readable`, `FileHandle`, `AbortController`, a timer id, …
    Handle(u16),
}

/// A regex literal as written.
#[derive(Clone, Debug)]
pub struct RegexLiteral {
    pub pattern: String,
    pub flags: String,
    /// The module-level `const` that holds it, for a literal outside every function.
    pub module: Option<String>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct OracleConfig {
    pub path: Option<String>,
    pub strict_null_checks: bool,
    pub no_unchecked_indexed_access: bool,
    pub exact_optional_property_types: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TupleBounds {
    pub required: u32,
    pub maximum: Option<u32>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Completeness {
    Known,
    Any,
    Unknown,
    Unreachable,
    Assertion,
    #[default]
    MissingNode,
}

/// The same owned answer is kept on the file and returned to individual queries.
pub type OracleType = TypeEvidence;

/// What the TypeScript checker infers for one expression or binding.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct TypeEvidence {
    /// Type at the declaration before flow narrowing at this use.
    pub declared: Option<(TyTag, Nullability)>,
    /// Source of the constraint, independent of any implementation that satisfies it.
    pub declaration: Option<(FileId, u32)>,
    pub bundled: bool,
    pub optional_call: bool,
    pub tuple_bounds: Option<TupleBounds>,
    /// All declarations and implementations, including ambiguous dispatch.
    pub callee_candidates: Vec<(FileId, u32)>,
    /// A null initializer observed through this selector's store registration.
    pub initial_state: Option<(FileId, Span)>,
    pub config: std::sync::Arc<OracleConfig>,
    pub completeness: Completeness,
    pub reason: Option<&'static str>,
    /// The tag of the type without `null` and `undefined`.
    pub tag: TyTag,
    /// Which of `null` and `undefined` the type includes; `NonNull` for `any` and `unknown`, which claim nothing.
    pub nullability: Nullability,
    pub is_any: bool,
    pub is_unknown: bool,
    /// `never`: no value gets here.
    pub is_never: bool,
    /// A tuple's required prefix length; its tag is `Array`.
    pub tuple: Option<u32>,
    /// The members of a type that is a literal or a union of literals, without `null` and `undefined`, in the
    /// checker's order: by kind, then by value.
    pub literals: Vec<Literal>,
    /// Reading an element of it by index or key may give `undefined` although the type does not say
    /// so: an array, a tuple's rest, a type with an index signature (`noUncheckedIndexedAccess` off).
    pub index_element_nullable: bool,
    /// A type callers hand over to be changed: a builder, a context, a request or a response.
    pub is_contract_mutable: bool,
    /// The unique implementation or declaration. Open dispatch supplies no single target.
    pub callee: Option<(FileId, u32)>,
}

impl OracleType {
    /// The type includes `null` or `undefined`.
    #[allow(dead_code, reason = "the oracle integration tests read it and the unit tests do not, so no expect holds in both")]
    pub fn nullable(&self) -> bool {
        self.nullability != Nullability::NonNull
    }
}

/// Which of `null` and `undefined` a type includes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Nullability {
    #[default]
    NonNull,
    NullOnly,
    /// `undefined` or `void`, not `null`: an optional property, `Map.get`, `Array.find`.
    MaybeUndefined,
    /// Both `null` and `undefined`.
    Nullable,
}

/// One member of a literal type.
#[derive(Clone, Debug, PartialEq)]
pub enum Literal {
    Bool(bool),
    Number(f64),
    /// Its decimal digits, with a leading `-` when negative.
    BigInt(String),
    String(String),
}

/// What calling a function does, in terms of its parameters.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Summary {
    /// What the function, the functions written inside it and every function they call do.
    pub effects: Effects,
    /// For a function whose body only forwards its parameters: where the chain of forwarders ends.
    pub forwards_to: Option<FunctionId>,
    /// One entry per formal, including the rest parameter.
    pub params: Vec<ParamFact>,
    pub this: ParamFact,
    pub ret: ReturnFact,
    /// In slot order.
    pub outer: Vec<OuterFact>,
    pub throws: Throws,
    pub trust: Trust,
}

impl Summary {
    pub fn param(&self, index: usize) -> Option<&ParamFact> {
        self.params.get(index)
    }
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct ParamFact {
    pub mutates: Mutation,
    pub escapes: Escape,
    pub invoked: Invoked,
    /// To the return value: which taint kinds survive, which sanitizers were applied.
    pub flows: TaintFlow,
    /// At most 4.
    pub sinks: Vec<SinkUse>,
    pub releases: Option<Protocol>,
    /// Called as a resolve or reject function on every normal path.
    pub settles: bool,
    pub tested: Tested,
    /// Read through without a nullish test on some path.
    pub deref: bool,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub enum MutationKind {
    #[default]
    None,
    /// `push`, `set`, `add`: grows what it was given.
    Appends,
    /// `sort`, `reverse`, `splice`, `shift`: changes the order or drops elements in place.
    Reorders,
    /// A store, `delete`, `Object.assign`.
    Writes,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Mutation {
    pub kind: MutationKind,
    /// The fields written through, at most two deep: empty for the object itself.
    pub path: Vec<String>,
    pub span: Option<Span>,
}

/// Where a parameter's value goes besides being read.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Escape {
    pub returned: bool,
    /// Into outer state or a field of an object the function did not allocate.
    pub stored: bool,
    /// By a closure that may run after the call returns.
    pub captured: bool,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Invoked {
    /// Called before the function returns.
    pub now: bool,
    /// Kept and called later: a timer, a listener, a stored callback.
    pub later: bool,
    /// What it returns is thrown away.
    pub result_dropped: bool,
}

/// A set of taint kinds, each the grammar of the text a value carries.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct TaintSet(pub u8);

impl TaintSet {
    pub const URL: TaintSet = TaintSet(1);
    pub const REQUEST: TaintSet = TaintSet(1 << 1);
    pub const PATH: TaintSet = TaintSet(1 << 2);
    pub const TEXT: TaintSet = TaintSet(1 << 3);
    pub const STORAGE: TaintSet = TaintSet(1 << 4);
    pub const SECRET: TaintSet = TaintSet(1 << 5);
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TaintFlow {
    pub survives: TaintSet,
    /// Bits of the sanitizers applied on the way, as the taint domain numbers them.
    pub sanitized: u16,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SinkKind {
    Shell,
    Code,
    Html,
    FsPath,
    Fetch,
    Pattern,
}

#[derive(Clone, Debug, PartialEq)]
pub struct SinkUse {
    pub kind: SinkKind,
    /// The parse context of the hole, as the sink's tokenizer numbers it.
    pub context: u8,
    /// The range a numeric argument must lie in.
    pub contract: Option<(f64, f64)>,
    pub span: Span,
}

/// An acquire and release pair of the platform table, by index.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Protocol(pub u16);

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Tested {
    pub truthy: bool,
    pub nullish: bool,
    pub identity: bool,
    /// Used as a key: `o[p]`, `p in o`, `map.get(p)`.
    pub key: bool,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct ReturnFact {
    pub tag: TyTag,
    pub nullish: Nullish,
    /// The falsy constants some `return` yields on purpose, with spans.
    pub falsy: FalsySet,
    pub origin: Origin,
    /// Taint the result carries without any parameter.
    pub taint: TaintSet,
    pub acquires: Option<Protocol>,
    /// The returned function or object releases what this call acquired, proved from the body.
    pub disposer: bool,
    pub promise: PromiseFact,
}

/// Which nullish values a function returns on purpose, each with one witness.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Nullish {
    pub null: Option<Span>,
    pub undefined: Option<Span>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FalsySet {
    pub empty_string: Option<Span>,
    pub zero: Option<Span>,
    pub nan: Option<Span>,
    pub r#false: Option<Span>,
}

/// Where a returned object comes from.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Origin {
    /// Nothing is proved: rules that need an origin are silent (I2).
    #[default]
    Unknown,
    /// Allocated by the function or by a callee that returns a fresh object, on every path.
    Fresh,
    /// The parameter itself.
    Param(u8),
    /// An object reachable from a parameter's fields.
    ParamField(u8),
    /// A position that does not fit the byte-sized origin read by older domains.
    WideParam {
        index: usize,
        field: bool,
    },
    /// Module-level or captured state.
    Outer,
    /// A thrown value.
    Caught,
    Mixed,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum PromiseFact {
    #[default]
    NotAPromise,
    Settles,
    MayReject,
}

#[derive(Clone, Debug, PartialEq)]
pub struct OuterFact {
    pub file: FileId,
    pub slot: Slot,
    pub access: Access,
    /// The write stores a value derived from this parameter.
    pub from_param: Option<usize>,
    pub tick: Tick,
    pub restored: Restore,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    Read,
    Write,
    ReadWrite,
}

/// When an access happens, relative to the call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tick {
    Same,
    AfterAwait,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Restore {
    Never,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Throws {
    #[default]
    Never,
    May {
        sync: bool,
        rejects: bool,
        /// Every value thrown is an `Error`.
        errors_only: bool,
    },
}

impl Throws {
    pub fn may(self) -> bool {
        self != Throws::Never
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Trust {
    #[default]
    Exact,
    /// A bound was hit: treated as unknown.
    Truncated,
    /// Not lowered: treated as unknown.
    Opaque,
}

/// A finding a syntax pack cannot decide without summaries.
#[derive(Clone, Debug)]
pub struct Pending {
    pub finding: Finding,
    /// The finding is dropped when any of these holds.
    pub unless: Vec<Unless>,
}

/// Each names the call at `site` of the function around the finding: what its callee's summary must
/// not say.
#[derive(Clone, Debug)]
pub enum Unless {
    Impure { site: crate::program::places::Site },
    Throws { site: crate::program::places::Site },
}

/// The complete path a flow finding proves.
#[derive(Clone, Debug, Default)]
pub struct Trace {
    pub steps: Vec<TraceStep>,
    /// The input that triggers the fault: `"throw null"`, `"constructor"`, `"#a#b"`.
    pub input: Option<String>,
    pub changes: Changes,
    pub safe: Option<Box<SafeCase>>,
    pub reason: Option<String>,
}

impl Trace {
    pub fn new(steps: Vec<TraceStep>, input: Option<String>) -> Self {
        Self { steps, input, ..Self::default() }
    }

    pub fn attach(&self, finding: &mut Finding) {
        finding.trace.clone_from(&self.steps);
        finding.evidence =
            Evidence { input: self.input.clone(), reason: self.reason.clone(), changes: self.changes.clone(), safe: self.safe.clone() };
    }
}

/// Minimal per-function metadata kept for a demand-loaded `node_modules` file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LibraryFunction {
    pub name: Option<String>,
    pub label: String,
    pub span: Span,
    pub is_async: bool,
    pub has_flow: bool,
    pub returns_value: bool,
}

/// Minimal per-file metadata kept for a demand-loaded `node_modules` file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LibraryFile {
    pub path: super::RepoPath,
    pub functions: Vec<LibraryFunction>,
}

/// The `node_modules` files the program's calls reach, lowered and summarized. Never linted.
#[derive(Default)]
pub struct LibrarySummaries {
    /// Each loaded file's compact metadata (without pinning full AST/flow IR in RAM).
    pub files: Vec<LibraryFile>,
    /// `(index into files, index into its functions)`.
    pub functions: Vec<(usize, usize)>,
    /// Per entry of `functions`.
    pub summaries: Vec<Summary>,
    /// Per importing file and import, per name it calls: the library function, by index into `functions`.
    pub entries: BTreeMap<(FileId, usize), BTreeMap<String, usize>>,
    /// Exports the program calls into `node_modules`, and how many of them got a summary.
    pub demanded: u32,
    pub summarized: u32,
    /// Packages the program calls into, and how many of them got a summary for some export.
    pub packages_demanded: u32,
    pub packages_summarized: u32,
    /// Files read from `node_modules`.
    pub files_loaded: u32,
    /// A count bound stopped the reading: what lies past it is unknown.
    pub truncated: bool,
}

impl LibrarySummaries {
    /// The library function a call of the program reaches, by index into `functions`, and its summary.
    pub fn callee(&self, file: FileId, callee: &Callee) -> Option<(usize, &Summary)> {
        let Callee::Import { import, name } = callee else { return None };
        let index = *self.entries.get(&(file, *import))?.get(name)?;
        Some((index, &self.summaries[index]))
    }
}

/// What the flow engines found, and how much of the program they could read.
#[derive(Default)]
pub struct FlowResults {
    pub findings: Vec<FlowFinding>,
    /// Functions lowered, and of those, opaque.
    pub lowered: u32,
    pub opaque: u32,
}

#[derive(Clone, Debug)]
pub struct FlowFinding {
    pub kind: FlowKind,
    pub function: FunctionId,
    pub span: Span,
    pub message: String,
    pub trace: Trace,
}

/// The fault a flow finding proves: one per flow rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FlowKind {
    // Engine 1: values.
    FalsyCaughtValue,
    MeaningfulFalsyConflation,
    PrototypeChainLookup,
    NumericContractViolation,
    NullDerefOnFeasiblePath,
    LossySplitIndex,
    PartialFunctionOnExternalText,
    SharedConstantMutation,
    ErrorEnumerationLoss,
    ExplicitUndefinedOverride,
    LossyJsonStringify,
    InvalidLoopDirection,
    UnmodifiedLoopCondition,
    SingleIterationLoop,
    LoopMutationIndexSkip,
    UnassignedVariableRead,
    DeadOverwriteBeforeRead,
    UnconditionalRecursion,
    BrokenSortComparator,
    UncheckedIndexDeref,
    AliasedInputMutation,
    NullableGuardGapOnAny,
    // Engine 2: taint.
    UnescapedTemplateContext,
    UrlAuthorityInjection,
    RequestForgery,
    IncompleteUrlHostCheck,
    PathTraversalFsSink,
    PrefixContainmentWithoutBoundary,
    UnsafeDynamicRegexp,
    GlobPatternInjection,
    EvalOrScriptUrl,
    UnvalidatedPostmessageOrigin,
    TimingUnsafeSecretCompare,
    WeakCrypto,
    // Engine 3: protocols, settlement, ticks.
    ResourceLeakOnErrorPath,
    UseAfterClose,
    UncheckedFetchStatus,
    DroppedDisposer,
    StreamPipeUnhandledError,
    ReentrantAcquire,
    UnboundedRetentionChain,
    UnhandledNodeCallbackError,
    SyncIoInAsyncHandler,
    UnsettledPromise,
    DelayedRejection,
    DroppedCallbackPromise,
    AmbientStateAcrossAwait,
    DirectStateOrPropMutation,
    RenderPhaseImpurityOrRefAccess,
    InvalidDomEventUsage,
    StaleStateInDeferredCallback,
    UnstableDepEffectLoop,
    // Engine 2's proofs for rules whose own check reads one expression: they reach its sink through
    // variables and calls.
    CommandInjection,
    UnsafeHtmlSink,
    PrototypePollutionKey,
    RawSql,
    ImpliedEval,
    /// A regex that backtracks polynomially, run on text from outside the program.
    CatastrophicRegex,
}
