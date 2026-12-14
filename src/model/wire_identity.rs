//! Plain-data facts for wire-identity injectivity and binary truncation collision analysis.

use crate::finding::Span;

/// All wire-identity facts extracted from one source file.
#[derive(Clone, Debug, Default)]
pub struct WireIdentityFacts {
    /// Functions, methods, or constructors that directly pack a parameter into 8 or 16 bits.
    pub encoders: Vec<WireEncoderFact>,
    /// Parameter-to-argument forwarding edges between callables.
    pub forward_edges: Vec<WireForwardEdge>,
    /// Class constructor parameter -> `this.<field>` writes.
    pub class_field_assigns: Vec<ClassFieldAssign>,
    /// Class method reads of `this.<field>` passed to a call or directly encoded.
    pub class_field_uses: Vec<ClassFieldUse>,
    /// Admission/validation checks on a parameter, local variable, or object property.
    pub admissions: Vec<AdmissionCheck>,
    /// Sites where a local/parameter or object property flows into a call or direct wire encode.
    pub value_flows: Vec<ValueFlowSite>,
    /// Calls to a predicate function inside a guard (`if (!isValid(x)) throw` or `if (isValid(x))`).
    pub predicate_guards: Vec<PredicateGuardSite>,
}

/// Identifies a callable definition within a file.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CallableKey {
    /// Function declaration, function expression, or `const f = (...) => ...`.
    Function(String),
    /// Property method on an exported or local object literal (`encode.text`).
    ObjectMethod { object: String, method: String },
    /// Class constructor (`new IndexedPeer(...)`).
    ClassCtor(String),
    /// Method on a class (`Mux.attachChannel`).
    ClassMethod { class: String, method: String },
}

/// Syntactic call target recorded in the front end, resolved across imports in the rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WireCallRef {
    /// Direct call `fnName(...)`.
    Direct { name: String, import: Option<(usize, String)> },
    /// Member call `obj.method(...)` or `this.method(...)`.
    Member { object: String, is_this: bool, method: String, import: Option<(usize, String)> },
    /// Constructor call `new ClassName(...)`.
    New { class_name: String, import: Option<(usize, String)> },
}

/// A callable parameter directly packed into an 8-bit or 16-bit binary wire slot.
#[derive(Clone, Debug)]
pub struct WireEncoderFact {
    pub callable: CallableKey,
    pub param_index: usize,
    pub param_name: String,
    pub width_bits: u8,
    pub span: Span,
    pub anchor: String,
}

/// A parameter of `caller` forwarded unmodified to `callee` at `callee_arg`.
#[derive(Clone, Debug)]
pub struct WireForwardEdge {
    pub caller: CallableKey,
    pub caller_param: usize,
    pub callee: WireCallRef,
    pub callee_arg: usize,
    pub wrapped: bool,
}

/// A class constructor parameter stored onto `this.<field>`.
#[derive(Clone, Debug)]
pub struct ClassFieldAssign {
    pub class: String,
    pub param_index: usize,
    pub param_name: String,
    pub field_name: String,
}

/// A class method passing `this.<field>` to a call or directly encoding it.
#[derive(Clone, Debug)]
pub struct ClassFieldUse {
    pub class: String,
    pub field_name: String,
    pub sink: FlowSink,
    pub wrapped: bool,
    pub span: Span,
}

/// Where a value flows: either directly into a binary wire encoding or into a callable argument.
#[derive(Clone, Debug)]
pub enum FlowSink {
    DirectEncode { width_bits: u8, anchor: String },
    CallArg { callee: WireCallRef, arg_index: usize },
}

/// What value an admission check constrains or a flow site reads.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum CheckedTarget {
    /// A parameter or local variable inside the enclosing callable.
    Local { name: String, param_index: Option<usize> },
    /// A property access `<obj>.<prop>` (e.g. `entry.ix`).
    Property { prop: String, object_hint: Option<String> },
}

/// One atomic integer constraint extracted from an admission condition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IntConstraint {
    /// `Number.isInteger(x)`
    IsInteger,
    /// `Number.isSafeInteger(x)`
    IsSafeInteger,
    /// `typeof x === 'number'`
    IsNumber,
    /// `x >= k`
    Ge(i128),
    /// `x > k`
    Gt(i128),
    /// `x <= k`
    Le(i128),
    /// `x < k`
    Lt(i128),
    /// `x === k`
    Eq(i128),
    /// `x !== k`
    Ne(i128),
}

/// A boolean formula over atomic integer constraints on a single target.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConstraintExpr {
    Atom(IntConstraint),
    Not(Box<ConstraintExpr>),
    And(Vec<ConstraintExpr>),
    Or(Vec<ConstraintExpr>),
    /// An unrelated or opaque condition (treated conservatively: neutral in conjunctions).
    Unknown,
}

/// Rewrite shape for synthesizing a lossless-prefix upper-bound guard.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GuardRewriteKind {
    /// Rejection guard `if (!Number.isInteger(x) || x < 0)` -> append ` || <x> > 0xffff` (or `0xff`).
    RejectOr,
    /// Acceptance predicate `Number.isInteger(x) && x >= 0` -> append ` && <x> <= 0xffff` (or `0xff`).
    AcceptAnd,
}

/// Exact insertion metadata for synthesizing an upper-bound guard.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GuardRewriteSite {
    pub kind: GuardRewriteKind,
    /// Byte offset where ` || x > 0xffff` or ` && x <= 0xffff` is inserted.
    pub insert_at: u32,
    /// Exact source slice of the checked expression (e.g. `entry.ix` or `slotId`).
    pub value_expr: String,
}

/// An admission or validation check constraining a numeric target.
#[derive(Clone, Debug)]
pub struct AdmissionCheck {
    pub enclosing: CallableKey,
    pub target: CheckedTarget,
    /// Display expression for finding messages (e.g. `entry.ix`, `slotId`).
    pub expr_text: String,
    /// Accepted-domain constraint formula (already negated for `if (bad) throw` guards).
    pub accepted: ConstraintExpr,
    /// True if this check is a boolean predicate function returning the acceptance condition.
    pub is_return_predicate: bool,
    /// True if `Number.isInteger` / `Number.isSafeInteger` / `typeof === 'number'` appeared.
    pub has_numeric_check: bool,
    /// Span of the admission guard (where the finding is reported).
    pub span: Span,
    /// Enclosing statement/function anchor.
    pub anchor: String,
    /// Optional crisp rewrite site for the lossless-prefix guard solver.
    pub rewrite: Option<GuardRewriteSite>,
    /// Byte span of the block/scope where this admission holds (for matching local flows).
    pub scope_span: Span,
}

/// A site where a local, parameter, or object property flows into a wire encoder or callable.
#[derive(Clone, Debug)]
pub struct ValueFlowSite {
    pub enclosing: CallableKey,
    pub target: CheckedTarget,
    pub sink: FlowSink,
    pub wrapped: bool,
    pub span: Span,
}

/// A guard calling a predicate function (`if (!isValid(x)) throw` or `if (isValid(x)) { ... }`).
#[derive(Clone, Debug)]
pub struct PredicateGuardSite {
    pub enclosing: CallableKey,
    pub callee: WireCallRef,
    pub arg_index: usize,
    pub target: CheckedTarget,
    pub scope_span: Span,
}
