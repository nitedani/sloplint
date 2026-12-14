//! Plain-data facts for SQL transaction membership propagation analysis (`transaction-id-lost`).

use crate::finding::Span;

/// All transaction-membership facts extracted from one source file.
#[derive(Clone, Debug, Default)]
pub struct TransactionFacts {
    /// Class declarations with their constructor fields, transaction lifecycle, and query methods.
    pub classes: Vec<TxClassFact>,
    /// Prepared-query / driver-command wrapper classes that forward a constructor arg to a driver sink.
    pub prepared_classes: Vec<PreparedQueryFact>,
    /// Method calls across the file that may invoke a session's prepare/execute method or a builder wrapper.
    pub method_calls: Vec<SessionCallFact>,
}

/// Class metadata and transaction-token lifecycle facts.
#[derive(Clone, Debug)]
pub struct TxClassFact {
    pub name: String,
    /// Optional superclass name (`class AwsDataApiSession extends PgSession`).
    pub superclass: Option<String>,
    /// Implemented interface names (`implements DbSession`).
    pub implements: Vec<String>,
    /// Fields initialized from constructor parameters (`readonly transactionId?: string`, `this.txId = txId`, `this.#txId = txId`).
    pub ctor_fields: Vec<CtorFieldFact>,
    /// Evidence that a begin operation produces a token stored into a child instance of this class (or `this.<field>`).
    pub begin_spawns: Vec<BeginSpawnFact>,
    /// Field names (`this.<field>`) consumed by a commit or rollback operation on this class.
    pub terminal_fields: Vec<String>,
    /// Query-preparation or execution methods on this class that forward an argument into a prepared query or driver command.
    pub query_methods: Vec<QueryMethodFact>,
}

/// A class field initialized from a constructor parameter.
#[derive(Clone, Debug)]
pub struct CtorFieldFact {
    /// Field name without `this.` prefix; private fields keep `#` prefix (e.g. `transactionId` or `#txId`).
    pub field_name: String,
    /// Constructor parameter index that initializes this field.
    pub ctor_param_index: usize,
}

/// Proof that a begin operation creates a transaction token bound onto a scoped session instance.
#[derive(Clone, Debug)]
pub struct BeginSpawnFact {
    pub method_name: String,
    /// Constructor argument index where the begin token is passed to `new <SelfClass>(...)`, if child-scoped.
    pub target_ctor_arg: Option<usize>,
    /// Direct `this.<field>` assigned from begin token, if mutated in place.
    pub target_field: Option<String>,
    /// True when the same method also passes the begin token to a commit or rollback operation.
    pub has_commit_or_rollback: bool,
    pub span: Span,
}

/// A prepared-query wrapper class whose constructor forwards a parameter to a driver command or call.
#[derive(Clone, Debug)]
pub struct PreparedQueryFact {
    pub class_name: String,
    pub tx_slots: Vec<PreparedTxSlot>,
}

/// One constructor parameter of a prepared-query class that flows into a driver command or call.
#[derive(Clone, Debug)]
pub struct PreparedTxSlot {
    pub ctor_param_index: usize,
    pub ctor_param_name: String,
    /// Property key if passed inside an object literal to the command/call (e.g. `transactionId`, `txToken`).
    pub command_prop: Option<String>,
    /// Display name of the driver command or call (e.g. `ExecuteStatementCommand`, `driver.execute`).
    pub driver_sink: String,
    pub span: Span,
}

/// A query-preparation or execution method on a session class.
#[derive(Clone, Debug)]
pub struct QueryMethodFact {
    pub method_name: String,
    pub total_params: usize,
    pub anchor: String,
    pub sinks: Vec<QuerySinkFact>,
}

/// One argument reaching a prepared-query constructor or direct driver command/call inside a session method.
#[derive(Clone, Debug)]
pub struct QuerySinkFact {
    pub kind: QuerySinkKind,
    pub forwarding: TxForwardExpr,
    pub span: Span,
}

/// Where a session method sends a transaction-ID argument.
#[derive(Clone, Debug)]
pub enum QuerySinkKind {
    /// `new PreparedQuery(..., arg, ...)`
    PreparedCtor { class_name: String, import: Option<(usize, String)>, arg_index: usize },
    /// Direct driver command or call (`new ExecuteStatementCommand({ ..., transactionId: arg })` or `this.client.send(...)`).
    DirectDriver { driver_sink: String, command_prop: Option<String> },
}

/// How a session method populates a transaction-ID sink slot.
#[derive(Clone, Debug)]
pub enum TxForwardExpr {
    /// Directly forwards `this.<field>` (safe).
    ThisField(String),
    /// Forwards `param` with a fallback to `this.<fallback_field>` (`param ?? this.txId`, default param, or guard).
    ParamWithFallback { param_index: usize, param_name: String, fallback_field: String },
    /// Forwards `param` directly with NO fallback to `this.<txField>` (vulnerable to omission/`undefined`).
    BareParam { param_index: usize, param_name: String, rewrite: TxRewriteSite },
    /// Passes literal `undefined` (or `void 0`) directly into the tx-ID slot.
    LiteralUndefined { rewrite: TxRewriteSite },
}

/// Exact byte-range metadata for synthesizing a transaction-ID fallback (`param ?? this.<txField>`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TxRewriteSite {
    pub start: u32,
    pub end: u32,
    /// Source expression being forwarded (e.g. `transactionId` or `txToken`), or empty for literal `undefined`.
    pub expr_text: String,
    /// If the site is an object literal shorthand property `{ sql, transactionId }`, stores the property key.
    pub shorthand_prop: Option<String>,
}

/// How a caller supplies an argument at a given call position.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CallArgState {
    /// Argument is explicitly `undefined` or `void 0`.
    ExplicitUndefined,
    /// Argument is a string literal (used for statement-name role-collision detection).
    StringLiteral(String),
    /// Argument is `this.<field>`.
    ThisField(String),
    /// Argument forwards a parameter of the enclosing method (`_prepare(name?: string)` -> `prepareQuery(..., name)`).
    ForwardedParam { param_index: usize, param_name: String },
    /// Any other explicit expression.
    Other,
}

/// Receiver provenance for a method call `recv.method(...)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReceiverHint {
    /// `this.method(...)` inside an enclosing class.
    This { enclosing_class: Option<String> },
    /// Receiver has a known TypeScript type annotation (e.g. `PgSession`, `AwsDataApiSession`, `SqlSession`).
    Typed(String),
    /// Receiver is a local initialized with `new ClassName(...)`.
    NewInstance(String),
    /// Receiver is untyped (plain JS or inferred), with its identifier or property name.
    Untyped { name: String },
}

/// One method call that may invoke a session's prepare/execute method or a builder wrapper method.
#[derive(Clone, Debug)]
pub struct SessionCallFact {
    pub method_name: String,
    pub receiver: ReceiverHint,
    pub enclosing_class: Option<String>,
    pub enclosing_method: Option<String>,
    pub args: Vec<CallArgState>,
    pub has_spread: bool,
    pub span: Span,
}
