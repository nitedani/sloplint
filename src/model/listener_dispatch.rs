//! Plain-data facts for shared synchronous listener-dispatch loop consolidation
//! (`duplicate-listener-dispatch`).

use crate::finding::Span;

/// All listener-dispatch facts extracted from one source file.
#[derive(Clone, Debug, Default)]
pub struct ListenerDispatchFacts {
    /// Candidate synchronous listener-dispatch loops in this file.
    pub loops: Vec<ListenerDispatchLoop>,
}

/// How the loop handles promise-returning listener callbacks.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum PromiseHandling {
    /// Pure synchronous invocation with no promise check or `.catch(...)`.
    SyncOnly,
    /// Invokes `result.catch(...)` on promise results without waiting for settlement.
    CatchOnly,
    /// Invokes `result.catch(...)` on promise results and collects them into a local `pending` array.
    CatchAndCollect,
}

/// How the enclosing function completes after the listener-dispatch loop finishes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum CompletionAfterLoop {
    /// Synchronous post-loop continuation (or end of function) with no pending wait.
    Immediate,
    /// Waits for collected promises via `if (pending.length > 0) Promise.all(pending).finally(done) else done()`.
    PromiseAllFinally,
    /// Conditional synchronous post-loop guard (e.g. `if (!this.subscribed) return; forward(...)`).
    ConditionalPostLoop,
}

/// How the loop's synchronous `catch` block handles callback errors.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ErrorAbortMode {
    /// `if (fail(err)) return;` — returns from enclosing function only when handler returns truthy.
    Conditional,
    /// `fail(err); return;` — always aborts and returns from enclosing function on sync throw.
    Always,
    /// `fail(err);` — handles error and continues iterating remaining listeners.
    Never,
}

/// How a promise-checking loop identifies a thenable/promise return value.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum PromisePredicate {
    /// No promise predicate (sync-only loop).
    None,
    /// Imported predicate function (`import { isPromise } from '...'`).
    Imported { import_idx: usize, exported_name: String, local_name: String },
    /// Local predicate function declared in the same file.
    LocalFn { name: String },
    /// `result instanceof Promise`.
    InlineInstanceOf,
    /// Inline structural thenable check (`typeof x === 'object' && x !== null && 'then' in x && ...`).
    InlineThenable,
}

/// An index-aware per-listener payload transform call such as `forListener(value, list, i)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IndexTransformCall {
    /// Local callee identifier as written in source.
    pub local_name: String,
    /// Import source `(import_idx, exported_name)` if imported, `None` if declared locally.
    pub import: Option<(usize, String)>,
    /// Source slice of the payload argument passed as the first parameter (`value`).
    pub value_expr: String,
}

/// Optional `const list = <snapshotExpr>` declaration immediately preceding the loop.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrefixListDecl {
    /// Span of the entire `const list = ...;` declaration statement.
    pub span: Span,
    /// Local identifier name (`list`).
    pub var_name: String,
    /// Exact source of the initializer expression (e.g. `listeners.list()`).
    pub init_expr: String,
    /// True if `invoke_expr` directly references `var_name` (e.g. `forListener(value, list, i)`).
    pub used_in_invoke: bool,
}

/// One extracted candidate synchronous listener-dispatch loop.
#[derive(Clone, Debug)]
pub struct ListenerDispatchLoop {
    /// Span of the `for` loop statement (where the finding points).
    pub span: Span,
    /// Full replacement span covering any dedicated `const pending = []`, optional subsumable
    /// `const list = ...`, the loop itself, and (for `PromiseAllFinally`) the trailing `if` block.
    pub replace_span: Span,
    /// Anchor label (enclosing class.method or function name).
    pub anchor: String,
    /// True when the enclosing function is declared `async` (loops containing `await` are excluded).
    pub is_async_enclosing: bool,
    /// Whether the loop collects pending promises into a local wait array.
    pub has_pending_wait: bool,
    /// Name of the local pending-promises array (`pending`), when `has_pending_wait` is true.
    pub pending_var: Option<String>,
    /// Exact promise-handling mode inside `try`.
    pub promise_handling: PromiseHandling,
    /// Exact post-loop completion timing contract.
    pub completion_after_loop: CompletionAfterLoop,
    /// Whether statements remain in the enclosing function after `replace_span`.
    pub has_post_loop_continuation: bool,
    /// Exact synchronous abort behavior inside `catch`.
    pub error_abort: ErrorAbortMode,
    /// Whether the callback argument expression allocates a fresh payload copy inside `try`
    /// (e.g. `new Uint8Array(data)`), which must stay inside `try` and never be hoisted.
    pub copies_payload_inside_try: bool,
    /// Whether the callback invocation passes the iteration index `i` (e.g. `forListener(value, list, i)`).
    pub uses_index_aware_payload_transform: bool,
    /// Optional structured index-aware transform call (for synthesizing shared `deliver`).
    pub index_transform: Option<IndexTransformCall>,
    /// Predicate used to test callback results for thenables/promises.
    pub promise_predicate: PromisePredicate,
    /// Source expression evaluating to the listener snapshot array (e.g. `listeners.list()`).
    pub list_expr: String,
    /// Optional preceding `const list = <init>` declaration tied exclusively to this loop.
    pub prefix_list: Option<PrefixListDecl>,
    /// If `list_expr` is `<recv>.<method>()`, the receiver expression (`listeners`) and method name (`list`).
    pub list_receiver_call: Option<(String, String)>,
    /// Loop callback variable name (`cb`).
    pub cb_var: String,
    /// Optional loop index variable name (`i`), when referenced in `invoke_expr`.
    pub index_var: Option<String>,
    /// Exact source of the callback invocation expression inside `try` (e.g. `cb(new Uint8Array(data), info)`),
    /// or block body statements if local `const` setup precedes `cb(...)` inside `try`.
    pub invoke_expr: String,
    /// Catch error parameter name (`err`).
    pub err_var: String,
    /// Source expression of the error handler inside `catch` / `.catch`.
    pub fail_expr: String,
    /// For `CompletionAfterLoop::PromiseAllFinally`, the completion callback expression.
    pub done_expr: Option<String>,
    /// True if `done_expr` is already a zero-argument callable reference (`done`),
    /// false if an expression to wrap in `() => <done_expr>`.
    pub done_is_callable: bool,
}

impl ListenerDispatchLoop {
    /// True when the synchronous `catch` handler returns a boolean controlling early abort.
    pub fn error_handler_returns_abort_bool(&self) -> bool {
        self.error_abort == ErrorAbortMode::Conditional
    }
}
