//! Plain-data facts for bounded async storage write-retry protocol analysis (`duplicate-retry-protocol`).

use crate::finding::Span;

/// All bounded async write-retry protocol loops extracted from one source file.
#[derive(Clone, Debug, Default)]
pub struct RetryProtocolFacts {
    pub loops: Vec<RetryLoopFact>,
}

/// One bounded multi-attempt async write-commit-push-retry state machine.
#[derive(Clone, Debug)]
pub struct RetryLoopFact {
    pub anchor: String,
    pub fn_name: Option<String>,
    /// Location of the protocol entry (function name or callback/loop header) for findings.
    pub span: Span,
    pub enclosing: RetryEnclosingKind,
    /// Explicit TypeScript return type annotation text (e.g. `Promise<FileBranchWrite>`), if present.
    pub return_type_text: Option<String>,
    /// Proven total number of attempts (must be `>= 2`).
    pub max_attempts: u32,
    pub return_contract: ReturnContract,
    /// Awaited pre-loop ensure/prepare expressions (without leading `await`).
    pub ensure_exprs: Vec<String>,
    pub remote: Option<RemoteCheckFact>,
    pub sync: Option<SyncStepFact>,
    pub before: Option<BeforeStepFact>,
    pub commit: CommitStepFact,
    pub ahead: Option<AheadStepFact>,
    pub push: PushPhaseFact,
    pub outer_catch: OuterCatchFact,
    /// Count of canonical protocol transitions owned by this loop.
    pub transition_count: u32,
    /// True if a lock acquisition/release happens inside each attempt rather than outside the loop.
    pub has_lock_reentry_inside_loop: bool,
    /// True if the body observes wall clocks, stack frames, or `Function.prototype.toString`.
    pub observes_clock_or_stack: bool,
    /// True if a runner/deps binding is reassigned inside the loop.
    pub has_dynamic_port_mutation: bool,
    /// True if mutable local variables outside the loop are mutated across attempts.
    pub has_extra_loop_state: bool,
    /// True if the loop contains `switch` or unrelated branching that defeats transition reduction.
    pub has_unrelated_switches: bool,
    /// False if any expression contains unliftable multi-`await` syntax that would alter microtasks.
    pub synthesizable: bool,
}

#[derive(Clone, Debug)]
pub enum RetryEnclosingKind {
    /// Dedicated helper `async function cycle(...) { try { ... } catch { ... } }`.
    StandaloneHelper {
        fn_decl_start: u32,
        fn_decl_end: u32,
        async_kw_span: Option<(u32, u32)>,
        body_start: u32,
        body_end: u32,
        single_call: Option<SingleCallSite>,
    },
    /// Inline async callback `withLock(..., async () => { try { ... } catch { ... } })`.
    InlineCallback { arrow_start: u32, arrow_end: u32, params_text: String },
    /// Exported or direct top-level function containing `try { ... } catch { ... }`.
    DirectFn { async_kw_span: Option<(u32, u32)>, body_start: u32, body_end: u32, has_prelude: bool },
}

#[derive(Clone, Debug)]
pub struct SingleCallSite {
    pub call_start: u32,
    pub call_end: u32,
    pub args_match_params: bool,
}

#[derive(Clone, Debug)]
pub struct RemoteCheckFact {
    pub kind: RemoteInitKind,
    pub no_remote_return: ReturnObjShape,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RemoteInitKind {
    DirectAwait { awaited_expr: String },
    AwaitNotUndefined { awaited_expr: String },
    AwaitNotNull { awaited_expr: String },
    AwaitTruthy { awaited_expr: String },
    SyncExpr { expr: String },
}

#[derive(Clone, Debug)]
pub struct SyncStepFact {
    pub conditional_on_remote: bool,
    pub awaited_expr: String,
}

#[derive(Clone, Debug)]
pub struct BeforeStepFact {
    pub var_name: String,
    pub awaited_expr: String,
    pub trim: bool,
}

#[derive(Clone, Debug)]
pub struct CommitStepFact {
    pub changed_var: String,
    /// Full awaited commit call expression (without leading `await`).
    pub call_expr: String,
    /// Optional inline `await op(...)` statements immediately preceding the commit call.
    pub pre_commit_await_exprs: Vec<String>,
    pub helper: Option<CommitHelperCall>,
}

#[derive(Clone, Debug)]
pub struct CommitHelperCall {
    pub local_name: String,
    /// `Some((import_idx, exported_name))` when imported from another module; `None` when local.
    pub import: Option<(usize, String)>,
    pub args: Vec<String>,
    /// True if `local_name` has any reference outside the loop's `replace_span`.
    pub used_elsewhere_in_file: bool,
}

#[derive(Clone, Debug)]
pub struct AheadStepFact {
    pub kind: AheadInitKind,
    pub not_ahead_return: ReturnObjShape,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AheadInitKind {
    GuardedRefAndCount { guard_await_expr: String, count_await_expr: String, parse_mode: AheadCountParse, fallback_value: bool },
    DirectAwait { awaited_expr: String },
    AwaitParsed { awaited_expr: String, parse_mode: AheadCountParse },
    SyncExpr { expr: String },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AheadCountParse {
    TrimNotZero,
    NumberGreaterThanZero,
    Truthy,
}

#[derive(Clone, Debug)]
pub struct PushPhaseFact {
    pub push_exprs: Vec<String>,
    pub success_return: ReturnObjShape,
    pub catch_param: String,
    pub terminal_guards: Vec<TerminalGuardFact>,
    pub final_refusal_error_expr: String,
    pub final_refusal_return: ReturnObjShape,
    pub rollback_guarded_by_changed: bool,
    pub rollback_uses_before: bool,
    pub rollback_exprs: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct TerminalGuardFact {
    pub cond_expr: String,
    pub outcome: TerminalOutcomeKind,
    pub return_shape: ReturnObjShape,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TerminalOutcomeKind {
    /// Returns saved-not-pushed success (`{ ok: true, changed, pushed: false }`).
    SavedNotPushed,
    /// Returns committed failure (`{ ok: false, committed: true, error: ... }`).
    FailedCommitted { error_expr: String },
}

#[derive(Clone, Debug)]
pub struct OuterCatchFact {
    pub catch_param: String,
    pub cleanup_exprs: Vec<String>,
    pub error_expr: String,
    pub failure_return: ReturnObjShape,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReturnObjShape {
    pub fields: Vec<(String, ReturnFieldVal)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReturnFieldVal {
    Bool(bool),
    ChangedVar,
    ErrorExpr,
    Other(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReturnContract {
    pub ok_field: Option<String>,
    pub has_changed: bool,
    pub has_pushed: bool,
    pub has_committed: bool,
    pub error_field: String,
    pub final_refusal_committed: bool,
    pub outer_failure_committed: bool,
    pub success_keys: Vec<String>,
    pub failure_keys: Vec<String>,
}
