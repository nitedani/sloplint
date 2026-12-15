//! Front-end Oxc AST extractor for `superseded-stream-write` (Superseded Stream Write Ownership Prover).
//!
//! Structurally locates async submission pipelines that allocate a fresh per-request identity
//! (e.g. `new AbortController()`, fresh object/symbol, or incremented request counter), store it
//! into a shared enclosing owner slot, establish a latest-wins ownership contract (via sibling
//! ownership-guarded cleanup/status writes or synchronous target reset on submission), and write
//! streamed values to a shared state/cache target inside an async sink (`WritableStream`,
//! `for await`, `while` reader loop, `.then`, or chunk callback).
//!
//! Zero repository, file-path, or identifier names are hardcoded. All Oxc AST inspection stays
//! inside `src/front/`; `src/study/latest.rs` consumes only the parser-free IR below.

use crate::front::local::LineIndex;
use crate::model::{FileKind, Program};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    ArrowFunctionBody, AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern, ChainElement, Class, ClassElement,
    Declaration, ExportDefaultDeclarationKind, Expression, ForOfStatement, FormalParameters, FunctionBody, LogicalOperator,
    MethodDefinitionKind, ObjectPropertyKind, PropertyKey, Statement, UnaryOperator, UpdateOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];
const MAX_CANDIDATE_FILES: usize = 64;

// ---------------------------------------------------------------------------
// Public Parser-Free IR (consumed by `src/study/latest.rs`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LatestSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

/// Classification of the ownership guard dominating a streaming state/cache write.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WriteGuard {
    /// Strict identity check (`slot === id`, `id === slot`, `Object.is(slot, id)`, or equivalent).
    StrictIdentity,
    /// No ownership guard protects this write.
    Unguarded,
    /// Only checks that the owner slot is non-null/truthy (`slot !== null`, `if (slot)`).
    NonNullOnly,
    /// Permits writes when the owner slot is cleared/null OR matches identity (`!slot || slot === id`).
    NullOrIdentity,
    /// Custom exact 3-state truth table `[idle, own, other]` that does not match the 4 canonical guards.
    CustomMask { allow_idle: bool, allow_own: bool, allow_other: bool },
    /// An ownership guard existed before an intervening `await` with no fresh post-await guard.
    SuspendedGuard,
    /// Guard references the owner slot in a way that cannot be reduced statically.
    OpaqueGuard { snippet: String },
}

impl WriteGuard {
    pub fn label(&self) -> String {
        match self {
            Self::StrictIdentity => "strict identity (`owner === id`)".to_string(),
            Self::Unguarded => "unguarded (no ownership check)".to_string(),
            Self::NonNullOnly => "non-null only (`owner !== null`)".to_string(),
            Self::NullOrIdentity => "null-or-identity (`owner == null || owner === id`)".to_string(),
            Self::CustomMask { allow_idle, allow_own, allow_other } => {
                format!("custom guard (idle={allow_idle}, own={allow_own}, other={allow_other})")
            }
            Self::SuspendedGuard => "suspended guard (unresolved await between guard and write)".to_string(),
            Self::OpaqueGuard { snippet } => format!("opaque ownership guard (`{snippet}`)"),
        }
    }

    /// Exact `[idle, own, other]` write permission mask when statically known.
    pub fn mask(&self) -> Option<[bool; 3]> {
        match self {
            Self::StrictIdentity => Some([false, true, false]),
            Self::Unguarded => Some([true, true, true]),
            Self::NonNullOnly => Some([false, true, true]),
            Self::NullOrIdentity => Some([true, true, false]),
            Self::CustomMask { allow_idle, allow_own, allow_other } => Some([*allow_idle, *allow_own, *allow_other]),
            Self::SuspendedGuard | Self::OpaqueGuard { .. } => None,
        }
    }

    /// Severity rank for choosing the primary write when a sink has multiple writes.
    pub fn severity_rank(&self) -> u8 {
        match self {
            Self::Unguarded => 5,
            Self::NonNullOnly => 4,
            Self::CustomMask { .. } => 3,
            Self::NullOrIdentity => 2,
            Self::SuspendedGuard | Self::OpaqueGuard { .. } => 1,
            Self::StrictIdentity => 0,
        }
    }
}

/// How the submission allocates its per-request identity token.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AllocationKind {
    NewObject,
    FreshSymbol,
    ObjectLiteral,
    CounterIncrement,
    UuidCall,
}

impl AllocationKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::NewObject => "fresh `new` instance",
            Self::FreshSymbol => "fresh `Symbol()`",
            Self::ObjectLiteral => "fresh object token",
            Self::CounterIncrement => "incremented request counter",
            Self::UuidCall => "fresh UUID token",
        }
    }
}

/// One state/cache write extracted from a streaming sink.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SinkWriteIr {
    pub target_label: String,
    pub sink_kind: String,
    pub guard: WriteGuard,
    pub site: LatestSite,
    pub guard_site: Option<LatestSite>,
}

/// One extracted async submission / streaming ownership candidate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LatestCandidateIr {
    pub path: String,
    pub container_name: String,
    pub submit_name: String,
    pub owner_slot: String,
    pub identity_var: String,
    pub allocation_kind: AllocationKind,
    pub target_label: String,
    pub clears_target_on_start: bool,
    pub clears_owner_on_close_guarded: bool,
    pub clears_owner_on_close_unguarded: bool,
    pub has_sibling_identity_guard: bool,
    pub writes: Vec<SinkWriteIr>,
    pub blocking_reasons: Vec<String>,
    pub sites: Vec<LatestSite>,
    pub source_digests: Vec<(String, String)>,
}

#[derive(Debug, Clone, Default)]
pub struct LatestProgramIr {
    pub candidates: Vec<LatestCandidateIr>,
}

// ---------------------------------------------------------------------------
// Internal AST Representations
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum OwnerSlotRef {
    Member { object: String, prop: String },
    ThisMember { prop: String },
    Var(String),
}

impl OwnerSlotRef {
    fn display(&self) -> String {
        match self {
            Self::Member { object, prop } => format!("{object}.{prop}"),
            Self::ThisMember { prop } => format!("this.{prop}"),
            Self::Var(name) => name.clone(),
        }
    }

    fn root_name(&self) -> Option<&str> {
        match self {
            Self::Member { object, .. } => Some(object.as_str()),
            Self::Var(name) => Some(name.as_str()),
            Self::ThisMember { .. } => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum TargetKey {
    Call(String),
    MemberCall { object: String, method: String },
    AssignVar(String),
    AssignMember { object: String, prop: String },
    AssignThisMember { prop: String },
}

impl TargetKey {
    fn display(&self) -> String {
        match self {
            Self::Call(name) => format!("{name}(...)"),
            Self::MemberCall { object, method } => format!("{object}.{method}(...)"),
            Self::AssignVar(name) => name.clone(),
            Self::AssignMember { object, prop } => format!("{object}.{prop}"),
            Self::AssignThisMember { prop } => format!("this.{prop}"),
        }
    }
}

#[derive(Debug, Clone)]
struct IdentityBinding {
    var_name: String,
    kind: AllocationKind,
    alloc_span: Span,
    owner_slot: OwnerSlotRef,
    store_span: Span,
    idle_is_zero: bool,
}

#[derive(Debug, Clone, Copy)]
enum OwnerEval {
    Independent,
    Exact([bool; 3]),
    Opaque,
}

impl OwnerEval {
    fn not(self) -> Self {
        match self {
            Self::Independent => Self::Independent,
            Self::Exact([i, o, x]) => Self::Exact([!i, !o, !x]),
            Self::Opaque => Self::Opaque,
        }
    }

    fn and(self, rhs: Self) -> Self {
        match (self, rhs) {
            (Self::Independent, other) | (other, Self::Independent) => other,
            (Self::Exact(a), Self::Exact(b)) => Self::Exact([a[0] && b[0], a[1] && b[1], a[2] && b[2]]),
            _ => Self::Opaque,
        }
    }

    fn or(self, rhs: Self) -> Self {
        match (self, rhs) {
            (Self::Independent, Self::Independent) => Self::Independent,
            (Self::Exact(a), Self::Exact(b)) => Self::Exact([a[0] || b[0], a[1] || b[1], a[2] || b[2]]),
            _ => Self::Opaque,
        }
    }
}

#[derive(Debug, Clone)]
struct GuardState {
    mask: [bool; 3],
    constrained: bool,
    opaque: Option<String>,
    suspended: bool,
    guard_span: Option<Span>,
    signal_aborted_checked: bool,
}

impl Default for GuardState {
    fn default() -> Self {
        Self {
            mask: [true, true, true],
            constrained: false,
            opaque: None,
            suspended: false,
            guard_span: None,
            signal_aborted_checked: false,
        }
    }
}

impl GuardState {
    fn apply(&mut self, eval: OwnerEval, span: Span, snippet: &str) {
        match eval {
            OwnerEval::Independent => {}
            OwnerEval::Exact(m) => {
                self.mask = [self.mask[0] && m[0], self.mask[1] && m[1], self.mask[2] && m[2]];
                self.constrained = true;
                self.suspended = false;
                self.guard_span = Some(span);
            }
            OwnerEval::Opaque => {
                self.opaque = Some(snippet.to_string());
                self.constrained = true;
                self.suspended = false;
                self.guard_span = Some(span);
            }
        }
    }

    fn mark_await(&mut self) {
        if self.constrained {
            self.suspended = true;
            self.constrained = false;
            self.mask = [true, true, true];
            self.opaque = None;
        }
    }

    fn to_write_guard(&self) -> WriteGuard {
        if self.suspended && !self.constrained {
            return WriteGuard::SuspendedGuard;
        }
        if let Some(ref snippet) = self.opaque {
            return WriteGuard::OpaqueGuard { snippet: snippet.clone() };
        }
        if !self.constrained {
            return WriteGuard::Unguarded;
        }
        match self.mask {
            [false, true, false] => WriteGuard::StrictIdentity,
            [true, true, true] => WriteGuard::Unguarded,
            [false, true, true] => WriteGuard::NonNullOnly,
            [true, true, false] => WriteGuard::NullOrIdentity,
            [allow_idle, allow_own, allow_other] => WriteGuard::CustomMask { allow_idle, allow_own, allow_other },
        }
    }
}

struct FileCtx<'a> {
    path: String,
    text: &'a str,
    digest: String,
    lines: LineIndex<'a>,
}

impl<'a> FileCtx<'a> {
    fn site(&self, span: Span, label: impl Into<String>) -> LatestSite {
        let loc = self.lines.span(span.start, span.end);
        let raw = self.text.get(span.start as usize..span.end as usize).unwrap_or("");
        let excerpt = raw.lines().next().unwrap_or("").trim().chars().take(120).collect();
        LatestSite { path: self.path.clone(), line: loc.line, column: loc.column, label: label.into(), excerpt }
    }

    fn snippet(&self, span: Span) -> String {
        let raw = self.text.get(span.start as usize..span.end as usize).unwrap_or("");
        raw.lines().next().unwrap_or("").trim().chars().take(80).collect()
    }
}

#[derive(Clone)]
struct EnclosingScope {
    container_name: String,
    bindings: BTreeSet<String>,
    /// Enclosing helper function name -> targets cleared (reset to `null`/`undefined`/empty) by it.
    clear_helpers: BTreeMap<String, BTreeSet<TargetKey>>,
    in_class: bool,
}

// ---------------------------------------------------------------------------
// Public Entry Point
// ---------------------------------------------------------------------------

pub fn extract_program(program: &Program) -> LatestProgramIr {
    let mut out = LatestProgramIr::default();
    let mut parsed_files = 0usize;

    for file in &program.files {
        if parsed_files >= MAX_CANDIDATE_FILES {
            break;
        }
        if file.kind != FileKind::Source || !file.parsed || is_non_prod_path(file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else {
            continue;
        };
        if !looks_like_latest_candidate(text) {
            continue;
        }
        parsed_files += 1;

        let allocator = Allocator::default();
        let source_type = SourceType::from_path(file.path.as_str()).unwrap_or_default();
        let parsed = Parser::new(&allocator, text, source_type).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }

        let ctx = FileCtx { path: file.path.to_string(), text, digest: digest_text(text), lines: LineIndex::new(text) };
        extract_file(&ctx, &parsed.program.body, &mut out.candidates);
    }

    out.candidates.sort_by(|a, b| {
        a.path
            .cmp(&b.path)
            .then_with(|| a.container_name.cmp(&b.container_name))
            .then_with(|| a.submit_name.cmp(&b.submit_name))
            .then_with(|| a.owner_slot.cmp(&b.owner_slot))
    });
    out
}

fn looks_like_latest_candidate(text: &str) -> bool {
    let has_async = text.contains("await") || text.contains(".then(") || text.contains("WritableStream");
    let has_alloc =
        text.contains("new ") || text.contains("Symbol(") || text.contains("++") || text.contains("+= 1") || text.contains("randomUUID");
    has_async && has_alloc
}

// ---------------------------------------------------------------------------
// Container & Submission Discovery
// ---------------------------------------------------------------------------

fn extract_file<'a>(ctx: &FileCtx<'a>, stmts: &'a [Statement<'a>], out: &mut Vec<LatestCandidateIr>) {
    let mut module_bindings = BTreeSet::new();
    collect_declared_names(stmts, &mut module_bindings);
    let clear_helpers = collect_clear_helpers(stmts, &module_bindings, false);
    let module_scope =
        EnclosingScope { container_name: "<module>".to_string(), bindings: module_bindings.clone(), clear_helpers, in_class: false };

    scan_container_stmts(ctx, stmts, &module_scope, out);
}

fn scan_container_stmts<'a>(ctx: &FileCtx<'a>, stmts: &'a [Statement<'a>], enclosing: &EnclosingScope, out: &mut Vec<LatestCandidateIr>) {
    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    let name = f.id.as_ref().map_or_else(|| "<anonymous>".to_string(), |id| id.name.to_string());
                    inspect_function(ctx, &name, f.r#async, &f.params, &body.statements, f.span, enclosing, out);
                }
            }
            Statement::ClassDeclaration(c) => inspect_class(ctx, c, enclosing, out),
            Statement::VariableDeclaration(vd) => inspect_var_decl(ctx, vd, enclosing, out),
            Statement::ExportDeclaration(ed) => match &ed.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(body) = &f.body {
                        let name = f.id.as_ref().map_or_else(|| "<anonymous>".to_string(), |id| id.name.to_string());
                        inspect_function(ctx, &name, f.r#async, &f.params, &body.statements, f.span, enclosing, out);
                    }
                }
                Declaration::ClassDeclaration(c) => inspect_class(ctx, c, enclosing, out),
                Declaration::VariableDeclaration(vd) => inspect_var_decl(ctx, vd, enclosing, out),
                _ => {}
            },
            Statement::ExportDefaultDeclaration(ed) => match &ed.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    if let Some(body) = &f.body {
                        let name = f.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.to_string());
                        inspect_function(ctx, &name, f.r#async, &f.params, &body.statements, f.span, enclosing, out);
                    }
                }
                ExportDefaultDeclarationKind::ClassDeclaration(c) => inspect_class(ctx, c, enclosing, out),
                _ => {
                    if let Some(expr) = ed.declaration.as_expression() {
                        inspect_named_expr_fn(ctx, "default", expr, enclosing, out);
                    }
                }
            },
            Statement::BlockStatement(b) => scan_container_stmts(ctx, &b.body, enclosing, out),
            _ => {}
        }
    }
}

fn inspect_var_decl<'a>(ctx: &FileCtx<'a>, vd: &'a VariableDeclaration<'a>, enclosing: &EnclosingScope, out: &mut Vec<LatestCandidateIr>) {
    for decl in &vd.declarations {
        let Some(init) = &decl.init else { continue };
        let name = binding_ident(&decl.id).unwrap_or_else(|| "<anonymous>".to_string());
        inspect_named_expr_fn(ctx, &name, init, enclosing, out);
    }
}

fn inspect_named_expr_fn<'a>(
    ctx: &FileCtx<'a>,
    name: &str,
    expr: &'a Expression<'a>,
    enclosing: &EnclosingScope,
    out: &mut Vec<LatestCandidateIr>,
) {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(a) => {
            if let Some(stmts) = arrow_body_stmts(&a.body) {
                inspect_function(ctx, name, a.r#async, &a.params, stmts, a.span, enclosing, out);
            }
        }
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                inspect_function(ctx, name, f.r#async, &f.params, &body.statements, f.span, enclosing, out);
            }
        }
        Expression::CallExpression(call) => {
            // Unwrap wrapper calls like `useCallback(async (...) => { ... }, [])` or `memo(...)`.
            for arg in &call.arguments {
                if let Some(arg_expr) = arg.as_expression() {
                    inspect_named_expr_fn(ctx, name, arg_expr, enclosing, out);
                }
            }
        }
        Expression::ClassExpression(c) => inspect_class(ctx, c, enclosing, out),
        _ => {}
    }
}

fn inspect_class<'a>(ctx: &FileCtx<'a>, class: &'a Class<'a>, enclosing: &EnclosingScope, out: &mut Vec<LatestCandidateIr>) {
    let class_name = class.id.as_ref().map_or_else(|| "<class>".to_string(), |id| id.name.to_string());
    let mut clear_helpers = enclosing.clear_helpers.clone();
    let mut bindings = enclosing.bindings.clone();

    for elem in &class.body.body {
        if let ClassElement::MethodDefinition(m) = elem
            && matches!(m.kind, MethodDefinitionKind::Method)
            && let Some(m_name) = prop_key_name(&m.key)
            && let Some(body) = &m.value.body
        {
            bindings.insert(m_name.clone());
            let mut cleared = BTreeSet::new();
            collect_cleared_targets_in_stmts(&body.statements, &bindings, true, &mut cleared);
            if !cleared.is_empty() {
                clear_helpers.insert(format!("this.{m_name}"), cleared);
            }
        }
    }

    let class_scope = EnclosingScope { container_name: class_name, bindings, clear_helpers, in_class: true };
    for elem in &class.body.body {
        if let ClassElement::MethodDefinition(m) = elem
            && matches!(m.kind, MethodDefinitionKind::Method)
            && let Some(m_name) = prop_key_name(&m.key)
            && let Some(body) = &m.value.body
        {
            analyze_possible_submit(ctx, &m_name, m.value.r#async, &m.value.params, &body.statements, m.span, &class_scope, out);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn inspect_function<'a>(
    ctx: &FileCtx<'a>,
    name: &str,
    is_async: bool,
    params: &'a FormalParameters<'a>,
    stmts: &'a [Statement<'a>],
    span: Span,
    enclosing: &EnclosingScope,
    out: &mut Vec<LatestCandidateIr>,
) {
    // First check whether this function itself is a submission function within `enclosing`.
    analyze_possible_submit(ctx, name, is_async, params, stmts, span, enclosing, out);

    // Also treat this function as a container (e.g. a hook or factory closure) and inspect nested functions.
    let mut child_bindings = enclosing.bindings.clone();
    collect_param_names(params, &mut child_bindings);
    collect_declared_names(stmts, &mut child_bindings);
    let mut clear_helpers = enclosing.clear_helpers.clone();
    clear_helpers.extend(collect_clear_helpers(stmts, &child_bindings, enclosing.in_class));
    let child_scope =
        EnclosingScope { container_name: name.to_string(), bindings: child_bindings, clear_helpers, in_class: enclosing.in_class };
    scan_container_stmts(ctx, stmts, &child_scope, out);
}

// ---------------------------------------------------------------------------
// Submission Function Analysis
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn analyze_possible_submit<'a>(
    ctx: &FileCtx<'a>,
    submit_name: &str,
    is_async: bool,
    params: &'a FormalParameters<'a>,
    stmts: &'a [Statement<'a>],
    fn_span: Span,
    enclosing: &EnclosingScope,
    out: &mut Vec<LatestCandidateIr>,
) {
    // Must be async or contain `.then(` / `WritableStream`.
    if !is_async && !stmts_contain_async_handoff(stmts) {
        return;
    }

    let mut local_vars = BTreeSet::new();
    let mut submit_params = BTreeSet::new();
    collect_param_names(params, &mut submit_params);
    collect_param_names(params, &mut local_vars);
    collect_declared_names_deep(stmts, &mut local_vars);

    let identities = find_identity_bindings(stmts, &enclosing.bindings, &local_vars, enclosing.in_class);
    if identities.is_empty() {
        return;
    }

    for ident in identities {
        if let Some(cand) = analyze_submit_for_identity(ctx, submit_name, fn_span, stmts, &ident, &submit_params, &local_vars, enclosing) {
            out.push(cand);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_submit_for_identity<'a>(
    ctx: &FileCtx<'a>,
    submit_name: &str,
    fn_span: Span,
    stmts: &'a [Statement<'a>],
    ident: &IdentityBinding,
    submit_params: &BTreeSet<String>,
    local_vars: &BTreeSet<String>,
    enclosing: &EnclosingScope,
) -> Option<LatestCandidateIr> {
    let mut blocking_reasons = Vec::new();
    let mut sites = Vec::new();

    // Check for single-flight guard before owner store (e.g. `if (ref.current) return;`).
    if has_single_flight_guard_before(stmts, &ident.owner_slot, ident.store_span.start, ident.idle_is_zero) {
        return None;
    }

    let aborts_previous_on_start = calls_abort_on_slot_before(stmts, &ident.owner_slot, ident.store_span.start);

    // Collect targets synchronously cleared before the first await / handoff.
    let cleared_on_start = collect_pre_await_cleared_targets(stmts, enclosing);

    // Analyze sibling cleanup / close / catch / finally ownership checks.
    let mut sibling = SiblingOwnershipInfo::default();
    scan_sibling_ownership(ctx, stmts, ident, &mut sibling);

    // Extract streaming sink writes (WritableStream.write, for-await, while-await, .then / chunk callbacks).
    let mut sink_collector = SinkWriteCollector {
        ctx,
        submit_name,
        ident,
        submit_params,
        local_vars,
        enclosing,
        writes: Vec::new(),
        target_keys: Vec::new(),
        blocking_reasons: Vec::new(),
        signal_aborted_guarded: false,
    };
    collect_streaming_sink_writes(stmts, &mut sink_collector);

    // Fallback: if no dedicated stream loop/callback was found, check post-await writes directly in
    // the submission body ONLY when a sibling ownership guard already proves latest-wins intent.
    if sink_collector.writes.is_empty()
        && sink_collector.blocking_reasons.is_empty()
        && (sibling.has_sibling_identity_guard || sibling.clears_owner_on_close_guarded)
    {
        collect_direct_post_await_writes(stmts, &mut sink_collector);
    }

    if sink_collector.writes.is_empty() && sink_collector.blocking_reasons.is_empty() {
        return None;
    }

    // Check if any write target is cleared on start.
    let clears_target_on_start = sink_collector.target_keys.iter().any(|k| cleared_on_start.contains(k));

    // Latest-wins ownership contract must be established by either a sibling ownership guard
    // (`if (owner === id) ...`) OR an explicit synchronous target clear on start with owner cleanup.
    let contract_established = sibling.has_sibling_identity_guard
        || (clears_target_on_start && (sibling.clears_owner_on_close_guarded || sibling.clears_owner_on_close_unguarded));
    if !contract_established {
        return None;
    }

    // Check for unmodeled callback resubmission (recursive call to `submit` inside sink/close/catch).
    if has_recursive_resubmission(stmts, submit_name, enclosing.in_class) {
        blocking_reasons.push(format!("unmodeled callback resubmission of `{submit_name}`"));
    }

    // Cancellation-gated write: if submit explicitly aborts the prior controller AND the write checks
    // `id.signal.aborted`, treat as cancellation-gated (Unknown, never a false positive).
    if aborts_previous_on_start && sink_collector.signal_aborted_guarded {
        blocking_reasons.push("cancellation-gated write via `signal.aborted` after aborting previous owner".to_string());
    }

    blocking_reasons.extend(sink_collector.blocking_reasons);

    // Order writes so the worst-guarded write is first (becomes the primary Finding site).
    let mut writes = sink_collector.writes;
    writes.sort_by(|a, b| {
        b.guard
            .severity_rank()
            .cmp(&a.guard.severity_rank())
            .then_with(|| a.site.line.cmp(&b.site.line))
            .then_with(|| a.site.column.cmp(&b.site.column))
    });

    // Primary site is the worst-guarded write; supporting sites follow.
    if let Some(primary) = writes.first() {
        sites.push(primary.site.clone());
        if let Some(ref gs) = primary.guard_site {
            sites.push(gs.clone());
        }
    } else {
        sites.push(ctx.site(fn_span, format!("submission `{submit_name}`")));
    }
    sites.push(ctx.site(ident.alloc_span, format!("per-request identity `{}` allocated", ident.var_name)));
    sites.push(ctx.site(ident.store_span, format!("shared owner `{}` updated", ident.owner_slot.display())));
    if let Some(clear_site) = sibling.close_clear_site {
        sites.push(clear_site);
    } else if let Some(sib_site) = sibling.sibling_guard_site {
        sites.push(sib_site);
    }

    let target_label = writes
        .first()
        .map(|w| w.target_label.clone())
        .or_else(|| sink_collector.target_keys.first().map(TargetKey::display))
        .unwrap_or_else(|| "<shared state>".to_string());

    Some(LatestCandidateIr {
        path: ctx.path.clone(),
        container_name: enclosing.container_name.clone(),
        submit_name: submit_name.to_string(),
        owner_slot: ident.owner_slot.display(),
        identity_var: ident.var_name.clone(),
        allocation_kind: ident.kind,
        target_label,
        clears_target_on_start,
        clears_owner_on_close_guarded: sibling.clears_owner_on_close_guarded,
        clears_owner_on_close_unguarded: sibling.clears_owner_on_close_unguarded,
        has_sibling_identity_guard: sibling.has_sibling_identity_guard,
        writes,
        blocking_reasons,
        sites,
        source_digests: vec![(ctx.path.clone(), ctx.digest.clone())],
    })
}

// ---------------------------------------------------------------------------
// Identity Allocation & Owner Slot Store Extraction
// ---------------------------------------------------------------------------

fn find_identity_bindings<'a>(
    stmts: &'a [Statement<'a>],
    enclosing_bindings: &BTreeSet<String>,
    local_vars: &BTreeSet<String>,
    in_class: bool,
) -> Vec<IdentityBinding> {
    let mut allocs: Vec<(String, AllocationKind, Span, bool)> = Vec::new();
    let mut stores: Vec<(OwnerSlotRef, String, Span)> = Vec::new();
    let mut incremented_counters: BTreeSet<String> = BTreeSet::new();

    collect_allocs_and_stores(stmts, enclosing_bindings, local_vars, in_class, &mut incremented_counters, &mut allocs, &mut stores);

    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for (var_name, kind, alloc_span, idle_is_zero) in allocs {
        for (slot, rhs_var, store_span) in &stores {
            if *rhs_var == var_name && store_span.start >= alloc_span.start {
                let key = (slot.display(), var_name.clone());
                if seen.insert(key) {
                    out.push(IdentityBinding {
                        var_name: var_name.clone(),
                        kind,
                        alloc_span,
                        owner_slot: slot.clone(),
                        store_span: *store_span,
                        idle_is_zero,
                    });
                }
            }
        }
    }
    out
}

fn collect_allocs_and_stores<'a>(
    stmts: &'a [Statement<'a>],
    enclosing_bindings: &BTreeSet<String>,
    local_vars: &BTreeSet<String>,
    in_class: bool,
    incremented_counters: &mut BTreeSet<String>,
    allocs: &mut Vec<(String, AllocationKind, Span, bool)>,
    stores: &mut Vec<(OwnerSlotRef, String, Span)>,
) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    let Some(var_name) = binding_ident(&decl.id) else { continue };
                    let Some(init) = &decl.init else { continue };
                    if let Some((kind, idle_is_zero, inline_slot)) =
                        classify_fresh_allocation(init, enclosing_bindings, local_vars, in_class, incremented_counters)
                    {
                        allocs.push((var_name.clone(), kind, decl.span, idle_is_zero));
                        if let Some(slot) = inline_slot {
                            stores.push((slot, var_name, decl.span));
                        }
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                let expr = unwrap_expr(&es.expression);
                // Track standalone counter increments (`reqId++`, `++reqId`, `reqId += 1`).
                if let Some(counter_name) = extract_counter_increment_target(expr, enclosing_bindings, in_class) {
                    incremented_counters.insert(counter_name);
                }
                // Track `<ownerSlot> = <ident>`.
                if let Expression::AssignmentExpression(a) = expr
                    && a.operator == AssignmentOperator::Assign
                    && let Some(slot) = assignment_target_to_owner_slot(&a.left, enclosing_bindings, local_vars, in_class)
                    && let Expression::Identifier(rhs) = unwrap_expr(&a.right)
                {
                    stores.push((slot, rhs.name.to_string(), a.span));
                }
            }
            Statement::TryStatement(t) => {
                collect_allocs_and_stores(&t.block.body, enclosing_bindings, local_vars, in_class, incremented_counters, allocs, stores);
            }
            Statement::BlockStatement(b) => {
                collect_allocs_and_stores(&b.body, enclosing_bindings, local_vars, in_class, incremented_counters, allocs, stores);
            }
            _ => {}
        }
    }
}

fn classify_fresh_allocation(
    expr: &Expression<'_>,
    enclosing_bindings: &BTreeSet<String>,
    local_vars: &BTreeSet<String>,
    in_class: bool,
    incremented_counters: &BTreeSet<String>,
) -> Option<(AllocationKind, bool, Option<OwnerSlotRef>)> {
    match unwrap_expr(expr) {
        Expression::NewExpression(_) => Some((AllocationKind::NewObject, false, None)),
        Expression::ObjectExpression(obj) if obj.properties.is_empty() => Some((AllocationKind::ObjectLiteral, false, None)),
        Expression::CallExpression(call) => {
            if let Expression::Identifier(id) = unwrap_expr(&call.callee)
                && id.name.as_str() == "Symbol"
            {
                return Some((AllocationKind::FreshSymbol, false, None));
            }
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && m.property.name.as_str() == "randomUUID"
            {
                return Some((AllocationKind::UuidCall, false, None));
            }
            None
        }
        Expression::UpdateExpression(u) if u.operator == UpdateOperator::Increment => {
            let slot = simple_assign_to_owner_slot(&u.argument, enclosing_bindings, local_vars, in_class);
            Some((AllocationKind::CounterIncrement, true, slot))
        }
        Expression::AssignmentExpression(a) if a.operator == AssignmentOperator::Addition => {
            let slot = assignment_target_to_owner_slot(&a.left, enclosing_bindings, local_vars, in_class);
            Some((AllocationKind::CounterIncrement, true, slot))
        }
        Expression::Identifier(id) if incremented_counters.contains(id.name.as_str()) => {
            let slot = if enclosing_bindings.contains(id.name.as_str()) { Some(OwnerSlotRef::Var(id.name.to_string())) } else { None };
            Some((AllocationKind::CounterIncrement, true, slot))
        }
        Expression::StaticMemberExpression(m) => {
            let key = member_display(m);
            if let Some(k) = key
                && incremented_counters.contains(&k)
            {
                let slot = expr_to_owner_slot(expr, enclosing_bindings, local_vars, in_class);
                return Some((AllocationKind::CounterIncrement, true, slot));
            }
            None
        }
        _ => None,
    }
}

fn extract_counter_increment_target(expr: &Expression<'_>, enclosing_bindings: &BTreeSet<String>, in_class: bool) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::UpdateExpression(u) if u.operator == UpdateOperator::Increment => match &u.argument {
            oxc_ast::ast::SimpleAssignmentTarget::AssignmentTargetIdentifier(id) if enclosing_bindings.contains(id.name.as_str()) => {
                Some(id.name.to_string())
            }
            oxc_ast::ast::SimpleAssignmentTarget::StaticMemberExpression(m) => {
                if in_class && matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) {
                    Some(format!("this.{}", m.property.name))
                } else if let Expression::Identifier(obj) = unwrap_expr(&m.object)
                    && enclosing_bindings.contains(obj.name.as_str())
                {
                    Some(format!("{}.{}", obj.name, m.property.name))
                } else {
                    None
                }
            }
            _ => None,
        },
        Expression::AssignmentExpression(a) if a.operator == AssignmentOperator::Addition => match &a.left {
            AssignmentTarget::AssignmentTargetIdentifier(id) if enclosing_bindings.contains(id.name.as_str()) => Some(id.name.to_string()),
            AssignmentTarget::StaticMemberExpression(m) => {
                if in_class && matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) {
                    Some(format!("this.{}", m.property.name))
                } else if let Expression::Identifier(obj) = unwrap_expr(&m.object)
                    && enclosing_bindings.contains(obj.name.as_str())
                {
                    Some(format!("{}.{}", obj.name, m.property.name))
                } else {
                    None
                }
            }
            _ => None,
        },
        _ => None,
    }
}

fn assignment_target_to_owner_slot(
    target: &AssignmentTarget<'_>,
    enclosing_bindings: &BTreeSet<String>,
    local_vars: &BTreeSet<String>,
    in_class: bool,
) -> Option<OwnerSlotRef> {
    match target {
        AssignmentTarget::AssignmentTargetIdentifier(id) => {
            if enclosing_bindings.contains(id.name.as_str()) && !local_vars.contains(id.name.as_str()) {
                Some(OwnerSlotRef::Var(id.name.to_string()))
            } else {
                None
            }
        }
        AssignmentTarget::StaticMemberExpression(m) => {
            if in_class && matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) {
                Some(OwnerSlotRef::ThisMember { prop: m.property.name.to_string() })
            } else if let Expression::Identifier(obj) = unwrap_expr(&m.object)
                && enclosing_bindings.contains(obj.name.as_str())
                && !local_vars.contains(obj.name.as_str())
            {
                Some(OwnerSlotRef::Member { object: obj.name.to_string(), prop: m.property.name.to_string() })
            } else {
                None
            }
        }
        _ => None,
    }
}

fn simple_assign_to_owner_slot(
    target: &oxc_ast::ast::SimpleAssignmentTarget<'_>,
    enclosing_bindings: &BTreeSet<String>,
    local_vars: &BTreeSet<String>,
    in_class: bool,
) -> Option<OwnerSlotRef> {
    match target {
        oxc_ast::ast::SimpleAssignmentTarget::AssignmentTargetIdentifier(id) => {
            if enclosing_bindings.contains(id.name.as_str()) && !local_vars.contains(id.name.as_str()) {
                Some(OwnerSlotRef::Var(id.name.to_string()))
            } else {
                None
            }
        }
        oxc_ast::ast::SimpleAssignmentTarget::StaticMemberExpression(m) => {
            if in_class && matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) {
                Some(OwnerSlotRef::ThisMember { prop: m.property.name.to_string() })
            } else if let Expression::Identifier(obj) = unwrap_expr(&m.object)
                && enclosing_bindings.contains(obj.name.as_str())
                && !local_vars.contains(obj.name.as_str())
            {
                Some(OwnerSlotRef::Member { object: obj.name.to_string(), prop: m.property.name.to_string() })
            } else {
                None
            }
        }
        _ => None,
    }
}

fn expr_to_owner_slot(
    expr: &Expression<'_>,
    enclosing_bindings: &BTreeSet<String>,
    local_vars: &BTreeSet<String>,
    in_class: bool,
) -> Option<OwnerSlotRef> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => {
            if enclosing_bindings.contains(id.name.as_str()) && !local_vars.contains(id.name.as_str()) {
                Some(OwnerSlotRef::Var(id.name.to_string()))
            } else {
                None
            }
        }
        Expression::StaticMemberExpression(m) => {
            if in_class && matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) {
                Some(OwnerSlotRef::ThisMember { prop: m.property.name.to_string() })
            } else if let Expression::Identifier(obj) = unwrap_expr(&m.object)
                && enclosing_bindings.contains(obj.name.as_str())
                && !local_vars.contains(obj.name.as_str())
            {
                Some(OwnerSlotRef::Member { object: obj.name.to_string(), prop: m.property.name.to_string() })
            } else {
                None
            }
        }
        _ => None,
    }
}

fn expr_matches_slot(expr: &Expression<'_>, slot: &OwnerSlotRef) -> bool {
    match (unwrap_expr(expr), slot) {
        (Expression::Identifier(id), OwnerSlotRef::Var(name)) => id.name.as_str() == name.as_str(),
        (Expression::StaticMemberExpression(m), OwnerSlotRef::Member { object, prop }) => {
            m.property.name.as_str() == prop.as_str()
                && matches!(unwrap_expr(&m.object), Expression::Identifier(id) if id.name.as_str() == object.as_str())
        }
        (Expression::StaticMemberExpression(m), OwnerSlotRef::ThisMember { prop }) => {
            m.property.name.as_str() == prop.as_str() && matches!(unwrap_expr(&m.object), Expression::ThisExpression(_))
        }
        _ => false,
    }
}

fn assign_target_matches_slot(target: &AssignmentTarget<'_>, slot: &OwnerSlotRef) -> bool {
    match (target, slot) {
        (AssignmentTarget::AssignmentTargetIdentifier(id), OwnerSlotRef::Var(name)) => id.name.as_str() == name.as_str(),
        (AssignmentTarget::StaticMemberExpression(m), OwnerSlotRef::Member { object, prop }) => {
            m.property.name.as_str() == prop.as_str()
                && matches!(unwrap_expr(&m.object), Expression::Identifier(id) if id.name.as_str() == object.as_str())
        }
        (AssignmentTarget::StaticMemberExpression(m), OwnerSlotRef::ThisMember { prop }) => {
            m.property.name.as_str() == prop.as_str() && matches!(unwrap_expr(&m.object), Expression::ThisExpression(_))
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// 3-State Abstract Guard Evaluator over `{Idle, Own, Other}`
// ---------------------------------------------------------------------------

fn eval_owner_predicate(expr: &Expression<'_>, slot: &OwnerSlotRef, id_var: &str, idle_is_zero: bool) -> OwnerEval {
    let u = unwrap_expr(expr);
    if !expr_mentions_slot(u, slot) {
        return OwnerEval::Independent;
    }
    if expr_matches_slot(u, slot) {
        // Bare truthiness `if (slot)`: false when Idle, true when Own or Other.
        return OwnerEval::Exact([false, true, true]);
    }
    match u {
        Expression::UnaryExpression(un) if un.operator == UnaryOperator::LogicalNot => {
            eval_owner_predicate(&un.argument, slot, id_var, idle_is_zero).not()
        }
        Expression::LogicalExpression(log) => {
            let l = eval_owner_predicate(&log.left, slot, id_var, idle_is_zero);
            let r = eval_owner_predicate(&log.right, slot, id_var, idle_is_zero);
            match log.operator {
                LogicalOperator::And => l.and(r),
                LogicalOperator::Or => l.or(r),
                LogicalOperator::Coalesce => OwnerEval::Opaque,
            }
        }
        Expression::BinaryExpression(bin) => eval_owner_binary(bin.operator, &bin.left, &bin.right, slot, id_var, idle_is_zero),
        Expression::CallExpression(call) => {
            // `Object.is(slot, id)` or `Object.is(id, slot)` or `Boolean(slot)`.
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && matches!(unwrap_expr(&m.object), Expression::Identifier(o) if o.name.as_str() == "Object")
                && m.property.name.as_str() == "is"
                && call.arguments.len() == 2
                && let (Some(a), Some(b)) = (call.arguments[0].as_expression(), call.arguments[1].as_expression())
            {
                return eval_owner_binary(BinaryOperator::StrictEquality, a, b, slot, id_var, idle_is_zero);
            }
            if let Expression::Identifier(id) = unwrap_expr(&call.callee)
                && id.name.as_str() == "Boolean"
                && call.arguments.len() == 1
                && let Some(arg) = call.arguments[0].as_expression()
            {
                return eval_owner_predicate(arg, slot, id_var, idle_is_zero);
            }
            OwnerEval::Opaque
        }
        _ => OwnerEval::Opaque,
    }
}

fn eval_owner_binary(
    op: BinaryOperator,
    left: &Expression<'_>,
    right: &Expression<'_>,
    slot: &OwnerSlotRef,
    id_var: &str,
    idle_is_zero: bool,
) -> OwnerEval {
    let is_eq = matches!(op, BinaryOperator::StrictEquality | BinaryOperator::Equality);
    let is_neq = matches!(op, BinaryOperator::StrictInequality | BinaryOperator::Inequality);
    if !is_eq && !is_neq {
        return OwnerEval::Opaque;
    }

    let other = if expr_matches_slot(left, slot) {
        unwrap_expr(right)
    } else if expr_matches_slot(right, slot) {
        unwrap_expr(left)
    } else {
        return OwnerEval::Opaque;
    };

    let eq_mask = if matches!(other, Expression::Identifier(id) if id.name.as_str() == id_var) {
        [false, true, false]
    } else if is_idle_literal(other, idle_is_zero) {
        [true, false, false]
    } else {
        return OwnerEval::Opaque;
    };

    if is_eq { OwnerEval::Exact(eq_mask) } else { OwnerEval::Exact([!eq_mask[0], !eq_mask[1], !eq_mask[2]]) }
}

fn is_idle_literal(expr: &Expression<'_>, idle_is_zero: bool) -> bool {
    match unwrap_expr(expr) {
        Expression::NullLiteral(_) => true,
        Expression::Identifier(id) if id.name.as_str() == "undefined" => true,
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::Void => true,
        Expression::NumericLiteral(n) if idle_is_zero && n.value == 0.0 => true,
        _ => false,
    }
}

fn expr_mentions_slot(expr: &Expression<'_>, slot: &OwnerSlotRef) -> bool {
    let u = unwrap_expr(expr);
    if expr_matches_slot(u, slot) {
        return true;
    }
    match u {
        Expression::UnaryExpression(un) => expr_mentions_slot(&un.argument, slot),
        Expression::BinaryExpression(b) => expr_mentions_slot(&b.left, slot) || expr_mentions_slot(&b.right, slot),
        Expression::LogicalExpression(l) => expr_mentions_slot(&l.left, slot) || expr_mentions_slot(&l.right, slot),
        Expression::ConditionalExpression(c) => {
            expr_mentions_slot(&c.test, slot) || expr_mentions_slot(&c.consequent, slot) || expr_mentions_slot(&c.alternate, slot)
        }
        Expression::CallExpression(c) => {
            expr_mentions_slot(&c.callee, slot)
                || c.arguments.iter().any(|a| a.as_expression().is_some_and(|e| expr_mentions_slot(e, slot)))
        }
        Expression::ChainExpression(c) => match &c.expression {
            ChainElement::CallExpression(call) => {
                expr_mentions_slot(&call.callee, slot)
                    || call.arguments.iter().any(|a| a.as_expression().is_some_and(|e| expr_mentions_slot(e, slot)))
            }
            ChainElement::StaticMemberExpression(m) => expr_mentions_slot(&m.object, slot),
            ChainElement::ComputedMemberExpression(m) => expr_mentions_slot(&m.object, slot) || expr_mentions_slot(&m.expression, slot),
            _ => false,
        },
        Expression::StaticMemberExpression(m) => expr_mentions_slot(&m.object, slot),
        Expression::ComputedMemberExpression(m) => expr_mentions_slot(&m.object, slot) || expr_mentions_slot(&m.expression, slot),
        _ => false,
    }
}

fn expr_checks_signal_aborted(expr: &Expression<'_>, id_var: &str) -> bool {
    let u = unwrap_expr(expr);
    match u {
        Expression::StaticMemberExpression(m) if m.property.name.as_str() == "aborted" => {
            if let Expression::StaticMemberExpression(sig) = unwrap_expr(&m.object)
                && sig.property.name.as_str() == "signal"
                && let Expression::Identifier(id) = unwrap_expr(&sig.object)
            {
                return id.name.as_str() == id_var;
            }
            false
        }
        Expression::UnaryExpression(un) => expr_checks_signal_aborted(&un.argument, id_var),
        Expression::LogicalExpression(l) => expr_checks_signal_aborted(&l.left, id_var) || expr_checks_signal_aborted(&l.right, id_var),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Pre-Await Guards, Abort Check & Synchronous Clear Helpers
// ---------------------------------------------------------------------------

fn has_single_flight_guard_before(stmts: &[Statement<'_>], slot: &OwnerSlotRef, store_start: u32, idle_is_zero: bool) -> bool {
    for stmt in stmts {
        if stmt.span().start >= store_start {
            break;
        }
        if let Statement::IfStatement(if_s) = stmt
            && stmt_always_exits(&if_s.consequent)
            && matches!(eval_owner_predicate(&if_s.test, slot, "", idle_is_zero), OwnerEval::Exact([false, true, true]))
        {
            return true;
        }
    }
    false
}

fn calls_abort_on_slot_before(stmts: &[Statement<'_>], slot: &OwnerSlotRef, store_start: u32) -> bool {
    for stmt in stmts {
        if stmt.span().start >= store_start {
            break;
        }
        if stmt_calls_abort_on_slot(stmt, slot) {
            return true;
        }
    }
    false
}

fn stmt_calls_abort_on_slot(stmt: &Statement<'_>, slot: &OwnerSlotRef) -> bool {
    match stmt {
        Statement::ExpressionStatement(es) => expr_calls_abort_on_slot(&es.expression, slot),
        Statement::BlockStatement(b) => b.body.iter().any(|s| stmt_calls_abort_on_slot(s, slot)),
        Statement::TryStatement(t) => t.block.body.iter().any(|s| stmt_calls_abort_on_slot(s, slot)),
        Statement::IfStatement(i) => {
            stmt_calls_abort_on_slot(&i.consequent, slot) || i.alternate.as_ref().is_some_and(|a| stmt_calls_abort_on_slot(a, slot))
        }
        _ => false,
    }
}

fn expr_calls_abort_on_slot(expr: &Expression<'_>, slot: &OwnerSlotRef) -> bool {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && m.property.name.as_str() == "abort"
                && expr_matches_slot(&m.object, slot)
            {
                return true;
            }
            false
        }
        Expression::ChainExpression(c) => {
            if let ChainElement::CallExpression(call) = &c.expression
                && let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && m.property.name.as_str() == "abort"
                && expr_matches_slot(&m.object, slot)
            {
                return true;
            }
            false
        }
        _ => false,
    }
}

fn collect_clear_helpers<'a>(
    stmts: &'a [Statement<'a>],
    enclosing_bindings: &BTreeSet<String>,
    in_class: bool,
) -> BTreeMap<String, BTreeSet<TargetKey>> {
    let mut helpers = BTreeMap::new();
    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let (Some(id), Some(body)) = (&f.id, &f.body) {
                    let mut cleared = BTreeSet::new();
                    collect_cleared_targets_in_stmts(&body.statements, enclosing_bindings, in_class, &mut cleared);
                    if !cleared.is_empty() {
                        helpers.insert(id.name.to_string(), cleared);
                    }
                }
            }
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    let Some(name) = binding_ident(&decl.id) else { continue };
                    let Some(init) = &decl.init else { continue };
                    match unwrap_expr(init) {
                        Expression::ArrowFunctionExpression(a) => match &a.body {
                            ArrowFunctionBody::FunctionBody(b) => {
                                let mut cleared = BTreeSet::new();
                                collect_cleared_targets_in_stmts(&b.statements, enclosing_bindings, in_class, &mut cleared);
                                if !cleared.is_empty() {
                                    helpers.insert(name, cleared);
                                }
                            }
                            other => {
                                if let Some(e) = other.as_expression() {
                                    let mut cleared = BTreeSet::new();
                                    collect_cleared_target_in_expr(e, enclosing_bindings, in_class, &mut cleared);
                                    if !cleared.is_empty() {
                                        helpers.insert(name, cleared);
                                    }
                                }
                            }
                        },
                        Expression::FunctionExpression(f) => {
                            if let Some(b) = &f.body {
                                let mut cleared = BTreeSet::new();
                                collect_cleared_targets_in_stmts(&b.statements, enclosing_bindings, in_class, &mut cleared);
                                if !cleared.is_empty() {
                                    helpers.insert(name, cleared);
                                }
                            }
                        }
                        Expression::CallExpression(c) => {
                            if let Some(arg_e) = c.arguments.first().and_then(|a| a.as_expression()) {
                                let mut cleared = BTreeSet::new();
                                match unwrap_expr(arg_e) {
                                    Expression::ArrowFunctionExpression(a) => match &a.body {
                                        ArrowFunctionBody::FunctionBody(b) => {
                                            collect_cleared_targets_in_stmts(&b.statements, enclosing_bindings, in_class, &mut cleared);
                                        }
                                        other => {
                                            if let Some(e) = other.as_expression() {
                                                collect_cleared_target_in_expr(e, enclosing_bindings, in_class, &mut cleared);
                                            }
                                        }
                                    },
                                    Expression::FunctionExpression(f) => {
                                        if let Some(b) = &f.body {
                                            collect_cleared_targets_in_stmts(&b.statements, enclosing_bindings, in_class, &mut cleared);
                                        }
                                    }
                                    _ => {}
                                }
                                if !cleared.is_empty() {
                                    helpers.insert(name, cleared);
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
    helpers
}

fn collect_pre_await_cleared_targets(stmts: &[Statement<'_>], enclosing: &EnclosingScope) -> BTreeSet<TargetKey> {
    let mut out = BTreeSet::new();
    collect_pre_await_cleared_inner(stmts, enclosing, &mut out);
    out
}

fn collect_pre_await_cleared_inner(stmts: &[Statement<'_>], enclosing: &EnclosingScope, out: &mut BTreeSet<TargetKey>) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::TryStatement(t) => {
                if collect_pre_await_cleared_inner(&t.block.body, enclosing, out) {
                    return true;
                }
            }
            Statement::BlockStatement(b) => {
                if collect_pre_await_cleared_inner(&b.body, enclosing, out) {
                    return true;
                }
            }
            Statement::ExpressionStatement(es) => {
                if expr_contains_await(&es.expression) {
                    return true;
                }
                if let Expression::CallExpression(call) = unwrap_expr(&es.expression) {
                    if let Expression::Identifier(id) = unwrap_expr(&call.callee)
                        && let Some(targets) = enclosing.clear_helpers.get(id.name.as_str())
                    {
                        out.extend(targets.iter().cloned());
                    } else if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                        && enclosing.in_class
                        && matches!(unwrap_expr(&m.object), Expression::ThisExpression(_))
                        && let Some(targets) = enclosing.clear_helpers.get(&format!("this.{}", m.property.name))
                    {
                        out.extend(targets.iter().cloned());
                    }
                }
                collect_cleared_target_in_expr(&es.expression, &enclosing.bindings, enclosing.in_class, out);
            }
            _ => {
                if stmt_contains_await(stmt) {
                    return true;
                }
            }
        }
    }
    false
}

fn collect_cleared_targets_in_stmts(
    stmts: &[Statement<'_>],
    enclosing_bindings: &BTreeSet<String>,
    in_class: bool,
    out: &mut BTreeSet<TargetKey>,
) {
    for stmt in stmts {
        if let Statement::ExpressionStatement(es) = stmt {
            collect_cleared_target_in_expr(&es.expression, enclosing_bindings, in_class, out);
        }
    }
}

fn collect_cleared_target_in_expr(
    expr: &Expression<'_>,
    enclosing_bindings: &BTreeSet<String>,
    in_class: bool,
    out: &mut BTreeSet<TargetKey>,
) {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            let is_clear_arg = call.arguments.iter().any(|a| a.as_expression().is_some_and(is_reset_value));
            if !is_clear_arg {
                return;
            }
            match unwrap_expr(&call.callee) {
                Expression::Identifier(id) if enclosing_bindings.contains(id.name.as_str()) => {
                    out.insert(TargetKey::Call(id.name.to_string()));
                }
                Expression::StaticMemberExpression(m) => {
                    if let Expression::Identifier(obj) = unwrap_expr(&m.object)
                        && enclosing_bindings.contains(obj.name.as_str())
                    {
                        out.insert(TargetKey::MemberCall { object: obj.name.to_string(), method: m.property.name.to_string() });
                    }
                }
                _ => {}
            }
        }
        Expression::AssignmentExpression(a) if a.operator == AssignmentOperator::Assign && is_reset_value(&a.right) => match &a.left {
            AssignmentTarget::AssignmentTargetIdentifier(id) if enclosing_bindings.contains(id.name.as_str()) => {
                out.insert(TargetKey::AssignVar(id.name.to_string()));
            }
            AssignmentTarget::StaticMemberExpression(m) => {
                if in_class && matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) {
                    out.insert(TargetKey::AssignThisMember { prop: m.property.name.to_string() });
                } else if let Expression::Identifier(obj) = unwrap_expr(&m.object)
                    && enclosing_bindings.contains(obj.name.as_str())
                {
                    out.insert(TargetKey::AssignMember { object: obj.name.to_string(), prop: m.property.name.to_string() });
                }
            }
            _ => {}
        },
        _ => {}
    }
}

fn is_reset_value(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::NullLiteral(_) => true,
        Expression::Identifier(id) if id.name.as_str() == "undefined" => true,
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::Void => true,
        Expression::StringLiteral(s) if s.value.is_empty() => true,
        Expression::ObjectExpression(obj) => {
            !obj.properties.is_empty()
                && obj.properties.iter().all(|p| match p {
                    ObjectPropertyKind::ObjectProperty(prop) => is_reset_value(&prop.value),
                    ObjectPropertyKind::MethodProperty(_) | ObjectPropertyKind::SpreadProperty(_) => false,
                })
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Sibling Ownership Cleanup & Guard Analysis
// ---------------------------------------------------------------------------

#[derive(Default)]
struct SiblingOwnershipInfo {
    clears_owner_on_close_guarded: bool,
    clears_owner_on_close_unguarded: bool,
    has_sibling_identity_guard: bool,
    close_clear_site: Option<LatestSite>,
    sibling_guard_site: Option<LatestSite>,
}

fn scan_sibling_ownership(ctx: &FileCtx<'_>, stmts: &[Statement<'_>], ident: &IdentityBinding, info: &mut SiblingOwnershipInfo) {
    scan_sibling_stmts(ctx, stmts, ident, &GuardState::default(), false, info);
}

fn scan_sibling_stmts(
    ctx: &FileCtx<'_>,
    stmts: &[Statement<'_>],
    ident: &IdentityBinding,
    incoming_guard: &GuardState,
    in_write_sink: bool,
    info: &mut SiblingOwnershipInfo,
) {
    let mut guard = incoming_guard.clone();
    for stmt in stmts {
        match stmt {
            Statement::IfStatement(if_s) => {
                let eval = eval_owner_predicate(&if_s.test, &ident.owner_slot, &ident.var_name, ident.idle_is_zero);
                if !in_write_sink && matches!(eval, OwnerEval::Exact([false, true, false])) {
                    info.has_sibling_identity_guard = true;
                    if info.sibling_guard_site.is_none() {
                        info.sibling_guard_site = Some(ctx.site(if_s.test.span(), "sibling ownership identity guard"));
                    }
                }
                let mut then_g = guard.clone();
                then_g.apply(eval, if_s.test.span(), &ctx.snippet(if_s.test.span()));
                scan_sibling_stmt(ctx, &if_s.consequent, ident, &then_g, in_write_sink, info);
                if let Some(alt) = &if_s.alternate {
                    let mut else_g = guard.clone();
                    else_g.apply(eval.not(), if_s.test.span(), &ctx.snippet(if_s.test.span()));
                    scan_sibling_stmt(ctx, alt, ident, &else_g, in_write_sink, info);
                }
                if stmt_always_exits(&if_s.consequent) {
                    guard.apply(eval.not(), if_s.test.span(), &ctx.snippet(if_s.test.span()));
                } else if if_s.alternate.as_ref().is_some_and(|a| stmt_always_exits(a)) {
                    guard.apply(eval, if_s.test.span(), &ctx.snippet(if_s.test.span()));
                }
            }
            Statement::BlockStatement(b) => scan_sibling_stmts(ctx, &b.body, ident, &guard, in_write_sink, info),
            Statement::TryStatement(t) => {
                scan_sibling_stmts(ctx, &t.block.body, ident, &guard, in_write_sink, info);
                if let Some(h) = &t.handler {
                    scan_sibling_stmts(ctx, &h.body.body, ident, &GuardState::default(), in_write_sink, info);
                }
                if let Some(f) = &t.finalizer {
                    scan_sibling_stmts(ctx, &f.body, ident, &GuardState::default(), in_write_sink, info);
                }
            }
            Statement::ExpressionStatement(es) => {
                if !in_write_sink
                    && let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
                    && a.operator == AssignmentOperator::Assign
                    && assign_target_matches_slot(&a.left, &ident.owner_slot)
                    && is_idle_literal(&a.right, ident.idle_is_zero)
                {
                    if matches!(guard.to_write_guard(), WriteGuard::StrictIdentity) {
                        info.clears_owner_on_close_guarded = true;
                        info.has_sibling_identity_guard = true;
                        if info.close_clear_site.is_none() {
                            info.close_clear_site =
                                Some(ctx.site(a.span, format!("cleanup clears `{}` under identity guard", ident.owner_slot.display())));
                        }
                    } else {
                        info.clears_owner_on_close_unguarded = true;
                        if info.close_clear_site.is_none() {
                            info.close_clear_site = Some(ctx.site(a.span, format!("cleanup clears `{}`", ident.owner_slot.display())));
                        }
                    }
                }
                scan_sibling_expr(ctx, &es.expression, ident, info);
            }
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let Some(init) = &decl.init {
                        scan_sibling_expr(ctx, init, ident, info);
                    }
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    scan_sibling_expr(ctx, arg, ident, info);
                }
            }
            Statement::ForOfStatement(f) => scan_sibling_stmt(ctx, &f.body, ident, &GuardState::default(), true, info),
            Statement::WhileStatement(w) => scan_sibling_stmt(ctx, &w.body, ident, &GuardState::default(), true, info),
            _ => {}
        }
    }
}

fn scan_sibling_stmt(
    ctx: &FileCtx<'_>,
    stmt: &Statement<'_>,
    ident: &IdentityBinding,
    guard: &GuardState,
    in_write_sink: bool,
    info: &mut SiblingOwnershipInfo,
) {
    match stmt {
        Statement::BlockStatement(b) => scan_sibling_stmts(ctx, &b.body, ident, guard, in_write_sink, info),
        other => scan_sibling_stmts(ctx, std::slice::from_ref(other), ident, guard, in_write_sink, info),
    }
}

fn scan_sibling_expr(ctx: &FileCtx<'_>, expr: &Expression<'_>, ident: &IdentityBinding, info: &mut SiblingOwnershipInfo) {
    match unwrap_expr(expr) {
        Expression::AwaitExpression(a) => scan_sibling_expr(ctx, &a.argument, ident, info),
        Expression::CallExpression(call) => {
            scan_sibling_expr(ctx, &call.callee, ident, info);
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    scan_sibling_expr(ctx, e, ident, info);
                }
            }
        }
        Expression::NewExpression(ne) => {
            let is_writable = matches!(unwrap_expr(&ne.callee), Expression::Identifier(id) if id.name.as_str() == "WritableStream");
            for arg in &ne.arguments {
                if let Some(e) = arg.as_expression() {
                    if is_writable && let Expression::ObjectExpression(obj) = unwrap_expr(e) {
                        for prop in &obj.properties {
                            match prop {
                                ObjectPropertyKind::ObjectProperty(p) => {
                                    if let Some(pname) = prop_key_name(&p.key) {
                                        let is_write_method = pname == "write";
                                        if let Some(body) = fn_expr_stmts(&p.value) {
                                            scan_sibling_stmts(ctx, body, ident, &GuardState::default(), is_write_method, info);
                                        }
                                    }
                                }
                                ObjectPropertyKind::MethodProperty(m) => {
                                    if let Some(pname) = prop_key_name(&m.key)
                                        && let Some(body) = &m.value.body
                                    {
                                        let is_write_method = pname == "write";
                                        scan_sibling_stmts(ctx, &body.statements, ident, &GuardState::default(), is_write_method, info);
                                    }
                                }
                                ObjectPropertyKind::SpreadProperty(_) => {}
                            }
                        }
                    } else {
                        scan_sibling_expr(ctx, e, ident, info);
                    }
                }
            }
        }
        Expression::StaticMemberExpression(m) => scan_sibling_expr(ctx, &m.object, ident, info),
        Expression::ArrowFunctionExpression(a) => {
            if let Some(body) = arrow_body_stmts(&a.body) {
                scan_sibling_stmts(ctx, body, ident, &GuardState::default(), false, info);
            }
        }
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                scan_sibling_stmts(ctx, &body.statements, ident, &GuardState::default(), false, info);
            }
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Streaming Sink & Write Extraction
// ---------------------------------------------------------------------------

struct SinkWriteCollector<'a> {
    ctx: &'a FileCtx<'a>,
    submit_name: &'a str,
    ident: &'a IdentityBinding,
    submit_params: &'a BTreeSet<String>,
    local_vars: &'a BTreeSet<String>,
    enclosing: &'a EnclosingScope,
    writes: Vec<SinkWriteIr>,
    target_keys: Vec<TargetKey>,
    blocking_reasons: Vec<String>,
    signal_aborted_guarded: bool,
}

fn collect_streaming_sink_writes(stmts: &[Statement<'_>], col: &mut SinkWriteCollector<'_>) {
    for stmt in stmts {
        match stmt {
            Statement::ForOfStatement(f) if f.r#await => {
                let mut sink_locals = col.local_vars.clone();
                collect_for_left_names(f, &mut sink_locals);
                collect_writes_in_stmt(&f.body, "for-await stream loop", &GuardState::default(), &sink_locals, col);
            }
            Statement::WhileStatement(w) if stmt_contains_await(&w.body) => {
                collect_writes_in_stmt(&w.body, "async reader loop", &GuardState::default(), col.local_vars, col);
            }
            Statement::DoWhileStatement(w) if stmt_contains_await(&w.body) => {
                collect_writes_in_stmt(&w.body, "async reader loop", &GuardState::default(), col.local_vars, col);
            }
            Statement::TryStatement(t) => collect_streaming_sink_writes(&t.block.body, col),
            Statement::BlockStatement(b) => collect_streaming_sink_writes(&b.body, col),
            Statement::IfStatement(i) => {
                collect_streaming_sink_writes(std::slice::from_ref(&i.consequent), col);
                if let Some(alt) = &i.alternate {
                    collect_streaming_sink_writes(std::slice::from_ref(alt), col);
                }
            }
            Statement::ExpressionStatement(es) => collect_sinks_in_expr(&es.expression, col),
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let Some(init) = &decl.init {
                        collect_sinks_in_expr(init, col);
                    }
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    collect_sinks_in_expr(arg, col);
                }
            }
            _ => {}
        }
    }
}

fn collect_sinks_in_expr(expr: &Expression<'_>, col: &mut SinkWriteCollector<'_>) {
    match unwrap_expr(expr) {
        Expression::AwaitExpression(a) => collect_sinks_in_expr(&a.argument, col),
        Expression::NewExpression(ne) => {
            let is_writable = matches!(unwrap_expr(&ne.callee), Expression::Identifier(id) if id.name.as_str() == "WritableStream");
            if is_writable {
                for arg in &ne.arguments {
                    if let Some(e) = arg.as_expression()
                        && let Expression::ObjectExpression(obj) = unwrap_expr(e)
                    {
                        for prop in &obj.properties {
                            match prop {
                                ObjectPropertyKind::ObjectProperty(p) => {
                                    if prop_key_name(&p.key).as_deref() == Some("write") {
                                        collect_writes_in_callback(&p.value, "WritableStream.write", col);
                                    }
                                }
                                ObjectPropertyKind::MethodProperty(m) => {
                                    if prop_key_name(&m.key).as_deref() == Some("write")
                                        && let Some(body) = &m.value.body
                                    {
                                        let mut sink_locals = col.local_vars.clone();
                                        collect_param_names(&m.value.params, &mut sink_locals);
                                        collect_declared_names_deep(&body.statements, &mut sink_locals);
                                        collect_writes_in_stmts(
                                            &body.statements,
                                            "WritableStream.write",
                                            &GuardState::default(),
                                            &sink_locals,
                                            col,
                                        );
                                    }
                                }
                                ObjectPropertyKind::SpreadProperty(_) => {}
                            }
                        }
                    }
                }
                return;
            }
            for arg in &ne.arguments {
                if let Some(e) = arg.as_expression() {
                    collect_sinks_in_expr(e, col);
                }
            }
        }
        Expression::CallExpression(call) => {
            collect_sinks_in_expr(&call.callee, col);
            let method_name = match unwrap_expr(&call.callee) {
                Expression::StaticMemberExpression(m) => Some(m.property.name.as_str()),
                _ => None,
            };
            if method_name == Some("then") {
                if let Some(first_arg) = call.arguments.first().and_then(|a| a.as_expression()) {
                    collect_writes_in_callback(first_arg, "Promise.then callback", col);
                }
                return;
            }
            if matches!(method_name, Some("on" | "addEventListener"))
                && call.arguments.len() >= 2
                && let Some(evt) = call.arguments[0].as_expression()
                && matches!(unwrap_expr(evt), Expression::StringLiteral(s) if matches!(s.value.as_str(), Some("data" | "chunk" | "message")))
                && let Some(cb) = call.arguments[1].as_expression()
            {
                collect_writes_in_callback(cb, "stream event callback", col);
                return;
            }
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    collect_sinks_in_expr(e, col);
                }
            }
        }
        Expression::StaticMemberExpression(m) => collect_sinks_in_expr(&m.object, col),
        _ => {}
    }
}

fn collect_direct_post_await_writes(stmts: &[Statement<'_>], col: &mut SinkWriteCollector<'_>) {
    let mut seen_await = false;
    let mut guard = GuardState::default();
    collect_direct_post_await_inner(stmts, &mut seen_await, &mut guard, col);
}

fn collect_direct_post_await_inner(
    stmts: &[Statement<'_>],
    seen_await: &mut bool,
    guard: &mut GuardState,
    col: &mut SinkWriteCollector<'_>,
) {
    for stmt in stmts {
        match stmt {
            Statement::TryStatement(t) => collect_direct_post_await_inner(&t.block.body, seen_await, guard, col),
            Statement::BlockStatement(b) => collect_direct_post_await_inner(&b.body, seen_await, guard, col),
            Statement::IfStatement(if_s) => {
                if *seen_await {
                    let eval = eval_owner_predicate(&if_s.test, &col.ident.owner_slot, &col.ident.var_name, col.ident.idle_is_zero);
                    let mut then_g = guard.clone();
                    then_g.apply(eval, if_s.test.span(), &col.ctx.snippet(if_s.test.span()));
                    if expr_checks_signal_aborted(&if_s.test, &col.ident.var_name) {
                        then_g.signal_aborted_checked = true;
                    }
                    collect_writes_in_stmt(&if_s.consequent, "post-await write", &then_g, col.local_vars, col);
                    if let Some(alt) = &if_s.alternate {
                        let mut else_g = guard.clone();
                        else_g.apply(eval.not(), if_s.test.span(), &col.ctx.snippet(if_s.test.span()));
                        collect_writes_in_stmt(alt, "post-await write", &else_g, col.local_vars, col);
                    }
                    if stmt_always_exits(&if_s.consequent) {
                        guard.apply(eval.not(), if_s.test.span(), &col.ctx.snippet(if_s.test.span()));
                        if expr_checks_signal_aborted(&if_s.test, &col.ident.var_name) {
                            guard.signal_aborted_checked = true;
                        }
                    }
                } else if stmt_contains_await(stmt) {
                    *seen_await = true;
                }
            }
            other => {
                if *seen_await {
                    if stmt_contains_await(other) {
                        guard.mark_await();
                    }
                    if let Statement::ExpressionStatement(es) = other {
                        inspect_sink_expr_for_write(&es.expression, "post-await write", guard, col.local_vars, col);
                    }
                } else if stmt_contains_await(other) {
                    *seen_await = true;
                }
            }
        }
    }
}

fn collect_writes_in_stmt(
    stmt: &Statement<'_>,
    sink_kind: &str,
    guard: &GuardState,
    sink_locals: &BTreeSet<String>,
    col: &mut SinkWriteCollector<'_>,
) {
    match stmt {
        Statement::BlockStatement(b) => collect_writes_in_stmts(&b.body, sink_kind, guard, sink_locals, col),
        other => collect_writes_in_stmts(std::slice::from_ref(other), sink_kind, guard, sink_locals, col),
    }
}

fn collect_writes_in_stmts(
    stmts: &[Statement<'_>],
    sink_kind: &str,
    incoming_guard: &GuardState,
    sink_locals: &BTreeSet<String>,
    col: &mut SinkWriteCollector<'_>,
) {
    let mut guard = incoming_guard.clone();
    for stmt in stmts {
        match stmt {
            Statement::IfStatement(if_s) => {
                let eval = eval_owner_predicate(&if_s.test, &col.ident.owner_slot, &col.ident.var_name, col.ident.idle_is_zero);
                let checks_aborted = expr_checks_signal_aborted(&if_s.test, &col.ident.var_name);

                let mut then_g = guard.clone();
                then_g.apply(eval, if_s.test.span(), &col.ctx.snippet(if_s.test.span()));
                if checks_aborted {
                    then_g.signal_aborted_checked = true;
                }
                collect_writes_in_stmt(&if_s.consequent, sink_kind, &then_g, sink_locals, col);

                if let Some(alt) = &if_s.alternate {
                    let mut else_g = guard.clone();
                    else_g.apply(eval.not(), if_s.test.span(), &col.ctx.snippet(if_s.test.span()));
                    if checks_aborted {
                        else_g.signal_aborted_checked = true;
                    }
                    collect_writes_in_stmt(alt, sink_kind, &else_g, sink_locals, col);
                }

                if stmt_always_exits(&if_s.consequent) {
                    guard.apply(eval.not(), if_s.test.span(), &col.ctx.snippet(if_s.test.span()));
                    if checks_aborted {
                        guard.signal_aborted_checked = true;
                    }
                } else if if_s.alternate.as_ref().is_some_and(|a| stmt_always_exits(a)) {
                    guard.apply(eval, if_s.test.span(), &col.ctx.snippet(if_s.test.span()));
                } else if stmt_contains_await(stmt) {
                    guard.mark_await();
                }
            }
            Statement::BlockStatement(b) => {
                collect_writes_in_stmts(&b.body, sink_kind, &guard, sink_locals, col);
                if b.body.iter().any(stmt_contains_await) {
                    guard.mark_await();
                }
            }
            Statement::TryStatement(t) => {
                collect_writes_in_stmts(&t.block.body, sink_kind, &guard, sink_locals, col);
                if t.block.body.iter().any(stmt_contains_await) {
                    guard.mark_await();
                }
            }
            Statement::VariableDeclaration(vd) => {
                if vd.declarations.iter().any(|d| d.init.as_ref().is_some_and(expr_contains_await)) {
                    guard.mark_await();
                }
            }
            Statement::ExpressionStatement(es) => {
                inspect_sink_expr_for_write(&es.expression, sink_kind, &guard, sink_locals, col);
                if expr_contains_await(&es.expression) {
                    guard.mark_await();
                }
            }
            Statement::ForOfStatement(f) => {
                collect_writes_in_stmt(&f.body, sink_kind, &guard, sink_locals, col);
                if f.r#await || stmt_contains_await(&f.body) {
                    guard.mark_await();
                }
            }
            Statement::WhileStatement(w) => {
                collect_writes_in_stmt(&w.body, sink_kind, &guard, sink_locals, col);
                if stmt_contains_await(&w.body) {
                    guard.mark_await();
                }
            }
            Statement::ForStatement(f) => {
                collect_writes_in_stmt(&f.body, sink_kind, &guard, sink_locals, col);
                if stmt_contains_await(&f.body) {
                    guard.mark_await();
                }
            }
            _ => {
                if stmt_contains_await(stmt) {
                    guard.mark_await();
                }
            }
        }
    }
}

fn inspect_sink_expr_for_write(
    expr: &Expression<'_>,
    sink_kind: &str,
    guard: &GuardState,
    sink_locals: &BTreeSet<String>,
    col: &mut SinkWriteCollector<'_>,
) {
    let u = unwrap_expr(expr);
    match u {
        Expression::AwaitExpression(a) => {
            inspect_sink_expr_for_write(&a.argument, sink_kind, guard, sink_locals, col);
        }
        Expression::LogicalExpression(log) if log.operator == LogicalOperator::And => {
            let eval = eval_owner_predicate(&log.left, &col.ident.owner_slot, &col.ident.var_name, col.ident.idle_is_zero);
            let mut sub_g = guard.clone();
            sub_g.apply(eval, log.left.span(), &col.ctx.snippet(log.left.span()));
            if expr_checks_signal_aborted(&log.left, &col.ident.var_name) {
                sub_g.signal_aborted_checked = true;
            }
            inspect_sink_expr_for_write(&log.right, sink_kind, &sub_g, sink_locals, col);
        }
        Expression::ConditionalExpression(cond) => {
            let eval = eval_owner_predicate(&cond.test, &col.ident.owner_slot, &col.ident.var_name, col.ident.idle_is_zero);
            let mut then_g = guard.clone();
            then_g.apply(eval, cond.test.span(), &col.ctx.snippet(cond.test.span()));
            inspect_sink_expr_for_write(&cond.consequent, sink_kind, &then_g, sink_locals, col);
            let mut else_g = guard.clone();
            else_g.apply(eval.not(), cond.test.span(), &col.ctx.snippet(cond.test.span()));
            inspect_sink_expr_for_write(&cond.alternate, sink_kind, &else_g, sink_locals, col);
        }
        Expression::CallExpression(call) => {
            classify_sink_call_write(call, sink_kind, guard, sink_locals, col);
        }
        Expression::AssignmentExpression(a) => {
            classify_sink_assignment_write(a, sink_kind, guard, sink_locals, col);
        }
        _ => {}
    }
}

fn classify_sink_call_write(
    call: &oxc_ast::ast::CallExpression<'_>,
    sink_kind: &str,
    guard: &GuardState,
    sink_locals: &BTreeSet<String>,
    col: &mut SinkWriteCollector<'_>,
) {
    // Skip zero-arg calls and status/error calls (`setLoading(true/false)` / `setError(err)`).
    if call.arguments.is_empty() {
        return;
    }

    match unwrap_expr(&call.callee) {
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            if name == col.submit_name {
                return;
            }
            // Must be an enclosing binding (shared state/cache setter or mutator), not a local variable.
            if !col.enclosing.bindings.contains(name) || sink_locals.contains(name) {
                return;
            }
            // Skip clear helpers or literal-boolean / literal-null status writes.
            if col.enclosing.clear_helpers.contains_key(name) {
                return;
            }
            if call.arguments.len() == 1
                && let Some(arg0) = call.arguments[0].as_expression()
            {
                if is_status_literal_only(arg0) {
                    return;
                }
                if is_merging_or_append_arg(arg0, &col.enclosing.bindings, sink_locals) {
                    push_unique_reason(
                        &mut col.blocking_reasons,
                        format!("merging or append reducer in `{name}(...)` (not latest-wins overwrite)"),
                    );
                    return;
                }
            }
            // Check for independent per-request key in first argument (e.g. `mutate([reqId, ...], val)`).
            if call.arguments.len() >= 2
                && let Some(key_arg) = call.arguments[0].as_expression()
                && expr_depends_on_request_key(key_arg, &col.ident.var_name, col.submit_params)
            {
                push_unique_reason(&mut col.blocking_reasons, format!("independent per-request write key in `{name}(...)`"));
                return;
            }
            record_sink_write(TargetKey::Call(name.to_string()), call.span, sink_kind, guard, col);
        }
        Expression::StaticMemberExpression(m) => {
            let method = m.property.name.as_str();
            // `Object.assign(shared, chunk)` is a merging write.
            if matches!(unwrap_expr(&m.object), Expression::Identifier(o) if o.name.as_str() == "Object") && method == "assign" {
                if let Some(target_arg) = call.arguments.first().and_then(|a| a.as_expression())
                    && let Expression::Identifier(t) = unwrap_expr(target_arg)
                    && col.enclosing.bindings.contains(t.name.as_str())
                    && !sink_locals.contains(t.name.as_str())
                {
                    push_unique_reason(
                        &mut col.blocking_reasons,
                        "merging `Object.assign` into shared state (not latest-wins overwrite)".to_string(),
                    );
                }
                return;
            }

            let obj_name = match unwrap_expr(&m.object) {
                Expression::Identifier(obj)
                    if col.enclosing.bindings.contains(obj.name.as_str()) && !sink_locals.contains(obj.name.as_str()) =>
                {
                    obj.name.to_string()
                }
                Expression::ThisExpression(_) if col.enclosing.in_class => "this".to_string(),
                _ => return,
            };

            // Skip calls on the owner slot itself (e.g. `abortControllerRef.current.abort()`).
            if col.ident.owner_slot.root_name() == Some(obj_name.as_str()) {
                return;
            }
            if matches!(method, "push" | "unshift" | "splice" | "add" | "append") {
                push_unique_reason(
                    &mut col.blocking_reasons,
                    format!("merging or append call `{obj_name}.{method}(...)` (not latest-wins overwrite)"),
                );
                return;
            }
            // Check `cache.set(key, val)` / `store.set(key, val)` / `subject.next(val)` / `emitter.emit(...)`.
            if matches!(method, "set" | "put") && call.arguments.len() >= 2 {
                if let Some(key_arg) = call.arguments[0].as_expression()
                    && expr_depends_on_request_key(key_arg, &col.ident.var_name, col.submit_params)
                {
                    push_unique_reason(
                        &mut col.blocking_reasons,
                        format!("independent per-request write key in `{obj_name}.{method}(...)`"),
                    );
                    return;
                }
                if let Some(val_arg) = call.arguments[1].as_expression()
                    && is_merging_or_append_arg(val_arg, &col.enclosing.bindings, sink_locals)
                {
                    push_unique_reason(
                        &mut col.blocking_reasons,
                        format!("merging or append reducer in `{obj_name}.{method}(...)` (not latest-wins overwrite)"),
                    );
                    return;
                }
                record_sink_write(TargetKey::MemberCall { object: obj_name, method: method.to_string() }, call.span, sink_kind, guard, col);
            } else if matches!(method, "next" | "update" | "write" | "publish" | "setState") {
                if let Some(arg0) = call.arguments[0].as_expression() {
                    if is_status_literal_only(arg0) {
                        return;
                    }
                    if is_merging_or_append_arg(arg0, &col.enclosing.bindings, sink_locals) {
                        push_unique_reason(
                            &mut col.blocking_reasons,
                            format!("merging or append reducer in `{obj_name}.{method}(...)` (not latest-wins overwrite)"),
                        );
                        return;
                    }
                }
                record_sink_write(TargetKey::MemberCall { object: obj_name, method: method.to_string() }, call.span, sink_kind, guard, col);
            }
        }
        _ => {}
    }
}

fn classify_sink_assignment_write(
    assign: &oxc_ast::ast::AssignmentExpression<'_>,
    sink_kind: &str,
    guard: &GuardState,
    sink_locals: &BTreeSet<String>,
    col: &mut SinkWriteCollector<'_>,
) {
    // Reassigning the owner slot inside the write sink is unmodeled resubmission / ownership mutation.
    if assign_target_matches_slot(&assign.left, &col.ident.owner_slot) {
        push_unique_reason(
            &mut col.blocking_reasons,
            format!("unmodeled owner slot mutation `{}` inside streaming write sink", col.ident.owner_slot.display()),
        );
        return;
    }

    // Compound assignment (`+=`) to an enclosing shared variable/member is an append/accumulator, not latest-wins overwrite.
    if assign.operator == AssignmentOperator::Addition {
        if is_enclosing_assign_target(&assign.left, &col.enclosing.bindings, sink_locals, col.enclosing.in_class) {
            push_unique_reason(&mut col.blocking_reasons, "append (`+=`) into shared state (not latest-wins overwrite)".to_string());
        }
        return;
    }

    if assign.operator != AssignmentOperator::Assign {
        return;
    }

    if is_status_literal_only(&assign.right) {
        return;
    }

    match &assign.left {
        AssignmentTarget::AssignmentTargetIdentifier(id) => {
            if !col.enclosing.bindings.contains(id.name.as_str()) || sink_locals.contains(id.name.as_str()) {
                return;
            }
            if is_merging_or_append_arg(&assign.right, &col.enclosing.bindings, sink_locals) {
                push_unique_reason(
                    &mut col.blocking_reasons,
                    format!("merging or append assignment to `{}` (not latest-wins overwrite)", id.name),
                );
                return;
            }
            record_sink_write(TargetKey::AssignVar(id.name.to_string()), assign.span, sink_kind, guard, col);
        }
        AssignmentTarget::StaticMemberExpression(m) => {
            let target_key = if col.enclosing.in_class && matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) {
                TargetKey::AssignThisMember { prop: m.property.name.to_string() }
            } else if let Expression::Identifier(obj) = unwrap_expr(&m.object)
                && col.enclosing.bindings.contains(obj.name.as_str())
                && !sink_locals.contains(obj.name.as_str())
            {
                TargetKey::AssignMember { object: obj.name.to_string(), prop: m.property.name.to_string() }
            } else {
                return;
            };
            if is_merging_or_append_arg(&assign.right, &col.enclosing.bindings, sink_locals) {
                push_unique_reason(
                    &mut col.blocking_reasons,
                    format!("merging or append assignment to `{}` (not latest-wins overwrite)", target_key.display()),
                );
                return;
            }
            record_sink_write(target_key, assign.span, sink_kind, guard, col);
        }
        AssignmentTarget::ComputedMemberExpression(m) => {
            let is_enclosing = matches!(unwrap_expr(&m.object), Expression::Identifier(obj) if col.enclosing.bindings.contains(obj.name.as_str()) && !sink_locals.contains(obj.name.as_str()))
                || (col.enclosing.in_class && matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)));
            if is_enclosing && expr_depends_on_request_key(&m.expression, &col.ident.var_name, col.submit_params) {
                push_unique_reason(&mut col.blocking_reasons, "independent per-request computed key write".to_string());
            }
        }
        _ => {}
    }
}

fn record_sink_write(target_key: TargetKey, span: Span, sink_kind: &str, guard: &GuardState, col: &mut SinkWriteCollector<'_>) {
    if guard.signal_aborted_checked {
        col.signal_aborted_guarded = true;
    }
    let write_guard = guard.to_write_guard();
    let target_label = target_key.display();
    if !col.target_keys.contains(&target_key) {
        col.target_keys.push(target_key);
    }
    let guard_site = guard.guard_span.map(|gs| col.ctx.site(gs, format!("write guard: {}", write_guard.label())));
    col.writes.push(SinkWriteIr {
        target_label: target_label.clone(),
        sink_kind: sink_kind.to_string(),
        guard: write_guard,
        site: col.ctx.site(span, format!("streaming write to `{target_label}` in {sink_kind}")),
        guard_site,
    });
}

fn is_status_literal_only(expr: &Expression<'_>) -> bool {
    matches!(unwrap_expr(expr), Expression::BooleanLiteral(_) | Expression::NullLiteral(_))
        || matches!(unwrap_expr(expr), Expression::Identifier(id) if id.name.as_str() == "undefined")
}

fn is_merging_or_append_arg(expr: &Expression<'_>, enclosing_bindings: &BTreeSet<String>, sink_locals: &BTreeSet<String>) -> bool {
    match unwrap_expr(expr) {
        // Functional state updater `setState(prev => ...)` merges/transforms prior state.
        Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_) => true,
        // Array spread `[...items, chunk]` where `items` is an enclosing shared binding.
        Expression::ArrayExpression(arr) => arr.elements.iter().any(|el| {
            matches!(
                el,
                oxc_ast::ast::ArrayExpressionElement::SpreadElement(sp)
                    if references_enclosing_binding(&sp.argument, enclosing_bindings, sink_locals)
            )
        }),
        // Object spread `{ ...prevData, ...chunk }` where `prevData` is an enclosing shared binding.
        Expression::ObjectExpression(obj) => obj.properties.iter().any(|p| {
            matches!(
                p,
                ObjectPropertyKind::SpreadProperty(sp)
                    if references_enclosing_binding(&sp.argument, enclosing_bindings, sink_locals)
            )
        }),
        // `items.concat(chunk)` on an enclosing binding.
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && matches!(m.property.name.as_str(), "concat" | "merge")
                && references_enclosing_binding(&m.object, enclosing_bindings, sink_locals)
            {
                return true;
            }
            false
        }
        _ => false,
    }
}

fn references_enclosing_binding(expr: &Expression<'_>, enclosing_bindings: &BTreeSet<String>, sink_locals: &BTreeSet<String>) -> bool {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => enclosing_bindings.contains(id.name.as_str()) && !sink_locals.contains(id.name.as_str()),
        Expression::StaticMemberExpression(m) => references_enclosing_binding(&m.object, enclosing_bindings, sink_locals),
        _ => false,
    }
}

fn expr_depends_on_request_key(expr: &Expression<'_>, id_var: &str, submit_params: &BTreeSet<String>) -> bool {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => id.name.as_str() == id_var || submit_params.contains(id.name.as_str()),
        Expression::ArrayExpression(arr) => {
            arr.elements.iter().any(|el| el.as_expression().is_some_and(|e| expr_depends_on_request_key(e, id_var, submit_params)))
        }
        Expression::TemplateLiteral(tpl) => tpl.expressions.iter().any(|e| expr_depends_on_request_key(e, id_var, submit_params)),
        Expression::StaticMemberExpression(m) => expr_depends_on_request_key(&m.object, id_var, submit_params),
        Expression::BinaryExpression(b) => {
            expr_depends_on_request_key(&b.left, id_var, submit_params) || expr_depends_on_request_key(&b.right, id_var, submit_params)
        }
        _ => false,
    }
}

fn is_enclosing_assign_target(
    target: &AssignmentTarget<'_>,
    enclosing_bindings: &BTreeSet<String>,
    sink_locals: &BTreeSet<String>,
    in_class: bool,
) -> bool {
    match target {
        AssignmentTarget::AssignmentTargetIdentifier(id) => {
            enclosing_bindings.contains(id.name.as_str()) && !sink_locals.contains(id.name.as_str())
        }
        AssignmentTarget::StaticMemberExpression(m) => {
            (in_class && matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)))
                || matches!(unwrap_expr(&m.object), Expression::Identifier(o) if enclosing_bindings.contains(o.name.as_str()) && !sink_locals.contains(o.name.as_str()))
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Recursive Resubmission Check
// ---------------------------------------------------------------------------

fn has_recursive_resubmission(stmts: &[Statement<'_>], submit_name: &str, in_class: bool) -> bool {
    if submit_name.starts_with('<') || submit_name == "default" {
        return false;
    }
    stmts.iter().any(|s| stmt_calls_submit(s, submit_name, in_class))
}

fn stmt_calls_submit(stmt: &Statement<'_>, submit_name: &str, in_class: bool) -> bool {
    match stmt {
        Statement::ExpressionStatement(es) => expr_calls_submit(&es.expression, submit_name, in_class),
        Statement::BlockStatement(b) => b.body.iter().any(|s| stmt_calls_submit(s, submit_name, in_class)),
        Statement::IfStatement(i) => {
            stmt_calls_submit(&i.consequent, submit_name, in_class)
                || i.alternate.as_ref().is_some_and(|a| stmt_calls_submit(a, submit_name, in_class))
        }
        Statement::TryStatement(t) => {
            t.block.body.iter().any(|s| stmt_calls_submit(s, submit_name, in_class))
                || t.handler.as_ref().is_some_and(|h| h.body.body.iter().any(|s| stmt_calls_submit(s, submit_name, in_class)))
                || t.finalizer.as_ref().is_some_and(|f| f.body.iter().any(|s| stmt_calls_submit(s, submit_name, in_class)))
        }
        Statement::ForOfStatement(f) => stmt_calls_submit(&f.body, submit_name, in_class),
        Statement::WhileStatement(w) => stmt_calls_submit(&w.body, submit_name, in_class),
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(|e| expr_calls_submit(e, submit_name, in_class)),
        Statement::VariableDeclaration(vd) => {
            vd.declarations.iter().any(|d| d.init.as_ref().is_some_and(|e| expr_calls_submit(e, submit_name, in_class)))
        }
        _ => false,
    }
}

fn expr_calls_submit(expr: &Expression<'_>, submit_name: &str, in_class: bool) -> bool {
    match unwrap_expr(expr) {
        Expression::AwaitExpression(a) => expr_calls_submit(&a.argument, submit_name, in_class),
        Expression::UnaryExpression(u) => expr_calls_submit(&u.argument, submit_name, in_class),
        Expression::ChainExpression(c) => match &c.expression {
            ChainElement::CallExpression(call) => {
                let direct = matches!(unwrap_expr(&call.callee), Expression::Identifier(id) if id.name.as_str() == submit_name);
                let method = in_class
                    && matches!(
                        unwrap_expr(&call.callee),
                        Expression::StaticMemberExpression(m)
                            if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) && m.property.name.as_str() == submit_name
                    );
                direct
                    || method
                    || expr_calls_submit(&call.callee, submit_name, in_class)
                    || call.arguments.iter().any(|a| a.as_expression().is_some_and(|e| expr_calls_submit(e, submit_name, in_class)))
            }
            _ => false,
        },
        Expression::CallExpression(call) => {
            let direct = matches!(unwrap_expr(&call.callee), Expression::Identifier(id) if id.name.as_str() == submit_name);
            let method = in_class
                && matches!(
                    unwrap_expr(&call.callee),
                    Expression::StaticMemberExpression(m)
                        if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) && m.property.name.as_str() == submit_name
                );
            if direct || method {
                return true;
            }
            expr_calls_submit(&call.callee, submit_name, in_class)
                || call.arguments.iter().any(|a| a.as_expression().is_some_and(|e| expr_calls_submit(e, submit_name, in_class)))
        }
        Expression::NewExpression(ne) => {
            ne.arguments.iter().any(|a| a.as_expression().is_some_and(|e| expr_calls_submit(e, submit_name, in_class)))
        }
        Expression::ObjectExpression(obj) => obj.properties.iter().any(|p| match p {
            ObjectPropertyKind::ObjectProperty(prop) => expr_calls_submit(&prop.value, submit_name, in_class),
            ObjectPropertyKind::MethodProperty(m) => {
                m.value.body.as_ref().is_some_and(|b| b.statements.iter().any(|s| stmt_calls_submit(s, submit_name, in_class)))
            }
            ObjectPropertyKind::SpreadProperty(sp) => expr_calls_submit(&sp.argument, submit_name, in_class),
        }),
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(b) => b.statements.iter().any(|s| stmt_calls_submit(s, submit_name, in_class)),
            other => other.as_expression().is_some_and(|e| expr_calls_submit(e, submit_name, in_class)),
        },
        Expression::FunctionExpression(f) => {
            f.body.as_ref().is_some_and(|b| b.statements.iter().any(|s| stmt_calls_submit(s, submit_name, in_class)))
        }
        Expression::StaticMemberExpression(m) => expr_calls_submit(&m.object, submit_name, in_class),
        Expression::LogicalExpression(l) => {
            expr_calls_submit(&l.left, submit_name, in_class) || expr_calls_submit(&l.right, submit_name, in_class)
        }
        Expression::ConditionalExpression(c) => {
            expr_calls_submit(&c.consequent, submit_name, in_class) || expr_calls_submit(&c.alternate, submit_name, in_class)
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Generic AST Helpers
// ---------------------------------------------------------------------------

fn unwrap_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(t) => expr = &t.expression,
            Expression::TSTypeAssertion(t) => expr = &t.expression,
            Expression::TSNonNullExpression(t) => expr = &t.expression,
            Expression::TSSatisfiesExpression(t) => expr = &t.expression,
            _ => return expr,
        }
    }
}

fn arrow_body_stmts<'a>(body: &'a ArrowFunctionBody<'a>) -> Option<&'a [Statement<'a>]> {
    match body {
        ArrowFunctionBody::FunctionBody(b) => Some(b.statements.as_slice()),
        _ => None,
    }
}

fn collect_writes_in_callback(expr: &Expression<'_>, sink_kind: &str, col: &mut SinkWriteCollector<'_>) {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(a) => {
            let mut sink_locals = col.local_vars.clone();
            collect_param_names(&a.params, &mut sink_locals);
            match &a.body {
                ArrowFunctionBody::FunctionBody(b) => {
                    collect_declared_names_deep(&b.statements, &mut sink_locals);
                    collect_writes_in_stmts(&b.statements, sink_kind, &GuardState::default(), &sink_locals, col);
                }
                other => {
                    if let Some(e) = other.as_expression() {
                        inspect_sink_expr_for_write(e, sink_kind, &GuardState::default(), &sink_locals, col);
                    }
                }
            }
        }
        Expression::FunctionExpression(f) => {
            if let Some(b) = &f.body {
                let mut sink_locals = col.local_vars.clone();
                collect_param_names(&f.params, &mut sink_locals);
                collect_declared_names_deep(&b.statements, &mut sink_locals);
                collect_writes_in_stmts(&b.statements, sink_kind, &GuardState::default(), &sink_locals, col);
            }
        }
        _ => {}
    }
}

fn fn_expr_stmts<'a>(expr: &'a Expression<'a>) -> Option<&'a [Statement<'a>]> {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(a) => arrow_body_stmts(&a.body),
        Expression::FunctionExpression(f) => f.body.as_ref().map(|b: &oxc_allocator::Box<'a, FunctionBody<'a>>| b.statements.as_slice()),
        _ => None,
    }
}

fn binding_ident(pat: &BindingPattern<'_>) -> Option<String> {
    match pat {
        BindingPattern::BindingIdentifier(id) => Some(id.name.to_string()),
        BindingPattern::AssignmentPattern(ap) => binding_ident(&ap.left),
        _ => None,
    }
}

fn collect_binding_names(pat: &BindingPattern<'_>, out: &mut BTreeSet<String>) {
    match pat {
        BindingPattern::BindingIdentifier(id) => {
            out.insert(id.name.to_string());
        }
        BindingPattern::ObjectPattern(obj) => {
            for prop in &obj.properties {
                collect_binding_names(&prop.value, out);
            }
            if let Some(rest) = &obj.rest {
                collect_binding_names(&rest.argument, out);
            }
        }
        BindingPattern::ArrayPattern(arr) => {
            for el in &arr.elements {
                if let Some(pat) = el.as_binding_pattern() {
                    collect_binding_names(pat, out);
                }
            }
            if let Some(rest) = &arr.rest {
                collect_binding_names(&rest.argument, out);
            }
        }
        BindingPattern::AssignmentPattern(ap) => collect_binding_names(&ap.left, out),
    }
}

fn collect_param_names(params: &FormalParameters<'_>, out: &mut BTreeSet<String>) {
    for p in &params.items {
        collect_binding_names(&p.pattern, out);
    }
    if let Some(rest) = &params.rest {
        collect_binding_names(&rest.rest.argument, out);
    }
}

fn collect_for_left_names(f: &ForOfStatement<'_>, out: &mut BTreeSet<String>) {
    if let oxc_ast::ast::ForStatementLeft::VariableDeclaration(vd) = &f.left {
        for d in &vd.declarations {
            collect_binding_names(&d.id, out);
        }
    }
}

fn collect_declared_names(stmts: &[Statement<'_>], out: &mut BTreeSet<String>) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    collect_binding_names(&decl.id, out);
                }
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id {
                    out.insert(id.name.to_string());
                }
            }
            Statement::ClassDeclaration(c) => {
                if let Some(id) = &c.id {
                    out.insert(id.name.to_string());
                }
            }
            Statement::ExportDeclaration(ed) => match &ed.declaration {
                Declaration::VariableDeclaration(vd) => {
                    for d in &vd.declarations {
                        collect_binding_names(&d.id, out);
                    }
                }
                Declaration::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id {
                        out.insert(id.name.to_string());
                    }
                }
                Declaration::ClassDeclaration(c) => {
                    if let Some(id) = &c.id {
                        out.insert(id.name.to_string());
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }
}

fn collect_declared_names_deep(stmts: &[Statement<'_>], out: &mut BTreeSet<String>) {
    collect_declared_names(stmts, out);
    for stmt in stmts {
        match stmt {
            Statement::BlockStatement(b) => collect_declared_names_deep(&b.body, out),
            Statement::TryStatement(t) => {
                collect_declared_names_deep(&t.block.body, out);
                if let Some(h) = &t.handler {
                    collect_declared_names_deep(&h.body.body, out);
                }
                if let Some(f) = &t.finalizer {
                    collect_declared_names_deep(&f.body, out);
                }
            }
            Statement::IfStatement(i) => {
                collect_declared_names_deep(std::slice::from_ref(&i.consequent), out);
                if let Some(alt) = &i.alternate {
                    collect_declared_names_deep(std::slice::from_ref(alt), out);
                }
            }
            Statement::ForOfStatement(f) => {
                collect_for_left_names(f, out);
                collect_declared_names_deep(std::slice::from_ref(&f.body), out);
            }
            Statement::WhileStatement(w) => collect_declared_names_deep(std::slice::from_ref(&w.body), out),
            _ => {}
        }
    }
}

fn prop_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.to_string()),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(str::to_string),
        _ => None,
    }
}

fn member_display(m: &oxc_ast::ast::StaticMemberExpression<'_>) -> Option<String> {
    match unwrap_expr(&m.object) {
        Expression::Identifier(obj) => Some(format!("{}.{}", obj.name, m.property.name)),
        Expression::ThisExpression(_) => Some(format!("this.{}", m.property.name)),
        _ => None,
    }
}

fn stmt_always_exits(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ReturnStatement(_) | Statement::ThrowStatement(_) | Statement::BreakStatement(_) | Statement::ContinueStatement(_) => {
            true
        }
        Statement::BlockStatement(b) => b.body.iter().any(stmt_always_exits),
        Statement::IfStatement(i) => stmt_always_exits(&i.consequent) && i.alternate.as_ref().is_some_and(|a| stmt_always_exits(a)),
        _ => false,
    }
}

fn stmts_contain_async_handoff(stmts: &[Statement<'_>]) -> bool {
    stmts.iter().any(|s| stmt_contains_await(s) || stmt_contains_then_or_writable(s))
}

fn stmt_contains_then_or_writable(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ExpressionStatement(es) => expr_contains_then_or_writable(&es.expression),
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(expr_contains_then_or_writable),
        Statement::VariableDeclaration(vd) => vd.declarations.iter().any(|d| d.init.as_ref().is_some_and(expr_contains_then_or_writable)),
        Statement::BlockStatement(b) => b.body.iter().any(stmt_contains_then_or_writable),
        Statement::TryStatement(t) => t.block.body.iter().any(stmt_contains_then_or_writable),
        Statement::IfStatement(i) => {
            stmt_contains_then_or_writable(&i.consequent) || i.alternate.as_ref().is_some_and(|a| stmt_contains_then_or_writable(a))
        }
        _ => false,
    }
}

fn expr_contains_then_or_writable(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::CallExpression(c) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&c.callee)
                && matches!(m.property.name.as_str(), "then" | "pipeTo" | "on")
            {
                return true;
            }
            expr_contains_then_or_writable(&c.callee)
                || c.arguments.iter().any(|a| a.as_expression().is_some_and(expr_contains_then_or_writable))
        }
        Expression::NewExpression(ne) => {
            matches!(unwrap_expr(&ne.callee), Expression::Identifier(id) if id.name.as_str() == "WritableStream")
        }
        Expression::AwaitExpression(a) => expr_contains_then_or_writable(&a.argument),
        _ => false,
    }
}

fn stmt_contains_await(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ExpressionStatement(es) => expr_contains_await(&es.expression),
        Statement::VariableDeclaration(vd) => vd.declarations.iter().any(|d| d.init.as_ref().is_some_and(expr_contains_await)),
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(expr_contains_await),
        Statement::BlockStatement(b) => b.body.iter().any(stmt_contains_await),
        Statement::TryStatement(t) => {
            t.block.body.iter().any(stmt_contains_await)
                || t.handler.as_ref().is_some_and(|h| h.body.body.iter().any(stmt_contains_await))
                || t.finalizer.as_ref().is_some_and(|f| f.body.iter().any(stmt_contains_await))
        }
        Statement::IfStatement(i) => {
            expr_contains_await(&i.test)
                || stmt_contains_await(&i.consequent)
                || i.alternate.as_ref().is_some_and(|a| stmt_contains_await(a))
        }
        Statement::ForOfStatement(f) => f.r#await || expr_contains_await(&f.right) || stmt_contains_await(&f.body),
        Statement::WhileStatement(w) => expr_contains_await(&w.test) || stmt_contains_await(&w.body),
        Statement::DoWhileStatement(w) => expr_contains_await(&w.test) || stmt_contains_await(&w.body),
        Statement::ForStatement(f) => stmt_contains_await(&f.body),
        _ => false,
    }
}

fn expr_contains_await(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::AwaitExpression(_) => true,
        Expression::CallExpression(c) => {
            expr_contains_await(&c.callee) || c.arguments.iter().any(|a| a.as_expression().is_some_and(expr_contains_await))
        }
        Expression::BinaryExpression(b) => expr_contains_await(&b.left) || expr_contains_await(&b.right),
        Expression::LogicalExpression(l) => expr_contains_await(&l.left) || expr_contains_await(&l.right),
        Expression::UnaryExpression(u) => expr_contains_await(&u.argument),
        Expression::ConditionalExpression(c) => {
            expr_contains_await(&c.test) || expr_contains_await(&c.consequent) || expr_contains_await(&c.alternate)
        }
        Expression::AssignmentExpression(a) => expr_contains_await(&a.right),
        Expression::StaticMemberExpression(m) => expr_contains_await(&m.object),
        Expression::ObjectExpression(obj) => obj.properties.iter().any(|p| match p {
            ObjectPropertyKind::ObjectProperty(prop) => expr_contains_await(&prop.value),
            ObjectPropertyKind::MethodProperty(_) => false,
            ObjectPropertyKind::SpreadProperty(sp) => expr_contains_await(&sp.argument),
        }),
        Expression::ArrayExpression(arr) => arr.elements.iter().any(|el| el.as_expression().is_some_and(expr_contains_await)),
        // Do not descend into nested closures (their awaits belong to their own execution frames).
        Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_) => false,
        _ => false,
    }
}

fn push_unique_reason(list: &mut Vec<String>, reason: String) {
    if !list.contains(&reason) {
        list.push(reason);
    }
}

fn is_non_prod_path(path: &str) -> bool {
    path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn digest_text(text: &str) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in text.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    format!("fnv1a:{hash:016x}")
}
