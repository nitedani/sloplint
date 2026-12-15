//! Front-end Oxc AST + resolved-binding extractor for `thenable-slot-release`.
//!
//! Structurally extracts concurrency-bounded FIFO semaphore/queue dispatchers using Oxc AST and
//! resolved `SymbolId` bindings (zero hardcoded repo, file, or identifier names):
//! - capacity, active-count, and FIFO waiting-queue fields/locals bound to the same instance/scope,
//! - admission method/function accepting `PromiseLike<T>` / async thunks and enqueuing into the queue,
//! - dispatcher guard, `.shift()` dequeue, pre-invocation active increment, `try/catch` sync-throw
//!   release, and reschedule edge,
//! - result-handling policy classification:
//!   - `NormalizeAll`: `Promise.resolve(result)` / `Promise.resolve<T>(result)`, structural
//!     `typeof result?.then === 'function'` check, or `await` + `finally`,
//!   - `InstanceOfPromiseOnly`: `result instanceof Promise` with early decrement in the fallback,
//!   - `DropResultBeforeAssimilation`: `void` / discarded result or early decrement before assimilation,
//! - soundness blockers (`Unknown`, silent in default CLI) for synchronous-only limiters, opaque
//!   executors, custom `[Symbol.hasInstance]`, shadowed `Promise`, or slots released by external
//!   completion tokens.
//!
//! All Oxc AST/semantic inspection stays strictly inside `src/front/`; `src/study/thenable_slot.rs`
//! consumes only the parser-free IR types below.

use crate::front::local::LineIndex;
use crate::model::{FileKind, Program, RepoPath};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, Class, ClassElement,
    Declaration, ExportDefaultDeclarationKind, Expression, FunctionBody, LogicalOperator, MethodDefinitionKind, ObjectPropertyKind,
    PropertyKey, SimpleAssignmentTarget, Statement, TSType, UnaryOperator, UpdateOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_semantic::{Semantic, SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];
const MAX_CANDIDATE_FILES: usize = 64;

// ---------------------------------------------------------------------------
// Public Parser-Free IR (consumed by `src/study/thenable_slot.rs`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ThenableSlotSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SlotRetentionPolicy {
    /// Normalizes every returned value via `Promise.resolve(...)`, structural `.then` check,
    /// or `await` + `finally`, holding the slot for both native promises and structural thenables.
    NormalizeAll,
    /// Guards slot retention with `result instanceof Promise` and decrements the active counter
    /// in the fallback branch, releasing the slot early on any structural thenable (`{ then }`).
    InstanceOfPromiseOnly,
    /// Drops the thunk return value (e.g. `Promise.resolve(void next.thunk())`) or decrements the
    /// active counter before assimilating the returned promise/thenable.
    DropResultBeforeAssimilation,
}

impl SlotRetentionPolicy {
    pub const fn label(self) -> &'static str {
        match self {
            Self::NormalizeAll => "Promise.resolve / structural thenable assimilation",
            Self::InstanceOfPromiseOnly => "instanceof Promise guard with early else-branch release",
            Self::DropResultBeforeAssimilation => "dropped thunk return value / early release before assimilation",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ThenableSlotDispatcherIr {
    pub path: String,
    pub name: String,
    pub source_digests: Vec<(String, String)>,
    pub retention_policy: SlotRetentionPolicy,
    pub sites: Vec<ThenableSlotSite>,
    pub unknown_reasons: Vec<String>,
}

#[derive(Debug, Clone, Default)]
pub struct ThenableSlotProgramIr {
    pub dispatchers: Vec<ThenableSlotDispatcherIr>,
}

// ---------------------------------------------------------------------------
// Internal Slot & Method Representation
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum StateSlot {
    Local(SymbolId),
    Field(String),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum MethodKey {
    Field(String),
    Local(SymbolId),
}

struct CallableUnit<'a> {
    key: MethodKey,
    display_name: String,
    span: Span,
    is_async: bool,
    params: &'a oxc_ast::ast::FormalParameters<'a>,
    body: &'a FunctionBody<'a>,
}

#[allow(dead_code)]
#[derive(Debug, Clone)]
struct DispatchCore {
    queue_slot: StateSlot,
    active_slot: StateSlot,
    capacity_slot: StateSlot,
    entry_sym: SymbolId,
    dequeue_span: Span,
    increment_span: Span,
}

#[allow(dead_code)]
#[derive(Debug, Clone)]
struct AdmissionInfo {
    admit_span: Span,
    thunk_prop: Option<String>,
    resolve_prop: Option<String>,
    reject_prop: Option<String>,
    has_promise_wrapper: bool,
    sync_only_return_reason: Option<String>,
    reschedule_target: Option<MethodKey>,
    external_token_only: bool,
}

#[derive(Debug, Clone)]
enum ResultAnalysis {
    Classified {
        policy: SlotRetentionPolicy,
        primary_span: Span,
        early_decrement_span: Option<Span>,
        next_admission_span: Option<Span>,
        reschedule_target: Option<MethodKey>,
    },
    Unknown {
        reason: String,
        span: Span,
    },
    NotApplicable,
}

// ---------------------------------------------------------------------------
// Public Entry Point
// ---------------------------------------------------------------------------

pub fn extract_program(program: &Program) -> ThenableSlotProgramIr {
    let mut out = ThenableSlotProgramIr::default();

    let prod_files: Vec<(RepoPath, &str)> = program
        .snapshot
        .texts()
        .filter(|(path, _)| is_candidate_source_path(program, path))
        .map(|(path, text)| (path.clone(), text.as_ref()))
        .collect();

    let mut parsed_count = 0usize;
    for (path, text) in &prod_files {
        if parsed_count >= MAX_CANDIDATE_FILES {
            break;
        }
        if !might_contain_thenable_semaphore(text) {
            continue;
        }
        parsed_count += 1;
        extract_file(path.as_str(), text, &mut out.dispatchers);
    }

    out.dispatchers.sort_by(|a, b| a.path.cmp(&b.path).then_with(|| a.name.cmp(&b.name)));
    out
}

fn is_candidate_source_path(program: &Program, path: &RepoPath) -> bool {
    let s = path.as_str();
    if !(s.ends_with(".ts")
        || s.ends_with(".tsx")
        || s.ends_with(".mts")
        || s.ends_with(".cts")
        || s.ends_with(".js")
        || s.ends_with(".jsx")
        || s.ends_with(".mjs")
        || s.ends_with(".cjs"))
    {
        return false;
    }
    if s.ends_with(".d.ts") || s.ends_with(".d.mts") || s.ends_with(".d.cts") {
        return false;
    }
    if s.contains(".test.") || s.contains(".spec.") {
        return false;
    }
    if s.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg)) {
        return false;
    }
    if let Some(file) = program.files.iter().find(|f| f.path == *path)
        && file.kind != FileKind::Source
    {
        return false;
    }
    true
}

fn might_contain_thenable_semaphore(text: &str) -> bool {
    let has_queue = text.contains(".shift(") && text.contains(".push(");
    let has_inc = text.contains("++") || text.contains("+=");
    let has_dec = text.contains("--") || text.contains("-=");
    let has_async = text.contains("Promise") || text.contains(".then(") || text.contains("await ");
    has_queue && has_inc && has_dec && has_async
}

// ---------------------------------------------------------------------------
// File Extraction
// ---------------------------------------------------------------------------

fn extract_file(path: &str, text: &str, out: &mut Vec<ThenableSlotDispatcherIr>) {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return;
    }

    let semantic = SemanticBuilder::new().build(&parsed.program).semantic;
    let lines = LineIndex::new(text);
    let digest = fnv1a_digest(text);

    let file_has_custom_has_instance = find_custom_has_instance(&parsed.program.body);
    let file_shadows_promise = file_overrides_global_promise(&parsed.program.body);
    let thenable_helpers = collect_structural_thenable_helpers(&parsed.program.body, &semantic);

    let ctx = FileContext {
        path,
        text,
        lines: &lines,
        digest: &digest,
        semantic: &semantic,
        file_has_custom_has_instance,
        file_shadows_promise,
        thenable_helpers: &thenable_helpers,
    };

    for stmt in &parsed.program.body {
        visit_top_level_stmt(stmt, &ctx, out);
    }
}

struct FileContext<'a> {
    path: &'a str,
    text: &'a str,
    lines: &'a LineIndex<'a>,
    digest: &'a str,
    semantic: &'a Semantic<'a>,
    file_has_custom_has_instance: Option<Span>,
    file_shadows_promise: Option<Span>,
    thenable_helpers: &'a BTreeSet<SymbolId>,
}

fn visit_top_level_stmt<'a>(stmt: &'a Statement<'a>, ctx: &FileContext<'a>, out: &mut Vec<ThenableSlotDispatcherIr>) {
    match stmt {
        Statement::ClassDeclaration(class) => analyze_class(class, None, ctx, out),
        Statement::FunctionDeclaration(func) => {
            if let Some(body) = &func.body {
                let name = func.id.as_ref().map_or_else(|| "anonymous".to_string(), |id| id.name.to_string());
                analyze_closure_scope(&name, func.span, body, ctx, out);
            }
        }
        Statement::VariableDeclaration(decl) => visit_var_decl_containers(decl, ctx, out),
        Statement::ExportDeclaration(export) => match &export.declaration {
            Declaration::ClassDeclaration(class) => analyze_class(class, None, ctx, out),
            Declaration::FunctionDeclaration(func) => {
                if let Some(body) = &func.body {
                    let name = func.id.as_ref().map_or_else(|| "anonymous".to_string(), |id| id.name.to_string());
                    analyze_closure_scope(&name, func.span, body, ctx, out);
                }
            }
            Declaration::VariableDeclaration(vdecl) => visit_var_decl_containers(vdecl, ctx, out),
            _ => {}
        },
        Statement::ExportDefaultDeclaration(export) => match &export.declaration {
            ExportDefaultDeclarationKind::ClassDeclaration(class) => analyze_class(class, Some("default"), ctx, out),
            ExportDefaultDeclarationKind::FunctionDeclaration(func) => {
                if let Some(body) = &func.body {
                    let name = func.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.to_string());
                    analyze_closure_scope(&name, func.span, body, ctx, out);
                }
            }
            ExportDefaultDeclarationKind::ArrowFunctionExpression(arrow) => {
                if let ArrowFunctionBody::FunctionBody(body) = &arrow.body {
                    analyze_closure_scope("default", arrow.span, body, ctx, out);
                }
            }
            ExportDefaultDeclarationKind::FunctionExpression(func) => {
                if let Some(body) = &func.body {
                    analyze_closure_scope("default", func.span, body, ctx, out);
                }
            }
            ExportDefaultDeclarationKind::ClassExpression(class) => analyze_class(class, Some("default"), ctx, out),
            _ => {}
        },
        _ => {}
    }
}

fn visit_var_decl_containers<'a>(decl: &'a VariableDeclaration<'a>, ctx: &FileContext<'a>, out: &mut Vec<ThenableSlotDispatcherIr>) {
    for d in &decl.declarations {
        let name = d.id.get_binding_identifier().map_or_else(|| "anonymous".to_string(), |id| id.name.to_string());
        let Some(init) = &d.init else { continue };
        match unwrap_expr(init) {
            Expression::ClassExpression(class) => analyze_class(class, Some(&name), ctx, out),
            Expression::FunctionExpression(func) => {
                if let Some(body) = &func.body {
                    analyze_closure_scope(&name, func.span, body, ctx, out);
                }
            }
            Expression::ArrowFunctionExpression(arrow) => {
                if let ArrowFunctionBody::FunctionBody(body) = &arrow.body {
                    analyze_closure_scope(&name, arrow.span, body, ctx, out);
                }
            }
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// Class & Closure Container Analysis
// ---------------------------------------------------------------------------

fn analyze_class<'a>(class: &'a Class<'a>, fallback_name: Option<&str>, ctx: &FileContext<'a>, out: &mut Vec<ThenableSlotDispatcherIr>) {
    let class_name = class
        .id
        .as_ref()
        .map(|id| id.name.to_string())
        .or_else(|| fallback_name.map(str::to_string))
        .unwrap_or_else(|| "Class".to_string());

    let mut units: Vec<CallableUnit<'a>> = Vec::new();
    for elem in &class.body.body {
        match elem {
            ClassElement::MethodDefinition(m) if m.kind == MethodDefinitionKind::Method => {
                let Some(body) = &m.value.body else { continue };
                let Some(name) = property_key_name(&m.key) else { continue };
                units.push(CallableUnit {
                    key: MethodKey::Field(name.clone()),
                    display_name: name,
                    span: m.span,
                    is_async: m.value.r#async,
                    params: &m.value.params,
                    body,
                });
            }
            ClassElement::PropertyDefinition(p) => {
                let Some(init) = &p.value else { continue };
                let Some(name) = property_key_name(&p.key) else { continue };
                match unwrap_expr(init) {
                    Expression::ArrowFunctionExpression(arrow) => {
                        if let ArrowFunctionBody::FunctionBody(body) = &arrow.body {
                            units.push(CallableUnit {
                                key: MethodKey::Field(name.clone()),
                                display_name: name,
                                span: p.span,
                                is_async: arrow.r#async,
                                params: &arrow.params,
                                body,
                            });
                        }
                    }
                    Expression::FunctionExpression(func) => {
                        if let Some(body) = &func.body {
                            units.push(CallableUnit {
                                key: MethodKey::Field(name.clone()),
                                display_name: name,
                                span: p.span,
                                is_async: func.r#async,
                                params: &func.params,
                                body,
                            });
                        }
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }

    if units.is_empty() {
        return;
    }

    analyze_units(&class_name, class.span, &units, true, ctx, out);
}

fn analyze_closure_scope<'a>(
    scope_name: &str,
    scope_span: Span,
    body: &'a FunctionBody<'a>,
    ctx: &FileContext<'a>,
    out: &mut Vec<ThenableSlotDispatcherIr>,
) {
    let mut units: Vec<CallableUnit<'a>> = Vec::new();
    collect_closure_units(&body.statements, &mut units);
    if units.is_empty() {
        return;
    }
    analyze_units(scope_name, scope_span, &units, false, ctx, out);
}

fn collect_closure_units<'a>(stmts: &'a [Statement<'a>], out: &mut Vec<CallableUnit<'a>>) {
    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(func) => {
                if let (Some(id), Some(body)) = (&func.id, &func.body)
                    && let Some(sym) = id.symbol_id.get()
                {
                    out.push(CallableUnit {
                        key: MethodKey::Local(sym),
                        display_name: id.name.to_string(),
                        span: func.span,
                        is_async: func.r#async,
                        params: &func.params,
                        body,
                    });
                }
            }
            Statement::VariableDeclaration(decl) => {
                for d in &decl.declarations {
                    let Some(id) = d.id.get_binding_identifier() else { continue };
                    let Some(sym) = id.symbol_id.get() else { continue };
                    let Some(init) = &d.init else { continue };
                    match unwrap_expr(init) {
                        Expression::ArrowFunctionExpression(arrow) => {
                            if let ArrowFunctionBody::FunctionBody(body) = &arrow.body {
                                out.push(CallableUnit {
                                    key: MethodKey::Local(sym),
                                    display_name: id.name.to_string(),
                                    span: d.span,
                                    is_async: arrow.r#async,
                                    params: &arrow.params,
                                    body,
                                });
                            }
                        }
                        Expression::FunctionExpression(func) => {
                            if let Some(body) = &func.body {
                                out.push(CallableUnit {
                                    key: MethodKey::Local(sym),
                                    display_name: id.name.to_string(),
                                    span: d.span,
                                    is_async: func.r#async,
                                    params: &func.params,
                                    body,
                                });
                            }
                        }
                        _ => {}
                    }
                }
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument
                    && let Expression::ObjectExpression(obj) = unwrap_expr(arg)
                {
                    for prop in &obj.properties {
                        match prop {
                            ObjectPropertyKind::MethodProperty(m) => {
                                if let (Some(name), Some(body)) = (property_key_name(&m.key), &m.value.body) {
                                    out.push(CallableUnit {
                                        key: MethodKey::Field(name.clone()),
                                        display_name: name,
                                        span: m.span,
                                        is_async: m.value.r#async,
                                        params: &m.value.params,
                                        body,
                                    });
                                }
                            }
                            ObjectPropertyKind::ObjectProperty(p) => {
                                if let Some(name) = property_key_name(&p.key) {
                                    match unwrap_expr(&p.value) {
                                        Expression::ArrowFunctionExpression(arrow) => {
                                            if let ArrowFunctionBody::FunctionBody(body) = &arrow.body {
                                                out.push(CallableUnit {
                                                    key: MethodKey::Field(name.clone()),
                                                    display_name: name,
                                                    span: p.span,
                                                    is_async: arrow.r#async,
                                                    params: &arrow.params,
                                                    body,
                                                });
                                            }
                                        }
                                        Expression::FunctionExpression(func) => {
                                            if let Some(body) = &func.body {
                                                out.push(CallableUnit {
                                                    key: MethodKey::Field(name.clone()),
                                                    display_name: name,
                                                    span: p.span,
                                                    is_async: func.r#async,
                                                    params: &func.params,
                                                    body,
                                                });
                                            }
                                        }
                                        _ => {}
                                    }
                                }
                            }
                            ObjectPropertyKind::SpreadProperty(_) => {}
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

fn analyze_units<'a>(
    container_name: &str,
    _container_span: Span,
    units: &[CallableUnit<'a>],
    is_class: bool,
    ctx: &FileContext<'a>,
    out: &mut Vec<ThenableSlotDispatcherIr>,
) {
    // Identify helper methods/functions that release a slot (`active--` + optional reschedule).
    for (dispatch_idx, dispatch_unit) in units.iter().enumerate() {
        let Some(core) = extract_dispatch_core(dispatch_unit.body, ctx.semantic) else {
            continue;
        };

        // Find the admission unit(s) pushing into the same `queue_slot`.
        let admission = units
            .iter()
            .enumerate()
            .filter(|(idx, _)| *idx != dispatch_idx)
            .find_map(|(_, u)| extract_admission_info(u, &core.queue_slot, ctx.semantic));

        let Some(admission) = admission else {
            continue;
        };

        // Collect same-container release helpers (`active--` + reschedule/dispatch).
        let release_helpers = collect_release_helpers(units, &core.active_slot, ctx.semantic);

        let mut unknown_reasons: Vec<String> = Vec::new();
        let mut sites: Vec<ThenableSlotSite> = Vec::new();

        // Blocker 1: custom Symbol.hasInstance anywhere in the file.
        if let Some(span) = ctx.file_has_custom_has_instance {
            unknown_reasons.push("custom `Symbol.hasInstance` overrides `instanceof Promise` behavior".to_string());
            sites.push(make_site(ctx.path, ctx.text, ctx.lines, span, "custom Symbol.hasInstance definition"));
        }

        // Blocker 2: shadowed `Promise` intrinsic.
        if let Some(span) = ctx.file_shadows_promise.or_else(|| find_shadowed_promise_in_units(units, ctx.semantic)) {
            unknown_reasons.push("`Promise` intrinsic is shadowed in scope; standard Promise semantics cannot be assumed".to_string());
            sites.push(make_site(ctx.path, ctx.text, ctx.lines, span, "shadowed Promise reference"));
        }

        // Blocker 3: synchronous-only admission signature.
        if let Some(reason) = &admission.sync_only_return_reason {
            unknown_reasons.push(reason.clone());
            sites.push(make_site(ctx.path, ctx.text, ctx.lines, admission.admit_span, "synchronous-only admission signature"));
        }

        // Blocker 4: external completion token admission (no thunk, resolves a release callback/token).
        let has_external_release_method = units.iter().enumerate().any(|(idx, u)| {
            idx != dispatch_idx
                && !release_helpers.contains(&u.key)
                && body_decrements_slot(u.body, &core.active_slot, ctx.semantic)
                && u.key != dispatch_unit.key
        });

        let analysis = if admission.external_token_only {
            ResultAnalysis::Unknown {
                reason: "slot is released by an external completion token rather than the thunk return value".to_string(),
                span: dispatch_unit.span,
            }
        } else {
            analyze_dispatch_result(dispatch_unit, &core, &admission, &release_helpers, units, is_class, ctx.semantic, ctx.thenable_helpers)
        };

        // Check reschedule edge (from admission or dispatch) to verify supported scheduler.
        let mut retention_policy = SlotRetentionPolicy::NormalizeAll;
        match analysis {
            ResultAnalysis::NotApplicable => {
                // If an external release method exists alongside a token-style dispatcher, emit Unknown.
                if has_external_release_method && !admission.has_promise_wrapper {
                    unknown_reasons.push("slot is released by an external completion token rather than the thunk return value".to_string());
                } else {
                    continue;
                }
            }
            ResultAnalysis::Unknown { reason, span } => {
                unknown_reasons.push(reason);
                sites.push(make_site(ctx.path, ctx.text, ctx.lines, span, "soundness blocker in dispatcher"));
            }
            ResultAnalysis::Classified { policy, primary_span, early_decrement_span, next_admission_span, reschedule_target } => {
                retention_policy = policy;

                // Validate reschedule target if it delegates to another method/function.
                let sched_target = reschedule_target.as_ref().or(admission.reschedule_target.as_ref());
                if let Some(target_key) = sched_target
                    && *target_key != dispatch_unit.key
                    && let Some(sched_unit) = units.iter().find(|u| u.key == *target_key)
                    && let Some(blocker) = verify_reschedule_unit(sched_unit, &dispatch_unit.key, ctx.semantic)
                {
                    unknown_reasons.push(blocker);
                }

                // Order sites so primary site is the retention-decision / early-release line,
                // followed by early decrement + next admission + admission contract.
                sites.push(make_site(
                    ctx.path,
                    ctx.text,
                    ctx.lines,
                    primary_span,
                    match policy {
                        SlotRetentionPolicy::InstanceOfPromiseOnly => {
                            "slot retention guarded by `instanceof Promise` (misses structural thenables)"
                        }
                        SlotRetentionPolicy::DropResultBeforeAssimilation => {
                            "thunk return value dropped or slot released before Promise/thenable assimilation"
                        }
                        SlotRetentionPolicy::NormalizeAll => "thunk result normalized before slot release",
                    },
                ));
                if let Some(dec_span) = early_decrement_span {
                    sites.push(make_site(ctx.path, ctx.text, ctx.lines, dec_span, "early active-slot decrement on fallback path"));
                }
                if let Some(adm_span) = next_admission_span {
                    sites.push(make_site(
                        ctx.path,
                        ctx.text,
                        ctx.lines,
                        adm_span,
                        "next queued job scheduled/admitted while thenable is still pending",
                    ));
                }
            }
        }

        sites.push(make_site(ctx.path, ctx.text, ctx.lines, core.dequeue_span, "FIFO dequeue and pre-invocation slot reservation"));
        sites.push(make_site(ctx.path, ctx.text, ctx.lines, admission.admit_span, "admission API enqueuing queued work"));

        // Deduplicate unknown_reasons while preserving order.
        let mut seen = BTreeSet::new();
        unknown_reasons.retain(|r| seen.insert(r.clone()));

        let full_name = format!("{container_name}.{}", dispatch_unit.display_name);
        out.push(ThenableSlotDispatcherIr {
            path: ctx.path.to_string(),
            name: full_name,
            source_digests: vec![(ctx.path.to_string(), ctx.digest.to_string())],
            retention_policy,
            sites,
            unknown_reasons,
        });
    }
}

// ---------------------------------------------------------------------------
// Step A: Dispatcher Core Extraction (guard + FIFO shift + active increment)
// ---------------------------------------------------------------------------

fn extract_dispatch_core<'a>(body: &'a FunctionBody<'a>, semantic: &Semantic<'a>) -> Option<DispatchCore> {
    let mut guard_queue: Option<StateSlot> = None;
    let mut guard_active_cap: Option<(StateSlot, StateSlot)> = None;
    let mut dequeue: Option<(StateSlot, SymbolId, Span)> = None;
    let mut increment: Option<(StateSlot, Span)> = None;

    scan_dispatch_stmts(&body.statements, semantic, &mut guard_queue, &mut guard_active_cap, &mut dequeue, &mut increment);

    let (queue_slot, entry_sym, dequeue_span) = dequeue?;
    let (inc_slot, increment_span) = increment?;
    let guard_q = guard_queue?;
    let (lhs, rhs) = guard_active_cap?;

    if guard_q != queue_slot {
        return None;
    }
    let capacity_slot = if lhs == inc_slot && rhs != inc_slot {
        rhs
    } else if rhs == inc_slot && lhs != inc_slot {
        lhs
    } else {
        return None;
    };

    Some(DispatchCore { queue_slot, active_slot: inc_slot, capacity_slot, entry_sym, dequeue_span, increment_span })
}

fn scan_dispatch_stmts<'a>(
    stmts: &'a [Statement<'a>],
    semantic: &Semantic<'a>,
    guard_queue: &mut Option<StateSlot>,
    guard_active_cap: &mut Option<(StateSlot, StateSlot)>,
    dequeue: &mut Option<(StateSlot, SymbolId, Span)>,
    increment: &mut Option<(StateSlot, Span)>,
) {
    for stmt in stmts {
        match stmt {
            Statement::IfStatement(if_stmt) => {
                let prev_q = guard_queue.is_some();
                let prev_ac = guard_active_cap.is_some();
                collect_guard_parts(&if_stmt.test, semantic, guard_queue, guard_active_cap);
                if (guard_queue.is_some() != prev_q || guard_active_cap.is_some() != prev_ac)
                    && let Statement::BlockStatement(block) = &if_stmt.consequent
                    && !block_always_returns(&block.body)
                {
                    scan_dispatch_stmts(&block.body, semantic, guard_queue, guard_active_cap, dequeue, increment);
                }
            }
            Statement::VariableDeclaration(vdecl) => {
                if dequeue.is_none() {
                    for d in &vdecl.declarations {
                        let Some(sym) = binding_symbol(&d.id) else { continue };
                        let Some(init) = &d.init else { continue };
                        if let Some(q_slot) = extract_shift_call_slot(init, semantic) {
                            *dequeue = Some((q_slot, sym, d.span));
                            break;
                        }
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                if increment.is_none()
                    && let Some(slot) = extract_increment_slot(&es.expression, semantic)
                {
                    *increment = Some((slot, es.span));
                }
            }
            Statement::BlockStatement(block) => {
                scan_dispatch_stmts(&block.body, semantic, guard_queue, guard_active_cap, dequeue, increment);
            }
            _ => {}
        }
    }
}

fn block_always_returns(stmts: &[Statement<'_>]) -> bool {
    stmts.iter().any(|s| matches!(s, Statement::ReturnStatement(_)))
}

fn collect_guard_parts<'a>(
    expr: &'a Expression<'a>,
    semantic: &Semantic<'a>,
    queue_slot: &mut Option<StateSlot>,
    active_cap: &mut Option<(StateSlot, StateSlot)>,
) {
    match unwrap_expr(expr) {
        Expression::LogicalExpression(log) if matches!(log.operator, LogicalOperator::Or | LogicalOperator::And) => {
            collect_guard_parts(&log.left, semantic, queue_slot, active_cap);
            collect_guard_parts(&log.right, semantic, queue_slot, active_cap);
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            if queue_slot.is_none()
                && let Some(q) = extract_length_slot(&u.argument, semantic)
            {
                *queue_slot = Some(q);
            }
        }
        Expression::BinaryExpression(bin) => {
            if queue_slot.is_none() {
                if let Some(q) = extract_length_slot(&bin.left, semantic)
                    && is_numeric_zero_or_one(&bin.right)
                {
                    *queue_slot = Some(q);
                    return;
                }
                if let Some(q) = extract_length_slot(&bin.right, semantic)
                    && is_numeric_zero_or_one(&bin.left)
                {
                    *queue_slot = Some(q);
                    return;
                }
            }
            if active_cap.is_none()
                && matches!(
                    bin.operator,
                    BinaryOperator::StrictEquality
                        | BinaryOperator::Equality
                        | BinaryOperator::GreaterEqualThan
                        | BinaryOperator::GreaterThan
                        | BinaryOperator::LessThan
                        | BinaryOperator::LessEqualThan
                )
                && let (Some(l), Some(r)) = (expr_to_slot(semantic, &bin.left), expr_to_slot(semantic, &bin.right))
            {
                *active_cap = Some((l, r));
            }
        }
        _ => {}
    }
}

fn extract_length_slot<'a>(expr: &'a Expression<'a>, semantic: &Semantic<'a>) -> Option<StateSlot> {
    if let Expression::StaticMemberExpression(m) = unwrap_expr(expr)
        && m.property.name == "length"
    {
        return expr_to_slot(semantic, &m.object);
    }
    None
}

fn extract_shift_call_slot<'a>(expr: &'a Expression<'a>, semantic: &Semantic<'a>) -> Option<StateSlot> {
    if let Expression::CallExpression(call) = unwrap_expr(expr)
        && let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
        && m.property.name == "shift"
        && call.arguments.is_empty()
    {
        return expr_to_slot(semantic, &m.object);
    }
    None
}

fn extract_increment_slot<'a>(expr: &'a Expression<'a>, semantic: &Semantic<'a>) -> Option<StateSlot> {
    match unwrap_expr(expr) {
        Expression::UpdateExpression(u) if u.operator == UpdateOperator::Increment => simple_target_to_slot(semantic, &u.argument),
        Expression::AssignmentExpression(a) if a.operator == AssignmentOperator::Addition && is_numeric_one(&a.right) => {
            target_to_slot(semantic, &a.left)
        }
        Expression::AssignmentExpression(a) if a.operator == AssignmentOperator::Assign => {
            let slot = target_to_slot(semantic, &a.left)?;
            if let Expression::BinaryExpression(b) = unwrap_expr(&a.right)
                && b.operator == BinaryOperator::Addition
                && ((expr_to_slot(semantic, &b.left).as_ref() == Some(&slot) && is_numeric_one(&b.right))
                    || (expr_to_slot(semantic, &b.right).as_ref() == Some(&slot) && is_numeric_one(&b.left)))
            {
                return Some(slot);
            }
            None
        }
        _ => None,
    }
}

fn extract_decrement_slot<'a>(expr: &'a Expression<'a>, semantic: &Semantic<'a>) -> Option<StateSlot> {
    match unwrap_expr(expr) {
        Expression::UpdateExpression(u) if u.operator == UpdateOperator::Decrement => simple_target_to_slot(semantic, &u.argument),
        Expression::AssignmentExpression(a) if a.operator == AssignmentOperator::Subtraction && is_numeric_one(&a.right) => {
            target_to_slot(semantic, &a.left)
        }
        Expression::AssignmentExpression(a) if a.operator == AssignmentOperator::Assign => {
            let slot = target_to_slot(semantic, &a.left)?;
            if let Expression::BinaryExpression(b) = unwrap_expr(&a.right)
                && b.operator == BinaryOperator::Subtraction
                && expr_to_slot(semantic, &b.left).as_ref() == Some(&slot)
                && is_numeric_one(&b.right)
            {
                return Some(slot);
            }
            None
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Step B: Admission Extraction (`lock` / `acquire` / `enqueue`)
// ---------------------------------------------------------------------------

fn extract_admission_info<'a>(unit: &CallableUnit<'a>, queue_slot: &StateSlot, semantic: &Semantic<'a>) -> Option<AdmissionInfo> {
    let param_syms: BTreeMap<SymbolId, Option<&'a TSType<'a>>> = unit
        .params
        .items
        .iter()
        .filter_map(|p| {
            let sym = binding_symbol(&p.pattern)?;
            let ty = p.type_annotation.as_ref().map(|t| &t.type_annotation);
            Some((sym, ty))
        })
        .collect();

    let mut found_push = false;
    let mut thunk_prop: Option<String> = None;
    let mut thunk_param_sym: Option<SymbolId> = None;
    let mut resolve_prop: Option<String> = None;
    let mut reject_prop: Option<String> = None;
    let mut has_promise_wrapper = false;
    let mut reschedule_target: Option<MethodKey> = None;

    scan_admission_stmts(
        &unit.body.statements,
        queue_slot,
        &param_syms,
        semantic,
        None,
        None,
        &mut found_push,
        &mut thunk_prop,
        &mut thunk_param_sym,
        &mut resolve_prop,
        &mut reject_prop,
        &mut has_promise_wrapper,
        &mut reschedule_target,
    );

    if !found_push {
        return None;
    }

    let external_token_only = thunk_prop.is_none() && resolve_prop.is_some();
    let sync_only_return_reason = if let Some(sym) = thunk_param_sym {
        param_syms.get(&sym).copied().flatten().and_then(check_thunk_type_sync_only)
    } else if !external_token_only && !has_promise_wrapper && !unit.is_async {
        Some("synchronous-only admission API (no Promise wrapper or async assimilation)".to_string())
    } else {
        None
    };

    Some(AdmissionInfo {
        admit_span: unit.span,
        thunk_prop,
        resolve_prop,
        reject_prop,
        has_promise_wrapper,
        sync_only_return_reason,
        reschedule_target,
        external_token_only,
    })
}

#[allow(clippy::too_many_arguments)]
fn scan_admission_stmts<'a>(
    stmts: &'a [Statement<'a>],
    queue_slot: &StateSlot,
    param_syms: &BTreeMap<SymbolId, Option<&'a TSType<'a>>>,
    semantic: &Semantic<'a>,
    resolve_sym: Option<SymbolId>,
    reject_sym: Option<SymbolId>,
    found_push: &mut bool,
    thunk_prop: &mut Option<String>,
    thunk_param_sym: &mut Option<SymbolId>,
    resolve_prop: &mut Option<String>,
    reject_prop: &mut Option<String>,
    has_promise_wrapper: &mut bool,
    reschedule_target: &mut Option<MethodKey>,
) {
    for stmt in stmts {
        match stmt {
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    scan_admission_expr(
                        arg,
                        queue_slot,
                        param_syms,
                        semantic,
                        resolve_sym,
                        reject_sym,
                        found_push,
                        thunk_prop,
                        thunk_param_sym,
                        resolve_prop,
                        reject_prop,
                        has_promise_wrapper,
                        reschedule_target,
                    );
                }
            }
            Statement::ExpressionStatement(es) => {
                scan_admission_expr(
                    &es.expression,
                    queue_slot,
                    param_syms,
                    semantic,
                    resolve_sym,
                    reject_sym,
                    found_push,
                    thunk_prop,
                    thunk_param_sym,
                    resolve_prop,
                    reject_prop,
                    has_promise_wrapper,
                    reschedule_target,
                );
            }
            Statement::VariableDeclaration(vdecl) => {
                for d in &vdecl.declarations {
                    if let Some(init) = &d.init {
                        scan_admission_expr(
                            init,
                            queue_slot,
                            param_syms,
                            semantic,
                            resolve_sym,
                            reject_sym,
                            found_push,
                            thunk_prop,
                            thunk_param_sym,
                            resolve_prop,
                            reject_prop,
                            has_promise_wrapper,
                            reschedule_target,
                        );
                    }
                }
            }
            Statement::BlockStatement(block) => {
                scan_admission_stmts(
                    &block.body,
                    queue_slot,
                    param_syms,
                    semantic,
                    resolve_sym,
                    reject_sym,
                    found_push,
                    thunk_prop,
                    thunk_param_sym,
                    resolve_prop,
                    reject_prop,
                    has_promise_wrapper,
                    reschedule_target,
                );
            }
            Statement::IfStatement(if_stmt) => {
                scan_admission_stmts(
                    std::slice::from_ref(&if_stmt.consequent),
                    queue_slot,
                    param_syms,
                    semantic,
                    resolve_sym,
                    reject_sym,
                    found_push,
                    thunk_prop,
                    thunk_param_sym,
                    resolve_prop,
                    reject_prop,
                    has_promise_wrapper,
                    reschedule_target,
                );
                if let Some(alt) = &if_stmt.alternate {
                    scan_admission_stmts(
                        std::slice::from_ref(alt),
                        queue_slot,
                        param_syms,
                        semantic,
                        resolve_sym,
                        reject_sym,
                        found_push,
                        thunk_prop,
                        thunk_param_sym,
                        resolve_prop,
                        reject_prop,
                        has_promise_wrapper,
                        reschedule_target,
                    );
                }
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn scan_admission_expr<'a>(
    expr: &'a Expression<'a>,
    queue_slot: &StateSlot,
    param_syms: &BTreeMap<SymbolId, Option<&'a TSType<'a>>>,
    semantic: &Semantic<'a>,
    resolve_sym: Option<SymbolId>,
    reject_sym: Option<SymbolId>,
    found_push: &mut bool,
    thunk_prop: &mut Option<String>,
    thunk_param_sym: &mut Option<SymbolId>,
    resolve_prop: &mut Option<String>,
    reject_prop: &mut Option<String>,
    has_promise_wrapper: &mut bool,
    reschedule_target: &mut Option<MethodKey>,
) {
    match unwrap_expr(expr) {
        Expression::NewExpression(ne) => {
            if matches!(unwrap_expr(&ne.callee), Expression::Identifier(id) if id.name == "Promise") {
                *has_promise_wrapper = true;
                if let Some(exec_arg) = ne.arguments.first().and_then(Argument::as_expression) {
                    match unwrap_expr(exec_arg) {
                        Expression::ArrowFunctionExpression(arrow) => {
                            let r_sym = arrow.params.items.first().and_then(|p| binding_symbol(&p.pattern));
                            let j_sym = arrow.params.items.get(1).and_then(|p| binding_symbol(&p.pattern));
                            match &arrow.body {
                                ArrowFunctionBody::FunctionBody(fb) => scan_admission_stmts(
                                    &fb.statements,
                                    queue_slot,
                                    param_syms,
                                    semantic,
                                    r_sym,
                                    j_sym,
                                    found_push,
                                    thunk_prop,
                                    thunk_param_sym,
                                    resolve_prop,
                                    reject_prop,
                                    has_promise_wrapper,
                                    reschedule_target,
                                ),
                                other => {
                                    if let Some(expr) = other.as_expression() {
                                        scan_admission_expr(
                                            expr,
                                            queue_slot,
                                            param_syms,
                                            semantic,
                                            r_sym,
                                            j_sym,
                                            found_push,
                                            thunk_prop,
                                            thunk_param_sym,
                                            resolve_prop,
                                            reject_prop,
                                            has_promise_wrapper,
                                            reschedule_target,
                                        );
                                    }
                                }
                            }
                        }
                        Expression::FunctionExpression(func) => {
                            if let Some(body) = &func.body {
                                let r_sym = func.params.items.first().and_then(|p| binding_symbol(&p.pattern));
                                let j_sym = func.params.items.get(1).and_then(|p| binding_symbol(&p.pattern));
                                scan_admission_stmts(
                                    &body.statements,
                                    queue_slot,
                                    param_syms,
                                    semantic,
                                    r_sym,
                                    j_sym,
                                    found_push,
                                    thunk_prop,
                                    thunk_param_sym,
                                    resolve_prop,
                                    reject_prop,
                                    has_promise_wrapper,
                                    reschedule_target,
                                );
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && m.property.name == "push"
                && expr_to_slot(semantic, &m.object).as_ref() == Some(queue_slot)
            {
                *found_push = true;
                if let Some(arg) = call.arguments.first().and_then(Argument::as_expression)
                    && let Expression::ObjectExpression(obj) = unwrap_expr(arg)
                {
                    for prop in &obj.properties {
                        if let ObjectPropertyKind::ObjectProperty(p) = prop
                            && let Some(prop_name) = property_key_name(&p.key)
                            && let Expression::Identifier(val_id) = unwrap_expr(&p.value)
                            && let Some(sym) = ref_symbol(semantic, val_id)
                        {
                            if param_syms.contains_key(&sym) {
                                *thunk_prop = Some(prop_name);
                                *thunk_param_sym = Some(sym);
                            } else if resolve_sym == Some(sym) {
                                *resolve_prop = Some(prop_name);
                            } else if reject_sym == Some(sym) {
                                *reject_prop = Some(prop_name);
                            }
                        }
                    }
                }
                return;
            }
            if *found_push
                && reschedule_target.is_none()
                && let Some(target) = call_to_method_key(call, semantic)
            {
                *reschedule_target = Some(target);
            }
        }
        _ => {}
    }
}

/// Returns `Some(reason)` if a TypeScript thunk parameter type explicitly restricts the return type
/// to synchronous primitive / non-thenable values (no `PromiseLike`, `Thenable`, `Promise`, `any`,
/// `unknown`, `object`, or generic type parameter).
fn check_thunk_type_sync_only(ty: &TSType<'_>) -> Option<String> {
    let ret_ty = match ty {
        TSType::TSFunctionType(f) => &f.return_type.type_annotation,
        TSType::TSParenthesizedType(p) => return check_thunk_type_sync_only(&p.type_annotation),
        _ => return None,
    };
    if is_strictly_sync_primitive_type(ret_ty) {
        Some("synchronous-only limiter: admission thunk return type excludes PromiseLike/thenable values".to_string())
    } else {
        None
    }
}

fn is_strictly_sync_primitive_type(ty: &TSType<'_>) -> bool {
    match ty {
        TSType::TSNumberKeyword(_)
        | TSType::TSStringKeyword(_)
        | TSType::TSBooleanKeyword(_)
        | TSType::TSBigIntKeyword(_)
        | TSType::TSSymbolKeyword(_)
        | TSType::TSVoidKeyword(_)
        | TSType::TSUndefinedKeyword(_)
        | TSType::TSNullKeyword(_)
        | TSType::TSNeverKeyword(_)
        | TSType::TSLiteralType(_) => true,
        TSType::TSParenthesizedType(p) => is_strictly_sync_primitive_type(&p.type_annotation),
        TSType::TSUnionType(u) => !u.types.is_empty() && u.types.iter().all(is_strictly_sync_primitive_type),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Step C & E: Dispatcher Result Analysis & Reschedule Verification
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn analyze_dispatch_result<'a>(
    dispatch_unit: &CallableUnit<'a>,
    core: &DispatchCore,
    admission: &AdmissionInfo,
    release_helpers: &BTreeSet<MethodKey>,
    units: &[CallableUnit<'a>],
    _is_class: bool,
    semantic: &Semantic<'a>,
    thenable_helpers: &BTreeSet<SymbolId>,
) -> ResultAnalysis {
    let stmts = &dispatch_unit.body.statements;

    // 1. Check for external completion token release inside the dispatcher (e.g., creating a
    // `release` closure that decrements `active` and passing it to `next.resolve(release)` or
    // `next.thunk(release)`).
    if let Some(span) = find_external_token_handoff(stmts, core, admission, semantic) {
        return ResultAnalysis::Unknown {
            reason: "slot is released by an external completion token/callback rather than the thunk return value".to_string(),
            span,
        };
    }

    // 2. Check for opaque executor handoff: `next.thunk` or `next` passed as argument to another
    // function/method instead of directly invoking `next.thunk()`.
    if let Some(span) = find_opaque_executor_handoff(stmts, core, admission, semantic) {
        return ResultAnalysis::Unknown {
            reason: "opaque executor handles queued thunk outside observable dispatcher control".to_string(),
            span,
        };
    }

    // 3. Locate the try/catch (or main body after increment) containing thunk invocation.
    let (work_stmts, has_finally_release) = extract_work_block(stmts, core, release_helpers, semantic);

    // 4. Async/await dispatcher: `await next.thunk()` with `finally { active--; reschedule(); }`.
    if dispatch_unit.is_async
        && has_finally_release
        && let Some(await_span) = find_awaited_thunk_call(work_stmts, core, admission, semantic)
    {
        return ResultAnalysis::Classified {
            policy: SlotRetentionPolicy::NormalizeAll,
            primary_span: await_span,
            early_decrement_span: None,
            next_admission_span: None,
            reschedule_target: None,
        };
    }

    // 5. Look for direct `Promise.resolve(...)` / `Promise.resolve(void ...)` or `const result = ...`.
    let mut result_sym: Option<(SymbolId, Span, bool)> = None; // (sym, span, was_voided)

    for (idx, stmt) in work_stmts.iter().enumerate() {
        match stmt {
            Statement::VariableDeclaration(vdecl) => {
                for d in &vdecl.declarations {
                    let Some(sym) = binding_symbol(&d.id) else { continue };
                    let Some(init) = &d.init else { continue };
                    if is_void_wrapped_thunk_call(init, core, admission, semantic) {
                        result_sym = Some((sym, d.span, true));
                    } else if is_direct_thunk_call(init, core, admission, semantic) {
                        result_sym = Some((sym, d.span, false));
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                let expr = unwrap_expr(&es.expression);
                // Direct `Promise.resolve(next.thunk()).then(...)` or `Promise.resolve(void next.thunk()).then(...)`
                if let Some(classified) =
                    classify_promise_resolve_chain(expr, core, admission, result_sym.as_ref(), release_helpers, units, semantic)
                {
                    return classified;
                }
                // Bare `next.thunk();` statement dropping its return value, followed by decrement!
                if (is_direct_thunk_call(expr, core, admission, semantic) || is_void_wrapped_thunk_call(expr, core, admission, semantic))
                    && let Some((dec_span, adm_span, resched)) =
                        find_immediate_release_in_tail(&work_stmts[idx + 1..], core, release_helpers, semantic)
                {
                    return ResultAnalysis::Classified {
                        policy: SlotRetentionPolicy::DropResultBeforeAssimilation,
                        primary_span: es.span,
                        early_decrement_span: Some(dec_span),
                        next_admission_span: adm_span,
                        reschedule_target: resched,
                    };
                }
                // If `result` was bound and immediately decremented without any promise/thenable branch:
                if let Some((_, res_span, _)) = result_sym
                    && extract_decrement_slot(expr, semantic).as_ref() == Some(&core.active_slot)
                {
                    let (adm_span, resched) = find_reschedule_in_stmts(&work_stmts[idx..], core, semantic);
                    return ResultAnalysis::Classified {
                        policy: SlotRetentionPolicy::DropResultBeforeAssimilation,
                        primary_span: res_span,
                        early_decrement_span: Some(es.span),
                        next_admission_span: adm_span,
                        reschedule_target: resched,
                    };
                }
            }
            Statement::IfStatement(if_stmt) => {
                if let Some((sym, _, was_voided)) = result_sym {
                    if was_voided {
                        return ResultAnalysis::Classified {
                            policy: SlotRetentionPolicy::DropResultBeforeAssimilation,
                            primary_span: if_stmt.span,
                            early_decrement_span: None,
                            next_admission_span: None,
                            reschedule_target: None,
                        };
                    }
                    let tail = &work_stmts[idx + 1..];
                    if let Some(res) = classify_result_branch(if_stmt, tail, sym, core, release_helpers, semantic, thenable_helpers) {
                        return res;
                    }
                }
            }
            _ => {}
        }
    }

    ResultAnalysis::NotApplicable
}

fn extract_work_block<'a>(
    stmts: &'a [Statement<'a>],
    core: &DispatchCore,
    release_helpers: &BTreeSet<MethodKey>,
    semantic: &Semantic<'a>,
) -> (&'a [Statement<'a>], bool) {
    for stmt in stmts {
        if let Statement::TryStatement(try_stmt) = stmt {
            let has_finally =
                try_stmt.finalizer.as_ref().is_some_and(|f| stmts_release_slot(&f.body, &core.active_slot, release_helpers, semantic));
            return (&try_stmt.block.body, has_finally);
        }
    }
    (stmts, false)
}

/// Checks `Promise.resolve(next.thunk()).then(...)`, `Promise.resolve<T>(next.thunk()).then(...)`,
/// `Promise.resolve(result).then(...)`, and broken `Promise.resolve(void next.thunk()).then(...)` /
/// `Promise.resolve().then(...)` (when `result` was computed and dropped).
fn classify_promise_resolve_chain<'a>(
    expr: &'a Expression<'a>,
    core: &DispatchCore,
    admission: &AdmissionInfo,
    result_sym: Option<&(SymbolId, Span, bool)>,
    release_helpers: &BTreeSet<MethodKey>,
    _units: &[CallableUnit<'a>],
    semantic: &Semantic<'a>,
) -> Option<ResultAnalysis> {
    let (resolve_call, has_full_release, resched) = unwrap_promise_chain(expr, core, release_helpers, semantic)?;
    if !has_full_release {
        return None;
    }

    // `Promise.resolve(...)` call arguments:
    let Some(arg) = resolve_call.arguments.first().and_then(Argument::as_expression) else {
        // `Promise.resolve().then(...)` after calling `next.thunk()` drops the result!
        if let Some((_, res_span, _)) = result_sym {
            return Some(ResultAnalysis::Classified {
                policy: SlotRetentionPolicy::DropResultBeforeAssimilation,
                primary_span: resolve_call.span,
                early_decrement_span: Some(*res_span),
                next_admission_span: Some(resolve_call.span),
                reschedule_target: resched,
            });
        }
        return None;
    };

    // Case 1: `Promise.resolve(void next.thunk())` or `Promise.resolve(void result)`
    if is_void_wrapped_thunk_call(arg, core, admission, semantic)
        || result_sym.is_some_and(|(sym, _, was_voided)| *was_voided && expr_is_symbol(arg, *sym, semantic))
        || result_sym.is_some_and(|(sym, _, _)| is_void_wrapped_symbol(arg, *sym, semantic))
    {
        return Some(ResultAnalysis::Classified {
            policy: SlotRetentionPolicy::DropResultBeforeAssimilation,
            primary_span: resolve_call.span,
            early_decrement_span: Some(arg.span()),
            next_admission_span: Some(expr.span()),
            reschedule_target: resched,
        });
    }

    // Case 2: `Promise.resolve(next.thunk())` or `Promise.resolve<T>(next.thunk())` or `Promise.resolve(result)`
    if is_direct_thunk_call(arg, core, admission, semantic)
        || result_sym.is_some_and(|(sym, _, was_voided)| !was_voided && expr_is_symbol(arg, *sym, semantic))
    {
        return Some(ResultAnalysis::Classified {
            policy: SlotRetentionPolicy::NormalizeAll,
            primary_span: resolve_call.span,
            early_decrement_span: None,
            next_admission_span: None,
            reschedule_target: resched,
        });
    }

    None
}

/// Unwraps a `.then(onF, onR)` / `.then(onF).catch(onR)` / `.finally(onDone)` chain anchored on
/// `Promise.resolve(...)`, verifying that slot release occurs on both fulfillment and rejection.
fn unwrap_promise_chain<'a>(
    expr: &'a Expression<'a>,
    core: &DispatchCore,
    release_helpers: &BTreeSet<MethodKey>,
    semantic: &Semantic<'a>,
) -> Option<(&'a CallExpression<'a>, bool, Option<MethodKey>)> {
    let mut cur = unwrap_expr(expr);
    let mut fulfill_releases = false;
    let mut reject_releases = false;
    let mut resched: Option<MethodKey> = None;

    while let Expression::CallExpression(call) = cur {
        let Expression::StaticMemberExpression(member) = unwrap_expr(&call.callee) else {
            break;
        };
        let prop = member.property.name.as_str();
        match prop {
            "then" => {
                if let Some(f) = call.arguments.first().and_then(Argument::as_expression)
                    && callback_releases_slot(f, &core.active_slot, release_helpers, semantic)
                {
                    fulfill_releases = true;
                    if resched.is_none() {
                        resched = callback_reschedule_target(f, semantic);
                    }
                }
                if let Some(r) = call.arguments.get(1).and_then(Argument::as_expression)
                    && callback_releases_slot(r, &core.active_slot, release_helpers, semantic)
                {
                    reject_releases = true;
                    if resched.is_none() {
                        resched = callback_reschedule_target(r, semantic);
                    }
                }
                cur = unwrap_expr(&member.object);
            }
            "catch" => {
                if let Some(r) = call.arguments.first().and_then(Argument::as_expression)
                    && callback_releases_slot(r, &core.active_slot, release_helpers, semantic)
                {
                    reject_releases = true;
                    if resched.is_none() {
                        resched = callback_reschedule_target(r, semantic);
                    }
                }
                cur = unwrap_expr(&member.object);
            }
            "finally" => {
                if let Some(f) = call.arguments.first().and_then(Argument::as_expression)
                    && callback_releases_slot(f, &core.active_slot, release_helpers, semantic)
                {
                    fulfill_releases = true;
                    reject_releases = true;
                    if resched.is_none() {
                        resched = callback_reschedule_target(f, semantic);
                    }
                }
                cur = unwrap_expr(&member.object);
            }
            "resolve" => {
                if matches!(unwrap_expr(&member.object), Expression::Identifier(id) if id.name == "Promise") {
                    return Some((call, fulfill_releases && reject_releases, resched));
                }
                break;
            }
            _ => break,
        }
    }
    None
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BranchGuardKind {
    InstanceOfPromise,
    NotInstanceOfPromise,
    StructuralThenable,
    NotStructuralThenable,
    OpaquePredicate,
}

fn classify_result_branch<'a>(
    if_stmt: &'a oxc_ast::ast::IfStatement<'a>,
    tail: &'a [Statement<'a>],
    result_sym: SymbolId,
    core: &DispatchCore,
    release_helpers: &BTreeSet<MethodKey>,
    semantic: &Semantic<'a>,
    thenable_helpers: &BTreeSet<SymbolId>,
) -> Option<ResultAnalysis> {
    let guard = classify_branch_guard(&if_stmt.test, result_sym, semantic, thenable_helpers)?;

    let consequent_stmts = stmt_as_slice(&if_stmt.consequent);
    let alternate_stmts: &[Statement<'a>] = if let Some(alt) = &if_stmt.alternate { stmt_as_slice(alt) } else { tail };

    match guard {
        BranchGuardKind::OpaquePredicate => Some(ResultAnalysis::Unknown {
            reason: "opaque predicate guards slot retention branch; structural thenable behavior is unresolved".to_string(),
            span: if_stmt.test.span(),
        }),
        BranchGuardKind::InstanceOfPromise => {
            // True branch attaches `.then(...)` on `result`, false branch decrements early & reschedules.
            let true_attaches = stmts_attach_then_on_symbol(consequent_stmts, result_sym, core, release_helpers, semantic);
            let false_early = find_immediate_release_in_tail(alternate_stmts, core, release_helpers, semantic);
            if true_attaches && let Some((dec_span, adm_span, resched)) = false_early {
                return Some(ResultAnalysis::Classified {
                    policy: SlotRetentionPolicy::InstanceOfPromiseOnly,
                    primary_span: if_stmt.test.span(),
                    early_decrement_span: Some(dec_span),
                    next_admission_span: adm_span,
                    reschedule_target: resched,
                });
            }
            None
        }
        BranchGuardKind::NotInstanceOfPromise => {
            // True branch decrements early & reschedules, false/tail branch attaches `.then(...)`.
            let true_early = find_immediate_release_in_tail(consequent_stmts, core, release_helpers, semantic);
            let false_attaches = stmts_attach_then_on_symbol(alternate_stmts, result_sym, core, release_helpers, semantic);
            if false_attaches && let Some((dec_span, adm_span, resched)) = true_early {
                return Some(ResultAnalysis::Classified {
                    policy: SlotRetentionPolicy::InstanceOfPromiseOnly,
                    primary_span: if_stmt.test.span(),
                    early_decrement_span: Some(dec_span),
                    next_admission_span: adm_span,
                    reschedule_target: resched,
                });
            }
            None
        }
        BranchGuardKind::StructuralThenable => {
            let true_attaches = stmts_attach_then_on_symbol(consequent_stmts, result_sym, core, release_helpers, semantic);
            let false_early = find_immediate_release_in_tail(alternate_stmts, core, release_helpers, semantic);
            if true_attaches && let Some((_, _, resched)) = false_early {
                return Some(ResultAnalysis::Classified {
                    policy: SlotRetentionPolicy::NormalizeAll,
                    primary_span: if_stmt.test.span(),
                    early_decrement_span: None,
                    next_admission_span: None,
                    reschedule_target: resched,
                });
            }
            None
        }
        BranchGuardKind::NotStructuralThenable => {
            let true_early = find_immediate_release_in_tail(consequent_stmts, core, release_helpers, semantic);
            let false_attaches = stmts_attach_then_on_symbol(alternate_stmts, result_sym, core, release_helpers, semantic);
            if false_attaches && let Some((_, _, resched)) = true_early {
                return Some(ResultAnalysis::Classified {
                    policy: SlotRetentionPolicy::NormalizeAll,
                    primary_span: if_stmt.test.span(),
                    early_decrement_span: None,
                    next_admission_span: None,
                    reschedule_target: resched,
                });
            }
            None
        }
    }
}

fn classify_branch_guard<'a>(
    expr: &'a Expression<'a>,
    result_sym: SymbolId,
    semantic: &Semantic<'a>,
    thenable_helpers: &BTreeSet<SymbolId>,
) -> Option<BranchGuardKind> {
    match unwrap_expr(expr) {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            match classify_branch_guard(&u.argument, result_sym, semantic, thenable_helpers)? {
                BranchGuardKind::InstanceOfPromise => Some(BranchGuardKind::NotInstanceOfPromise),
                BranchGuardKind::NotInstanceOfPromise => Some(BranchGuardKind::InstanceOfPromise),
                BranchGuardKind::StructuralThenable => Some(BranchGuardKind::NotStructuralThenable),
                BranchGuardKind::NotStructuralThenable => Some(BranchGuardKind::StructuralThenable),
                BranchGuardKind::OpaquePredicate => Some(BranchGuardKind::OpaquePredicate),
            }
        }
        Expression::BinaryExpression(bin) if bin.operator == BinaryOperator::Instanceof => {
            if expr_is_symbol(&bin.left, result_sym, semantic)
                && matches!(unwrap_expr(&bin.right), Expression::Identifier(id) if id.name == "Promise")
            {
                return Some(BranchGuardKind::InstanceOfPromise);
            }
            if expr_references_symbol(&bin.left, result_sym, semantic) {
                return Some(BranchGuardKind::OpaquePredicate);
            }
            None
        }
        Expression::CallExpression(call) => {
            if call.arguments.iter().any(|a| a.as_expression().is_some_and(|e| expr_is_symbol(e, result_sym, semantic))) {
                if let Expression::Identifier(id) = unwrap_expr(&call.callee)
                    && let Some(sym) = ref_symbol(semantic, id)
                    && thenable_helpers.contains(&sym)
                {
                    return Some(BranchGuardKind::StructuralThenable);
                }
                return Some(BranchGuardKind::OpaquePredicate);
            }
            None
        }
        _ => {
            if expr_checks_typeof_then_function(expr, result_sym, semantic) {
                return Some(BranchGuardKind::StructuralThenable);
            }
            if expr_checks_not_typeof_then_function(expr, result_sym, semantic) {
                return Some(BranchGuardKind::NotStructuralThenable);
            }
            if expr_references_symbol(expr, result_sym, semantic) {
                // E.g. `result instanceof Promise || (result != null && typeof result.then === 'function')`
                if let Expression::LogicalExpression(log) = unwrap_expr(expr) {
                    if log.operator == LogicalOperator::Or
                        && (expr_checks_typeof_then_function(&log.left, result_sym, semantic)
                            || expr_checks_typeof_then_function(&log.right, result_sym, semantic))
                    {
                        return Some(BranchGuardKind::StructuralThenable);
                    }
                    if log.operator == LogicalOperator::And {
                        let l = classify_branch_guard(&log.left, result_sym, semantic, thenable_helpers);
                        let r = classify_branch_guard(&log.right, result_sym, semantic, thenable_helpers);
                        if l == Some(BranchGuardKind::StructuralThenable) || r == Some(BranchGuardKind::StructuralThenable) {
                            return Some(BranchGuardKind::StructuralThenable);
                        }
                        if l == Some(BranchGuardKind::InstanceOfPromise) || r == Some(BranchGuardKind::InstanceOfPromise) {
                            return Some(BranchGuardKind::InstanceOfPromise);
                        }
                    }
                }
            }
            None
        }
    }
}

fn expr_checks_typeof_then_function<'a>(expr: &'a Expression<'a>, sym: SymbolId, semantic: &Semantic<'a>) -> bool {
    match unwrap_expr(expr) {
        Expression::LogicalExpression(log) if matches!(log.operator, LogicalOperator::And | LogicalOperator::Or) => {
            expr_checks_typeof_then_function(&log.left, sym, semantic) || expr_checks_typeof_then_function(&log.right, sym, semantic)
        }
        Expression::BinaryExpression(bin) if matches!(bin.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            (is_typeof_sym_then(&bin.left, sym, semantic) && is_string_lit(&bin.right, "function"))
                || (is_typeof_sym_then(&bin.right, sym, semantic) && is_string_lit(&bin.left, "function"))
        }
        _ => false,
    }
}

fn expr_checks_not_typeof_then_function<'a>(expr: &'a Expression<'a>, sym: SymbolId, semantic: &Semantic<'a>) -> bool {
    match unwrap_expr(expr) {
        Expression::LogicalExpression(log) if matches!(log.operator, LogicalOperator::Or | LogicalOperator::And) => {
            expr_checks_not_typeof_then_function(&log.left, sym, semantic)
                || expr_checks_not_typeof_then_function(&log.right, sym, semantic)
        }
        Expression::BinaryExpression(bin) if matches!(bin.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality) => {
            (is_typeof_sym_then(&bin.left, sym, semantic) && is_string_lit(&bin.right, "function"))
                || (is_typeof_sym_then(&bin.right, sym, semantic) && is_string_lit(&bin.left, "function"))
        }
        _ => false,
    }
}

fn is_typeof_sym_then<'a>(expr: &'a Expression<'a>, sym: SymbolId, semantic: &Semantic<'a>) -> bool {
    let Expression::UnaryExpression(u) = unwrap_expr(expr) else {
        return false;
    };
    if u.operator != UnaryOperator::Typeof {
        return false;
    }
    match unwrap_expr(&u.argument) {
        Expression::StaticMemberExpression(m) => m.property.name == "then" && expr_is_symbol(&m.object, sym, semantic),
        Expression::ChainExpression(c) => match &c.expression {
            oxc_ast::ast::ChainElement::StaticMemberExpression(m) => m.property.name == "then" && expr_is_symbol(&m.object, sym, semantic),
            _ => false,
        },
        _ => false,
    }
}

fn stmts_attach_then_on_symbol<'a>(
    stmts: &'a [Statement<'a>],
    result_sym: SymbolId,
    core: &DispatchCore,
    release_helpers: &BTreeSet<MethodKey>,
    semantic: &Semantic<'a>,
) -> bool {
    for stmt in stmts {
        if let Statement::ExpressionStatement(es) = stmt
            && expr_attaches_then_on_symbol(&es.expression, result_sym, core, release_helpers, semantic)
        {
            return true;
        }
        if let Statement::ReturnStatement(ret) = stmt
            && let Some(arg) = &ret.argument
            && expr_attaches_then_on_symbol(arg, result_sym, core, release_helpers, semantic)
        {
            return true;
        }
    }
    false
}

fn expr_attaches_then_on_symbol<'a>(
    expr: &'a Expression<'a>,
    result_sym: SymbolId,
    core: &DispatchCore,
    release_helpers: &BTreeSet<MethodKey>,
    semantic: &Semantic<'a>,
) -> bool {
    let mut cur = unwrap_expr(expr);
    let mut fulfill_ok = false;
    let mut reject_ok = false;
    while let Expression::CallExpression(call) = cur {
        let Expression::StaticMemberExpression(member) = unwrap_expr(&call.callee) else {
            break;
        };
        match member.property.name.as_str() {
            "then" => {
                if let Some(f) = call.arguments.first().and_then(Argument::as_expression)
                    && callback_releases_slot(f, &core.active_slot, release_helpers, semantic)
                {
                    fulfill_ok = true;
                }
                if let Some(r) = call.arguments.get(1).and_then(Argument::as_expression)
                    && callback_releases_slot(r, &core.active_slot, release_helpers, semantic)
                {
                    reject_ok = true;
                }
                cur = unwrap_expr(&member.object);
            }
            "catch" => {
                if let Some(r) = call.arguments.first().and_then(Argument::as_expression)
                    && callback_releases_slot(r, &core.active_slot, release_helpers, semantic)
                {
                    reject_ok = true;
                }
                cur = unwrap_expr(&member.object);
            }
            "finally" => {
                if let Some(f) = call.arguments.first().and_then(Argument::as_expression)
                    && callback_releases_slot(f, &core.active_slot, release_helpers, semantic)
                {
                    fulfill_ok = true;
                    reject_ok = true;
                }
                cur = unwrap_expr(&member.object);
            }
            "resolve" => {
                if matches!(unwrap_expr(&member.object), Expression::Identifier(id) if id.name == "Promise")
                    && call.arguments.first().and_then(Argument::as_expression).is_some_and(|a| expr_is_symbol(a, result_sym, semantic))
                {
                    return fulfill_ok && reject_ok;
                }
                break;
            }
            _ => break,
        }
    }
    fulfill_ok && reject_ok && expr_is_symbol(cur, result_sym, semantic)
}

fn find_immediate_release_in_tail<'a>(
    stmts: &'a [Statement<'a>],
    core: &DispatchCore,
    release_helpers: &BTreeSet<MethodKey>,
    semantic: &Semantic<'a>,
) -> Option<(Span, Option<Span>, Option<MethodKey>)> {
    let mut dec_span = None;
    let mut adm_span = None;
    let mut resched = None;
    for stmt in stmts {
        if let Statement::ExpressionStatement(es) = stmt {
            if dec_span.is_none() {
                if extract_decrement_slot(&es.expression, semantic).as_ref() == Some(&core.active_slot) {
                    dec_span = Some(es.span);
                    continue;
                }
                if let Expression::CallExpression(call) = unwrap_expr(&es.expression)
                    && let Some(key) = call_to_method_key(call, semantic)
                    && release_helpers.contains(&key)
                {
                    dec_span = Some(es.span);
                    adm_span = Some(es.span);
                    continue;
                }
            }
            if adm_span.is_none()
                && let Expression::CallExpression(call) = unwrap_expr(&es.expression)
                && let Some(key) = call_to_method_key(call, semantic)
                && !release_helpers.contains(&key)
            {
                adm_span = Some(es.span);
                resched = Some(key);
            }
        }
    }
    dec_span.map(|d| (d, adm_span, resched))
}

fn find_reschedule_in_stmts<'a>(
    stmts: &'a [Statement<'a>],
    _core: &DispatchCore,
    semantic: &Semantic<'a>,
) -> (Option<Span>, Option<MethodKey>) {
    for stmt in stmts {
        if let Statement::ExpressionStatement(es) = stmt
            && let Expression::CallExpression(call) = unwrap_expr(&es.expression)
            && let Some(key) = call_to_method_key(call, semantic)
        {
            return (Some(es.span), Some(key));
        }
    }
    (None, None)
}

fn verify_reschedule_unit<'a>(unit: &CallableUnit<'a>, dispatch_key: &MethodKey, semantic: &Semantic<'a>) -> Option<String> {
    // Supported reschedule patterns: direct call to `dispatch_key`, or inside a supported async
    // scheduler (`setImmediate`, `setTimeout`, `queueMicrotask`, `nextTick`, `Promise.resolve().then`).
    let mut found_supported = false;
    let mut found_opaque = false;
    scan_reschedule_stmts(&unit.body.statements, dispatch_key, semantic, &mut found_supported, &mut found_opaque);
    if found_supported {
        None
    } else if found_opaque {
        Some("opaque executor/scheduler wraps dispatcher reschedule".to_string())
    } else {
        None
    }
}

fn scan_reschedule_stmts<'a>(
    stmts: &'a [Statement<'a>],
    dispatch_key: &MethodKey,
    semantic: &Semantic<'a>,
    found_supported: &mut bool,
    found_opaque: &mut bool,
) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                scan_reschedule_expr(&es.expression, dispatch_key, semantic, found_supported, found_opaque);
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    scan_reschedule_expr(arg, dispatch_key, semantic, found_supported, found_opaque);
                }
            }
            Statement::BlockStatement(block) => {
                scan_reschedule_stmts(&block.body, dispatch_key, semantic, found_supported, found_opaque);
            }
            Statement::IfStatement(if_stmt) => {
                scan_reschedule_stmts(std::slice::from_ref(&if_stmt.consequent), dispatch_key, semantic, found_supported, found_opaque);
                if let Some(alt) = &if_stmt.alternate {
                    scan_reschedule_stmts(std::slice::from_ref(alt), dispatch_key, semantic, found_supported, found_opaque);
                }
            }
            _ => {}
        }
    }
}

fn scan_reschedule_expr<'a>(
    expr: &'a Expression<'a>,
    dispatch_key: &MethodKey,
    semantic: &Semantic<'a>,
    found_supported: &mut bool,
    found_opaque: &mut bool,
) {
    let Expression::CallExpression(call) = unwrap_expr(expr) else {
        return;
    };
    if call_to_method_key(call, semantic).as_ref() == Some(dispatch_key) {
        *found_supported = true;
        return;
    }
    let is_known_sched = is_supported_scheduler_callee(&call.callee);
    let callback_calls_dispatch =
        call.arguments.iter().any(|arg| arg.as_expression().is_some_and(|e| callback_invokes_method(e, dispatch_key, semantic)));
    if callback_calls_dispatch {
        if is_known_sched {
            *found_supported = true;
        } else {
            *found_opaque = true;
        }
    }
}

fn is_supported_scheduler_callee(callee: &Expression<'_>) -> bool {
    match unwrap_expr(callee) {
        Expression::Identifier(id) => matches!(id.name.as_str(), "setImmediate" | "setTimeout" | "queueMicrotask"),
        Expression::StaticMemberExpression(m) => {
            matches!(m.property.name.as_str(), "setImmediate" | "setTimeout" | "queueMicrotask" | "nextTick" | "then")
        }
        _ => false,
    }
}

fn callback_invokes_method<'a>(expr: &'a Expression<'a>, target: &MethodKey, semantic: &Semantic<'a>) -> bool {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(arrow) => match &arrow.body {
            ArrowFunctionBody::FunctionBody(fb) => stmts_invoke_method(&fb.statements, target, semantic),
            other => other.as_expression().is_some_and(
                |e| matches!(unwrap_expr(e), Expression::CallExpression(c) if call_to_method_key(c, semantic).as_ref() == Some(target)),
            ),
        },
        Expression::FunctionExpression(func) => func.body.as_ref().is_some_and(|b| stmts_invoke_method(&b.statements, target, semantic)),
        Expression::CallExpression(call) => {
            // `this.doRunNext.bind(this)`
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && m.property.name == "bind"
                && expr_to_method_key(&m.object, semantic).as_ref() == Some(target)
            {
                return true;
            }
            false
        }
        _ => expr_to_method_key(expr, semantic).as_ref() == Some(target),
    }
}

fn stmts_invoke_method<'a>(stmts: &'a [Statement<'a>], target: &MethodKey, semantic: &Semantic<'a>) -> bool {
    stmts.iter().any(|s| match s {
        Statement::ExpressionStatement(es) => matches!(
            unwrap_expr(&es.expression),
            Expression::CallExpression(c) if call_to_method_key(c, semantic).as_ref() == Some(target)
        ),
        Statement::ReturnStatement(ret) => ret.argument.as_ref().is_some_and(|a| {
            matches!(
                unwrap_expr(a),
                Expression::CallExpression(c) if call_to_method_key(c, semantic).as_ref() == Some(target)
            )
        }),
        _ => false,
    })
}

// ---------------------------------------------------------------------------
// Blocker Detectors (External Token, Opaque Executor, Shadowed Promise, Symbol.hasInstance)
// ---------------------------------------------------------------------------

fn find_external_token_handoff<'a>(
    stmts: &'a [Statement<'a>],
    core: &DispatchCore,
    admission: &AdmissionInfo,
    semantic: &Semantic<'a>,
) -> Option<Span> {
    let mut release_closure_syms: BTreeSet<SymbolId> = BTreeSet::new();
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(vdecl) => {
                for d in &vdecl.declarations {
                    if let (Some(sym), Some(init)) = (binding_symbol(&d.id), &d.init)
                        && callback_decrements_slot(init, &core.active_slot, semantic)
                    {
                        release_closure_syms.insert(sym);
                    }
                }
            }
            Statement::FunctionDeclaration(func) => {
                if let (Some(id), Some(body)) = (&func.id, &func.body)
                    && let Some(sym) = id.symbol_id.get()
                    && body_decrements_slot(body, &core.active_slot, semantic)
                {
                    release_closure_syms.insert(sym);
                }
            }
            _ => {}
        }
    }

    find_token_call_in_stmts(stmts, core, admission, &release_closure_syms, semantic)
}

fn find_token_call_in_stmts<'a>(
    stmts: &'a [Statement<'a>],
    core: &DispatchCore,
    admission: &AdmissionInfo,
    release_syms: &BTreeSet<SymbolId>,
    semantic: &Semantic<'a>,
) -> Option<Span> {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                if let Some(span) = check_token_call_expr(&es.expression, core, admission, release_syms, semantic) {
                    return Some(span);
                }
            }
            Statement::TryStatement(t) => {
                if let Some(span) = find_token_call_in_stmts(&t.block.body, core, admission, release_syms, semantic) {
                    return Some(span);
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(span) = find_token_call_in_stmts(&b.body, core, admission, release_syms, semantic) {
                    return Some(span);
                }
            }
            _ => {}
        }
    }
    None
}

fn check_token_call_expr<'a>(
    expr: &'a Expression<'a>,
    core: &DispatchCore,
    admission: &AdmissionInfo,
    release_syms: &BTreeSet<SymbolId>,
    semantic: &Semantic<'a>,
) -> Option<Span> {
    let Expression::CallExpression(call) = unwrap_expr(expr) else {
        return None;
    };
    let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) else {
        return None;
    };
    if !expr_is_symbol(&m.object, core.entry_sym, semantic) {
        return None;
    }
    let prop = m.property.name.as_str();
    let is_resolve = admission.resolve_prop.as_deref() == Some(prop);
    let is_thunk = admission.thunk_prop.as_deref() == Some(prop);
    if !is_resolve && !is_thunk {
        return None;
    }
    let passes_release = call.arguments.iter().any(|arg| {
        arg.as_expression().is_some_and(|e| {
            callback_decrements_slot(e, &core.active_slot, semantic) || release_syms.iter().any(|sym| expr_is_symbol(e, *sym, semantic))
        })
    });
    if passes_release { Some(call.span) } else { None }
}

fn find_opaque_executor_handoff<'a>(
    stmts: &'a [Statement<'a>],
    core: &DispatchCore,
    admission: &AdmissionInfo,
    semantic: &Semantic<'a>,
) -> Option<Span> {
    let thunk_prop = admission.thunk_prop.as_deref()?;
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                if let Some(span) = check_opaque_executor_expr(&es.expression, core.entry_sym, thunk_prop, semantic) {
                    return Some(span);
                }
            }
            Statement::VariableDeclaration(vdecl) => {
                for d in &vdecl.declarations {
                    if let Some(init) = &d.init
                        && let Some(span) = check_opaque_executor_expr(init, core.entry_sym, thunk_prop, semantic)
                    {
                        return Some(span);
                    }
                }
            }
            Statement::TryStatement(t) => {
                if let Some(span) = find_opaque_executor_handoff(&t.block.body, core, admission, semantic) {
                    return Some(span);
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(span) = find_opaque_executor_handoff(&b.body, core, admission, semantic) {
                    return Some(span);
                }
            }
            _ => {}
        }
    }
    None
}

fn check_opaque_executor_expr<'a>(
    expr: &'a Expression<'a>,
    entry_sym: SymbolId,
    thunk_prop: &str,
    semantic: &Semantic<'a>,
) -> Option<Span> {
    let Expression::CallExpression(call) = unwrap_expr(expr) else {
        return None;
    };
    // Passing `next.thunk` (uninvoked function reference) or `next` itself into an external executor call.
    // Ignore `Promise.resolve(next.thunk())` where `next.thunk()` IS invoked directly!
    let passes_uninvoked_thunk = call.arguments.iter().any(|arg| {
        arg.as_expression().is_some_and(|e| match unwrap_expr(e) {
            Expression::StaticMemberExpression(m) => m.property.name == thunk_prop && expr_is_symbol(&m.object, entry_sym, semantic),
            Expression::Identifier(id) => ref_symbol(semantic, id) == Some(entry_sym),
            _ => false,
        })
    });
    if passes_uninvoked_thunk {
        return Some(call.span);
    }
    None
}

fn find_custom_has_instance(stmts: &[Statement<'_>]) -> Option<Span> {
    for stmt in stmts {
        if let Some(span) = find_has_instance_in_stmt(stmt) {
            return Some(span);
        }
    }
    None
}

fn find_has_instance_in_stmt(stmt: &Statement<'_>) -> Option<Span> {
    match stmt {
        Statement::ExpressionStatement(es) => find_has_instance_in_expr(&es.expression),
        Statement::ClassDeclaration(c) => find_has_instance_in_class(c),
        Statement::ExportDeclaration(e) => match &e.declaration {
            Declaration::ClassDeclaration(c) => find_has_instance_in_class(c),
            Declaration::VariableDeclaration(v) => v.declarations.iter().find_map(|d| d.init.as_ref().and_then(find_has_instance_in_expr)),
            Declaration::FunctionDeclaration(f) => f.body.as_ref().and_then(|b| find_custom_has_instance(&b.statements)),
            _ => None,
        },
        Statement::ExportDefaultDeclaration(e) => match &e.declaration {
            ExportDefaultDeclarationKind::ClassDeclaration(c) | ExportDefaultDeclarationKind::ClassExpression(c) => {
                find_has_instance_in_class(c)
            }
            ExportDefaultDeclarationKind::FunctionDeclaration(f) | ExportDefaultDeclarationKind::FunctionExpression(f) => {
                f.body.as_ref().and_then(|b| find_custom_has_instance(&b.statements))
            }
            ExportDefaultDeclarationKind::ArrowFunctionExpression(a) => match &a.body {
                ArrowFunctionBody::FunctionBody(fb) => find_custom_has_instance(&fb.statements),
                other => other.as_expression().and_then(find_has_instance_in_expr),
            },
            _ => None,
        },
        Statement::VariableDeclaration(v) => v.declarations.iter().find_map(|d| d.init.as_ref().and_then(find_has_instance_in_expr)),
        Statement::FunctionDeclaration(f) => f.body.as_ref().and_then(|b| find_custom_has_instance(&b.statements)),
        Statement::BlockStatement(b) => find_custom_has_instance(&b.body),
        Statement::IfStatement(i) => find_has_instance_in_expr(&i.test)
            .or_else(|| find_has_instance_in_stmt(&i.consequent))
            .or_else(|| i.alternate.as_ref().and_then(find_has_instance_in_stmt)),
        _ => None,
    }
}

fn find_has_instance_in_class(class: &Class<'_>) -> Option<Span> {
    for elem in &class.body.body {
        match elem {
            ClassElement::MethodDefinition(m) => {
                if m.key.as_expression().is_some_and(is_symbol_has_instance_expr) {
                    return Some(m.span);
                }
                if let Some(body) = &m.value.body
                    && let Some(span) = find_custom_has_instance(&body.statements)
                {
                    return Some(span);
                }
            }
            ClassElement::PropertyDefinition(p) => {
                if p.key.as_expression().is_some_and(is_symbol_has_instance_expr) {
                    return Some(p.span);
                }
                if let Some(val) = &p.value
                    && let Some(span) = find_has_instance_in_expr(val)
                {
                    return Some(span);
                }
            }
            ClassElement::StaticBlock(s) => {
                if let Some(span) = find_custom_has_instance(&s.body) {
                    return Some(span);
                }
            }
            _ => {}
        }
    }
    None
}

fn find_has_instance_in_expr(expr: &Expression<'_>) -> Option<Span> {
    if is_symbol_has_instance_expr(expr) {
        return Some(expr.span());
    }
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => find_has_instance_in_expr(&call.callee)
            .or_else(|| call.arguments.iter().find_map(|a| a.as_expression().and_then(find_has_instance_in_expr))),
        Expression::AssignmentExpression(a) => {
            if let AssignmentTarget::ComputedMemberExpression(cm) = &a.left
                && is_symbol_has_instance_expr(&cm.expression)
            {
                return Some(a.span);
            }
            find_has_instance_in_expr(&a.right)
        }
        Expression::ObjectExpression(obj) => obj.properties.iter().find_map(|p| match p {
            ObjectPropertyKind::ObjectProperty(prop) => {
                if prop.key.as_expression().is_some_and(is_symbol_has_instance_expr) {
                    Some(prop.span)
                } else {
                    find_has_instance_in_expr(&prop.value)
                }
            }
            ObjectPropertyKind::MethodProperty(m) => {
                if m.key.as_expression().is_some_and(is_symbol_has_instance_expr) {
                    Some(m.span)
                } else {
                    m.value.body.as_ref().and_then(|b| find_custom_has_instance(&b.statements))
                }
            }
            ObjectPropertyKind::SpreadProperty(s) => find_has_instance_in_expr(&s.argument),
        }),
        Expression::ClassExpression(c) => find_has_instance_in_class(c),
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(fb) => find_custom_has_instance(&fb.statements),
            other => other.as_expression().and_then(find_has_instance_in_expr),
        },
        Expression::FunctionExpression(f) => f.body.as_ref().and_then(|b| find_custom_has_instance(&b.statements)),
        _ => None,
    }
}

fn is_symbol_has_instance_expr(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(m) => {
            matches!(unwrap_expr(&m.object), Expression::Identifier(id) if id.name == "Symbol") && m.property.name == "hasInstance"
        }
        _ => false,
    }
}

fn file_overrides_global_promise(stmts: &[Statement<'_>]) -> Option<Span> {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(id) = d.id.get_binding_identifier()
                        && id.name == "Promise"
                    {
                        return Some(d.span);
                    }
                }
            }
            Statement::FunctionDeclaration(f) if f.id.as_ref().is_some_and(|id| id.name == "Promise") => return Some(f.span),
            Statement::ClassDeclaration(c) if c.id.as_ref().is_some_and(|id| id.name == "Promise") => return Some(c.span),
            Statement::ImportDeclaration(imp) => {
                if let Some(specs) = &imp.specifiers {
                    for s in specs {
                        if s.local().name == "Promise" {
                            return Some(imp.span);
                        }
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
                    && let AssignmentTarget::StaticMemberExpression(m) = &a.left
                    && m.property.name == "Promise"
                    && matches!(unwrap_expr(&m.object), Expression::Identifier(id) if matches!(id.name.as_str(), "globalThis" | "window" | "global"))
                {
                    return Some(es.span);
                }
            }
            _ => {}
        }
    }
    None
}

fn find_shadowed_promise_in_units<'a>(units: &[CallableUnit<'a>], semantic: &Semantic<'a>) -> Option<Span> {
    for u in units {
        if let Some(span) = find_shadowed_promise_in_stmts(&u.body.statements, semantic) {
            return Some(span);
        }
    }
    None
}

fn find_shadowed_promise_in_stmts<'a>(stmts: &'a [Statement<'a>], semantic: &Semantic<'a>) -> Option<Span> {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                if let Some(span) = find_shadowed_promise_in_expr(&es.expression, semantic) {
                    return Some(span);
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument
                    && let Some(span) = find_shadowed_promise_in_expr(arg, semantic)
                {
                    return Some(span);
                }
            }
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(id) = d.id.get_binding_identifier()
                        && id.name == "Promise"
                    {
                        return Some(d.span);
                    }
                    if let Some(init) = &d.init
                        && let Some(span) = find_shadowed_promise_in_expr(init, semantic)
                    {
                        return Some(span);
                    }
                }
            }
            Statement::IfStatement(i) => {
                if let Some(span) = find_shadowed_promise_in_expr(&i.test, semantic)
                    .or_else(|| find_shadowed_promise_in_stmts(std::slice::from_ref(&i.consequent), semantic))
                    .or_else(|| i.alternate.as_ref().and_then(|a| find_shadowed_promise_in_stmts(std::slice::from_ref(a), semantic)))
                {
                    return Some(span);
                }
            }
            Statement::TryStatement(t) => {
                if let Some(span) = find_shadowed_promise_in_stmts(&t.block.body, semantic)
                    .or_else(|| t.handler.as_ref().and_then(|h| find_shadowed_promise_in_stmts(&h.body.body, semantic)))
                    .or_else(|| t.finalizer.as_ref().and_then(|f| find_shadowed_promise_in_stmts(&f.body, semantic)))
                {
                    return Some(span);
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(span) = find_shadowed_promise_in_stmts(&b.body, semantic) {
                    return Some(span);
                }
            }
            _ => {}
        }
    }
    None
}

fn find_shadowed_promise_in_expr<'a>(expr: &'a Expression<'a>, semantic: &Semantic<'a>) -> Option<Span> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => {
            if id.name == "Promise" && ref_symbol(semantic, id).is_some() {
                return Some(id.span);
            }
            None
        }
        Expression::BinaryExpression(b) => {
            find_shadowed_promise_in_expr(&b.left, semantic).or_else(|| find_shadowed_promise_in_expr(&b.right, semantic))
        }
        Expression::LogicalExpression(l) => {
            find_shadowed_promise_in_expr(&l.left, semantic).or_else(|| find_shadowed_promise_in_expr(&l.right, semantic))
        }
        Expression::UnaryExpression(u) => find_shadowed_promise_in_expr(&u.argument, semantic),
        Expression::StaticMemberExpression(m) => find_shadowed_promise_in_expr(&m.object, semantic),
        Expression::CallExpression(c) => find_shadowed_promise_in_expr(&c.callee, semantic)
            .or_else(|| c.arguments.iter().find_map(|a| a.as_expression().and_then(|e| find_shadowed_promise_in_expr(e, semantic)))),
        Expression::NewExpression(n) => find_shadowed_promise_in_expr(&n.callee, semantic)
            .or_else(|| n.arguments.iter().find_map(|a| a.as_expression().and_then(|e| find_shadowed_promise_in_expr(e, semantic)))),
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(fb) => find_shadowed_promise_in_stmts(&fb.statements, semantic),
            other => other.as_expression().and_then(|expr| find_shadowed_promise_in_expr(expr, semantic)),
        },
        Expression::FunctionExpression(f) => f.body.as_ref().and_then(|b| find_shadowed_promise_in_stmts(&b.statements, semantic)),
        _ => None,
    }
}

/// Collects top-level helper functions in the same file whose body checks `typeof param?.then === 'function'`.
fn collect_structural_thenable_helpers<'a>(stmts: &'a [Statement<'a>], semantic: &Semantic<'a>) -> BTreeSet<SymbolId> {
    let mut helpers = BTreeSet::new();
    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let (Some(id), Some(body)) = (&f.id, &f.body)
                    && let Some(sym) = id.symbol_id.get()
                    && fn_checks_structural_thenable(&f.params, body, semantic)
                {
                    helpers.insert(sym);
                }
            }
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let (Some(sym), Some(init)) = (binding_symbol(&d.id), &d.init) {
                        let ok = match unwrap_expr(init) {
                            Expression::ArrowFunctionExpression(a) => match &a.body {
                                ArrowFunctionBody::FunctionBody(fb) => fn_checks_structural_thenable(&a.params, fb, semantic),
                                other => other.as_expression().is_some_and(|expr| {
                                    a.params
                                        .items
                                        .first()
                                        .and_then(|p| binding_symbol(&p.pattern))
                                        .is_some_and(|sym| expr_checks_typeof_then_function(expr, sym, semantic))
                                }),
                            },
                            Expression::FunctionExpression(f) => {
                                f.body.as_ref().is_some_and(|b| fn_checks_structural_thenable(&f.params, b, semantic))
                            }
                            _ => false,
                        };
                        if ok {
                            helpers.insert(sym);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    helpers
}

fn fn_checks_structural_thenable<'a>(
    params: &'a oxc_ast::ast::FormalParameters<'a>,
    body: &'a FunctionBody<'a>,
    semantic: &Semantic<'a>,
) -> bool {
    let Some(param_sym) = params.items.first().and_then(|p| binding_symbol(&p.pattern)) else {
        return false;
    };
    body.statements.iter().any(|s| match s {
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(|a| expr_checks_typeof_then_function(a, param_sym, semantic)),
        Statement::ExpressionStatement(es) => expr_checks_typeof_then_function(&es.expression, param_sym, semantic),
        _ => false,
    })
}

fn collect_release_helpers<'a>(units: &[CallableUnit<'a>], active_slot: &StateSlot, semantic: &Semantic<'a>) -> BTreeSet<MethodKey> {
    let mut helpers = BTreeSet::new();
    for u in units {
        // A small helper method/function whose sole job is releasing a slot (`active--` + optional reschedule),
        // without doing a `.shift()` dequeue itself.
        if body_decrements_slot(u.body, active_slot, semantic) && !body_has_shift(u.body) {
            helpers.insert(u.key.clone());
        }
    }
    helpers
}

fn body_has_shift(body: &FunctionBody<'_>) -> bool {
    body.statements.iter().any(|s| match s {
        Statement::VariableDeclaration(v) => v.declarations.iter().any(|d| {
            d.init.as_ref().is_some_and(|e| {
                matches!(
                    unwrap_expr(e),
                    Expression::CallExpression(c) if matches!(unwrap_expr(&c.callee), Expression::StaticMemberExpression(m) if m.property.name == "shift")
                )
            })
        }),
        _ => false,
    })
}

// ---------------------------------------------------------------------------
// Low-Level AST & Symbol Helpers
// ---------------------------------------------------------------------------

fn fnv1a_digest(text: &str) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in text.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    format!("fnv1a:{hash:016x}")
}

fn make_site(path: &str, text: &str, lines: &LineIndex<'_>, span: Span, label: impl Into<String>) -> ThenableSlotSite {
    let resolved = lines.span(span.start, span.end);
    let excerpt =
        text.get(span.start as usize..span.end as usize).unwrap_or("").lines().next().unwrap_or("").trim().chars().take(120).collect();
    ThenableSlotSite { path: path.to_string(), line: resolved.line, column: resolved.column, label: label.into(), excerpt }
}

fn unwrap_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(t) => expr = &t.expression,
            Expression::TSSatisfiesExpression(t) => expr = &t.expression,
            Expression::TSNonNullExpression(t) => expr = &t.expression,
            Expression::TSTypeAssertion(t) => expr = &t.expression,
            _ => return expr,
        }
    }
}

fn property_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.to_string()),
        PropertyKey::PrivateIdentifier(id) => Some(format!("#{}", id.name)),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(str::to_string),
        _ => None,
    }
}

fn ref_symbol(semantic: &Semantic<'_>, id: &oxc_ast::ast::IdentifierReference<'_>) -> Option<SymbolId> {
    id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id())
}

fn binding_symbol(pat: &BindingPattern<'_>) -> Option<SymbolId> {
    pat.get_binding_identifier().and_then(|b| b.symbol_id.get())
}

fn expr_is_symbol(expr: &Expression<'_>, sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    matches!(unwrap_expr(expr), Expression::Identifier(id) if ref_symbol(semantic, id) == Some(sym))
}

fn expr_references_symbol(expr: &Expression<'_>, sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => ref_symbol(semantic, id) == Some(sym),
        Expression::StaticMemberExpression(m) => expr_references_symbol(&m.object, sym, semantic),
        Expression::ChainExpression(c) => match &c.expression {
            oxc_ast::ast::ChainElement::StaticMemberExpression(m) => expr_references_symbol(&m.object, sym, semantic),
            _ => false,
        },
        Expression::UnaryExpression(u) => expr_references_symbol(&u.argument, sym, semantic),
        Expression::BinaryExpression(b) => {
            expr_references_symbol(&b.left, sym, semantic) || expr_references_symbol(&b.right, sym, semantic)
        }
        Expression::LogicalExpression(l) => {
            expr_references_symbol(&l.left, sym, semantic) || expr_references_symbol(&l.right, sym, semantic)
        }
        Expression::CallExpression(c) => {
            expr_references_symbol(&c.callee, sym, semantic)
                || c.arguments.iter().any(|a| a.as_expression().is_some_and(|e| expr_references_symbol(e, sym, semantic)))
        }
        _ => false,
    }
}

fn expr_to_slot(semantic: &Semantic<'_>, expr: &Expression<'_>) -> Option<StateSlot> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => ref_symbol(semantic, id).map(StateSlot::Local),
        Expression::StaticMemberExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some(StateSlot::Field(m.property.name.to_string()))
        }
        Expression::PrivateFieldExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some(StateSlot::Field(format!("#{}", m.field.name)))
        }
        _ => None,
    }
}

fn target_to_slot(semantic: &Semantic<'_>, target: &AssignmentTarget<'_>) -> Option<StateSlot> {
    match target {
        AssignmentTarget::AssignmentTargetIdentifier(id) => ref_symbol(semantic, id).map(StateSlot::Local),
        AssignmentTarget::StaticMemberExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some(StateSlot::Field(m.property.name.to_string()))
        }
        AssignmentTarget::PrivateFieldExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some(StateSlot::Field(format!("#{}", m.field.name)))
        }
        AssignmentTarget::TSAsExpression(t) => expr_to_slot(semantic, &t.expression),
        AssignmentTarget::TSNonNullExpression(t) => expr_to_slot(semantic, &t.expression),
        _ => None,
    }
}

fn simple_target_to_slot(semantic: &Semantic<'_>, target: &SimpleAssignmentTarget<'_>) -> Option<StateSlot> {
    match target {
        SimpleAssignmentTarget::AssignmentTargetIdentifier(id) => ref_symbol(semantic, id).map(StateSlot::Local),
        SimpleAssignmentTarget::StaticMemberExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some(StateSlot::Field(m.property.name.to_string()))
        }
        SimpleAssignmentTarget::PrivateFieldExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some(StateSlot::Field(format!("#{}", m.field.name)))
        }
        _ => None,
    }
}

fn call_to_method_key(call: &CallExpression<'_>, semantic: &Semantic<'_>) -> Option<MethodKey> {
    expr_to_method_key(&call.callee, semantic)
}

fn expr_to_method_key(expr: &Expression<'_>, semantic: &Semantic<'_>) -> Option<MethodKey> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => ref_symbol(semantic, id).map(MethodKey::Local),
        Expression::StaticMemberExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some(MethodKey::Field(m.property.name.to_string()))
        }
        Expression::PrivateFieldExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some(MethodKey::Field(format!("#{}", m.field.name)))
        }
        _ => None,
    }
}

fn is_numeric_one(expr: &Expression<'_>) -> bool {
    matches!(unwrap_expr(expr), Expression::NumericLiteral(n) if (n.value - 1.0).abs() == 0.0)
}

fn is_numeric_zero_or_one(expr: &Expression<'_>) -> bool {
    matches!(unwrap_expr(expr), Expression::NumericLiteral(n) if n.value == 0.0 || (n.value - 1.0).abs() == 0.0)
}

fn is_string_lit(expr: &Expression<'_>, value: &str) -> bool {
    matches!(unwrap_expr(expr), Expression::StringLiteral(s) if s.value.as_str() == Some(value))
}

fn is_direct_thunk_call(expr: &Expression<'_>, core: &DispatchCore, admission: &AdmissionInfo, semantic: &Semantic<'_>) -> bool {
    let Some(thunk_prop) = admission.thunk_prop.as_deref() else {
        return false;
    };
    let Expression::CallExpression(call) = unwrap_expr(expr) else {
        return false;
    };
    let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) else {
        return false;
    };
    m.property.name == thunk_prop && expr_is_symbol(&m.object, core.entry_sym, semantic)
}

fn is_void_wrapped_thunk_call(expr: &Expression<'_>, core: &DispatchCore, admission: &AdmissionInfo, semantic: &Semantic<'_>) -> bool {
    let Expression::UnaryExpression(u) = unwrap_expr(expr) else {
        return false;
    };
    u.operator == UnaryOperator::Void && is_direct_thunk_call(&u.argument, core, admission, semantic)
}

fn is_void_wrapped_symbol(expr: &Expression<'_>, sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    let Expression::UnaryExpression(u) = unwrap_expr(expr) else {
        return false;
    };
    u.operator == UnaryOperator::Void && expr_is_symbol(&u.argument, sym, semantic)
}

fn find_awaited_thunk_call(
    stmts: &[Statement<'_>],
    core: &DispatchCore,
    admission: &AdmissionInfo,
    semantic: &Semantic<'_>,
) -> Option<Span> {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(init) = &d.init
                        && let Expression::AwaitExpression(aw) = unwrap_expr(init)
                        && is_direct_thunk_call(&aw.argument, core, admission, semantic)
                    {
                        return Some(aw.span);
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::AwaitExpression(aw) = unwrap_expr(&es.expression)
                    && is_direct_thunk_call(&aw.argument, core, admission, semantic)
                {
                    return Some(aw.span);
                }
            }
            _ => {}
        }
    }
    None
}

fn stmt_as_slice<'a>(stmt: &'a Statement<'a>) -> &'a [Statement<'a>] {
    match stmt {
        Statement::BlockStatement(b) => &b.body,
        other => std::slice::from_ref(other),
    }
}

fn body_decrements_slot(body: &FunctionBody<'_>, slot: &StateSlot, semantic: &Semantic<'_>) -> bool {
    stmts_decrement_slot(&body.statements, slot, semantic)
}

fn stmts_decrement_slot(stmts: &[Statement<'_>], slot: &StateSlot, semantic: &Semantic<'_>) -> bool {
    stmts.iter().any(|s| match s {
        Statement::ExpressionStatement(es) => extract_decrement_slot(&es.expression, semantic).as_ref() == Some(slot),
        Statement::BlockStatement(b) => stmts_decrement_slot(&b.body, slot, semantic),
        Statement::IfStatement(i) => {
            stmts_decrement_slot(stmt_as_slice(&i.consequent), slot, semantic)
                || i.alternate.as_ref().is_some_and(|a| stmts_decrement_slot(stmt_as_slice(a), slot, semantic))
        }
        Statement::TryStatement(t) => {
            stmts_decrement_slot(&t.block.body, slot, semantic)
                || t.handler.as_ref().is_some_and(|h| stmts_decrement_slot(&h.body.body, slot, semantic))
                || t.finalizer.as_ref().is_some_and(|f| stmts_decrement_slot(&f.body, slot, semantic))
        }
        _ => false,
    })
}

fn stmts_release_slot(stmts: &[Statement<'_>], slot: &StateSlot, release_helpers: &BTreeSet<MethodKey>, semantic: &Semantic<'_>) -> bool {
    if stmts_decrement_slot(stmts, slot, semantic) {
        return true;
    }
    stmts.iter().any(|s| match s {
        Statement::ExpressionStatement(es) => matches!(
            unwrap_expr(&es.expression),
            Expression::CallExpression(c) if call_to_method_key(c, semantic).is_some_and(|k| release_helpers.contains(&k))
        ),
        Statement::BlockStatement(b) => stmts_release_slot(&b.body, slot, release_helpers, semantic),
        _ => false,
    })
}

fn callback_decrements_slot(expr: &Expression<'_>, slot: &StateSlot, semantic: &Semantic<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(fb) => body_decrements_slot(fb, slot, semantic),
            other => other.as_expression().is_some_and(|e| extract_decrement_slot(e, semantic).as_ref() == Some(slot)),
        },
        Expression::FunctionExpression(f) => f.body.as_ref().is_some_and(|b| body_decrements_slot(b, slot, semantic)),
        _ => false,
    }
}

fn callback_releases_slot(expr: &Expression<'_>, slot: &StateSlot, release_helpers: &BTreeSet<MethodKey>, semantic: &Semantic<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(fb) => stmts_release_slot(&fb.statements, slot, release_helpers, semantic),
            other => other.as_expression().is_some_and(|e| {
                extract_decrement_slot(e, semantic).as_ref() == Some(slot)
                    || matches!(
                        unwrap_expr(e),
                        Expression::CallExpression(c) if call_to_method_key(c, semantic).is_some_and(|k| release_helpers.contains(&k))
                    )
            }),
        },
        Expression::FunctionExpression(f) => {
            f.body.as_ref().is_some_and(|b| stmts_release_slot(&b.statements, slot, release_helpers, semantic))
        }
        other => expr_to_method_key(other, semantic).is_some_and(|k| release_helpers.contains(&k)),
    }
}

fn callback_reschedule_target(expr: &Expression<'_>, semantic: &Semantic<'_>) -> Option<MethodKey> {
    let stmts: &[Statement<'_>] = match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(fb) => &fb.statements,
            other => {
                return other.as_expression().and_then(|e| match unwrap_expr(e) {
                    Expression::CallExpression(call) => call_to_method_key(call, semantic),
                    _ => None,
                });
            }
        },
        Expression::FunctionExpression(f) => &f.body.as_ref()?.statements,
        _ => return None,
    };
    for stmt in stmts.iter().rev() {
        if let Statement::ExpressionStatement(es) = stmt
            && let Expression::CallExpression(call) = unwrap_expr(&es.expression)
            && let Some(key) = call_to_method_key(call, semantic)
        {
            return Some(key);
        }
    }
    None
}
