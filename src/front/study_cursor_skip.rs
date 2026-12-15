//! Front-end Oxc AST + resolved-binding extractor for `post-flush-cursor-skip`.
//!
//! Structurally extracts cursor-indexed ordered job schedulers from modules, classes, and factory
//! closures using Oxc AST and resolved `SymbolId` bindings (zero hardcoded repo, file, or
//! identifier names):
//! - shared job array queue (`queue`), numeric flush cursor (`flushIndex`), active-flush state
//!   (`isFlushing` / `currentFlushPromise`), and post-flush callback runner (`flushPostFlushCbs`),
//! - queue clearing (`queue.length = 0`), cursor reset (`0` vs `-1`), post-flush callback
//!   invocation, and active-flag clearing order in the main flush loop,
//! - binary-search insertion start expression (`cursor + 1`, `active ? cursor + 1 : 0`, or
//!   constant) and ascending ID comparison direction (`midId < id` or `id > midId`),
//! - synchronous pre-job drain start expression and splice/execution loop,
//! - soundness blockers (`Unknown`, silent in default CLI): post-flush callbacks or newly queued
//!   post-phase work deliberately deferred to a separate microtask, a live main job occupying
//!   index `0` during post-flush, custom opaque comparators, shadowed `Array` or patched array
//!   methods, unresolved proof-critical helper bindings, or a missing ordering/drain contract.
//!
//! All Oxc AST/semantic inspection stays strictly inside `src/front/`; `src/study/cursor_skip.rs`
//! consumes only the parser-free IR types below.

use crate::front::local::LineIndex;
use crate::model::{FileKind, Program, RepoPath};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    ArrowFunctionBody, AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, Class, ClassElement,
    Declaration, ExportDefaultDeclarationKind, Expression, ForStatementInit, FormalParameter, FormalParameters, FunctionBody,
    LogicalOperator, MethodDefinitionKind, ObjectPropertyKind, PropertyKey, SimpleAssignmentTarget, Statement, UnaryOperator,
    UpdateOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_semantic::{Semantic, SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];
const MAX_CANDIDATE_FILES: usize = 64;

// ---------------------------------------------------------------------------
// Public Parser-Free IR (consumed by `src/study/cursor_skip.rs`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CursorSkipSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StartOffsetExpr {
    /// Unconditional `cursor + offset` (e.g., `flushIndex + 1`).
    CursorPlus { offset: i32 },
    /// Active-flag guarded `active ? cursor + active_offset : idle_const`.
    GuardedCursorPlus { active_offset: i32, idle_const: i32 },
    /// Constant start offset (e.g., `0`).
    Constant(i32),
}

impl StartOffsetExpr {
    pub const fn eval(self, cursor: i32, active: bool) -> i32 {
        match self {
            Self::CursorPlus { offset } => cursor.saturating_add(offset),
            Self::GuardedCursorPlus { active_offset, idle_const } => {
                if active {
                    cursor.saturating_add(active_offset)
                } else {
                    idle_const
                }
            }
            Self::Constant(c) => c,
        }
    }

    pub fn describe(self) -> String {
        match self {
            Self::CursorPlus { offset: 0 } => "cursor".to_string(),
            Self::CursorPlus { offset } if offset > 0 => format!("cursor + {offset}"),
            Self::CursorPlus { offset } => format!("cursor - {}", offset.saturating_neg()),
            Self::GuardedCursorPlus { active_offset: 0, idle_const } => format!("active ? cursor : {idle_const}"),
            Self::GuardedCursorPlus { active_offset, idle_const } if active_offset > 0 => {
                format!("active ? cursor + {active_offset} : {idle_const}")
            }
            Self::GuardedCursorPlus { active_offset, idle_const } => {
                format!("active ? cursor - {} : {idle_const}", active_offset.saturating_neg())
            }
            Self::Constant(c) => c.to_string(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CursorSkipSchedulerIr {
    pub path: String,
    pub name: String,
    pub source_digests: Vec<(String, String)>,
    pub initial_cursor: i32,
    pub post_reset_cursor: i32,
    pub active_flag_during_post: bool,
    pub insert_start: StartOffsetExpr,
    pub pre_drain_start: StartOffsetExpr,
    pub has_append_fast_path: bool,
    pub sites: Vec<CursorSkipSite>,
    pub unknown_reasons: Vec<String>,
}

#[derive(Debug, Clone, Default)]
pub struct CursorSkipProgramIr {
    pub schedulers: Vec<CursorSkipSchedulerIr>,
}

// ---------------------------------------------------------------------------
// Internal Slot & Callable Representation
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum StateSlot {
    Local(SymbolId),
    Field(String),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum MethodKey {
    Local(SymbolId),
    Field(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SlotInit {
    EmptyArray,
    Int(i32),
    Bool(bool),
    Null,
}

enum CallableBody<'a> {
    Block(&'a FunctionBody<'a>),
    Expr(&'a Expression<'a>),
}

struct CallableUnit<'a> {
    key: MethodKey,
    display_name: String,
    params: &'a FormalParameters<'a>,
    body: CallableBody<'a>,
}

struct FileContext<'a> {
    path: &'a str,
    text: &'a str,
    lines: &'a LineIndex<'a>,
    digest: &'a str,
    semantic: &'a Semantic<'a>,
    shadowed_array_span: Option<Span>,
}

// ---------------------------------------------------------------------------
// Public Entry Point
// ---------------------------------------------------------------------------

pub fn extract_program(program: &Program) -> CursorSkipProgramIr {
    let mut out = CursorSkipProgramIr::default();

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
        if !might_contain_queue_scheduler(text) {
            continue;
        }
        parsed_count += 1;
        extract_file(path.as_str(), text, &mut out.schedulers);
    }

    out.schedulers.sort_by(|a, b| a.path.cmp(&b.path).then_with(|| a.name.cmp(&b.name)));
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

fn might_contain_queue_scheduler(text: &str) -> bool {
    let has_length = text.contains(".length");
    let has_array_mut = text.contains(".splice(") || text.contains(".push(");
    let has_midpoint_or_loop = text.contains(">>>")
        || text.contains(">>")
        || text.contains("Math.floor")
        || text.contains(".length = 0")
        || text.contains(".length=0");
    has_length && has_array_mut && has_midpoint_or_loop
}

// ---------------------------------------------------------------------------
// File & Container Extraction
// ---------------------------------------------------------------------------

fn extract_file(path: &str, text: &str, out: &mut Vec<CursorSkipSchedulerIr>) {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return;
    }

    let semantic = SemanticBuilder::new().build(&parsed.program).semantic;
    let lines = LineIndex::new(text);
    let digest = fnv1a_digest(text);
    let shadowed_array_span = find_shadowed_array_in_stmts(&parsed.program.body);

    let ctx = FileContext { path, text, lines: &lines, digest: &digest, semantic: &semantic, shadowed_array_span };

    // 1. Module-level scheduler container.
    let mut mod_inits: BTreeMap<StateSlot, (SlotInit, Span)> = BTreeMap::new();
    let mut mod_units: Vec<CallableUnit<'_>> = Vec::new();
    collect_scope_items(&parsed.program.body, &mut mod_inits, &mut mod_units);
    if !mod_units.is_empty() {
        let mod_name = file_stem_name(path);
        analyze_container(&mod_name, &mod_inits, &mod_units, false, &ctx, out);
    }

    // 2. Class and factory-closure containers.
    for stmt in &parsed.program.body {
        visit_top_level_containers(stmt, &ctx, out);
    }
}

fn visit_top_level_containers<'a>(stmt: &'a Statement<'a>, ctx: &FileContext<'a>, out: &mut Vec<CursorSkipSchedulerIr>) {
    match stmt {
        Statement::ClassDeclaration(class) => analyze_class(class, None, ctx, out),
        Statement::FunctionDeclaration(func) => {
            if let Some(body) = &func.body {
                let name = func.id.as_ref().map_or_else(|| "anonymous".to_string(), |id| id.name.to_string());
                analyze_closure_scope(&name, body, ctx, out);
            }
        }
        Statement::VariableDeclaration(decl) => visit_var_decl_containers(decl, ctx, out),
        Statement::ExportDeclaration(export) => match &export.declaration {
            Declaration::ClassDeclaration(class) => analyze_class(class, None, ctx, out),
            Declaration::FunctionDeclaration(func) => {
                if let Some(body) = &func.body {
                    let name = func.id.as_ref().map_or_else(|| "anonymous".to_string(), |id| id.name.to_string());
                    analyze_closure_scope(&name, body, ctx, out);
                }
            }
            Declaration::VariableDeclaration(decl) => visit_var_decl_containers(decl, ctx, out),
            _ => {}
        },
        Statement::ExportDefaultDeclaration(export) => match &export.declaration {
            ExportDefaultDeclarationKind::ClassDeclaration(class) => analyze_class(class, Some("default"), ctx, out),
            ExportDefaultDeclarationKind::ClassExpression(class) => analyze_class(class, Some("default"), ctx, out),
            ExportDefaultDeclarationKind::FunctionDeclaration(func) => {
                if let Some(body) = &func.body {
                    let name = func.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.to_string());
                    analyze_closure_scope(&name, body, ctx, out);
                }
            }
            ExportDefaultDeclarationKind::FunctionExpression(func) => {
                if let Some(body) = &func.body {
                    analyze_closure_scope("default", body, ctx, out);
                }
            }
            ExportDefaultDeclarationKind::ArrowFunctionExpression(arrow) => {
                if let ArrowFunctionBody::FunctionBody(body) = &arrow.body {
                    analyze_closure_scope("default", body, ctx, out);
                }
            }
            _ => {}
        },
        _ => {}
    }
}

fn visit_var_decl_containers<'a>(decl: &'a VariableDeclaration<'a>, ctx: &FileContext<'a>, out: &mut Vec<CursorSkipSchedulerIr>) {
    for d in &decl.declarations {
        let name = d.id.get_binding_identifier().map_or_else(|| "anonymous".to_string(), |id| id.name.to_string());
        let Some(init) = &d.init else { continue };
        match unwrap_expr(init) {
            Expression::ClassExpression(class) => analyze_class(class, Some(&name), ctx, out),
            Expression::FunctionExpression(func) => {
                if let Some(body) = &func.body {
                    analyze_closure_scope(&name, body, ctx, out);
                }
            }
            Expression::ArrowFunctionExpression(arrow) => {
                if let ArrowFunctionBody::FunctionBody(body) = &arrow.body {
                    analyze_closure_scope(&name, body, ctx, out);
                }
            }
            _ => {}
        }
    }
}

fn analyze_class<'a>(class: &'a Class<'a>, fallback_name: Option<&str>, ctx: &FileContext<'a>, out: &mut Vec<CursorSkipSchedulerIr>) {
    let class_name = class
        .id
        .as_ref()
        .map(|id| id.name.to_string())
        .or_else(|| fallback_name.map(str::to_string))
        .unwrap_or_else(|| "Class".to_string());

    let mut inits: BTreeMap<StateSlot, (SlotInit, Span)> = BTreeMap::new();
    let mut units: Vec<CallableUnit<'a>> = Vec::new();

    for elem in &class.body.body {
        match elem {
            ClassElement::PropertyDefinition(p) => {
                let Some(name) = property_key_name(&p.key) else { continue };
                let Some(val) = &p.value else { continue };
                match unwrap_expr(val) {
                    Expression::ArrowFunctionExpression(arrow) => {
                        let body = match &arrow.body {
                            ArrowFunctionBody::FunctionBody(fb) => CallableBody::Block(fb),
                            other => {
                                let Some(expr) = other.as_expression() else { continue };
                                CallableBody::Expr(expr)
                            }
                        };
                        units.push(CallableUnit { key: MethodKey::Field(name.clone()), display_name: name, params: &arrow.params, body });
                    }
                    Expression::FunctionExpression(func) => {
                        if let Some(fb) = &func.body {
                            units.push(CallableUnit {
                                key: MethodKey::Field(name.clone()),
                                display_name: name,
                                params: &func.params,
                                body: CallableBody::Block(fb),
                            });
                        }
                    }
                    other => {
                        if let Some(init) = classify_slot_init(other) {
                            inits.insert(StateSlot::Field(name), (init, p.span));
                        }
                    }
                }
            }
            ClassElement::MethodDefinition(m) => {
                if m.kind == MethodDefinitionKind::Constructor {
                    if let Some(fb) = &m.value.body {
                        collect_constructor_field_inits(&fb.statements, &mut inits);
                    }
                } else if m.kind == MethodDefinitionKind::Method
                    && let Some(fb) = &m.value.body
                    && let Some(name) = property_key_name(&m.key)
                {
                    units.push(CallableUnit {
                        key: MethodKey::Field(name.clone()),
                        display_name: name,
                        params: &m.value.params,
                        body: CallableBody::Block(fb),
                    });
                }
            }
            _ => {}
        }
    }

    if !units.is_empty() {
        analyze_container(&class_name, &inits, &units, true, ctx, out);
    }
}

fn collect_constructor_field_inits<'a>(stmts: &'a [Statement<'a>], inits: &mut BTreeMap<StateSlot, (SlotInit, Span)>) {
    for stmt in stmts {
        if let Statement::ExpressionStatement(es) = stmt
            && let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
            && a.operator == AssignmentOperator::Assign
            && let Some(field) = this_field_from_target(&a.left)
            && let Some(init) = classify_slot_init(&a.right)
        {
            inits.entry(StateSlot::Field(field)).or_insert((init, a.span));
        }
    }
}

fn analyze_closure_scope<'a>(scope_name: &str, body: &'a FunctionBody<'a>, ctx: &FileContext<'a>, out: &mut Vec<CursorSkipSchedulerIr>) {
    let mut inits: BTreeMap<StateSlot, (SlotInit, Span)> = BTreeMap::new();
    let mut units: Vec<CallableUnit<'a>> = Vec::new();
    collect_scope_items(&body.statements, &mut inits, &mut units);
    if !units.is_empty() {
        analyze_container(scope_name, &inits, &units, false, ctx, out);
    }
}

fn collect_scope_items<'a>(
    stmts: &'a [Statement<'a>],
    inits: &mut BTreeMap<StateSlot, (SlotInit, Span)>,
    units: &mut Vec<CallableUnit<'a>>,
) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(decl) => collect_var_decl_items(decl, inits, units),
            Statement::FunctionDeclaration(func) => {
                if let (Some(id), Some(body)) = (&func.id, &func.body)
                    && let Some(sym) = id.symbol_id.get()
                {
                    units.push(CallableUnit {
                        key: MethodKey::Local(sym),
                        display_name: id.name.to_string(),
                        params: &func.params,
                        body: CallableBody::Block(body),
                    });
                }
            }
            Statement::ExportDeclaration(export) => match &export.declaration {
                Declaration::VariableDeclaration(decl) => collect_var_decl_items(decl, inits, units),
                Declaration::FunctionDeclaration(func) => {
                    if let (Some(id), Some(body)) = (&func.id, &func.body)
                        && let Some(sym) = id.symbol_id.get()
                    {
                        units.push(CallableUnit {
                            key: MethodKey::Local(sym),
                            display_name: id.name.to_string(),
                            params: &func.params,
                            body: CallableBody::Block(body),
                        });
                    }
                }
                _ => {}
            },
            Statement::ExportDefaultDeclaration(export) => {
                if let ExportDefaultDeclarationKind::FunctionDeclaration(func) = &export.declaration
                    && let (Some(id), Some(body)) = (&func.id, &func.body)
                    && let Some(sym) = id.symbol_id.get()
                {
                    units.push(CallableUnit {
                        key: MethodKey::Local(sym),
                        display_name: id.name.to_string(),
                        params: &func.params,
                        body: CallableBody::Block(body),
                    });
                }
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument
                    && let Expression::ObjectExpression(obj) = unwrap_expr(arg)
                {
                    for prop in &obj.properties {
                        if let ObjectPropertyKind::ObjectProperty(p) = prop
                            && let Some(name) = property_key_name(&p.key)
                        {
                            match unwrap_expr(&p.value) {
                                Expression::FunctionExpression(func) => {
                                    if let Some(fb) = &func.body {
                                        units.push(CallableUnit {
                                            key: MethodKey::Field(name.clone()),
                                            display_name: name,
                                            params: &func.params,
                                            body: CallableBody::Block(fb),
                                        });
                                    }
                                }
                                Expression::ArrowFunctionExpression(arrow) => {
                                    let body = match &arrow.body {
                                        ArrowFunctionBody::FunctionBody(fb) => CallableBody::Block(fb),
                                        other => {
                                            let Some(expr) = other.as_expression() else { continue };
                                            CallableBody::Expr(expr)
                                        }
                                    };
                                    units.push(CallableUnit {
                                        key: MethodKey::Field(name.clone()),
                                        display_name: name,
                                        params: &arrow.params,
                                        body,
                                    });
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

fn collect_var_decl_items<'a>(
    decl: &'a VariableDeclaration<'a>,
    inits: &mut BTreeMap<StateSlot, (SlotInit, Span)>,
    units: &mut Vec<CallableUnit<'a>>,
) {
    for d in &decl.declarations {
        let Some(id) = d.id.get_binding_identifier() else { continue };
        let Some(sym) = id.symbol_id.get() else { continue };
        let Some(init) = &d.init else { continue };
        match unwrap_expr(init) {
            Expression::ArrowFunctionExpression(arrow) => {
                let body = match &arrow.body {
                    ArrowFunctionBody::FunctionBody(fb) => CallableBody::Block(fb),
                    other => {
                        let Some(expr) = other.as_expression() else { continue };
                        CallableBody::Expr(expr)
                    }
                };
                units.push(CallableUnit { key: MethodKey::Local(sym), display_name: id.name.to_string(), params: &arrow.params, body });
            }
            Expression::FunctionExpression(func) => {
                if let Some(fb) = &func.body {
                    units.push(CallableUnit {
                        key: MethodKey::Local(sym),
                        display_name: id.name.to_string(),
                        params: &func.params,
                        body: CallableBody::Block(fb),
                    });
                }
            }
            other => {
                if let Some(slot_init) = classify_slot_init(other) {
                    inits.insert(StateSlot::Local(sym), (slot_init, d.span));
                }
            }
        }
    }
}

fn classify_slot_init(expr: &Expression<'_>) -> Option<SlotInit> {
    match unwrap_expr(expr) {
        Expression::ArrayExpression(arr) if arr.elements.is_empty() => Some(SlotInit::EmptyArray),
        Expression::BooleanLiteral(b) => Some(SlotInit::Bool(b.value)),
        Expression::NullLiteral(_) => Some(SlotInit::Null),
        other => eval_int_lit(other).map(SlotInit::Int),
    }
}

// ---------------------------------------------------------------------------
// Core Container Scheduler Analysis
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct FlushAnalysis {
    unit_idx: usize,
    queue_slot: StateSlot,
    cursor_slot: StateSlot,
    loop_span: Span,
    queue_clear_span: Option<Span>,
    cursor_reset: Option<(i32, Span)>,
    post_flush_span: Option<Span>,
    post_flush_deferred_span: Option<Span>,
    live_slot_zero_span: Option<Span>,
    unresolved_post_flush: Option<(String, Span)>,
    active_flag_slot: Option<StateSlot>,
    active_flag_clear_span: Option<Span>,
    active_flag_during_post: bool,
    post_phase_flags: BTreeSet<StateSlot>,
    has_reflush: bool,
}

#[derive(Debug, Clone)]
enum InsertExtraction {
    Found { unit_idx: usize, start: StartOffsetExpr, start_span: Span, active_flag: Option<StateSlot> },
    Blocked { unit_idx: usize, reason: String, span: Span },
    None,
}

#[derive(Debug, Clone)]
struct EnqueueAnalysis {
    has_append_fast_path: bool,
    defers_during_post_span: Option<Span>,
    unresolved_insert_helper: Option<(String, Span)>,
}

#[derive(Debug, Clone)]
struct PreDrainAnalysis {
    start: StartOffsetExpr,
    start_span: Span,
}

fn analyze_container<'a>(
    container_name: &str,
    inits: &BTreeMap<StateSlot, (SlotInit, Span)>,
    units: &[CallableUnit<'a>],
    is_class: bool,
    ctx: &FileContext<'a>,
    out: &mut Vec<CursorSkipSchedulerIr>,
) {
    let unit_by_key: BTreeMap<MethodKey, usize> = units.iter().enumerate().map(|(i, u)| (u.key.clone(), i)).collect();

    // Find every flush loop candidate in this container.
    let mut seen_pairs: BTreeSet<(StateSlot, StateSlot)> = BTreeSet::new();
    for (unit_idx, unit) in units.iter().enumerate() {
        let CallableBody::Block(fb) = unit.body else { continue };
        let Some(flush) = analyze_flush_unit(unit_idx, fb, inits, units, &unit_by_key, is_class, ctx.semantic) else {
            continue;
        };
        if !seen_pairs.insert((flush.queue_slot.clone(), flush.cursor_slot.clone())) {
            continue;
        }

        // Look up binary-search insertion and pre-drain contracts for the SAME (queue_slot, cursor_slot).
        let insert = find_binary_insertion(&flush.queue_slot, &flush.cursor_slot, units, &unit_by_key, is_class, ctx.semantic);
        let pre_drain = find_pre_drain(&flush.queue_slot, &flush.cursor_slot, flush.unit_idx, units, ctx.semantic);

        let has_post_evidence = flush.post_flush_span.is_some()
            || flush.post_flush_deferred_span.is_some()
            || flush.unresolved_post_flush.is_some()
            || flush.live_slot_zero_span.is_some();

        // Only treat this container as a cursor-indexed scheduler if it has a post-flush phase
        // AND at least one of binary-search insertion or pre-drain splicing on the same queue.
        let has_insert = !matches!(insert, InsertExtraction::None);
        if !has_post_evidence || (!has_insert && pre_drain.is_none()) {
            continue;
        }

        let insert_unit_idx = match &insert {
            InsertExtraction::Found { unit_idx, .. } | InsertExtraction::Blocked { unit_idx, .. } => Some(*unit_idx),
            InsertExtraction::None => None,
        };
        let enqueue =
            analyze_enqueue(&flush.queue_slot, insert_unit_idx, &flush.post_phase_flags, units, &unit_by_key, is_class, ctx.semantic);

        let mut unknown_reasons: Vec<String> = Vec::new();
        let mut sites: Vec<CursorSkipSite> = Vec::new();

        // Primary site: post-flush cursor reset if present, else queue clear or main loop.
        if let Some((reset_val, reset_span)) = flush.cursor_reset {
            sites.push(make_site(ctx, reset_span, format!("post-flush cursor reset (`cursor = {reset_val}`)")));
        } else if let Some(clear_span) = flush.queue_clear_span {
            sites.push(make_site(ctx, clear_span, "queue clear in flush cleanup".to_string()));
        } else {
            sites.push(make_site(ctx, flush.loop_span, "main scheduler flush loop".to_string()));
        }

        if let Some(clear_span) = flush.queue_clear_span
            && flush.cursor_reset.is_some()
        {
            sites.push(make_site(ctx, clear_span, "queue cleared before post-flush callbacks".to_string()));
        }
        if let Some(post_span) = flush.post_flush_span {
            sites.push(make_site(ctx, post_span, "post-flush callbacks invoked synchronously".to_string()));
        }
        if let Some(active_span) = flush.active_flag_clear_span {
            sites.push(make_site(
                ctx,
                active_span,
                if flush.active_flag_during_post {
                    "active-flush flag cleared only after post-flush callbacks"
                } else {
                    "active-flush flag cleared before post-flush callbacks"
                }
                .to_string(),
            ));
        }

        // Check shadowed Array / patched queue methods.
        if let Some(shadow_span) = ctx.shadowed_array_span {
            unknown_reasons.push("shadowed global `Array` binding or patched `Array.prototype` method".to_string());
            sites.push(make_site(ctx, shadow_span, "shadowed Array intrinsic or patched Array.prototype".to_string()));
        } else if let Some(patch_span) = find_queue_method_patch(&flush.queue_slot, units, ctx.semantic) {
            unknown_reasons.push("queue array instance methods (`splice`/`push`/`sort`) are monkey-patched".to_string());
            sites.push(make_site(ctx, patch_span, "monkey-patched queue array method".to_string()));
        }

        // Check post-flush soundness blockers.
        if let Some(defer_span) = flush.post_flush_deferred_span {
            unknown_reasons.push("post-flush callbacks are deliberately deferred to a separate microtask/task".to_string());
            sites.push(make_site(ctx, defer_span, "deferred post-flush callback scheduling".to_string()));
        }
        if let Some(live_span) = flush.live_slot_zero_span {
            unknown_reasons
                .push("live main job occupies index 0 during post-flush (queue is not cleared before post-flush callbacks)".to_string());
            sites.push(make_site(ctx, live_span, "queue not cleared before post-flush callbacks".to_string()));
        } else if flush.queue_clear_span.is_none() && flush.post_flush_span.is_some() {
            unknown_reasons
                .push("live main job may occupy index 0 during post-flush (no queue clear before post-flush callbacks)".to_string());
        }
        if let Some((name, span)) = &flush.unresolved_post_flush {
            unknown_reasons.push(format!("unresolved post-flush callback runner binding `{name}`"));
            sites.push(make_site(ctx, *span, format!("unresolved post-flush runner `{name}`")));
        }

        if let Some(defer_span) = enqueue.defers_during_post_span {
            unknown_reasons.push("scheduler deliberately defers work queued during post-flush to the next microtask".to_string());
            sites.push(make_site(ctx, defer_span, "post-phase work deferred to next microtask".to_string()));
        }
        if let Some((name, span)) = &enqueue.unresolved_insert_helper {
            unknown_reasons.push(format!("unresolved insertion helper binding `{name}`"));
            sites.push(make_site(ctx, *span, format!("unresolved insertion helper `{name}`")));
        }

        // Check cursor initializer and post-flush cursor reset.
        let initial_cursor = match inits.get(&flush.cursor_slot) {
            Some((SlotInit::Int(v), _)) => *v,
            _ => {
                unknown_reasons.push("initial flush cursor value could not be statically resolved to an integer literal".to_string());
                0
            }
        };
        let post_reset_cursor = match flush.cursor_reset {
            Some((v, _)) => v,
            None => {
                if unknown_reasons.is_empty() {
                    unknown_reasons.push("post-flush cursor reset value could not be statically resolved".to_string());
                }
                0
            }
        };

        // Check binary-search insertion contract.
        let insert_start = match &insert {
            InsertExtraction::Found { start, start_span, active_flag, .. } => {
                sites.push(make_site(ctx, *start_span, format!("binary-search insertion start (`{}`)", start.describe())));
                if let Some(flag) = active_flag
                    && let Some(flush_flag) = &flush.active_flag_slot
                    && flag != flush_flag
                {
                    unknown_reasons
                        .push("binary-search active-flush guard references a different state flag than the flush loop".to_string());
                }
                *start
            }
            InsertExtraction::Blocked { reason, span, .. } => {
                unknown_reasons.push(reason.clone());
                sites.push(make_site(ctx, *span, reason.clone()));
                StartOffsetExpr::Constant(0)
            }
            InsertExtraction::None => {
                unknown_reasons.push("missing ascending binary-search insertion ordering contract on shared queue".to_string());
                StartOffsetExpr::Constant(0)
            }
        };

        // Check synchronous pre-flush drain contract.
        let pre_drain_start = match &pre_drain {
            Some(pd) => {
                sites.push(make_site(ctx, pd.start_span, format!("pre-flush drain start (`{}`)", pd.start.describe())));
                pd.start
            }
            None => {
                unknown_reasons.push("missing synchronous pre-flush drain contract on shared queue".to_string());
                StartOffsetExpr::Constant(0)
            }
        };

        // Check recursive re-flush / drain-to-quiescence after post-flush callbacks.
        if !flush.has_reflush && unknown_reasons.is_empty() {
            unknown_reasons.push("flush loop does not re-drain jobs queued during post-flush callbacks".to_string());
        }

        // Check active flag consistency when a guarded expression is used.
        let uses_guard = matches!(insert_start, StartOffsetExpr::GuardedCursorPlus { .. })
            || matches!(pre_drain_start, StartOffsetExpr::GuardedCursorPlus { .. });
        let active_flag_during_post = if uses_guard && flush.active_flag_slot.is_none() {
            unknown_reasons.push("active-flush guard flag is not updated by the main flush loop".to_string());
            true
        } else {
            flush.active_flag_during_post
        };

        let sched_name = format!("{container_name}::{}", units[flush.unit_idx].display_name);
        out.push(CursorSkipSchedulerIr {
            path: ctx.path.to_string(),
            name: sched_name,
            source_digests: vec![(ctx.path.to_string(), ctx.digest.to_string())],
            initial_cursor,
            post_reset_cursor,
            active_flag_during_post,
            insert_start,
            pre_drain_start,
            has_append_fast_path: enqueue.has_append_fast_path,
            sites,
            unknown_reasons,
        });
    }
}

// ---------------------------------------------------------------------------
// Flush Loop & Post-Flush Cleanup Extraction
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum CleanupEvent {
    QueueClear(Span),
    LiveSlotZeroPreserved(Span),
    CursorReset(i32, Span),
    PostFlushCall(Span),
    DeferredPostFlush(Span),
    UnresolvedPostFlush(String, Span),
    FlagWrite(StateSlot, bool, Span),
    ReFlush,
}

fn analyze_flush_unit<'a>(
    unit_idx: usize,
    fb: &'a FunctionBody<'a>,
    inits: &BTreeMap<StateSlot, (SlotInit, Span)>,
    units: &[CallableUnit<'a>],
    unit_by_key: &BTreeMap<MethodKey, usize>,
    is_class: bool,
    semantic: &Semantic<'a>,
) -> Option<FlushAnalysis> {
    // 1. Find the main `for (cursor = 0; cursor < queue.length; cursor++)` loop either directly
    //    or inside a `try { ... } finally { ... }` statement.
    let mut main_loop: Option<(StateSlot, StateSlot, Span)> = None;
    let mut cleanup_stmts: Vec<&'a Statement<'a>> = Vec::new();
    let mut pre_loop_true_flags: BTreeSet<StateSlot> = BTreeSet::new();

    for (idx, stmt) in fb.statements.iter().enumerate() {
        if main_loop.is_none() {
            collect_bool_true_writes(stmt, semantic, &mut pre_loop_true_flags);
            if let Some(found) = match_main_flush_loop(stmt, inits, semantic) {
                main_loop = Some(found);
                cleanup_stmts.extend(fb.statements[idx + 1..].iter());
                break;
            }
            if let Statement::TryStatement(try_stmt) = stmt {
                for inner in &try_stmt.block.body {
                    if let Some(found) = match_main_flush_loop(inner, inits, semantic) {
                        main_loop = Some(found);
                        break;
                    }
                }
                if main_loop.is_some() {
                    if let Some(fin) = &try_stmt.finalizer {
                        cleanup_stmts.extend(fin.body.iter());
                    }
                    cleanup_stmts.extend(fb.statements[idx + 1..].iter());
                    break;
                }
            }
        }
    }

    let (queue_slot, cursor_slot, loop_span) = main_loop?;
    let self_key = &units[unit_idx].key;

    // 2. Walk cleanup statements in execution order.
    let mut events: Vec<CleanupEvent> = Vec::new();
    for stmt in &cleanup_stmts {
        collect_cleanup_events(stmt, &queue_slot, &cursor_slot, self_key, units, unit_by_key, is_class, semantic, &mut events);
    }

    // 3. Interpret event ordering around the post-flush callback execution.
    let post_idx = events.iter().position(|e| {
        matches!(e, CleanupEvent::PostFlushCall(_) | CleanupEvent::DeferredPostFlush(_) | CleanupEvent::UnresolvedPostFlush(_, _))
    });

    let mut queue_clear_span: Option<Span> = None;
    let mut cursor_reset: Option<(i32, Span)> = None;
    let mut post_flush_span: Option<Span> = None;
    let mut post_flush_deferred_span: Option<Span> = None;
    let mut live_slot_zero_span: Option<Span> = None;
    let mut unresolved_post_flush: Option<(String, Span)> = None;
    let mut has_reflush = false;

    let mut flag_cleared_before_post: BTreeMap<StateSlot, Span> = BTreeMap::new();
    let mut flag_cleared_after_post: BTreeMap<StateSlot, Span> = BTreeMap::new();
    let mut flag_set_before_post: BTreeSet<StateSlot> = BTreeSet::new();

    for (i, ev) in events.iter().enumerate() {
        let before_post = post_idx.is_none_or(|p| i < p);
        let after_post = post_idx.is_some_and(|p| i > p);
        match ev {
            CleanupEvent::QueueClear(span) => {
                if before_post {
                    queue_clear_span = Some(*span);
                } else if queue_clear_span.is_none() && live_slot_zero_span.is_none() {
                    // Queue cleared only AFTER post-flush callbacks -> live main job remained at index 0.
                    live_slot_zero_span = Some(*span);
                }
            }
            CleanupEvent::LiveSlotZeroPreserved(span) => {
                if before_post {
                    live_slot_zero_span = Some(*span);
                }
            }
            CleanupEvent::CursorReset(val, span) => {
                if before_post {
                    cursor_reset = Some((*val, *span));
                }
            }
            CleanupEvent::PostFlushCall(span) => {
                if post_flush_span.is_none() {
                    post_flush_span = Some(*span);
                }
            }
            CleanupEvent::DeferredPostFlush(span) => {
                if post_flush_deferred_span.is_none() {
                    post_flush_deferred_span = Some(*span);
                }
            }
            CleanupEvent::UnresolvedPostFlush(name, span) => {
                if unresolved_post_flush.is_none() {
                    unresolved_post_flush = Some((name.clone(), *span));
                }
            }
            CleanupEvent::FlagWrite(slot, val, span) => {
                if *val {
                    if before_post {
                        flag_set_before_post.insert(slot.clone());
                    }
                } else if before_post {
                    flag_cleared_before_post.insert(slot.clone(), *span);
                } else if after_post {
                    flag_cleared_after_post.insert(slot.clone(), *span);
                }
            }
            CleanupEvent::ReFlush => {
                has_reflush = true;
            }
        }
    }

    // Identify the active-flush flag: a boolean slot set to `true` before the main loop and set to `false` in cleanup.
    let mut active_flag_slot: Option<StateSlot> = None;
    let mut active_flag_clear_span: Option<Span> = None;
    let mut active_flag_during_post = true;

    for slot in &pre_loop_true_flags {
        if let Some(span) = flag_cleared_after_post.get(slot) {
            active_flag_slot = Some(slot.clone());
            active_flag_clear_span = Some(*span);
            active_flag_during_post = true;
            break;
        }
        if let Some(span) = flag_cleared_before_post.get(slot) {
            active_flag_slot = Some(slot.clone());
            active_flag_clear_span = Some(*span);
            active_flag_during_post = false;
            break;
        }
    }

    // Post-phase flags: set `true` in cleanup before post-flush and `false` after post-flush.
    let post_phase_flags: BTreeSet<StateSlot> =
        flag_set_before_post.into_iter().filter(|slot| flag_cleared_after_post.contains_key(slot)).collect();

    Some(FlushAnalysis {
        unit_idx,
        queue_slot,
        cursor_slot,
        loop_span,
        queue_clear_span,
        cursor_reset,
        post_flush_span,
        post_flush_deferred_span,
        live_slot_zero_span,
        unresolved_post_flush,
        active_flag_slot,
        active_flag_clear_span,
        active_flag_during_post,
        post_phase_flags,
        has_reflush,
    })
}

fn match_main_flush_loop<'a>(
    stmt: &'a Statement<'a>,
    inits: &BTreeMap<StateSlot, (SlotInit, Span)>,
    semantic: &Semantic<'a>,
) -> Option<(StateSlot, StateSlot, Span)> {
    let Statement::ForStatement(for_stmt) = stmt else { return None };

    // Init: `cursor = 0`
    let cursor_slot = match for_stmt.init.as_ref()? {
        ForStatementInit::AssignmentExpression(a) if a.operator == AssignmentOperator::Assign && eval_int_lit(&a.right) == Some(0) => {
            target_to_slot(semantic, &a.left)?
        }
        _ => return None,
    };

    // Test: `cursor < queue.length`
    let test = for_stmt.test.as_ref()?;
    let queue_slot = match_cursor_lt_queue_length(test, &cursor_slot, semantic)?;

    // Update: `cursor++` / `++cursor` / `cursor += 1`
    let update = for_stmt.update.as_ref()?;
    if !is_slot_increment(update, &cursor_slot, semantic) {
        return None;
    }

    // Verify queue_slot is initialized as an empty array (if we have an initializer for it).
    if let Some((init, _)) = inits.get(&queue_slot)
        && *init != SlotInit::EmptyArray
    {
        return None;
    }

    // Verify loop body reads `queue[cursor]`.
    if !stmt_reads_indexed_slot(&for_stmt.body, &queue_slot, &cursor_slot, semantic) {
        return None;
    }

    Some((queue_slot, cursor_slot, for_stmt.span))
}

#[allow(clippy::too_many_arguments)]
fn collect_cleanup_events<'a>(
    stmt: &'a Statement<'a>,
    queue_slot: &StateSlot,
    cursor_slot: &StateSlot,
    self_key: &MethodKey,
    units: &[CallableUnit<'a>],
    unit_by_key: &BTreeMap<MethodKey, usize>,
    is_class: bool,
    semantic: &Semantic<'a>,
    events: &mut Vec<CleanupEvent>,
) {
    match stmt {
        Statement::ExpressionStatement(es) => {
            collect_cleanup_expr_events(&es.expression, queue_slot, cursor_slot, self_key, units, unit_by_key, is_class, semantic, events);
        }
        Statement::BlockStatement(block) => {
            for s in &block.body {
                collect_cleanup_events(s, queue_slot, cursor_slot, self_key, units, unit_by_key, is_class, semantic, events);
            }
        }
        Statement::TryStatement(try_stmt) => {
            for s in &try_stmt.block.body {
                collect_cleanup_events(s, queue_slot, cursor_slot, self_key, units, unit_by_key, is_class, semantic, events);
            }
            if let Some(fin) = &try_stmt.finalizer {
                for s in &fin.body {
                    collect_cleanup_events(s, queue_slot, cursor_slot, self_key, units, unit_by_key, is_class, semantic, events);
                }
            }
        }
        Statement::IfStatement(if_stmt) => {
            // Check for recursive re-flush `if (queue.length || ...) { flushJobs(...) }`.
            if expr_checks_queue_nonempty(&if_stmt.test, queue_slot, semantic)
                && stmt_calls_method(&if_stmt.consequent, self_key, is_class, semantic)
            {
                events.push(CleanupEvent::ReFlush);
                return;
            }
            // Otherwise inspect branches for deferred / inline post-flush or flag writes.
            collect_cleanup_events(&if_stmt.consequent, queue_slot, cursor_slot, self_key, units, unit_by_key, is_class, semantic, events);
            if let Some(alt) = &if_stmt.alternate {
                collect_cleanup_events(alt, queue_slot, cursor_slot, self_key, units, unit_by_key, is_class, semantic, events);
            }
        }
        Statement::ForStatement(for_stmt) => {
            // An inline loop invoking callbacks from another array (not queue_slot) counts as an inline post-flush runner.
            if let Some(test) = &for_stmt.test
                && !expr_references_slot(test, queue_slot, semantic)
                && stmt_invokes_any_callable(&for_stmt.body)
            {
                events.push(CleanupEvent::PostFlushCall(for_stmt.span));
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_cleanup_expr_events<'a>(
    expr: &'a Expression<'a>,
    queue_slot: &StateSlot,
    cursor_slot: &StateSlot,
    self_key: &MethodKey,
    units: &[CallableUnit<'a>],
    unit_by_key: &BTreeMap<MethodKey, usize>,
    is_class: bool,
    semantic: &Semantic<'a>,
    events: &mut Vec<CleanupEvent>,
) {
    match unwrap_expr(expr) {
        Expression::SequenceExpression(seq) => {
            for e in &seq.expressions {
                collect_cleanup_expr_events(e, queue_slot, cursor_slot, self_key, units, unit_by_key, is_class, semantic, events);
            }
        }
        Expression::AssignmentExpression(a) if a.operator == AssignmentOperator::Assign => {
            // `queue.length = 0`
            if is_queue_length_target(&a.left, queue_slot, semantic) && eval_int_lit(&a.right) == Some(0) {
                events.push(CleanupEvent::QueueClear(a.span));
                return;
            }
            // `queue = []`
            if target_to_slot(semantic, &a.left).as_ref() == Some(queue_slot)
                && matches!(unwrap_expr(&a.right), Expression::ArrayExpression(arr) if arr.elements.is_empty())
            {
                events.push(CleanupEvent::QueueClear(a.span));
                return;
            }
            // `queue[0] = ...` (explicit live job placed at index 0)
            if is_queue_index_zero_target(&a.left, queue_slot, semantic) {
                events.push(CleanupEvent::LiveSlotZeroPreserved(a.span));
                return;
            }
            // `cursor = <int>`
            if target_to_slot(semantic, &a.left).as_ref() == Some(cursor_slot)
                && let Some(val) = eval_int_lit(&a.right)
            {
                events.push(CleanupEvent::CursorReset(val, a.span));
                return;
            }
            // `flag = true / false`
            if let Some(slot) = target_to_slot(semantic, &a.left)
                && let Expression::BooleanLiteral(b) = unwrap_expr(&a.right)
            {
                events.push(CleanupEvent::FlagWrite(slot, b.value, a.span));
            }
        }
        Expression::CallExpression(call) => {
            // `queue.splice(0)` / `queue.splice(0, queue.length)` vs `queue.splice(1)` (leaves index 0 live)
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && m.property.name == "splice"
                && expr_to_slot(semantic, &m.object).as_ref() == Some(queue_slot)
            {
                if let Some(arg0) = call.arguments.first().and_then(|a| a.as_expression()) {
                    if eval_int_lit(arg0) == Some(0) && (call.arguments.len() == 1 || call.arguments.len() == 2) {
                        events.push(CleanupEvent::QueueClear(call.span));
                    } else if eval_int_lit(arg0).is_some_and(|idx| idx >= 1) {
                        events.push(CleanupEvent::LiveSlotZeroPreserved(call.span));
                    }
                }
                return;
            }

            // Deferred post-flush via `queueMicrotask(...)`, `Promise.resolve().then(...)`, `setTimeout(...)`
            if is_async_deferral_call(call) {
                events.push(CleanupEvent::DeferredPostFlush(call.span));
                return;
            }

            // Direct call to a local/class post-flush runner vs recursive self call vs unresolved binding.
            if let Some(callee_key) = call_to_method_key(call, is_class, semantic) {
                if &callee_key == self_key {
                    events.push(CleanupEvent::ReFlush);
                } else if let Some(&target_idx) = unit_by_key.get(&callee_key) {
                    if unit_looks_like_post_flush_runner(&units[target_idx], queue_slot, semantic) {
                        events.push(CleanupEvent::PostFlushCall(call.span));
                    }
                } else if let Some(name) = direct_callee_name(call) {
                    events.push(CleanupEvent::UnresolvedPostFlush(name, call.span));
                }
            } else if let Some(name) = direct_callee_name(call) {
                events.push(CleanupEvent::UnresolvedPostFlush(name, call.span));
            }
        }
        _ => {}
    }
}

/// Checks whether a resolved container callable invokes callbacks from a post-flush queue
/// (distinct from `queue_slot`).
fn unit_looks_like_post_flush_runner<'a>(unit: &CallableUnit<'a>, queue_slot: &StateSlot, semantic: &Semantic<'a>) -> bool {
    let CallableBody::Block(fb) = unit.body else { return false };
    // Must not simply iterate `queue_slot` directly; must invoke a callback (e.g., `cb()` or `call(cb)`).
    let mut has_call = false;
    let mut clears_or_reads_other_array = false;
    scan_post_runner_stmts(&fb.statements, queue_slot, semantic, &mut has_call, &mut clears_or_reads_other_array);
    has_call && clears_or_reads_other_array
}

fn scan_post_runner_stmts<'a>(
    stmts: &'a [Statement<'a>],
    queue_slot: &StateSlot,
    semantic: &Semantic<'a>,
    has_call: &mut bool,
    has_other_array: &mut bool,
) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                scan_post_runner_expr(&es.expression, queue_slot, semantic, has_call, has_other_array);
            }
            Statement::VariableDeclaration(decl) => {
                for d in &decl.declarations {
                    if let Some(init) = &d.init {
                        scan_post_runner_expr(init, queue_slot, semantic, has_call, has_other_array);
                    }
                }
            }
            Statement::BlockStatement(b) => scan_post_runner_stmts(&b.body, queue_slot, semantic, has_call, has_other_array),
            Statement::IfStatement(i) => {
                scan_post_runner_expr(&i.test, queue_slot, semantic, has_call, has_other_array);
                scan_post_runner_stmt(&i.consequent, queue_slot, semantic, has_call, has_other_array);
                if let Some(a) = &i.alternate {
                    scan_post_runner_stmt(a, queue_slot, semantic, has_call, has_other_array);
                }
            }
            Statement::ForStatement(f) => {
                if let Some(test) = &f.test {
                    scan_post_runner_expr(test, queue_slot, semantic, has_call, has_other_array);
                }
                scan_post_runner_stmt(&f.body, queue_slot, semantic, has_call, has_other_array);
            }
            Statement::ForOfStatement(f) => {
                scan_post_runner_expr(&f.right, queue_slot, semantic, has_call, has_other_array);
                scan_post_runner_stmt(&f.body, queue_slot, semantic, has_call, has_other_array);
            }
            Statement::WhileStatement(w) => {
                scan_post_runner_expr(&w.test, queue_slot, semantic, has_call, has_other_array);
                scan_post_runner_stmt(&w.body, queue_slot, semantic, has_call, has_other_array);
            }
            Statement::TryStatement(t) => {
                scan_post_runner_stmts(&t.block.body, queue_slot, semantic, has_call, has_other_array);
                if let Some(fin) = &t.finalizer {
                    scan_post_runner_stmts(&fin.body, queue_slot, semantic, has_call, has_other_array);
                }
            }
            _ => {}
        }
    }
}

fn scan_post_runner_stmt<'a>(
    stmt: &'a Statement<'a>,
    queue_slot: &StateSlot,
    semantic: &Semantic<'a>,
    has_call: &mut bool,
    has_other_array: &mut bool,
) {
    scan_post_runner_stmts(std::slice::from_ref(stmt), queue_slot, semantic, has_call, has_other_array);
}

fn scan_post_runner_expr<'a>(
    expr: &'a Expression<'a>,
    queue_slot: &StateSlot,
    semantic: &Semantic<'a>,
    has_call: &mut bool,
    has_other_array: &mut bool,
) {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            *has_call = true;
            scan_post_runner_expr(&call.callee, queue_slot, semantic, has_call, has_other_array);
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    scan_post_runner_expr(e, queue_slot, semantic, has_call, has_other_array);
                }
            }
        }
        Expression::StaticMemberExpression(m) => {
            if matches!(m.property.name.as_str(), "length" | "sort" | "shift" | "splice" | "push")
                && expr_to_slot(semantic, &m.object).as_ref() != Some(queue_slot)
            {
                *has_other_array = true;
            }
            scan_post_runner_expr(&m.object, queue_slot, semantic, has_call, has_other_array);
        }
        Expression::ComputedMemberExpression(m) => {
            if expr_to_slot(semantic, &m.object).as_ref() != Some(queue_slot) {
                *has_other_array = true;
            }
            scan_post_runner_expr(&m.object, queue_slot, semantic, has_call, has_other_array);
            scan_post_runner_expr(&m.expression, queue_slot, semantic, has_call, has_other_array);
        }
        Expression::AssignmentExpression(a) => {
            if let AssignmentTarget::StaticMemberExpression(m) = &a.left
                && m.property.name == "length"
                && expr_to_slot(semantic, &m.object).as_ref() != Some(queue_slot)
            {
                *has_other_array = true;
            }
            scan_post_runner_expr(&a.right, queue_slot, semantic, has_call, has_other_array);
        }
        Expression::BinaryExpression(b) => {
            scan_post_runner_expr(&b.left, queue_slot, semantic, has_call, has_other_array);
            scan_post_runner_expr(&b.right, queue_slot, semantic, has_call, has_other_array);
        }
        Expression::LogicalExpression(l) => {
            scan_post_runner_expr(&l.left, queue_slot, semantic, has_call, has_other_array);
            scan_post_runner_expr(&l.right, queue_slot, semantic, has_call, has_other_array);
        }
        Expression::ConditionalExpression(c) => {
            scan_post_runner_expr(&c.test, queue_slot, semantic, has_call, has_other_array);
            scan_post_runner_expr(&c.consequent, queue_slot, semantic, has_call, has_other_array);
            scan_post_runner_expr(&c.alternate, queue_slot, semantic, has_call, has_other_array);
        }
        Expression::ArrayExpression(arr) => {
            *has_other_array = true;
            for el in &arr.elements {
                match el {
                    oxc_ast::ast::ArrayExpressionElement::SpreadElement(sp) => {
                        scan_post_runner_expr(&sp.argument, queue_slot, semantic, has_call, has_other_array);
                    }
                    oxc_ast::ast::ArrayExpressionElement::Elision(_) => {}
                    other => {
                        if let Some(e) = other.as_expression() {
                            scan_post_runner_expr(e, queue_slot, semantic, has_call, has_other_array);
                        }
                    }
                }
            }
        }
        Expression::NewExpression(ne) => {
            for arg in &ne.arguments {
                if let Some(e) = arg.as_expression() {
                    scan_post_runner_expr(e, queue_slot, semantic, has_call, has_other_array);
                }
            }
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Binary-Search Insertion Extraction (`findInsertionIndex`-shaped)
// ---------------------------------------------------------------------------

fn find_binary_insertion<'a>(
    queue_slot: &StateSlot,
    cursor_slot: &StateSlot,
    units: &[CallableUnit<'a>],
    unit_by_key: &BTreeMap<MethodKey, usize>,
    is_class: bool,
    semantic: &Semantic<'a>,
) -> InsertExtraction {
    for (unit_idx, unit) in units.iter().enumerate() {
        let CallableBody::Block(fb) = unit.body else { continue };
        match analyze_binary_search_in_stmts(
            unit_idx,
            &unit.params.items,
            &fb.statements,
            queue_slot,
            cursor_slot,
            units,
            unit_by_key,
            is_class,
            semantic,
        ) {
            InsertExtraction::None => continue,
            other => return other,
        }
    }
    InsertExtraction::None
}

#[allow(clippy::too_many_arguments)]
fn analyze_binary_search_in_stmts<'a>(
    unit_idx: usize,
    params: &'a [FormalParameter<'a>],
    stmts: &'a [Statement<'a>],
    queue_slot: &StateSlot,
    cursor_slot: &StateSlot,
    units: &[CallableUnit<'a>],
    unit_by_key: &BTreeMap<MethodKey, usize>,
    is_class: bool,
    semantic: &Semantic<'a>,
) -> InsertExtraction {
    // Collect local variable initializers before the `while` loop.
    let mut start_candidates: BTreeMap<SymbolId, (StartOffsetExpr, Option<StateSlot>, Span)> = BTreeMap::new();
    let mut end_candidates: BTreeSet<SymbolId> = BTreeSet::new();
    let mut param_syms: BTreeSet<SymbolId> = BTreeSet::new();
    for p in params {
        if let Some(sym) = param_symbol(p) {
            param_syms.insert(sym);
        }
    }

    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(decl) => {
                for d in &decl.declarations {
                    let Some(id) = d.id.get_binding_identifier() else { continue };
                    let Some(sym) = id.symbol_id.get() else { continue };
                    let Some(init) = &d.init else { continue };
                    if is_slot_length_expr(init, queue_slot, semantic) {
                        end_candidates.insert(sym);
                    } else if let Some((expr, flag)) = parse_start_offset_expr(init, cursor_slot, semantic) {
                        start_candidates.insert(sym, (expr, flag, d.span));
                    }
                }
            }
            Statement::IfStatement(if_stmt) => {
                // Support `let start = 0; if (activeFlag) { start = cursor + 1; }`
                if let Some((flag, negated)) = extract_flag_test(&if_stmt.test, semantic)
                    && !negated
                    && let Some((target_sym, StartOffsetExpr::CursorPlus { offset }, assign_span)) =
                        extract_single_start_assign(&if_stmt.consequent, cursor_slot, semantic)
                    && let Some(&(StartOffsetExpr::Constant(idle_const), _, _)) = start_candidates.get(&target_sym)
                {
                    start_candidates.insert(
                        target_sym,
                        (StartOffsetExpr::GuardedCursorPlus { active_offset: offset, idle_const }, Some(flag), assign_span),
                    );
                }
            }
            Statement::WhileStatement(while_stmt) => {
                let Some((lo_sym, hi_sym)) = match_lt_symbols(&while_stmt.test, semantic) else {
                    continue;
                };
                if !end_candidates.contains(&hi_sym) {
                    continue;
                }
                let Some((start_expr, active_flag, start_span)) = start_candidates.get(&lo_sym).cloned() else {
                    continue;
                };
                // Verify binary search midpoint + queue[mid] read + comparison inside loop body.
                let body_stmts = stmt_as_slice(&while_stmt.body);
                match verify_binary_search_body(body_stmts, lo_sym, hi_sym, &param_syms, queue_slot, units, unit_by_key, is_class, semantic)
                {
                    BinaryBodyVerdict::ValidAscending => {
                        return InsertExtraction::Found { unit_idx, start: start_expr, start_span, active_flag };
                    }
                    BinaryBodyVerdict::Blocked(reason, span) => {
                        return InsertExtraction::Blocked { unit_idx, reason, span };
                    }
                    BinaryBodyVerdict::NotBinarySearch => {}
                }
            }
            Statement::BlockStatement(block) => {
                let nested = analyze_binary_search_in_stmts(
                    unit_idx,
                    params,
                    &block.body,
                    queue_slot,
                    cursor_slot,
                    units,
                    unit_by_key,
                    is_class,
                    semantic,
                );
                if !matches!(nested, InsertExtraction::None) {
                    return nested;
                }
            }
            _ => {}
        }
    }

    InsertExtraction::None
}

enum BinaryBodyVerdict {
    ValidAscending,
    Blocked(String, Span),
    NotBinarySearch,
}

#[allow(clippy::too_many_arguments)]
fn verify_binary_search_body<'a>(
    stmts: &'a [Statement<'a>],
    lo_sym: SymbolId,
    hi_sym: SymbolId,
    param_syms: &BTreeSet<SymbolId>,
    queue_slot: &StateSlot,
    units: &[CallableUnit<'a>],
    unit_by_key: &BTreeMap<MethodKey, usize>,
    is_class: bool,
    semantic: &Semantic<'a>,
) -> BinaryBodyVerdict {
    let mut mid_sym: Option<SymbolId> = None;
    let mut elem_sym: Option<SymbolId> = None;
    let mut mid_id_sym: Option<SymbolId> = None;
    let mut unresolved_id_helper: Option<(String, Span)> = None;
    let mut opaque_id_helper: Option<Span> = None;

    for stmt in stmts {
        if let Statement::VariableDeclaration(decl) = stmt {
            for d in &decl.declarations {
                let Some(id) = d.id.get_binding_identifier() else { continue };
                let Some(sym) = id.symbol_id.get() else { continue };
                let Some(init) = &d.init else { continue };

                if mid_sym.is_none() && is_midpoint_expr(init, lo_sym, hi_sym, semantic) {
                    mid_sym = Some(sym);
                    continue;
                }
                if let Some(m) = mid_sym
                    && elem_sym.is_none()
                    && is_queue_index_expr(init, queue_slot, m, semantic)
                {
                    elem_sym = Some(sym);
                    continue;
                }
                if let Some(el) = elem_sym {
                    match classify_id_extraction_expr(init, el, param_syms, units, unit_by_key, is_class, semantic) {
                        IdExtractKind::Valid => {
                            mid_id_sym = Some(sym);
                        }
                        IdExtractKind::UnresolvedHelper(name, span) => {
                            unresolved_id_helper = Some((name, span));
                        }
                        IdExtractKind::OpaqueHelper(span) => {
                            opaque_id_helper = Some(span);
                        }
                        IdExtractKind::Other => {}
                    }
                }
            }
        }

        if let Statement::IfStatement(if_stmt) = stmt
            && let Some(m) = mid_sym
        {
            let then_advances_lo = stmt_assigns_sym_plus_one(&if_stmt.consequent, lo_sym, m, semantic);
            let else_shrinks_hi = if_stmt.alternate.as_ref().is_some_and(|a| stmt_assigns_sym(a, hi_sym, m, semantic));
            let then_shrinks_hi = stmt_assigns_sym(&if_stmt.consequent, hi_sym, m, semantic);
            let else_advances_lo = if_stmt.alternate.as_ref().is_some_and(|a| stmt_assigns_sym_plus_one(a, lo_sym, m, semantic));

            if !(then_advances_lo && else_shrinks_hi || then_shrinks_hi && else_advances_lo) {
                continue;
            }

            if let Some((name, span)) = unresolved_id_helper {
                return BinaryBodyVerdict::Blocked(format!("unresolved ID helper binding `{name}` in binary-search insertion"), span);
            }
            if let Some(span) = opaque_id_helper {
                return BinaryBodyVerdict::Blocked("custom opaque ID extractor/comparator in binary-search insertion".to_string(), span);
            }

            // Check for direct opaque comparator call in the `if` condition, e.g. `compare(midJob, job) < 0`.
            if expr_calls_opaque_comparator(&if_stmt.test, param_syms, units, unit_by_key, is_class, semantic) {
                return BinaryBodyVerdict::Blocked("custom opaque comparator in binary-search insertion".to_string(), if_stmt.test.span());
            }

            let is_mid_id = |e: &Expression<'a>| -> bool {
                if let Some(sym) = mid_id_sym
                    && expr_is_symbol(e, sym, semantic)
                {
                    return true;
                }
                if let Some(el) = elem_sym
                    && matches!(
                        classify_id_extraction_expr(e, el, param_syms, units, unit_by_key, is_class, semantic),
                        IdExtractKind::Valid
                    )
                {
                    return true;
                }
                if let Expression::ComputedMemberExpression(_) = unwrap_expr(e) {
                    return false;
                }
                // Inline `queue[mid].id` or `getId(queue[mid])`
                if let Expression::StaticMemberExpression(sm) = unwrap_expr(e)
                    && is_queue_index_expr(&sm.object, queue_slot, m, semantic)
                {
                    return true;
                }
                false
            };

            let is_target_id = |e: &Expression<'a>| -> bool {
                match unwrap_expr(e) {
                    Expression::Identifier(id) => ref_symbol(semantic, id).is_some_and(|s| param_syms.contains(&s)),
                    Expression::StaticMemberExpression(sm) => {
                        if let Expression::Identifier(id) = unwrap_expr(&sm.object) {
                            ref_symbol(semantic, id).is_some_and(|s| param_syms.contains(&s))
                        } else {
                            false
                        }
                    }
                    Expression::CallExpression(call) => {
                        call.arguments.first().and_then(|a| a.as_expression()).is_some_and(|ae| {
                            matches!(unwrap_expr(ae), Expression::Identifier(id) if ref_symbol(semantic, id).is_some_and(|s| param_syms.contains(&s)))
                        })
                    }
                    _ => false,
                }
            };

            let ascending = if then_advances_lo && else_shrinks_hi {
                cond_is_ascending_lt(&if_stmt.test, &is_mid_id, &is_target_id)
            } else {
                cond_is_ascending_ge(&if_stmt.test, &is_mid_id, &is_target_id)
            };

            if ascending {
                return BinaryBodyVerdict::ValidAscending;
            }
            return BinaryBodyVerdict::Blocked(
                "unsupported ordering comparison in binary-search insertion".to_string(),
                if_stmt.test.span(),
            );
        }
    }

    BinaryBodyVerdict::NotBinarySearch
}

enum IdExtractKind {
    Valid,
    UnresolvedHelper(String, Span),
    OpaqueHelper(Span),
    Other,
}

fn classify_id_extraction_expr<'a>(
    expr: &'a Expression<'a>,
    elem_sym: SymbolId,
    param_syms: &BTreeSet<SymbolId>,
    units: &[CallableUnit<'a>],
    unit_by_key: &BTreeMap<MethodKey, usize>,
    is_class: bool,
    semantic: &Semantic<'a>,
) -> IdExtractKind {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(m) if expr_is_symbol(&m.object, elem_sym, semantic) => IdExtractKind::Valid,
        Expression::LogicalExpression(l) if matches!(l.operator, LogicalOperator::Coalesce | LogicalOperator::Or) => {
            classify_id_extraction_expr(&l.left, elem_sym, param_syms, units, unit_by_key, is_class, semantic)
        }
        Expression::CallExpression(call) => {
            let passes_elem = call.arguments.first().and_then(|a| a.as_expression()).is_some_and(|e| expr_is_symbol(e, elem_sym, semantic));
            if !passes_elem {
                return IdExtractKind::Other;
            }
            // Parameter-supplied extractor (e.g. `getKey(midJob)` where `getKey` is a param) -> opaque!
            if let Expression::Identifier(id) = unwrap_expr(&call.callee)
                && ref_symbol(semantic, id).is_some_and(|s| param_syms.contains(&s))
            {
                return IdExtractKind::OpaqueHelper(call.span);
            }
            if let Some(key) = call_to_method_key(call, is_class, semantic) {
                if let Some(&idx) = unit_by_key.get(&key) {
                    if unit_is_pure_id_getter(&units[idx], semantic) {
                        return IdExtractKind::Valid;
                    }
                    return IdExtractKind::OpaqueHelper(call.span);
                }
                if let Some(name) = direct_callee_name(call) {
                    return IdExtractKind::UnresolvedHelper(name, call.span);
                }
                return IdExtractKind::OpaqueHelper(call.span);
            }
            if let Some(name) = direct_callee_name(call) {
                return IdExtractKind::UnresolvedHelper(name, call.span);
            }
            IdExtractKind::OpaqueHelper(call.span)
        }
        _ => IdExtractKind::Other,
    }
}

/// Checks whether a local helper like `const getId = (job) => job.id == null ? ... : job.id`
/// reads a property off its first parameter without delegating to an opaque callback.
fn unit_is_pure_id_getter<'a>(unit: &CallableUnit<'a>, semantic: &Semantic<'a>) -> bool {
    let Some(param_sym) = unit.params.items.first().and_then(param_symbol) else {
        return false;
    };
    match unit.body {
        CallableBody::Expr(expr) => expr_reads_param_prop(expr, param_sym, semantic),
        CallableBody::Block(fb) => fb.statements.iter().any(|s| {
            matches!(s, Statement::ReturnStatement(r) if r.argument.as_ref().is_some_and(|e| expr_reads_param_prop(e, param_sym, semantic)))
        }),
    }
}

fn expr_reads_param_prop(expr: &Expression<'_>, param_sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(m) => expr_is_symbol(&m.object, param_sym, semantic),
        Expression::ConditionalExpression(c) => {
            expr_reads_param_prop(&c.test, param_sym, semantic)
                || expr_reads_param_prop(&c.consequent, param_sym, semantic)
                || expr_reads_param_prop(&c.alternate, param_sym, semantic)
        }
        Expression::LogicalExpression(l) => {
            expr_reads_param_prop(&l.left, param_sym, semantic) || expr_reads_param_prop(&l.right, param_sym, semantic)
        }
        Expression::BinaryExpression(b) => {
            expr_reads_param_prop(&b.left, param_sym, semantic) || expr_reads_param_prop(&b.right, param_sym, semantic)
        }
        _ => false,
    }
}

fn expr_calls_opaque_comparator<'a>(
    expr: &'a Expression<'a>,
    param_syms: &BTreeSet<SymbolId>,
    units: &[CallableUnit<'a>],
    unit_by_key: &BTreeMap<MethodKey, usize>,
    is_class: bool,
    semantic: &Semantic<'a>,
) -> bool {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            if call.arguments.len() >= 2 {
                // Any 2-argument call inside binary search condition (like `compare(a, b) < 0` or `this.compare(a, b)`).
                if let Expression::Identifier(id) = unwrap_expr(&call.callee)
                    && ref_symbol(semantic, id).is_some_and(|s| param_syms.contains(&s))
                {
                    return true;
                }
                if let Some(key) = call_to_method_key(call, is_class, semantic) {
                    return unit_by_key.get(&key).is_none_or(|&idx| !unit_is_pure_id_getter(&units[idx], semantic));
                }
                return true;
            }
            false
        }
        Expression::BinaryExpression(b) => {
            expr_calls_opaque_comparator(&b.left, param_syms, units, unit_by_key, is_class, semantic)
                || expr_calls_opaque_comparator(&b.right, param_syms, units, unit_by_key, is_class, semantic)
        }
        Expression::LogicalExpression(l) => {
            expr_calls_opaque_comparator(&l.left, param_syms, units, unit_by_key, is_class, semantic)
                || expr_calls_opaque_comparator(&l.right, param_syms, units, unit_by_key, is_class, semantic)
        }
        Expression::UnaryExpression(u) => expr_calls_opaque_comparator(&u.argument, param_syms, units, unit_by_key, is_class, semantic),
        _ => false,
    }
}

/// Checks `midId < targetId` OR `targetId > midId`, optionally OR'd with a tie-breaker clause
/// `(midId === targetId && ...)`.
fn cond_is_ascending_lt<'a>(
    expr: &'a Expression<'a>,
    is_mid: &impl Fn(&Expression<'a>) -> bool,
    is_target: &impl Fn(&Expression<'a>) -> bool,
) -> bool {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b) => match b.operator {
            BinaryOperator::LessThan => is_mid(&b.left) && is_target(&b.right),
            BinaryOperator::GreaterThan => is_target(&b.left) && is_mid(&b.right),
            _ => false,
        },
        Expression::LogicalExpression(l) if l.operator == LogicalOperator::Or => {
            cond_is_ascending_lt(&l.left, is_mid, is_target) || cond_is_ascending_lt(&l.right, is_mid, is_target)
        }
        _ => false,
    }
}

/// Checks `midId >= targetId` OR `targetId <= midId` for the flipped `if/else` form.
fn cond_is_ascending_ge<'a>(
    expr: &'a Expression<'a>,
    is_mid: &impl Fn(&Expression<'a>) -> bool,
    is_target: &impl Fn(&Expression<'a>) -> bool,
) -> bool {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b) => match b.operator {
            BinaryOperator::GreaterEqualThan => is_mid(&b.left) && is_target(&b.right),
            BinaryOperator::LessEqualThan => is_target(&b.left) && is_mid(&b.right),
            _ => false,
        },
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Enqueue Analysis (`queueJob`-shaped)
// ---------------------------------------------------------------------------

fn analyze_enqueue<'a>(
    queue_slot: &StateSlot,
    insert_unit_idx: Option<usize>,
    post_phase_flags: &BTreeSet<StateSlot>,
    units: &[CallableUnit<'a>],
    unit_by_key: &BTreeMap<MethodKey, usize>,
    is_class: bool,
    semantic: &Semantic<'a>,
) -> EnqueueAnalysis {
    let mut has_append_fast_path = false;
    let mut defers_during_post_span: Option<Span> = None;
    let mut unresolved_insert_helper: Option<(String, Span)> = None;

    for unit in units {
        let CallableBody::Block(fb) = unit.body else { continue };
        let mut uses_queue_splice_insert = false;
        let mut uses_queue_push = false;
        scan_enqueue_stmts(
            &fb.statements,
            queue_slot,
            insert_unit_idx,
            post_phase_flags,
            unit_by_key,
            is_class,
            semantic,
            &mut uses_queue_splice_insert,
            &mut uses_queue_push,
            &mut defers_during_post_span,
            &mut unresolved_insert_helper,
        );
        if uses_queue_splice_insert && uses_queue_push {
            has_append_fast_path = true;
        }
    }

    EnqueueAnalysis { has_append_fast_path, defers_during_post_span, unresolved_insert_helper }
}

#[allow(clippy::too_many_arguments)]
fn scan_enqueue_stmts<'a>(
    stmts: &'a [Statement<'a>],
    queue_slot: &StateSlot,
    insert_unit_idx: Option<usize>,
    post_phase_flags: &BTreeSet<StateSlot>,
    unit_by_key: &BTreeMap<MethodKey, usize>,
    is_class: bool,
    semantic: &Semantic<'a>,
    uses_splice_insert: &mut bool,
    uses_push: &mut bool,
    defers_during_post: &mut Option<Span>,
    unresolved_insert: &mut Option<(String, Span)>,
) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => scan_enqueue_expr(
                &es.expression,
                queue_slot,
                insert_unit_idx,
                unit_by_key,
                is_class,
                semantic,
                uses_splice_insert,
                uses_push,
                unresolved_insert,
            ),
            Statement::BlockStatement(b) => scan_enqueue_stmts(
                &b.body,
                queue_slot,
                insert_unit_idx,
                post_phase_flags,
                unit_by_key,
                is_class,
                semantic,
                uses_splice_insert,
                uses_push,
                defers_during_post,
                unresolved_insert,
            ),
            Statement::IfStatement(i) => {
                // Detect `if (isPostFlushing) { deferred.push(job); return }` or `queueMicrotask(...)`.
                if let Some((flag, negated)) = extract_flag_test(&i.test, semantic)
                    && !negated
                    && post_phase_flags.contains(&flag)
                    && (stmt_defers_work(&i.consequent, queue_slot, semantic))
                {
                    *defers_during_post = Some(i.span);
                }
                scan_enqueue_stmts(
                    stmt_as_slice(&i.consequent),
                    queue_slot,
                    insert_unit_idx,
                    post_phase_flags,
                    unit_by_key,
                    is_class,
                    semantic,
                    uses_splice_insert,
                    uses_push,
                    defers_during_post,
                    unresolved_insert,
                );
                if let Some(alt) = &i.alternate {
                    scan_enqueue_stmts(
                        stmt_as_slice(alt),
                        queue_slot,
                        insert_unit_idx,
                        post_phase_flags,
                        unit_by_key,
                        is_class,
                        semantic,
                        uses_splice_insert,
                        uses_push,
                        defers_during_post,
                        unresolved_insert,
                    );
                }
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn scan_enqueue_expr<'a>(
    expr: &'a Expression<'a>,
    queue_slot: &StateSlot,
    insert_unit_idx: Option<usize>,
    unit_by_key: &BTreeMap<MethodKey, usize>,
    is_class: bool,
    semantic: &Semantic<'a>,
    uses_splice_insert: &mut bool,
    uses_push: &mut bool,
    unresolved_insert: &mut Option<(String, Span)>,
) {
    if let Expression::CallExpression(call) = unwrap_expr(expr)
        && let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
        && expr_to_slot(semantic, &m.object).as_ref() == Some(queue_slot)
    {
        if m.property.name == "push" {
            *uses_push = true;
        } else if m.property.name == "splice"
            && call.arguments.len() >= 3
            && call.arguments.get(1).and_then(|a| a.as_expression()).is_some_and(|e| eval_int_lit(e) == Some(0))
        {
            *uses_splice_insert = true;
            if insert_unit_idx.is_none()
                && let Some(arg0) = call.arguments.first().and_then(|a| a.as_expression())
                && let Expression::CallExpression(helper_call) = unwrap_expr(arg0)
            {
                let resolved = call_to_method_key(helper_call, is_class, semantic).is_some_and(|k| unit_by_key.contains_key(&k));
                if !resolved && let Some(name) = direct_callee_name(helper_call) {
                    *unresolved_insert = Some((name, helper_call.span));
                }
            }
        }
    }
}

fn stmt_defers_work<'a>(stmt: &'a Statement<'a>, queue_slot: &StateSlot, semantic: &Semantic<'a>) -> bool {
    for s in stmt_as_slice(stmt) {
        match s {
            Statement::ExpressionStatement(es) => {
                if let Expression::CallExpression(call) = unwrap_expr(&es.expression) {
                    if is_async_deferral_call(call) {
                        return true;
                    }
                    // Pushing into a separate deferred queue array (not `queue_slot`).
                    if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                        && m.property.name == "push"
                        && expr_to_slot(semantic, &m.object).as_ref() != Some(queue_slot)
                    {
                        return true;
                    }
                }
            }
            Statement::BlockStatement(b) if b.body.iter().any(|inner| stmt_defers_work(inner, queue_slot, semantic)) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

// ---------------------------------------------------------------------------
// Synchronous Pre-Flush Drain Extraction (`flushPreFlushCbs`-shaped)
// ---------------------------------------------------------------------------

fn find_pre_drain<'a>(
    queue_slot: &StateSlot,
    cursor_slot: &StateSlot,
    flush_unit_idx: usize,
    units: &[CallableUnit<'a>],
    semantic: &Semantic<'a>,
) -> Option<PreDrainAnalysis> {
    for (idx, unit) in units.iter().enumerate() {
        if idx == flush_unit_idx {
            continue;
        }
        let CallableBody::Block(fb) = unit.body else { continue };
        if let Some(found) = analyze_pre_drain_unit(unit, fb, queue_slot, cursor_slot, semantic) {
            return Some(found);
        }
    }
    None
}

fn analyze_pre_drain_unit<'a>(
    unit: &CallableUnit<'a>,
    fb: &'a FunctionBody<'a>,
    queue_slot: &StateSlot,
    cursor_slot: &StateSlot,
    semantic: &Semantic<'a>,
) -> Option<PreDrainAnalysis> {
    // Gather candidate loop-index start expressions from default parameter values and local `let`s.
    let mut start_by_sym: BTreeMap<SymbolId, (StartOffsetExpr, Span)> = BTreeMap::new();

    for p in &unit.params.items {
        if let Some(sym) = param_symbol(p) {
            if let Some(init) = &p.initializer
                && let Some((expr, _)) = parse_start_offset_expr(init, cursor_slot, semantic)
            {
                start_by_sym.insert(sym, (expr, p.span));
            } else if let BindingPattern::AssignmentPattern(ap) = &p.pattern
                && let Some((expr, _)) = parse_start_offset_expr(&ap.right, cursor_slot, semantic)
            {
                start_by_sym.insert(sym, (expr, p.span));
            }
        }
    }

    for stmt in &fb.statements {
        if let Statement::VariableDeclaration(decl) = stmt {
            for d in &decl.declarations {
                if let Some(id) = d.id.get_binding_identifier()
                    && let Some(sym) = id.symbol_id.get()
                    && let Some(init) = &d.init
                    && let Some((expr, _)) = parse_start_offset_expr(init, cursor_slot, semantic)
                {
                    start_by_sym.insert(sym, (expr, d.span));
                }
            }
        }
        if let Statement::ForStatement(for_stmt) = stmt {
            // Check inline `for (let i = <expr>; i < queue.length; i++)` initializer too.
            let mut local_start: Option<(SymbolId, StartOffsetExpr, Span)> = None;
            if let Some(ForStatementInit::VariableDeclaration(decl)) = &for_stmt.init
                && let Some(d) = decl.declarations.first()
                && let Some(id) = d.id.get_binding_identifier()
                && let Some(sym) = id.symbol_id.get()
                && let Some(init) = &d.init
                && let Some((expr, _)) = parse_start_offset_expr(init, cursor_slot, semantic)
            {
                local_start = Some((sym, expr, d.span));
            }

            let Some(test) = &for_stmt.test else { continue };
            let Some(idx_sym) = match_sym_lt_queue_length(test, queue_slot, semantic) else {
                continue;
            };

            let (start, start_span) = if let Some((sym, expr, span)) = local_start
                && sym == idx_sym
            {
                (expr, span)
            } else if let Some((expr, span)) = start_by_sym.get(&idx_sym).copied() {
                (expr, span)
            } else {
                continue;
            };

            // Verify body splices `queue.splice(idx_sym, 1)` and invokes the extracted callback.
            if body_splices_and_invokes_job(&for_stmt.body, queue_slot, idx_sym, semantic) {
                return Some(PreDrainAnalysis { start, start_span });
            }
        }
    }

    None
}

fn body_splices_and_invokes_job<'a>(stmt: &'a Statement<'a>, queue_slot: &StateSlot, idx_sym: SymbolId, semantic: &Semantic<'a>) -> bool {
    let mut has_splice_one = false;
    let mut has_job_call = false;
    let mut job_sym: Option<SymbolId> = None;
    scan_pre_drain_stmts(stmt_as_slice(stmt), queue_slot, idx_sym, semantic, &mut job_sym, &mut has_splice_one, &mut has_job_call);
    has_splice_one && has_job_call
}

fn scan_pre_drain_stmts<'a>(
    stmts: &'a [Statement<'a>],
    queue_slot: &StateSlot,
    idx_sym: SymbolId,
    semantic: &Semantic<'a>,
    job_sym: &mut Option<SymbolId>,
    has_splice_one: &mut bool,
    has_job_call: &mut bool,
) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(decl) => {
                for d in &decl.declarations {
                    if let Some(id) = d.id.get_binding_identifier()
                        && let Some(sym) = id.symbol_id.get()
                        && let Some(init) = &d.init
                        && is_queue_index_expr(init, queue_slot, idx_sym, semantic)
                    {
                        *job_sym = Some(sym);
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::CallExpression(call) = unwrap_expr(&es.expression) {
                    if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                        && m.property.name == "splice"
                        && expr_to_slot(semantic, &m.object).as_ref() == Some(queue_slot)
                        && call.arguments.len() >= 2
                        && call.arguments.first().and_then(|a| a.as_expression()).is_some_and(|e| expr_is_symbol(e, idx_sym, semantic))
                        && call.arguments.get(1).and_then(|a| a.as_expression()).is_some_and(|e| eval_int_lit(e) == Some(1))
                    {
                        *has_splice_one = true;
                    }
                    if let Some(js) = *job_sym
                        && (expr_is_symbol(&call.callee, js, semantic)
                            || call.arguments.iter().any(|a| a.as_expression().is_some_and(|e| expr_is_symbol(e, js, semantic))))
                    {
                        *has_job_call = true;
                    }
                }
            }
            Statement::BlockStatement(b) => {
                scan_pre_drain_stmts(&b.body, queue_slot, idx_sym, semantic, job_sym, has_splice_one, has_job_call);
            }
            Statement::IfStatement(i) => {
                scan_pre_drain_stmts(stmt_as_slice(&i.consequent), queue_slot, idx_sym, semantic, job_sym, has_splice_one, has_job_call);
                if let Some(alt) = &i.alternate {
                    scan_pre_drain_stmts(stmt_as_slice(alt), queue_slot, idx_sym, semantic, job_sym, has_splice_one, has_job_call);
                }
            }
            Statement::TryStatement(t) => {
                scan_pre_drain_stmts(&t.block.body, queue_slot, idx_sym, semantic, job_sym, has_splice_one, has_job_call);
            }
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// Shadowed Array & Patched Queue Method Checks
// ---------------------------------------------------------------------------

fn find_shadowed_array_in_stmts(stmts: &[Statement<'_>]) -> Option<Span> {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(decl) => {
                for d in &decl.declarations {
                    if let Some(id) = d.id.get_binding_identifier()
                        && id.name == "Array"
                    {
                        return Some(d.span);
                    }
                }
            }
            Statement::FunctionDeclaration(f) => {
                if f.id.as_ref().is_some_and(|id| id.name == "Array") {
                    return Some(f.span);
                }
            }
            Statement::ClassDeclaration(c) => {
                if c.id.as_ref().is_some_and(|id| id.name == "Array") {
                    return Some(c.span);
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Some(span) = find_array_proto_patch_in_expr(&es.expression) {
                    return Some(span);
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(span) = find_shadowed_array_in_stmts(&b.body) {
                    return Some(span);
                }
            }
            _ => {}
        }
    }
    None
}

fn find_array_proto_patch_in_expr(expr: &Expression<'_>) -> Option<Span> {
    match unwrap_expr(expr) {
        Expression::AssignmentExpression(a) => {
            if let AssignmentTarget::StaticMemberExpression(m) = &a.left
                && let Expression::StaticMemberExpression(proto) = unwrap_expr(&m.object)
                && proto.property.name == "prototype"
                && matches!(unwrap_expr(&proto.object), Expression::Identifier(id) if id.name == "Array")
            {
                return Some(a.span);
            }
            None
        }
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && m.property.name == "defineProperty"
                && matches!(unwrap_expr(&m.object), Expression::Identifier(id) if id.name == "Object")
                && let Some(arg0) = call.arguments.first().and_then(|a| a.as_expression())
                && let Expression::StaticMemberExpression(proto) = unwrap_expr(arg0)
                && proto.property.name == "prototype"
                && matches!(unwrap_expr(&proto.object), Expression::Identifier(id) if id.name == "Array")
            {
                return Some(call.span);
            }
            None
        }
        _ => None,
    }
}

fn find_queue_method_patch<'a>(queue_slot: &StateSlot, units: &[CallableUnit<'a>], semantic: &Semantic<'a>) -> Option<Span> {
    for unit in units {
        if let CallableBody::Block(fb) = unit.body
            && let Some(span) = find_queue_method_patch_in_stmts(&fb.statements, queue_slot, semantic)
        {
            return Some(span);
        }
    }
    None
}

fn find_queue_method_patch_in_stmts<'a>(stmts: &'a [Statement<'a>], queue_slot: &StateSlot, semantic: &Semantic<'a>) -> Option<Span> {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                if let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
                    && let AssignmentTarget::StaticMemberExpression(m) = &a.left
                    && matches!(m.property.name.as_str(), "splice" | "push" | "sort")
                    && expr_to_slot(semantic, &m.object).as_ref() == Some(queue_slot)
                {
                    return Some(a.span);
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(span) = find_queue_method_patch_in_stmts(&b.body, queue_slot, semantic) {
                    return Some(span);
                }
            }
            Statement::IfStatement(i) => {
                if let Some(span) = find_queue_method_patch_in_stmts(stmt_as_slice(&i.consequent), queue_slot, semantic) {
                    return Some(span);
                }
                if let Some(alt) = &i.alternate
                    && let Some(span) = find_queue_method_patch_in_stmts(stmt_as_slice(alt), queue_slot, semantic)
                {
                    return Some(span);
                }
            }
            _ => {}
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Low-Level AST Helpers
// ---------------------------------------------------------------------------

fn parse_start_offset_expr(
    expr: &Expression<'_>,
    cursor_slot: &StateSlot,
    semantic: &Semantic<'_>,
) -> Option<(StartOffsetExpr, Option<StateSlot>)> {
    match unwrap_expr(expr) {
        Expression::ConditionalExpression(c) => {
            let (flag, negated) = extract_flag_test(&c.test, semantic)?;
            let (active_branch, idle_branch) = if negated { (&c.alternate, &c.consequent) } else { (&c.consequent, &c.alternate) };
            let active_offset = parse_cursor_offset(active_branch, cursor_slot, semantic)?;
            let idle_const = eval_int_lit(idle_branch)?;
            Some((StartOffsetExpr::GuardedCursorPlus { active_offset, idle_const }, Some(flag)))
        }
        other => {
            if let Some(offset) = parse_cursor_offset(other, cursor_slot, semantic) {
                return Some((StartOffsetExpr::CursorPlus { offset }, None));
            }
            eval_int_lit(other).map(|c| (StartOffsetExpr::Constant(c), None))
        }
    }
}

fn parse_cursor_offset(expr: &Expression<'_>, cursor_slot: &StateSlot, semantic: &Semantic<'_>) -> Option<i32> {
    if expr_to_slot(semantic, expr).as_ref() == Some(cursor_slot) {
        return Some(0);
    }
    if let Expression::BinaryExpression(b) = unwrap_expr(expr) {
        match b.operator {
            BinaryOperator::Addition => {
                if expr_to_slot(semantic, &b.left).as_ref() == Some(cursor_slot) {
                    return eval_int_lit(&b.right);
                }
                if expr_to_slot(semantic, &b.right).as_ref() == Some(cursor_slot) {
                    return eval_int_lit(&b.left);
                }
            }
            BinaryOperator::Subtraction if expr_to_slot(semantic, &b.left).as_ref() == Some(cursor_slot) => {
                return eval_int_lit(&b.right).map(i32::saturating_neg);
            }
            _ => {}
        }
    }
    None
}

fn extract_flag_test(expr: &Expression<'_>, semantic: &Semantic<'_>) -> Option<(StateSlot, bool)> {
    match unwrap_expr(expr) {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => expr_to_slot(semantic, &u.argument).map(|s| (s, true)),
        other => expr_to_slot(semantic, other).map(|s| (s, false)),
    }
}

fn extract_single_start_assign<'a>(
    stmt: &'a Statement<'a>,
    cursor_slot: &StateSlot,
    semantic: &Semantic<'a>,
) -> Option<(SymbolId, StartOffsetExpr, Span)> {
    let slice = stmt_as_slice(stmt);
    if slice.len() != 1 {
        return None;
    }
    if let Statement::ExpressionStatement(es) = &slice[0]
        && let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
        && a.operator == AssignmentOperator::Assign
        && let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left
        && let Some(sym) = ref_symbol(semantic, id)
        && let Some((StartOffsetExpr::CursorPlus { offset }, _)) = parse_start_offset_expr(&a.right, cursor_slot, semantic)
    {
        return Some((sym, StartOffsetExpr::CursorPlus { offset }, a.span));
    }
    None
}

fn match_cursor_lt_queue_length(expr: &Expression<'_>, cursor_slot: &StateSlot, semantic: &Semantic<'_>) -> Option<StateSlot> {
    let Expression::BinaryExpression(b) = unwrap_expr(expr) else { return None };
    match b.operator {
        BinaryOperator::LessThan => {
            if expr_to_slot(semantic, &b.left).as_ref() == Some(cursor_slot) {
                slot_from_length_expr(&b.right, semantic)
            } else {
                None
            }
        }
        BinaryOperator::GreaterThan => {
            if expr_to_slot(semantic, &b.right).as_ref() == Some(cursor_slot) {
                slot_from_length_expr(&b.left, semantic)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn match_sym_lt_queue_length(expr: &Expression<'_>, queue_slot: &StateSlot, semantic: &Semantic<'_>) -> Option<SymbolId> {
    let Expression::BinaryExpression(b) = unwrap_expr(expr) else { return None };
    match b.operator {
        BinaryOperator::LessThan => {
            if is_slot_length_expr(&b.right, queue_slot, semantic)
                && let Expression::Identifier(id) = unwrap_expr(&b.left)
            {
                return ref_symbol(semantic, id);
            }
            None
        }
        BinaryOperator::GreaterThan => {
            if is_slot_length_expr(&b.left, queue_slot, semantic)
                && let Expression::Identifier(id) = unwrap_expr(&b.right)
            {
                return ref_symbol(semantic, id);
            }
            None
        }
        _ => None,
    }
}

fn match_lt_symbols(expr: &Expression<'_>, semantic: &Semantic<'_>) -> Option<(SymbolId, SymbolId)> {
    let Expression::BinaryExpression(b) = unwrap_expr(expr) else { return None };
    match b.operator {
        BinaryOperator::LessThan => {
            let Expression::Identifier(l) = unwrap_expr(&b.left) else { return None };
            let Expression::Identifier(r) = unwrap_expr(&b.right) else { return None };
            Some((ref_symbol(semantic, l)?, ref_symbol(semantic, r)?))
        }
        BinaryOperator::GreaterThan => {
            let Expression::Identifier(l) = unwrap_expr(&b.left) else { return None };
            let Expression::Identifier(r) = unwrap_expr(&b.right) else { return None };
            Some((ref_symbol(semantic, r)?, ref_symbol(semantic, l)?))
        }
        _ => None,
    }
}

fn is_midpoint_expr(expr: &Expression<'_>, lo_sym: SymbolId, hi_sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b)
            if matches!(b.operator, BinaryOperator::ShiftRightZeroFill | BinaryOperator::ShiftRight)
                && eval_int_lit(&b.right) == Some(1) =>
        {
            is_sum_of_symbols(&b.left, lo_sym, hi_sym, semantic)
        }
        Expression::CallExpression(call)
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && m.property.name == "floor"
                && matches!(unwrap_expr(&m.object), Expression::Identifier(id) if id.name == "Math")
                && let Some(arg0) = call.arguments.first().and_then(|a| a.as_expression())
                && let Expression::BinaryExpression(div) = unwrap_expr(arg0)
                && div.operator == BinaryOperator::Division
                && eval_int_lit(&div.right) == Some(2) =>
        {
            is_sum_of_symbols(&div.left, lo_sym, hi_sym, semantic)
        }
        _ => false,
    }
}

fn is_sum_of_symbols(expr: &Expression<'_>, a: SymbolId, b: SymbolId, semantic: &Semantic<'_>) -> bool {
    if let Expression::BinaryExpression(bin) = unwrap_expr(expr)
        && bin.operator == BinaryOperator::Addition
    {
        return (expr_is_symbol(&bin.left, a, semantic) && expr_is_symbol(&bin.right, b, semantic))
            || (expr_is_symbol(&bin.left, b, semantic) && expr_is_symbol(&bin.right, a, semantic));
    }
    false
}

fn is_queue_index_expr(expr: &Expression<'_>, queue_slot: &StateSlot, idx_sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    if let Expression::ComputedMemberExpression(m) = unwrap_expr(expr) {
        return expr_to_slot(semantic, &m.object).as_ref() == Some(queue_slot) && expr_is_symbol(&m.expression, idx_sym, semantic);
    }
    false
}

fn is_slot_increment(expr: &Expression<'_>, slot: &StateSlot, semantic: &Semantic<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::UpdateExpression(u) if u.operator == UpdateOperator::Increment => {
            simple_target_to_slot(semantic, &u.argument).as_ref() == Some(slot)
        }
        Expression::AssignmentExpression(a) if a.operator == AssignmentOperator::Addition => {
            target_to_slot(semantic, &a.left).as_ref() == Some(slot) && eval_int_lit(&a.right) == Some(1)
        }
        _ => false,
    }
}

fn stmt_reads_indexed_slot(stmt: &Statement<'_>, queue_slot: &StateSlot, cursor_slot: &StateSlot, semantic: &Semantic<'_>) -> bool {
    match stmt {
        Statement::BlockStatement(b) => b.body.iter().any(|s| stmt_reads_indexed_slot(s, queue_slot, cursor_slot, semantic)),
        Statement::VariableDeclaration(decl) => {
            decl.declarations.iter().any(|d| d.init.as_ref().is_some_and(|e| expr_reads_indexed_slot(e, queue_slot, cursor_slot, semantic)))
        }
        Statement::ExpressionStatement(es) => expr_reads_indexed_slot(&es.expression, queue_slot, cursor_slot, semantic),
        Statement::IfStatement(i) => {
            expr_reads_indexed_slot(&i.test, queue_slot, cursor_slot, semantic)
                || stmt_reads_indexed_slot(&i.consequent, queue_slot, cursor_slot, semantic)
                || i.alternate.as_ref().is_some_and(|a| stmt_reads_indexed_slot(a, queue_slot, cursor_slot, semantic))
        }
        Statement::TryStatement(t) => t.block.body.iter().any(|s| stmt_reads_indexed_slot(s, queue_slot, cursor_slot, semantic)),
        _ => false,
    }
}

fn expr_reads_indexed_slot(expr: &Expression<'_>, queue_slot: &StateSlot, cursor_slot: &StateSlot, semantic: &Semantic<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::ComputedMemberExpression(m) => {
            (expr_to_slot(semantic, &m.object).as_ref() == Some(queue_slot)
                && expr_to_slot(semantic, &m.expression).as_ref() == Some(cursor_slot))
                || expr_reads_indexed_slot(&m.object, queue_slot, cursor_slot, semantic)
                || expr_reads_indexed_slot(&m.expression, queue_slot, cursor_slot, semantic)
        }
        Expression::CallExpression(c) => {
            expr_reads_indexed_slot(&c.callee, queue_slot, cursor_slot, semantic)
                || c.arguments
                    .iter()
                    .any(|a| a.as_expression().is_some_and(|e| expr_reads_indexed_slot(e, queue_slot, cursor_slot, semantic)))
        }
        Expression::AssignmentExpression(a) => expr_reads_indexed_slot(&a.right, queue_slot, cursor_slot, semantic),
        Expression::LogicalExpression(l) => {
            expr_reads_indexed_slot(&l.left, queue_slot, cursor_slot, semantic)
                || expr_reads_indexed_slot(&l.right, queue_slot, cursor_slot, semantic)
        }
        Expression::BinaryExpression(b) => {
            expr_reads_indexed_slot(&b.left, queue_slot, cursor_slot, semantic)
                || expr_reads_indexed_slot(&b.right, queue_slot, cursor_slot, semantic)
        }
        _ => false,
    }
}

fn collect_bool_true_writes(stmt: &Statement<'_>, semantic: &Semantic<'_>, out: &mut BTreeSet<StateSlot>) {
    if let Statement::ExpressionStatement(es) = stmt
        && let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
        && a.operator == AssignmentOperator::Assign
        && matches!(unwrap_expr(&a.right), Expression::BooleanLiteral(b) if b.value)
        && let Some(slot) = target_to_slot(semantic, &a.left)
    {
        out.insert(slot);
    }
}

fn stmt_assigns_sym(stmt: &Statement<'_>, target: SymbolId, rhs: SymbolId, semantic: &Semantic<'_>) -> bool {
    let slice = stmt_as_slice(stmt);
    slice.iter().any(|s| {
        if let Statement::ExpressionStatement(es) = s
            && let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
            && a.operator == AssignmentOperator::Assign
            && let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left
            && ref_symbol(semantic, id) == Some(target)
        {
            return expr_is_symbol(&a.right, rhs, semantic);
        }
        false
    })
}

fn stmt_assigns_sym_plus_one(stmt: &Statement<'_>, target: SymbolId, rhs: SymbolId, semantic: &Semantic<'_>) -> bool {
    let slice = stmt_as_slice(stmt);
    slice.iter().any(|s| {
        if let Statement::ExpressionStatement(es) = s
            && let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
            && a.operator == AssignmentOperator::Assign
            && let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left
            && ref_symbol(semantic, id) == Some(target)
            && let Expression::BinaryExpression(bin) = unwrap_expr(&a.right)
            && bin.operator == BinaryOperator::Addition
        {
            return (expr_is_symbol(&bin.left, rhs, semantic) && eval_int_lit(&bin.right) == Some(1))
                || (expr_is_symbol(&bin.right, rhs, semantic) && eval_int_lit(&bin.left) == Some(1));
        }
        false
    })
}

fn is_async_deferral_call(call: &CallExpression<'_>) -> bool {
    match unwrap_expr(&call.callee) {
        Expression::Identifier(id) => matches!(id.name.as_str(), "queueMicrotask" | "setTimeout" | "setImmediate"),
        Expression::StaticMemberExpression(m) => {
            if m.property.name == "then" {
                return true;
            }
            if m.property.name == "nextTick" && matches!(unwrap_expr(&m.object), Expression::Identifier(id) if id.name == "process") {
                return true;
            }
            false
        }
        _ => false,
    }
}

fn expr_checks_queue_nonempty(expr: &Expression<'_>, queue_slot: &StateSlot, semantic: &Semantic<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::LogicalExpression(l) => {
            expr_checks_queue_nonempty(&l.left, queue_slot, semantic) || expr_checks_queue_nonempty(&l.right, queue_slot, semantic)
        }
        Expression::BinaryExpression(b) => {
            (is_slot_length_expr(&b.left, queue_slot, semantic) && eval_int_lit(&b.right) == Some(0))
                || (is_slot_length_expr(&b.right, queue_slot, semantic) && eval_int_lit(&b.left) == Some(0))
        }
        other => is_slot_length_expr(other, queue_slot, semantic),
    }
}

fn stmt_calls_method(stmt: &Statement<'_>, target: &MethodKey, is_class: bool, semantic: &Semantic<'_>) -> bool {
    for s in stmt_as_slice(stmt) {
        match s {
            Statement::ExpressionStatement(es) => {
                if let Expression::CallExpression(call) = unwrap_expr(&es.expression)
                    && call_to_method_key(call, is_class, semantic).as_ref() == Some(target)
                {
                    return true;
                }
            }
            Statement::BlockStatement(b) if b.body.iter().any(|inner| stmt_calls_method(inner, target, is_class, semantic)) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn stmt_invokes_any_callable(stmt: &Statement<'_>) -> bool {
    for s in stmt_as_slice(stmt) {
        match s {
            Statement::ExpressionStatement(es) => {
                if matches!(unwrap_expr(&es.expression), Expression::CallExpression(_)) {
                    return true;
                }
            }
            Statement::IfStatement(i) => {
                if stmt_invokes_any_callable(&i.consequent) || i.alternate.as_ref().is_some_and(stmt_invokes_any_callable) {
                    return true;
                }
            }
            Statement::BlockStatement(b) if b.body.iter().any(stmt_invokes_any_callable) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn is_queue_length_target(target: &AssignmentTarget<'_>, queue_slot: &StateSlot, semantic: &Semantic<'_>) -> bool {
    match target {
        AssignmentTarget::StaticMemberExpression(m) => {
            m.property.name == "length" && expr_to_slot(semantic, &m.object).as_ref() == Some(queue_slot)
        }
        AssignmentTarget::TSAsExpression(t) => expr_is_slot_length(&t.expression, queue_slot, semantic),
        AssignmentTarget::TSNonNullExpression(t) => expr_is_slot_length(&t.expression, queue_slot, semantic),
        _ => false,
    }
}

fn expr_is_slot_length(expr: &Expression<'_>, queue_slot: &StateSlot, semantic: &Semantic<'_>) -> bool {
    is_slot_length_expr(expr, queue_slot, semantic)
}

fn is_queue_index_zero_target(target: &AssignmentTarget<'_>, queue_slot: &StateSlot, semantic: &Semantic<'_>) -> bool {
    if let AssignmentTarget::ComputedMemberExpression(m) = target {
        return expr_to_slot(semantic, &m.object).as_ref() == Some(queue_slot) && eval_int_lit(&m.expression) == Some(0);
    }
    false
}

fn is_slot_length_expr(expr: &Expression<'_>, slot: &StateSlot, semantic: &Semantic<'_>) -> bool {
    slot_from_length_expr(expr, semantic).as_ref() == Some(slot)
}

fn slot_from_length_expr(expr: &Expression<'_>, semantic: &Semantic<'_>) -> Option<StateSlot> {
    if let Expression::StaticMemberExpression(m) = unwrap_expr(expr)
        && m.property.name == "length"
    {
        return expr_to_slot(semantic, &m.object);
    }
    None
}

fn expr_references_slot(expr: &Expression<'_>, slot: &StateSlot, semantic: &Semantic<'_>) -> bool {
    if expr_to_slot(semantic, expr).as_ref() == Some(slot) {
        return true;
    }
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(m) => expr_references_slot(&m.object, slot, semantic),
        Expression::ComputedMemberExpression(m) => {
            expr_references_slot(&m.object, slot, semantic) || expr_references_slot(&m.expression, slot, semantic)
        }
        Expression::BinaryExpression(b) => expr_references_slot(&b.left, slot, semantic) || expr_references_slot(&b.right, slot, semantic),
        Expression::LogicalExpression(l) => expr_references_slot(&l.left, slot, semantic) || expr_references_slot(&l.right, slot, semantic),
        _ => false,
    }
}

fn call_to_method_key(call: &CallExpression<'_>, is_class: bool, semantic: &Semantic<'_>) -> Option<MethodKey> {
    match unwrap_expr(&call.callee) {
        Expression::Identifier(id) => ref_symbol(semantic, id).map(MethodKey::Local),
        Expression::StaticMemberExpression(m) if is_class && matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some(MethodKey::Field(m.property.name.to_string()))
        }
        Expression::PrivateFieldExpression(m) if is_class && matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some(MethodKey::Field(format!("#{}", m.field.name)))
        }
        _ => None,
    }
}

fn direct_callee_name(call: &CallExpression<'_>) -> Option<String> {
    match unwrap_expr(&call.callee) {
        Expression::Identifier(id) => Some(id.name.to_string()),
        Expression::StaticMemberExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some(format!("this.{}", m.property.name))
        }
        _ => None,
    }
}

fn param_symbol(param: &FormalParameter<'_>) -> Option<SymbolId> {
    binding_symbol(&param.pattern)
}

fn binding_symbol(pat: &BindingPattern<'_>) -> Option<SymbolId> {
    match pat {
        BindingPattern::BindingIdentifier(id) => id.symbol_id.get(),
        BindingPattern::AssignmentPattern(ap) => binding_symbol(&ap.left),
        _ => None,
    }
}

fn stmt_as_slice<'a>(stmt: &'a Statement<'a>) -> &'a [Statement<'a>] {
    match stmt {
        Statement::BlockStatement(b) => &b.body,
        other => std::slice::from_ref(other),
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
        AssignmentTarget::TSSatisfiesExpression(t) => expr_to_slot(semantic, &t.expression),
        AssignmentTarget::TSTypeAssertion(t) => expr_to_slot(semantic, &t.expression),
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
        SimpleAssignmentTarget::TSAsExpression(t) => expr_to_slot(semantic, &t.expression),
        SimpleAssignmentTarget::TSNonNullExpression(t) => expr_to_slot(semantic, &t.expression),
        SimpleAssignmentTarget::TSSatisfiesExpression(t) => expr_to_slot(semantic, &t.expression),
        SimpleAssignmentTarget::TSTypeAssertion(t) => expr_to_slot(semantic, &t.expression),
        _ => None,
    }
}

fn this_field_from_target(target: &AssignmentTarget<'_>) -> Option<String> {
    match target {
        AssignmentTarget::StaticMemberExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some(m.property.name.to_string())
        }
        AssignmentTarget::PrivateFieldExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some(format!("#{}", m.field.name))
        }
        _ => None,
    }
}

fn expr_is_symbol(expr: &Expression<'_>, sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    matches!(unwrap_expr(expr), Expression::Identifier(id) if ref_symbol(semantic, id) == Some(sym))
}

fn ref_symbol(semantic: &Semantic<'_>, id: &oxc_ast::ast::IdentifierReference<'_>) -> Option<SymbolId> {
    id.reference_id.get().and_then(|rid| semantic.scoping().get_reference(rid).symbol_id())
}

fn eval_int_lit(expr: &Expression<'_>) -> Option<i32> {
    match unwrap_expr(expr) {
        Expression::NumericLiteral(n) => {
            let v = n.value;
            if v.is_finite() && v.fract() == 0.0 && v >= f64::from(i32::MIN) && v <= f64::from(i32::MAX) { Some(v as i32) } else { None }
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation => {
            eval_int_lit(&u.argument).and_then(i32::checked_neg)
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryPlus => eval_int_lit(&u.argument),
        _ => None,
    }
}

fn unwrap_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(t) => expr = &t.expression,
            Expression::TSNonNullExpression(t) => expr = &t.expression,
            Expression::TSSatisfiesExpression(t) => expr = &t.expression,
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

fn file_stem_name(path: &str) -> String {
    let base = path.rsplit('/').next().unwrap_or(path);
    base.split('.').next().unwrap_or("module").to_string()
}

fn make_site(ctx: &FileContext<'_>, span: Span, label: String) -> CursorSkipSite {
    let resolved = ctx.lines.span(span.start, span.end);
    let excerpt = snippet_at(ctx.text, span);
    CursorSkipSite { path: ctx.path.to_string(), line: resolved.line, column: resolved.column, label, excerpt }
}

fn snippet_at(text: &str, span: Span) -> String {
    let start = (span.start as usize).min(text.len());
    let end = (span.end as usize).min(text.len()).max(start);
    let slice = text.get(start..end).unwrap_or("");
    let compact = slice.split_whitespace().collect::<Vec<_>>().join(" ");
    let mut chars = compact.chars();
    let prefix: String = chars.by_ref().take(120).collect();
    if chars.next().is_some() { format!("{prefix}…") } else { prefix }
}

fn fnv1a_digest(text: &str) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in text.as_bytes() {
        hash ^= u64::from(b);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    format!("{hash:016x}")
}
