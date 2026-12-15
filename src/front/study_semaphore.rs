//! Front-end Oxc AST + resolved-binding extractor for `fragmented-permit-deadlock`.
//!
//! Structurally extracts partitioned/multi-waiter permit pools using Oxc AST and resolved
//! `SymbolId` bindings (zero hardcoded repo, file, or identifier names):
//! - pool capacity/available/pending/waiting slots and partition map (`Map` / `MutableHashMap`),
//! - admission/fast-path reservation and waiter construction/enqueue,
//! - round-robin iterator rotation vs FIFO head selection,
//! - unit-by-unit (`-= 1`) vs bulk `Math.min(need, pending)` / `Math.min(pending, need)` grants,
//! - partial-owner preservation across split/re-entrant releases and cleanup clearing,
//! - zero-residual resume guard and scoped release edge,
//! - soundness blockers (`Unknown`) for external wake sources, fractional/non-integer grants,
//!   suspended/async releases, dynamic capacity resizing, or unresolved queue ordering.
//!
//! All Oxc AST/semantic inspection stays strictly inside `src/front/`; `src/study/semaphore.rs`
//! consumes only the parser-free IR types below.

use crate::front::local::LineIndex;
use crate::model::{FileKind, Program, RepoPath};
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, Class, ClassElement,
    Declaration, ExportDefaultDeclarationKind, Expression, Function, FunctionBody, ImportDeclarationSpecifier, LogicalOperator,
    MethodDefinitionKind, ObjectPropertyKind, PropertyKey, SimpleAssignmentTarget, Statement, UnaryOperator, UpdateOperator,
    VariableDeclaration, WhileStatement,
};
use oxc_parser::Parser;
use oxc_semantic::{Semantic, SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];
const MAX_CANDIDATE_FILES: usize = 64;

// ---------------------------------------------------------------------------
// Public Parser-Free IR (consumed by `src/study/semaphore.rs`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SemaphoreSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GrantMode {
    /// Decrements waiter residual and pending permits by 1 per loop step.
    UnitByUnit,
    /// Grants `Math.min(need, pending)` (in either operand order or equivalent ternary) per step.
    BulkMin,
}

impl GrantMode {
    pub const fn label(self) -> &'static str {
        match self {
            Self::UnitByUnit => "unit-by-unit (-= 1)",
            Self::BulkMin => "bulk Math.min(need, pending)",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PartialRetention {
    /// Remembers an unfinished partially-granted waiter across loop steps and split releases,
    /// clearing the slot on completion/cleanup.
    Sticky,
    /// Discards or lacks a partial-owner pointer, rotating to another partition on the next grant.
    Discarded,
}

impl PartialRetention {
    pub const fn label(self) -> &'static str {
        match self {
            Self::Sticky => "sticky partial owner",
            Self::Discarded => "discarded partial owner",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RotationMode {
    /// Advances a partition iterator/cursor on each waiter selection (wrapping around).
    RoundRobin,
    /// Always serves the first waiting entry in queue order without rotating past unfinished waiters.
    FifoHead,
}

impl RotationMode {
    pub const fn label(self) -> &'static str {
        match self {
            Self::RoundRobin => "round-robin partition iterator",
            Self::FifoHead => "FIFO head queue",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum QueueOrder {
    /// Proven deterministic insertion-ordered map/set/array or wrapper delegating `[Symbol.iterator]` to `Map`.
    InsertionOrder { backing: String },
    /// Container iteration order could not be proved deterministic insertion order.
    Unresolved { reason: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SemaphorePoolIr {
    pub path: String,
    pub pool_name: String,
    pub source_digests: Vec<(String, String)>,
    pub grant_mode: GrantMode,
    pub partial_retention: PartialRetention,
    pub rotation_mode: RotationMode,
    pub queue_order: QueueOrder,
    pub has_reentrancy_guard: bool,
    pub has_zero_resume_guard: bool,
    pub has_cleanup_delete: bool,
    pub cleanup_clears_partial: bool,
    pub has_scoped_release: bool,
    pub has_admission_check: bool,
    pub sites: Vec<SemaphoreSite>,
    pub unknown_reasons: Vec<String>,
}

#[derive(Debug, Clone, Default)]
pub struct SemaphoreProgramIr {
    pub pools: Vec<SemaphorePoolIr>,
}

// ---------------------------------------------------------------------------
// Internal Slot & Backing-Map Representation
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum StateSlot {
    Local(SymbolId),
    Field(String),
}

#[derive(Debug, Clone)]
struct BackingMapDelegation {
    path: String,
    source_digest: String,
    backing_field: String,
    site: SemaphoreSite,
}

#[derive(Debug, Clone)]
struct AllocatorLoopAnalysis {
    loop_span: Span,
    grant_span: Span,
    resume_guard_span: Option<Span>,
    partial_slot: Option<StateSlot>,
    partial_span: Option<Span>,
    map_slot: StateSlot,
    iter_slot: Option<StateSlot>,
    pending_slot: StateSlot,
    waiting_slot: Option<StateSlot>,
    unit_candidate_slots: Vec<StateSlot>,
    need_prop: String,
    resume_prop: String,
    grant_mode: GrantMode,
    partial_retention: PartialRetention,
    rotation_mode: RotationMode,
    loop_clears_partial: bool,
    has_zero_resume_guard: bool,
    unknown_reasons: Vec<String>,
}

#[derive(Debug, Clone)]
enum GrantExprKind {
    Unit,
    BulkMin { pending: StateSlot },
    Fractional(String),
    Other,
}

// ---------------------------------------------------------------------------
// Public Entry Point
// ---------------------------------------------------------------------------

pub fn extract_program(program: &Program) -> SemaphoreProgramIr {
    let mut out = SemaphoreProgramIr::default();

    let prod_files: Vec<(RepoPath, &str)> = program
        .snapshot
        .texts()
        .filter(|(path, _)| is_candidate_source_path(program, path))
        .map(|(path, text)| (path.clone(), text.as_ref()))
        .collect();

    // Pass 1: collect verified `[Symbol.iterator]` -> `Map` delegations across the program.
    let mut backing_maps: BTreeMap<String, BackingMapDelegation> = BTreeMap::new();
    for (path, text) in &prod_files {
        if !text.contains("Symbol.iterator") {
            continue;
        }
        if let Some(info) = extract_backing_map_delegation(path.as_str(), text) {
            backing_maps.insert(path.as_str().to_string(), info);
        }
    }

    // Pass 2: fast spelling-independent pre-filter for files with a permit allocation loop.
    let mut parsed_count = 0usize;
    for (path, text) in &prod_files {
        if parsed_count >= MAX_CANDIDATE_FILES {
            break;
        }
        if !might_contain_permit_pool(text) {
            continue;
        }
        parsed_count += 1;
        extract_file(program, path, text, &backing_maps, &mut out.pools);
    }

    out.pools.sort_by(|a, b| a.path.cmp(&b.path).then_with(|| a.pool_name.cmp(&b.pool_name)));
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

fn might_contain_permit_pool(text: &str) -> bool {
    let has_loop = text.contains("while");
    let has_dec = text.contains("-=") || text.contains("--");
    let has_iter_or_collection = text.contains(".next(")
        || text.contains("Symbol.iterator")
        || text.contains("new Map")
        || text.contains("new Set")
        || text.contains(".values(")
        || text.contains(".entries(")
        || text.contains(".shift(");
    has_loop && has_dec && has_iter_or_collection
}

// ---------------------------------------------------------------------------
// Utility Helpers
// ---------------------------------------------------------------------------

fn fnv1a_digest(text: &str) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in text.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    format!("fnv1a:{hash:016x}")
}

fn make_site(path: &str, text: &str, lines: &LineIndex, span: Span, label: impl Into<String>) -> SemaphoreSite {
    let resolved = lines.span(span.start, span.end);
    let excerpt =
        text.get(span.start as usize..span.end as usize).unwrap_or("").lines().next().unwrap_or("").trim().chars().take(120).collect();
    SemaphoreSite { path: path.to_string(), line: resolved.line, column: resolved.column, label: label.into(), excerpt }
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

fn ref_symbol(semantic: &Semantic<'_>, id: &oxc_ast::ast::IdentifierReference<'_>) -> Option<SymbolId> {
    id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id())
}

fn binding_symbol(pat: &BindingPattern<'_>) -> Option<SymbolId> {
    pat.get_binding_identifier().and_then(|b| b.symbol_id.get())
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

fn is_numeric_one(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::NumericLiteral(n) => (n.value - 1.0).abs() == 0.0 && !n.raw.as_deref().unwrap_or("").contains('.'),
        Expression::BigIntLiteral(b) => b.value == "1",
        _ => false,
    }
}

fn is_numeric_zero(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::NumericLiteral(n) => n.value == 0.0,
        Expression::BigIntLiteral(b) => b.value == "0",
        _ => false,
    }
}

fn is_undefined_or_null(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::NullLiteral(_) => true,
        Expression::Identifier(id) => id.name == "undefined",
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::Void => true,
        _ => false,
    }
}

fn is_fractional_or_non_integer_expr(expr: &Expression<'_>) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::NumericLiteral(n) => {
            if !n.value.is_finite() || n.value.fract() != 0.0 {
                return Some(format!("non-integer numeric literal `{}` in permit grant", n.value));
            }
            None
        }
        Expression::BinaryExpression(b) => {
            if matches!(b.operator, BinaryOperator::Division | BinaryOperator::Remainder) {
                return Some("division or remainder used in permit grant".to_string());
            }
            is_fractional_or_non_integer_expr(&b.left).or_else(|| is_fractional_or_non_integer_expr(&b.right))
        }
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && let Expression::Identifier(obj) = unwrap_expr(&m.object)
                && obj.name == "Math"
            {
                if matches!(m.property.name.as_str(), "floor" | "ceil" | "round" | "trunc" | "random") {
                    return Some(format!("non-exact `Math.{}()` used in permit grant", m.property.name));
                }
                if m.property.name == "min" {
                    for arg in &call.arguments {
                        if let Some(e) = arg.as_expression()
                            && let Some(reason) = is_fractional_or_non_integer_expr(e)
                        {
                            return Some(reason);
                        }
                    }
                    return None;
                }
            }
            Some("opaque function call used to compute permit grant".to_string())
        }
        _ => None,
    }
}

fn is_symbol_iterator_key(key: &PropertyKey<'_>) -> bool {
    let Some(expr) = key.as_expression() else { return false };
    is_symbol_iterator_expr(expr)
}

fn is_symbol_iterator_expr(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(m) => {
            matches!(unwrap_expr(&m.object), Expression::Identifier(id) if id.name == "Symbol") && m.property.name == "iterator"
        }
        _ => false,
    }
}

fn prop_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.to_string()),
        PropertyKey::PrivateIdentifier(id) => Some(format!("#{}", id.name)),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(str::to_string),
        _ => None,
    }
}

fn is_math_random_call(expr: &Expression<'_>) -> bool {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return false };
    let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) else { return false };
    matches!(unwrap_expr(&m.object), Expression::Identifier(id) if id.name == "Math") && m.property.name == "random"
}

fn is_new_map_expr(expr: &Expression<'_>) -> bool {
    matches!(unwrap_expr(expr), Expression::NewExpression(n) if matches!(unwrap_expr(&n.callee), Expression::Identifier(id) if id.name == "Map"))
}

fn is_new_set_expr(expr: &Expression<'_>) -> bool {
    matches!(unwrap_expr(expr), Expression::NewExpression(n) if matches!(unwrap_expr(&n.callee), Expression::Identifier(id) if id.name == "Set"))
}

fn is_array_init_expr(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::ArrayExpression(_) => true,
        Expression::NewExpression(n) => matches!(unwrap_expr(&n.callee), Expression::Identifier(id) if id.name == "Array"),
        _ => false,
    }
}

fn is_async_scheduler_call(call: &CallExpression<'_>) -> bool {
    match unwrap_expr(&call.callee) {
        Expression::Identifier(id) => {
            matches!(id.name.as_str(), "setTimeout" | "setImmediate" | "queueMicrotask" | "setInterval")
        }
        Expression::StaticMemberExpression(m) => {
            if matches!(m.property.name.as_str(), "nextTick" | "setTimeout" | "setImmediate" | "queueMicrotask") {
                return true;
            }
            if m.property.name == "then"
                && let Expression::CallExpression(inner) = unwrap_expr(&m.object)
                && let Expression::StaticMemberExpression(pm) = unwrap_expr(&inner.callee)
                && matches!(unwrap_expr(&pm.object), Expression::Identifier(p) if p.name == "Promise")
                && pm.property.name == "resolve"
            {
                return true;
            }
            false
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Pass 1: Cross-File `[Symbol.iterator]` -> `Map` Delegation Detector
// ---------------------------------------------------------------------------

fn extract_backing_map_delegation(path: &str, text: &str) -> Option<BackingMapDelegation> {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return None;
    }
    let lines = LineIndex::new(text);

    let mut map_fields: BTreeSet<String> = BTreeSet::new();
    let mut iterator_delegations: Vec<(String, Span)> = Vec::new();
    let mut has_random_or_sort = false;

    for stmt in &parsed.program.body {
        collect_backing_map_facts_stmt(stmt, &mut map_fields, &mut iterator_delegations, &mut has_random_or_sort);
    }

    if has_random_or_sort {
        return None;
    }

    for (field, span) in iterator_delegations {
        if map_fields.contains(&field) || text.contains("new Map") {
            return Some(BackingMapDelegation {
                path: path.to_string(),
                source_digest: fnv1a_digest(text),
                backing_field: field.clone(),
                site: make_site(
                    path,
                    text,
                    &lines,
                    span,
                    format!("backing map `[Symbol.iterator]` delegates to `this.{field}` insertion-ordered Map"),
                ),
            });
        }
    }
    None
}

fn collect_backing_map_facts_stmt(
    stmt: &Statement<'_>,
    map_fields: &mut BTreeSet<String>,
    delegations: &mut Vec<(String, Span)>,
    has_random_or_sort: &mut bool,
) {
    match stmt {
        Statement::VariableDeclaration(decl) => {
            for d in &decl.declarations {
                if let Some(init) = &d.init {
                    collect_backing_map_facts_expr(init, map_fields, delegations, has_random_or_sort);
                }
            }
        }
        Statement::ExpressionStatement(e) => {
            if let Expression::AssignmentExpression(a) = unwrap_expr(&e.expression)
                && let AssignmentTarget::ComputedMemberExpression(cm) = &a.left
                && is_symbol_iterator_expr(&cm.expression)
                && let Some(field) = extract_iterator_return_field_expr(&a.right, has_random_or_sort)
            {
                delegations.push((field, a.span));
            }
            collect_backing_map_facts_expr(&e.expression, map_fields, delegations, has_random_or_sort);
        }
        Statement::ClassDeclaration(c) => collect_backing_map_facts_class(c, map_fields, delegations, has_random_or_sort),
        Statement::FunctionDeclaration(f) => {
            if let Some(body) = &f.body {
                for s in &body.statements {
                    collect_backing_map_facts_stmt(s, map_fields, delegations, has_random_or_sort);
                }
            }
        }
        Statement::ExportDeclaration(e) => {
            collect_backing_map_facts_decl(&e.declaration, map_fields, delegations, has_random_or_sort);
        }
        Statement::ExportDefaultDeclaration(e) => match &e.declaration {
            ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                collect_backing_map_facts_class(c, map_fields, delegations, has_random_or_sort);
            }
            ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    for s in &body.statements {
                        collect_backing_map_facts_stmt(s, map_fields, delegations, has_random_or_sort);
                    }
                }
            }
            _ => {
                if let Some(expr) = e.declaration.as_expression() {
                    collect_backing_map_facts_expr(expr, map_fields, delegations, has_random_or_sort);
                }
            }
        },
        Statement::BlockStatement(b) => {
            for s in &b.body {
                collect_backing_map_facts_stmt(s, map_fields, delegations, has_random_or_sort);
            }
        }
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                collect_backing_map_facts_expr(arg, map_fields, delegations, has_random_or_sort);
            }
        }
        Statement::IfStatement(i) => {
            collect_backing_map_facts_stmt(&i.consequent, map_fields, delegations, has_random_or_sort);
            if let Some(alt) = &i.alternate {
                collect_backing_map_facts_stmt(alt, map_fields, delegations, has_random_or_sort);
            }
        }
        _ => {}
    }
}

fn collect_backing_map_facts_decl(
    decl: &Declaration<'_>,
    map_fields: &mut BTreeSet<String>,
    delegations: &mut Vec<(String, Span)>,
    has_random_or_sort: &mut bool,
) {
    match decl {
        Declaration::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(init) = &d.init {
                    collect_backing_map_facts_expr(init, map_fields, delegations, has_random_or_sort);
                }
            }
        }
        Declaration::ClassDeclaration(c) => collect_backing_map_facts_class(c, map_fields, delegations, has_random_or_sort),
        Declaration::FunctionDeclaration(f) => {
            if let Some(body) = &f.body {
                for s in &body.statements {
                    collect_backing_map_facts_stmt(s, map_fields, delegations, has_random_or_sort);
                }
            }
        }
        _ => {}
    }
}

fn collect_backing_map_facts_class(
    class: &Class<'_>,
    map_fields: &mut BTreeSet<String>,
    delegations: &mut Vec<(String, Span)>,
    has_random_or_sort: &mut bool,
) {
    for el in &class.body.body {
        match el {
            ClassElement::PropertyDefinition(p) => {
                if let Some(name) = prop_key_name(&p.key)
                    && p.value.as_ref().is_some_and(is_new_map_expr)
                {
                    map_fields.insert(name);
                }
            }
            ClassElement::MethodDefinition(m) => {
                if is_symbol_iterator_key(&m.key)
                    && let Some(body) = &m.value.body
                    && let Some(field) = extract_iterator_return_field_stmts(&body.statements, has_random_or_sort)
                {
                    delegations.push((field, m.span));
                }
                if let Some(body) = &m.value.body {
                    for s in &body.statements {
                        collect_backing_map_facts_stmt(s, map_fields, delegations, has_random_or_sort);
                    }
                }
            }
            _ => {}
        }
    }
}

fn collect_backing_map_facts_expr(
    expr: &Expression<'_>,
    map_fields: &mut BTreeSet<String>,
    delegations: &mut Vec<(String, Span)>,
    has_random_or_sort: &mut bool,
) {
    match unwrap_expr(expr) {
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                match prop {
                    ObjectPropertyKind::ObjectProperty(p) => {
                        if is_symbol_iterator_key(&p.key)
                            && let Some(field) = extract_iterator_return_field_expr(&p.value, has_random_or_sort)
                        {
                            delegations.push((field, p.span));
                        }
                        if let Some(name) = prop_key_name(&p.key)
                            && is_new_map_expr(&p.value)
                        {
                            map_fields.insert(name);
                        }
                        collect_backing_map_facts_expr(&p.value, map_fields, delegations, has_random_or_sort);
                    }
                    ObjectPropertyKind::MethodProperty(m) => {
                        if is_symbol_iterator_key(&m.key)
                            && let Some(body) = &m.value.body
                            && let Some(field) = extract_iterator_return_field_stmts(&body.statements, has_random_or_sort)
                        {
                            delegations.push((field, m.span));
                        }
                        if let Some(body) = &m.value.body {
                            for s in &body.statements {
                                collect_backing_map_facts_stmt(s, map_fields, delegations, has_random_or_sort);
                            }
                        }
                    }
                    ObjectPropertyKind::SpreadProperty(_) => {}
                }
            }
        }
        Expression::AssignmentExpression(a) => {
            if let AssignmentTarget::StaticMemberExpression(m) = &a.left
                && matches!(unwrap_expr(&m.object), Expression::ThisExpression(_))
                && is_new_map_expr(&a.right)
            {
                map_fields.insert(m.property.name.to_string());
            }
            collect_backing_map_facts_expr(&a.right, map_fields, delegations, has_random_or_sort);
        }
        Expression::ArrowFunctionExpression(f) => match &f.body {
            ArrowFunctionBody::FunctionBody(fb) => {
                for s in &fb.statements {
                    collect_backing_map_facts_stmt(s, map_fields, delegations, has_random_or_sort);
                }
            }
            other => {
                if let Some(e) = other.as_expression() {
                    collect_backing_map_facts_expr(e, map_fields, delegations, has_random_or_sort);
                }
            }
        },
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                for s in &body.statements {
                    collect_backing_map_facts_stmt(s, map_fields, delegations, has_random_or_sort);
                }
            }
        }
        Expression::ClassExpression(c) => collect_backing_map_facts_class(c, map_fields, delegations, has_random_or_sort),
        Expression::CallExpression(call) => {
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    collect_backing_map_facts_expr(e, map_fields, delegations, has_random_or_sort);
                }
            }
        }
        _ => {}
    }
}

fn extract_iterator_return_field_expr(expr: &Expression<'_>, has_random_or_sort: &mut bool) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::FunctionExpression(f) => {
            f.body.as_ref().and_then(|b| extract_iterator_return_field_stmts(&b.statements, has_random_or_sort))
        }
        Expression::ArrowFunctionExpression(f) => match &f.body {
            ArrowFunctionBody::FunctionBody(fb) => extract_iterator_return_field_stmts(&fb.statements, has_random_or_sort),
            other => other.as_expression().and_then(|e| extract_delegated_this_field(e, has_random_or_sort)),
        },
        _ => None,
    }
}

fn extract_iterator_return_field_stmts(stmts: &[Statement<'_>], has_random_or_sort: &mut bool) -> Option<String> {
    for stmt in stmts {
        if let Statement::ReturnStatement(r) = stmt
            && let Some(arg) = &r.argument
            && let Some(field) = extract_delegated_this_field(arg, has_random_or_sort)
        {
            return Some(field);
        }
    }
    None
}

fn extract_delegated_this_field(expr: &Expression<'_>, has_random_or_sort: &mut bool) -> Option<String> {
    if is_math_random_call(expr) {
        *has_random_or_sort = true;
        return None;
    }
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return None };
    match unwrap_expr(&call.callee) {
        Expression::ComputedMemberExpression(cm) if is_symbol_iterator_expr(&cm.expression) => this_field_name(&cm.object),
        Expression::StaticMemberExpression(sm) => {
            if sm.property.name == "sort" {
                *has_random_or_sort = true;
                return None;
            }
            if matches!(sm.property.name.as_str(), "entries" | "values" | "keys") {
                return this_field_name(&sm.object);
            }
            None
        }
        _ => None,
    }
}

fn this_field_name(expr: &Expression<'_>) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some(m.property.name.to_string())
        }
        Expression::PrivateFieldExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some(format!("#{}", m.field.name))
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Pass 2: Per-File Semantic + Structural Pool Extraction
// ---------------------------------------------------------------------------

fn extract_file(
    program: &Program,
    path: &RepoPath,
    text: &str,
    backing_maps: &BTreeMap<String, BackingMapDelegation>,
    out: &mut Vec<SemaphorePoolIr>,
) {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path.as_str()).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return;
    }
    let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
    let lines = LineIndex::new(text);
    let imports = resolve_file_imports(program, path, &parsed.program);

    let mut emitted_spans: BTreeSet<(u32, u32)> = BTreeSet::new();

    for node in semantic.nodes().iter() {
        let AstKind::WhileStatement(while_stmt) = node.kind() else {
            continue;
        };
        let Some(loop_analysis) = analyze_while_loop(&semantic, while_stmt) else {
            continue;
        };

        let Some(pool) = build_pool_ir(path.as_str(), text, &lines, &semantic, node.id(), loop_analysis, &imports, backing_maps) else {
            continue;
        };

        if emitted_spans.insert((while_stmt.span.start, while_stmt.span.end)) {
            out.push(pool);
        }
    }
}

fn resolve_file_imports(program: &Program, path: &RepoPath, ast: &oxc_ast::ast::Program<'_>) -> BTreeMap<SymbolId, String> {
    let mut map = BTreeMap::new();
    for stmt in &ast.body {
        let Statement::ImportDeclaration(imp) = stmt else { continue };
        let Some(spec) = imp.source.value.as_str() else { continue };
        let Some(target) = resolve_relative_import(program, path, spec) else { continue };
        let Some(specifiers) = &imp.specifiers else { continue };
        for s in specifiers {
            let local_sym = match s {
                ImportDeclarationSpecifier::ImportSpecifier(sp) => sp.local.symbol_id.get(),
                ImportDeclarationSpecifier::ImportDefaultSpecifier(sp) => sp.local.symbol_id.get(),
                ImportDeclarationSpecifier::ImportNamespaceSpecifier(sp) => sp.local.symbol_id.get(),
            };
            if let Some(sym) = local_sym {
                map.insert(sym, target.clone());
            }
        }
    }
    map
}

fn resolve_relative_import(program: &Program, from: &RepoPath, spec: &str) -> Option<String> {
    if !spec.starts_with('.') {
        return None;
    }
    let dir = from.as_str().rsplit_once('/').map_or("", |(d, _)| d);
    let mut parts: Vec<&str> = if dir.is_empty() { Vec::new() } else { dir.split('/').collect() };
    for seg in spec.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                parts.pop();
            }
            s => parts.push(s),
        }
    }
    let joined = parts.join("/");
    let stripped =
        joined.strip_suffix(".js").or_else(|| joined.strip_suffix(".mjs")).or_else(|| joined.strip_suffix(".cjs")).unwrap_or(&joined);

    let candidates = [
        joined.clone(),
        format!("{stripped}.ts"),
        format!("{stripped}.tsx"),
        format!("{stripped}.mts"),
        format!("{stripped}.js"),
        format!("{stripped}.mjs"),
        format!("{stripped}/index.ts"),
        format!("{stripped}/index.js"),
    ];
    for c in candidates {
        let rp = RepoPath::new(c.clone());
        if program.snapshot.text(&rp).is_some() {
            return Some(c);
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Step A: Allocator `while` Loop Structural Analysis
// ---------------------------------------------------------------------------

fn analyze_while_loop(semantic: &Semantic<'_>, while_stmt: &WhileStatement<'_>) -> Option<AllocatorLoopAnalysis> {
    let mut positive_slots: Vec<StateSlot> = Vec::new();
    let mut test_map_slot: Option<StateSlot> = None;
    collect_while_positive_checks(semantic, &while_stmt.test, &mut positive_slots, &mut test_map_slot);
    if positive_slots.is_empty() {
        return None;
    }

    let body_stmts: &[Statement<'_>] = match &while_stmt.body {
        Statement::BlockStatement(b) => &b.body,
        other => std::slice::from_ref(other),
    };

    let mut unknown_reasons: Vec<String> = Vec::new();
    if stmts_contain_await(body_stmts) {
        unknown_reasons.push("allocator loop suspends with `await`".to_string());
    }
    if stmts_contain_math_random(body_stmts) {
        unknown_reasons.push("unresolved queue ordering: `Math.random()` inside allocator loop".to_string());
    }

    let selection = extract_waiter_selection(semantic, body_stmts, test_map_slot.as_ref())?;

    let mut local_inits: BTreeMap<SymbolId, &Expression<'_>> = BTreeMap::new();
    collect_local_inits(body_stmts, &mut local_inits);

    let mut waiter_dec: Option<(String, &Expression<'_>, Span, bool)> = None;
    let mut slot_decs: Vec<(StateSlot, Option<&Expression<'_>>, Span, bool)> = Vec::new();
    collect_loop_decrements(semantic, body_stmts, &selection.waiter_ref, &mut waiter_dec, &mut slot_decs);

    let (need_prop, grant_rhs, grant_span, is_unit_update) = waiter_dec?;
    let grant_kind = if is_unit_update {
        GrantExprKind::Unit
    } else {
        classify_grant_expr(semantic, grant_rhs, &selection.waiter_ref, &need_prop, &local_inits)
    };

    let (grant_mode, pending_slot, waiting_slot, unit_candidate_slots) = match grant_kind {
        GrantExprKind::Unit => {
            let unit_slots: Vec<StateSlot> = slot_decs
                .iter()
                .filter(|(_, rhs, _, is_upd)| *is_upd || rhs.is_some_and(|e| expr_resolves_to_unit(semantic, e, &local_inits)))
                .map(|(s, _, _, _)| s.clone())
                .collect();
            let matching_positive: Vec<StateSlot> = positive_slots.iter().filter(|s| unit_slots.contains(*s)).cloned().collect();
            if matching_positive.is_empty() {
                return None;
            }
            let pending = matching_positive[0].clone();
            let waiting = matching_positive.get(1).cloned();
            (GrantMode::UnitByUnit, pending, waiting, matching_positive)
        }
        GrantExprKind::BulkMin { pending } => {
            if !positive_slots.contains(&pending) {
                return None;
            }
            let grant_sym = match unwrap_expr(grant_rhs) {
                Expression::Identifier(id) => ref_symbol(semantic, id),
                _ => None,
            };
            let pending_decremented = slot_decs.iter().any(|(s, rhs, _, _)| {
                *s == pending
                    && rhs.is_some_and(|e| {
                        same_grant_expr(semantic, e, grant_rhs, grant_sym, &selection.waiter_ref, &need_prop, &local_inits)
                    })
            });
            if !pending_decremented {
                return None;
            }
            let waiting = positive_slots
                .iter()
                .find(|s| {
                    **s != pending
                        && slot_decs.iter().any(|(ds, rhs, _, _)| {
                            ds == *s
                                && rhs.is_some_and(|e| {
                                    same_grant_expr(semantic, e, grant_rhs, grant_sym, &selection.waiter_ref, &need_prop, &local_inits)
                                })
                        })
                })
                .cloned();
            (GrantMode::BulkMin, pending, waiting, Vec::new())
        }
        GrantExprKind::Fractional(reason) => {
            unknown_reasons.push(reason);
            let pending = positive_slots[0].clone();
            let waiting = positive_slots.get(1).cloned();
            (GrantMode::UnitByUnit, pending, waiting, positive_slots)
        }
        GrantExprKind::Other => return None,
    };

    let resume_info = extract_resume_and_partial(
        semantic,
        body_stmts,
        &selection.waiter_ref,
        &need_prop,
        selection.partial_slot.as_ref(),
        selection.direct_partial_slot,
        selection.cleared_partial_before_grant,
        selection.rotation_mode,
    )?;

    Some(AllocatorLoopAnalysis {
        loop_span: while_stmt.span,
        grant_span,
        resume_guard_span: Some(resume_info.guard_span),
        partial_slot: selection.partial_slot,
        partial_span: selection.partial_span,
        map_slot: selection.map_slot,
        iter_slot: selection.iter_slot,
        pending_slot,
        waiting_slot,
        unit_candidate_slots,
        need_prop,
        resume_prop: resume_info.resume_prop,
        grant_mode,
        partial_retention: resume_info.partial_retention,
        rotation_mode: selection.rotation_mode,
        loop_clears_partial: resume_info.loop_clears_partial,
        has_zero_resume_guard: true,
        unknown_reasons,
    })
}

fn collect_while_positive_checks(
    semantic: &Semantic<'_>,
    expr: &Expression<'_>,
    slots: &mut Vec<StateSlot>,
    map_slot: &mut Option<StateSlot>,
) {
    match unwrap_expr(expr) {
        Expression::LogicalExpression(l) if l.operator == LogicalOperator::And => {
            collect_while_positive_checks(semantic, &l.left, slots, map_slot);
            collect_while_positive_checks(semantic, &l.right, slots, map_slot);
        }
        Expression::BinaryExpression(b) => {
            let push_unique = |slots: &mut Vec<StateSlot>, s: StateSlot| {
                if !slots.contains(&s) {
                    slots.push(s);
                }
            };
            match b.operator {
                BinaryOperator::GreaterThan | BinaryOperator::StrictInequality | BinaryOperator::Inequality => {
                    if is_numeric_zero(&b.right) {
                        if let Some(s) = expr_to_slot(semantic, &b.left) {
                            push_unique(slots, s);
                        } else if let Some(ms) = map_size_slot(semantic, &b.left) {
                            *map_slot = Some(ms);
                        }
                    } else if is_numeric_zero(&b.left)
                        && b.operator != BinaryOperator::GreaterThan
                        && let Some(s) = expr_to_slot(semantic, &b.right)
                    {
                        push_unique(slots, s);
                    }
                }
                BinaryOperator::LessThan => {
                    if is_numeric_zero(&b.left) {
                        if let Some(s) = expr_to_slot(semantic, &b.right) {
                            push_unique(slots, s);
                        } else if let Some(ms) = map_size_slot(semantic, &b.right) {
                            *map_slot = Some(ms);
                        }
                    }
                }
                BinaryOperator::GreaterEqualThan => {
                    if is_numeric_one(&b.right)
                        && let Some(s) = expr_to_slot(semantic, &b.left)
                    {
                        push_unique(slots, s);
                    }
                }
                BinaryOperator::LessEqualThan => {
                    if is_numeric_one(&b.left)
                        && let Some(s) = expr_to_slot(semantic, &b.right)
                    {
                        push_unique(slots, s);
                    }
                }
                _ => {}
            }
        }
        _ => {}
    }
}

fn map_size_slot(semantic: &Semantic<'_>, expr: &Expression<'_>) -> Option<StateSlot> {
    let Expression::StaticMemberExpression(m) = unwrap_expr(expr) else { return None };
    if matches!(m.property.name.as_str(), "size" | "length") {
        return expr_to_slot(semantic, &m.object);
    }
    None
}

#[derive(Debug, Clone)]
enum WaiterRef {
    Local(SymbolId),
    Slot(StateSlot),
}

impl WaiterRef {
    fn matches_expr(&self, semantic: &Semantic<'_>, expr: &Expression<'_>) -> bool {
        match self {
            Self::Local(sym) => matches!(unwrap_expr(expr), Expression::Identifier(id) if ref_symbol(semantic, id) == Some(*sym)),
            Self::Slot(slot) => expr_to_slot(semantic, expr).as_ref() == Some(slot),
        }
    }
}

struct WaiterSelection {
    waiter_ref: WaiterRef,
    partial_slot: Option<StateSlot>,
    partial_span: Option<Span>,
    direct_partial_slot: bool,
    cleared_partial_before_grant: bool,
    map_slot: StateSlot,
    iter_slot: Option<StateSlot>,
    rotation_mode: RotationMode,
}

fn extract_waiter_selection(
    semantic: &Semantic<'_>,
    stmts: &[Statement<'_>],
    test_map_slot: Option<&StateSlot>,
) -> Option<WaiterSelection> {
    let mut partial_slot: Option<StateSlot> = None;
    let mut partial_span: Option<Span> = None;
    let mut waiter_local: Option<SymbolId> = None;
    let mut direct_partial_slot = false;
    let mut cleared_partial_before_grant = false;
    let mut iter_slot: Option<StateSlot> = None;
    let mut map_slot: Option<StateSlot> = test_map_slot.cloned();
    let mut rotation_mode = RotationMode::FifoHead;

    let scan_selection = |slice: &[Statement<'_>],
                          waiter_local: &mut Option<SymbolId>,
                          iter_slot: &mut Option<StateSlot>,
                          map_slot: &mut Option<StateSlot>,
                          rotation_mode: &mut RotationMode,
                          partial_slot: &Option<StateSlot>,
                          direct_partial_slot: &mut bool| {
        let mut step_syms: BTreeSet<SymbolId> = BTreeSet::new();
        for stmt in slice {
            match stmt {
                Statement::VariableDeclaration(vd) => {
                    for d in &vd.declarations {
                        let Some(init) = &d.init else { continue };
                        let decl_sym = binding_symbol(&d.id);
                        if let Some(it) = extract_iter_next_receiver(semantic, init) {
                            *iter_slot = Some(it);
                            *rotation_mode = RotationMode::RoundRobin;
                            if let Some(sym) = decl_sym {
                                step_syms.insert(sym);
                            }
                        } else if let Some(ms) = extract_direct_map_iterator_next(semantic, init) {
                            if map_slot.is_none() {
                                *map_slot = Some(ms);
                            }
                            if let Some(sym) = decl_sym {
                                if init_extracts_waiter_directly(init) {
                                    *waiter_local = Some(sym);
                                } else {
                                    step_syms.insert(sym);
                                }
                            }
                        } else if expr_reads_step_value(semantic, init, &step_syms) {
                            if let Some(sym) = decl_sym {
                                *waiter_local = Some(sym);
                            }
                        } else if let Some(ms) = extract_queue_head_map(semantic, init) {
                            if map_slot.is_none() {
                                *map_slot = Some(ms);
                            }
                            if let Some(sym) = decl_sym {
                                *waiter_local = Some(sym);
                            }
                        }
                    }
                }
                Statement::IfStatement(ifs) => {
                    if let Some((it, ms)) = extract_iter_wraparound(semantic, ifs) {
                        *iter_slot = Some(it);
                        *map_slot = Some(ms);
                        *rotation_mode = RotationMode::RoundRobin;
                    }
                }
                Statement::ExpressionStatement(es) => {
                    if let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
                        && a.operator == AssignmentOperator::Assign
                    {
                        if let Some(it) = extract_iter_next_receiver(semantic, &a.right) {
                            *iter_slot = Some(it);
                            *rotation_mode = RotationMode::RoundRobin;
                            if let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left
                                && let Some(sym) = ref_symbol(semantic, id)
                            {
                                step_syms.insert(sym);
                            }
                        } else if expr_reads_step_value(semantic, &a.right, &step_syms) {
                            if let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left
                                && let Some(sym) = ref_symbol(semantic, id)
                            {
                                *waiter_local = Some(sym);
                            } else if let Some(slot) = target_to_slot(semantic, &a.left)
                                && partial_slot.as_ref() == Some(&slot)
                            {
                                *direct_partial_slot = true;
                            }
                        } else if let Some(ms) = extract_queue_head_map(semantic, &a.right) {
                            if map_slot.is_none() {
                                *map_slot = Some(ms);
                            }
                            if let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left
                                && let Some(sym) = ref_symbol(semantic, id)
                            {
                                *waiter_local = Some(sym);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    };

    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let Some(sym) = binding_symbol(&d.id)
                        && let Some(init) = &d.init
                        && let Some(slot) = expr_to_slot(semantic, init)
                        && waiter_local.is_none()
                        && partial_slot.is_none()
                    {
                        partial_slot = Some(slot);
                        partial_span = Some(d.span);
                        waiter_local = Some(sym);
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
                    && a.operator == AssignmentOperator::Assign
                    && is_undefined_or_null(&a.right)
                    && let Some(slot) = target_to_slot(semantic, &a.left)
                    && partial_slot.as_ref() == Some(&slot)
                {
                    cleared_partial_before_grant = true;
                }
            }
            Statement::IfStatement(ifs) => {
                if let Some(checked_sym) = is_undefined_guard_local(semantic, &ifs.test)
                    && waiter_local == Some(checked_sym)
                {
                    let inner: &[Statement<'_>] = match &ifs.consequent {
                        Statement::BlockStatement(b) => &b.body,
                        other => std::slice::from_ref(other),
                    };
                    scan_selection(
                        inner,
                        &mut waiter_local,
                        &mut iter_slot,
                        &mut map_slot,
                        &mut rotation_mode,
                        &partial_slot,
                        &mut direct_partial_slot,
                    );
                    continue;
                }
                if let Some(checked_slot) = is_undefined_guard_slot(semantic, &ifs.test)
                    && partial_slot.is_none()
                {
                    let inner: &[Statement<'_>] = match &ifs.consequent {
                        Statement::BlockStatement(b) => &b.body,
                        other => std::slice::from_ref(other),
                    };
                    let mut dummy_local = None;
                    let mut tmp_iter = iter_slot.clone();
                    let mut tmp_map = map_slot.clone();
                    let mut tmp_rot = rotation_mode;
                    let tmp_partial = Some(checked_slot);
                    let mut tmp_direct = false;
                    scan_selection(inner, &mut dummy_local, &mut tmp_iter, &mut tmp_map, &mut tmp_rot, &tmp_partial, &mut tmp_direct);
                    if tmp_direct && tmp_map.is_some() {
                        partial_slot = tmp_partial;
                        partial_span = Some(ifs.span);
                        direct_partial_slot = true;
                        iter_slot = tmp_iter;
                        map_slot = tmp_map;
                        rotation_mode = tmp_rot;
                        continue;
                    }
                }
            }
            _ => {}
        }
    }

    if iter_slot.is_none() || map_slot.is_none() || (!direct_partial_slot && waiter_local.is_none()) {
        let mut flat_waiter = None;
        let mut flat_iter = iter_slot.clone();
        let mut flat_map = map_slot.clone();
        let mut flat_rot = rotation_mode;
        let mut flat_direct = false;
        scan_selection(stmts, &mut flat_waiter, &mut flat_iter, &mut flat_map, &mut flat_rot, &None, &mut flat_direct);
        if flat_waiter.is_some() && flat_map.is_some() {
            waiter_local = flat_waiter;
            iter_slot = flat_iter;
            map_slot = flat_map;
            rotation_mode = flat_rot;
            partial_slot = None;
            partial_span = None;
            direct_partial_slot = false;
            cleared_partial_before_grant = false;
        }
    }

    if map_slot.is_none()
        && let Some(StateSlot::Local(it_sym)) = &iter_slot
    {
        map_slot = infer_map_slot_from_iter_decl(semantic, *it_sym);
    }

    if let Some(ms) = &map_slot
        && rotation_mode == RotationMode::FifoHead
        && stmts_rotate_map_delete_set(semantic, stmts, ms)
    {
        rotation_mode = RotationMode::RoundRobin;
    }

    let map_slot = map_slot?;
    let waiter_ref = if direct_partial_slot { WaiterRef::Slot(partial_slot.clone()?) } else { WaiterRef::Local(waiter_local?) };

    Some(WaiterSelection {
        waiter_ref,
        partial_slot,
        partial_span,
        direct_partial_slot,
        cleared_partial_before_grant,
        map_slot,
        iter_slot,
        rotation_mode,
    })
}

fn is_undefined_guard_local(semantic: &Semantic<'_>, expr: &Expression<'_>) -> Option<SymbolId> {
    match unwrap_expr(expr) {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            if let Expression::Identifier(id) = unwrap_expr(&u.argument) {
                return ref_symbol(semantic, id);
            }
            None
        }
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            if is_undefined_or_null(&b.right)
                && let Expression::Identifier(id) = unwrap_expr(&b.left)
            {
                return ref_symbol(semantic, id);
            }
            if is_undefined_or_null(&b.left)
                && let Expression::Identifier(id) = unwrap_expr(&b.right)
            {
                return ref_symbol(semantic, id);
            }
            None
        }
        _ => None,
    }
}

fn is_undefined_guard_slot(semantic: &Semantic<'_>, expr: &Expression<'_>) -> Option<StateSlot> {
    match unwrap_expr(expr) {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => expr_to_slot(semantic, &u.argument),
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            if is_undefined_or_null(&b.right) {
                return expr_to_slot(semantic, &b.left);
            }
            if is_undefined_or_null(&b.left) {
                return expr_to_slot(semantic, &b.right);
            }
            None
        }
        _ => None,
    }
}

fn extract_iter_next_receiver(semantic: &Semantic<'_>, expr: &Expression<'_>) -> Option<StateSlot> {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return None };
    let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) else { return None };
    if m.property.name != "next" {
        return None;
    }
    expr_to_slot(semantic, &m.object)
}

fn extract_direct_map_iterator_next(semantic: &Semantic<'_>, expr: &Expression<'_>) -> Option<StateSlot> {
    let e = match unwrap_expr(expr) {
        Expression::StaticMemberExpression(m) if m.property.name == "value" => &m.object,
        other => other,
    };
    let Expression::CallExpression(call) = unwrap_expr(e) else { return None };
    let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) else { return None };
    if m.property.name != "next" {
        return None;
    }
    extract_iterator_source_map(semantic, &m.object)
}

fn init_extracts_waiter_directly(expr: &Expression<'_>) -> bool {
    matches!(unwrap_expr(expr), Expression::StaticMemberExpression(m) if m.property.name == "value")
}

fn extract_iterator_source_map(semantic: &Semantic<'_>, expr: &Expression<'_>) -> Option<StateSlot> {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return None };
    match unwrap_expr(&call.callee) {
        Expression::ComputedMemberExpression(cm) if is_symbol_iterator_expr(&cm.expression) => expr_to_slot(semantic, &cm.object),
        Expression::StaticMemberExpression(sm) if matches!(sm.property.name.as_str(), "entries" | "values" | "keys") => {
            expr_to_slot(semantic, &sm.object)
        }
        _ => None,
    }
}

fn extract_iter_wraparound(semantic: &Semantic<'_>, ifs: &oxc_ast::ast::IfStatement<'_>) -> Option<(StateSlot, StateSlot)> {
    let is_done_test = matches!(
        unwrap_expr(&ifs.test),
        Expression::StaticMemberExpression(m) if m.property.name == "done"
    );
    if !is_done_test {
        return None;
    }
    let stmts: &[Statement<'_>] = match &ifs.consequent {
        Statement::BlockStatement(b) => &b.body,
        other => std::slice::from_ref(other),
    };
    for s in stmts {
        if let Statement::ExpressionStatement(es) = s
            && let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
            && a.operator == AssignmentOperator::Assign
            && let Some(it) = target_to_slot(semantic, &a.left)
            && let Some(ms) = extract_iterator_source_map(semantic, &a.right)
        {
            return Some((it, ms));
        }
    }
    None
}

fn infer_map_slot_from_iter_decl(semantic: &Semantic<'_>, iter_sym: SymbolId) -> Option<StateSlot> {
    let decl_id = semantic.scoping().symbol_declaration(iter_sym);
    if let AstKind::VariableDeclarator(vd) = semantic.nodes().kind(decl_id)
        && let Some(init) = &vd.init
    {
        return extract_iterator_source_map(semantic, init);
    }
    None
}

fn expr_reads_step_value(semantic: &Semantic<'_>, expr: &Expression<'_>, step_syms: &BTreeSet<SymbolId>) -> bool {
    if step_syms.is_empty() {
        return false;
    }
    match unwrap_expr(expr) {
        Expression::Identifier(id) => ref_symbol(semantic, id).is_some_and(|s| step_syms.contains(&s)),
        Expression::StaticMemberExpression(m) => expr_reads_step_value(semantic, &m.object, step_syms),
        Expression::ComputedMemberExpression(m) => expr_reads_step_value(semantic, &m.object, step_syms),
        Expression::CallExpression(c) => expr_reads_step_value(semantic, &c.callee, step_syms),
        Expression::ChainExpression(c) => match &c.expression {
            oxc_ast::ast::ChainElement::CallExpression(call) => expr_reads_step_value(semantic, &call.callee, step_syms),
            oxc_ast::ast::ChainElement::StaticMemberExpression(m) => expr_reads_step_value(semantic, &m.object, step_syms),
            oxc_ast::ast::ChainElement::ComputedMemberExpression(m) => expr_reads_step_value(semantic, &m.object, step_syms),
            _ => false,
        },
        _ => false,
    }
}

fn extract_queue_head_map(semantic: &Semantic<'_>, expr: &Expression<'_>) -> Option<StateSlot> {
    match unwrap_expr(expr) {
        Expression::ComputedMemberExpression(cm) if is_numeric_zero(&cm.expression) => expr_to_slot(semantic, &cm.object),
        Expression::StaticMemberExpression(m) if m.property.name == "value" => extract_queue_head_map(semantic, &m.object),
        Expression::CallExpression(call) => {
            let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) else { return None };
            if m.property.name == "next" {
                return extract_queue_head_map(semantic, &m.object);
            }
            if matches!(m.property.name.as_str(), "values" | "entries") {
                return expr_to_slot(semantic, &m.object).or_else(|| extract_queue_head_map(semantic, &m.object));
            }
            None
        }
        _ => None,
    }
}

fn stmts_rotate_map_delete_set(semantic: &Semantic<'_>, stmts: &[Statement<'_>], map_slot: &StateSlot) -> bool {
    let mut has_delete = false;
    let mut has_set = false;
    for stmt in stmts {
        visit_exprs_in_stmt(stmt, &mut |expr| {
            if let Expression::CallExpression(call) = unwrap_expr(expr)
                && let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && expr_to_slot(semantic, &m.object).as_ref() == Some(map_slot)
            {
                if m.property.name == "delete" {
                    has_delete = true;
                } else if m.property.name == "set" {
                    has_set = true;
                }
            }
        });
    }
    has_delete && has_set
}

fn collect_local_inits<'a>(stmts: &'a [Statement<'a>], out: &mut BTreeMap<SymbolId, &'a Expression<'a>>) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let (Some(sym), Some(init)) = (binding_symbol(&d.id), &d.init) {
                        out.insert(sym, init);
                    }
                }
            }
            Statement::BlockStatement(b) => collect_local_inits(&b.body, out),
            _ => {}
        }
    }
}

fn collect_loop_decrements<'a>(
    semantic: &Semantic<'a>,
    stmts: &'a [Statement<'a>],
    waiter_ref: &WaiterRef,
    waiter_dec: &mut Option<(String, &'a Expression<'a>, Span, bool)>,
    slot_decs: &mut Vec<(StateSlot, Option<&'a Expression<'a>>, Span, bool)>,
) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                inspect_decrement_expr(semantic, &es.expression, waiter_ref, waiter_dec, slot_decs);
            }
            Statement::BlockStatement(b) => collect_loop_decrements(semantic, &b.body, waiter_ref, waiter_dec, slot_decs),
            _ => {}
        }
    }
}

fn inspect_decrement_expr<'a>(
    semantic: &Semantic<'a>,
    expr: &'a Expression<'a>,
    waiter_ref: &WaiterRef,
    waiter_dec: &mut Option<(String, &'a Expression<'a>, Span, bool)>,
    slot_decs: &mut Vec<(StateSlot, Option<&'a Expression<'a>>, Span, bool)>,
) {
    match unwrap_expr(expr) {
        Expression::AssignmentExpression(a) => {
            if a.operator == AssignmentOperator::Subtraction {
                if let AssignmentTarget::StaticMemberExpression(m) = &a.left
                    && waiter_ref.matches_expr(semantic, &m.object)
                    && waiter_dec.is_none()
                {
                    *waiter_dec = Some((m.property.name.to_string(), &a.right, a.span, false));
                } else if let Some(slot) = target_to_slot(semantic, &a.left) {
                    slot_decs.push((slot, Some(&a.right), a.span, false));
                }
            } else if a.operator == AssignmentOperator::Assign
                && let Expression::BinaryExpression(b) = unwrap_expr(&a.right)
                && b.operator == BinaryOperator::Subtraction
            {
                if let AssignmentTarget::StaticMemberExpression(m) = &a.left
                    && waiter_ref.matches_expr(semantic, &m.object)
                    && let Expression::StaticMemberExpression(lm) = unwrap_expr(&b.left)
                    && waiter_ref.matches_expr(semantic, &lm.object)
                    && lm.property.name == m.property.name
                    && waiter_dec.is_none()
                {
                    *waiter_dec = Some((m.property.name.to_string(), &b.right, a.span, false));
                } else if let Some(slot) = target_to_slot(semantic, &a.left)
                    && expr_to_slot(semantic, &b.left).as_ref() == Some(&slot)
                {
                    slot_decs.push((slot, Some(&b.right), a.span, false));
                }
            }
        }
        Expression::UpdateExpression(u) if u.operator == UpdateOperator::Decrement => {
            if let SimpleAssignmentTarget::StaticMemberExpression(m) = &u.argument
                && waiter_ref.matches_expr(semantic, &m.object)
                && waiter_dec.is_none()
            {
                *waiter_dec = Some((m.property.name.to_string(), expr, u.span, true));
            } else if let Some(slot) = simple_target_to_slot(semantic, &u.argument) {
                slot_decs.push((slot, None, u.span, true));
            }
        }
        Expression::SequenceExpression(seq) => {
            for e in &seq.expressions {
                inspect_decrement_expr(semantic, e, waiter_ref, waiter_dec, slot_decs);
            }
        }
        _ => {}
    }
}

fn classify_grant_expr<'a>(
    semantic: &Semantic<'a>,
    expr: &'a Expression<'a>,
    waiter_ref: &WaiterRef,
    need_prop: &str,
    local_inits: &BTreeMap<SymbolId, &'a Expression<'a>>,
) -> GrantExprKind {
    let resolved = resolve_local_expr(semantic, expr, local_inits);
    if is_numeric_one(resolved) {
        return GrantExprKind::Unit;
    }
    if let Some(pending) = extract_min_pending_slot(semantic, resolved, waiter_ref, need_prop) {
        return GrantExprKind::BulkMin { pending };
    }
    if let Some(reason) = is_fractional_or_non_integer_expr(resolved) {
        return GrantExprKind::Fractional(reason);
    }
    GrantExprKind::Other
}

fn resolve_local_expr<'a>(
    semantic: &Semantic<'a>,
    expr: &'a Expression<'a>,
    local_inits: &BTreeMap<SymbolId, &'a Expression<'a>>,
) -> &'a Expression<'a> {
    let mut cur = unwrap_expr(expr);
    for _ in 0..4 {
        if let Expression::Identifier(id) = cur
            && let Some(sym) = ref_symbol(semantic, id)
            && let Some(init) = local_inits.get(&sym)
        {
            cur = unwrap_expr(init);
            continue;
        }
        break;
    }
    cur
}

fn expr_resolves_to_unit<'a>(
    semantic: &Semantic<'a>,
    expr: &'a Expression<'a>,
    local_inits: &BTreeMap<SymbolId, &'a Expression<'a>>,
) -> bool {
    is_numeric_one(resolve_local_expr(semantic, expr, local_inits))
}

fn is_waiter_need_expr(semantic: &Semantic<'_>, expr: &Expression<'_>, waiter_ref: &WaiterRef, need_prop: &str) -> bool {
    matches!(
        unwrap_expr(expr),
        Expression::StaticMemberExpression(m) if waiter_ref.matches_expr(semantic, &m.object) && m.property.name == need_prop
    )
}

fn extract_min_pending_slot(semantic: &Semantic<'_>, expr: &Expression<'_>, waiter_ref: &WaiterRef, need_prop: &str) -> Option<StateSlot> {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) else { return None };
            if !(matches!(unwrap_expr(&m.object), Expression::Identifier(id) if id.name == "Math") && m.property.name == "min") {
                return None;
            }
            if call.arguments.len() != 2 {
                return None;
            }
            let a = call.arguments[0].as_expression()?;
            let b = call.arguments[1].as_expression()?;
            if is_waiter_need_expr(semantic, a, waiter_ref, need_prop) {
                return expr_to_slot(semantic, b);
            }
            if is_waiter_need_expr(semantic, b, waiter_ref, need_prop) {
                return expr_to_slot(semantic, a);
            }
            None
        }
        Expression::ConditionalExpression(cond) => {
            let Expression::BinaryExpression(b) = unwrap_expr(&cond.test) else { return None };
            let (lt_left, lt_right) = match b.operator {
                BinaryOperator::LessThan | BinaryOperator::LessEqualThan => (&b.left, &b.right),
                BinaryOperator::GreaterThan | BinaryOperator::GreaterEqualThan => (&b.right, &b.left),
                _ => return None,
            };
            let (small, large) = match b.operator {
                BinaryOperator::LessThan | BinaryOperator::LessEqualThan => (&cond.consequent, &cond.alternate),
                BinaryOperator::GreaterThan | BinaryOperator::GreaterEqualThan => (&cond.alternate, &cond.consequent),
                _ => return None,
            };
            if is_waiter_need_expr(semantic, lt_left, waiter_ref, need_prop)
                && is_waiter_need_expr(semantic, small, waiter_ref, need_prop)
                && let Some(p1) = expr_to_slot(semantic, lt_right)
                && expr_to_slot(semantic, large).as_ref() == Some(&p1)
            {
                return Some(p1);
            }
            if is_waiter_need_expr(semantic, lt_right, waiter_ref, need_prop)
                && is_waiter_need_expr(semantic, large, waiter_ref, need_prop)
                && let Some(p1) = expr_to_slot(semantic, lt_left)
                && expr_to_slot(semantic, small).as_ref() == Some(&p1)
            {
                return Some(p1);
            }
            None
        }
        _ => None,
    }
}

fn same_grant_expr<'a>(
    semantic: &Semantic<'a>,
    candidate: &'a Expression<'a>,
    original: &'a Expression<'a>,
    original_sym: Option<SymbolId>,
    waiter_ref: &WaiterRef,
    need_prop: &str,
    local_inits: &BTreeMap<SymbolId, &'a Expression<'a>>,
) -> bool {
    if let Some(sym) = original_sym
        && let Expression::Identifier(id) = unwrap_expr(candidate)
        && ref_symbol(semantic, id) == Some(sym)
    {
        return true;
    }
    let a = resolve_local_expr(semantic, candidate, local_inits);
    let b = resolve_local_expr(semantic, original, local_inits);
    match (extract_min_pending_slot(semantic, a, waiter_ref, need_prop), extract_min_pending_slot(semantic, b, waiter_ref, need_prop)) {
        (Some(p1), Some(p2)) => p1 == p2,
        _ => false,
    }
}

struct ResumeAndPartialInfo {
    guard_span: Span,
    resume_prop: String,
    partial_retention: PartialRetention,
    loop_clears_partial: bool,
}

#[allow(clippy::too_many_arguments)]
fn extract_resume_and_partial(
    semantic: &Semantic<'_>,
    stmts: &[Statement<'_>],
    waiter_ref: &WaiterRef,
    need_prop: &str,
    partial_slot: Option<&StateSlot>,
    direct_partial_slot: bool,
    cleared_partial_before_grant: bool,
    rotation_mode: RotationMode,
) -> Option<ResumeAndPartialInfo> {
    for stmt in stmts {
        let Statement::IfStatement(ifs) = stmt else { continue };
        let Some(is_zero_then) = classify_zero_guard(semantic, &ifs.test, waiter_ref, need_prop) else {
            continue;
        };

        let (resume_branch, unfinished_branch) =
            if is_zero_then { (Some(&ifs.consequent), ifs.alternate.as_ref()) } else { (ifs.alternate.as_ref(), Some(&ifs.consequent)) };

        let Some(resume_stmt) = resume_branch else { continue };
        let resume_prop = find_waiter_resume_call(semantic, resume_stmt, waiter_ref)?;

        let mut loop_clears_partial = cleared_partial_before_grant;
        if let Some(ps) = partial_slot
            && stmt_clears_slot(semantic, resume_stmt, ps)
        {
            loop_clears_partial = true;
        }

        let partial_retention = match partial_slot {
            Some(ps) => {
                if let Some(unf) = unfinished_branch {
                    if stmt_assigns_waiter_to_slot(semantic, unf, ps, waiter_ref) {
                        PartialRetention::Sticky
                    } else if stmt_clears_slot(semantic, unf, ps) {
                        PartialRetention::Discarded
                    } else if direct_partial_slot && !cleared_partial_before_grant {
                        PartialRetention::Sticky
                    } else {
                        PartialRetention::Discarded
                    }
                } else if direct_partial_slot && !cleared_partial_before_grant {
                    PartialRetention::Sticky
                } else {
                    PartialRetention::Discarded
                }
            }
            None => match rotation_mode {
                RotationMode::FifoHead => PartialRetention::Sticky,
                RotationMode::RoundRobin => PartialRetention::Discarded,
            },
        };

        return Some(ResumeAndPartialInfo { guard_span: ifs.span, resume_prop, partial_retention, loop_clears_partial });
    }
    None
}

fn classify_zero_guard(semantic: &Semantic<'_>, expr: &Expression<'_>, waiter_ref: &WaiterRef, need_prop: &str) -> Option<bool> {
    match unwrap_expr(expr) {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            is_waiter_need_expr(semantic, &u.argument, waiter_ref, need_prop).then_some(true)
        }
        Expression::BinaryExpression(b) => {
            let left_is_need = is_waiter_need_expr(semantic, &b.left, waiter_ref, need_prop);
            let right_is_need = is_waiter_need_expr(semantic, &b.right, waiter_ref, need_prop);
            match b.operator {
                BinaryOperator::StrictEquality | BinaryOperator::Equality => {
                    if (left_is_need && is_numeric_zero(&b.right)) || (right_is_need && is_numeric_zero(&b.left)) {
                        return Some(true);
                    }
                    None
                }
                BinaryOperator::LessEqualThan => (left_is_need && is_numeric_zero(&b.right)).then_some(true),
                BinaryOperator::GreaterEqualThan => (right_is_need && is_numeric_zero(&b.left)).then_some(true),
                BinaryOperator::GreaterThan => (left_is_need && is_numeric_zero(&b.right)).then_some(false),
                BinaryOperator::LessThan => (right_is_need && is_numeric_zero(&b.left)).then_some(false),
                BinaryOperator::StrictInequality | BinaryOperator::Inequality => {
                    if (left_is_need && is_numeric_zero(&b.right)) || (right_is_need && is_numeric_zero(&b.left)) {
                        return Some(false);
                    }
                    None
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn find_waiter_resume_call(semantic: &Semantic<'_>, stmt: &Statement<'_>, waiter_ref: &WaiterRef) -> Option<String> {
    let mut found = None;
    visit_exprs_in_stmt(stmt, &mut |expr| {
        if found.is_some() {
            return;
        }
        if let Expression::CallExpression(call) = unwrap_expr(expr)
            && let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
            && waiter_ref.matches_expr(semantic, &m.object)
        {
            found = Some(m.property.name.to_string());
        }
    });
    found
}

fn stmt_clears_slot(semantic: &Semantic<'_>, stmt: &Statement<'_>, slot: &StateSlot) -> bool {
    let mut cleared = false;
    visit_exprs_in_stmt(stmt, &mut |expr| {
        if let Expression::AssignmentExpression(a) = unwrap_expr(expr)
            && a.operator == AssignmentOperator::Assign
            && target_to_slot(semantic, &a.left).as_ref() == Some(slot)
            && is_undefined_or_null(&a.right)
        {
            cleared = true;
        }
    });
    cleared
}

fn stmt_assigns_waiter_to_slot(semantic: &Semantic<'_>, stmt: &Statement<'_>, slot: &StateSlot, waiter_ref: &WaiterRef) -> bool {
    let mut assigned = false;
    visit_exprs_in_stmt(stmt, &mut |expr| {
        if let Expression::AssignmentExpression(a) = unwrap_expr(expr)
            && a.operator == AssignmentOperator::Assign
            && target_to_slot(semantic, &a.left).as_ref() == Some(slot)
            && waiter_ref.matches_expr(semantic, &a.right)
        {
            assigned = true;
        }
    });
    assigned
}

// ---------------------------------------------------------------------------
// Step B: Enclosing Pool Verification, Queue Order, & Soundness Blockers
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn build_pool_ir(
    path: &str,
    text: &str,
    lines: &LineIndex,
    semantic: &Semantic<'_>,
    while_node_id: oxc_semantic::NodeId,
    mut loop_info: AllocatorLoopAnalysis,
    imports: &BTreeMap<SymbolId, String>,
    backing_maps: &BTreeMap<String, BackingMapDelegation>,
) -> Option<SemaphorePoolIr> {
    let mut release_node = None;
    let mut release_is_async = false;
    let mut release_in_async_scheduler = false;
    let mut has_reentrancy_guard = false;
    let mut pool_node = None;

    for anc in semantic.nodes().ancestors(while_node_id) {
        match anc.kind() {
            AstKind::CallExpression(call) if release_node.is_none() && is_async_scheduler_call(call) => {
                release_in_async_scheduler = true;
            }
            AstKind::IfStatement(ifs) if release_node.is_none() => {
                if is_reentrancy_guard_if(semantic, ifs) {
                    has_reentrancy_guard = true;
                }
            }
            AstKind::Function(f) => {
                if release_node.is_none() {
                    release_node = Some(anc.id());
                    release_is_async = f.r#async;
                }
                if scope_owns_slot(semantic, anc.id(), &loop_info.pending_slot) || scope_owns_slot(semantic, anc.id(), &loop_info.map_slot)
                {
                    pool_node = Some(anc.id());
                    break;
                }
            }
            AstKind::ArrowFunctionExpression(f) => {
                if release_node.is_none() {
                    release_node = Some(anc.id());
                    release_is_async = f.r#async;
                }
                if scope_owns_slot(semantic, anc.id(), &loop_info.pending_slot) || scope_owns_slot(semantic, anc.id(), &loop_info.map_slot)
                {
                    pool_node = Some(anc.id());
                    break;
                }
            }
            AstKind::Class(_) => {
                if matches!(loop_info.pending_slot, StateSlot::Field(_)) || matches!(loop_info.map_slot, StateSlot::Field(_)) {
                    pool_node = Some(anc.id());
                    break;
                }
            }
            AstKind::Program(_) if pool_node.is_none() => {
                pool_node = Some(anc.id());
            }
            _ => {}
        }
    }

    let pool_node_id = pool_node?;
    let pool_name = derive_container_name(semantic, pool_node_id);
    let release_slot = release_node.and_then(|rid| derive_function_slot(semantic, rid));
    let release_span = release_node.map_or(loop_info.loop_span, |rid| semantic.nodes().kind(rid).span());

    // Disambiguate `pending` vs `waiting` for UnitByUnit when both appear in `while (A > 0 && B > 0)`.
    if loop_info.unit_candidate_slots.len() >= 2 {
        let mut incremented_in_release = None;
        for node in semantic.nodes().iter() {
            let span = node.kind().span();
            if span.start < release_span.start || span.end > release_span.end {
                continue;
            }
            if let AstKind::AssignmentExpression(a) = node.kind()
                && (a.operator == AssignmentOperator::Addition
                    || (a.operator == AssignmentOperator::Assign
                        && matches!(unwrap_expr(&a.right), Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition)))
                && let Some(slot) = target_to_slot(semantic, &a.left)
                && loop_info.unit_candidate_slots.contains(&slot)
            {
                incremented_in_release = Some(slot);
                break;
            }
        }
        if let Some(pending) = incremented_in_release {
            let waiting = loop_info.unit_candidate_slots.iter().find(|s| **s != pending).cloned();
            loop_info.pending_slot = pending;
            loop_info.waiting_slot = waiting;
        }
    }

    let mut facts = PoolBodyFacts::default();
    collect_pool_facts(semantic, pool_node_id, &loop_info, release_span, release_slot.as_ref(), &mut facts);

    if !facts.has_pending_increment || !facts.has_waiter_literal {
        return None;
    }

    let mut unknown_reasons = loop_info.unknown_reasons.clone();

    if release_is_async || release_in_async_scheduler || facts.release_has_await || facts.release_in_scheduler {
        unknown_reasons.push("suspended or asynchronous permit release/allocation path".to_string());
    }
    if let Some(reason) = facts.external_wake_reason {
        unknown_reasons.push(reason);
    }
    if let Some(reason) = facts.fractional_reason {
        unknown_reasons.push(reason);
    }
    if let Some(reason) = facts.capacity_resize_reason {
        unknown_reasons.push(reason);
    }

    let mut source_digests = vec![(path.to_string(), fnv1a_digest(text))];
    let mut backing_site: Option<SemaphoreSite> = None;
    let queue_order = verify_queue_order(
        semantic,
        pool_node_id,
        &loop_info.map_slot,
        imports,
        backing_maps,
        path,
        &mut backing_site,
        &mut source_digests,
    );
    if let QueueOrder::Unresolved { reason } = &queue_order {
        unknown_reasons.push(format!("unresolved queue ordering: {reason}"));
    }

    if loop_info.partial_retention == PartialRetention::Sticky
        && loop_info.partial_slot.is_some()
        && !loop_info.loop_clears_partial
        && !facts.cleanup_clears_partial
    {
        unknown_reasons.push("sticky partial-owner slot is never cleared on waiter completion or cleanup".to_string());
    }

    unknown_reasons.sort();
    unknown_reasons.dedup();

    let mut sites = vec![make_site(
        path,
        text,
        lines,
        loop_info.grant_span,
        format!(
            "allocator loop grants permits via {} ({}, {})",
            loop_info.grant_mode.label(),
            loop_info.rotation_mode.label(),
            loop_info.partial_retention.label(),
        ),
    )];
    if let Some(ps) = loop_info.partial_span {
        sites.push(make_site(path, text, lines, ps, "partial-owner waiter slot"));
    }
    if let Some(rs) = loop_info.resume_guard_span {
        sites.push(make_site(path, text, lines, rs, "zero-residual resume guard"));
    }
    if let Some(ws) = facts.waiter_literal_span {
        sites.push(make_site(path, text, lines, ws, "waiter entry construction and enqueue"));
    }
    if let Some(cs) = facts.cleanup_span {
        sites.push(make_site(path, text, lines, cs, "waiter cleanup removes finished partition entry"));
    }
    if let Some(ss) = facts.scoped_release_span {
        sites.push(make_site(path, text, lines, ss, "scoped release returns permits to allocator"));
    }
    if let Some(bs) = backing_site {
        sites.push(bs);
    }

    Some(SemaphorePoolIr {
        path: path.to_string(),
        pool_name,
        source_digests,
        grant_mode: loop_info.grant_mode,
        partial_retention: loop_info.partial_retention,
        rotation_mode: loop_info.rotation_mode,
        queue_order,
        has_reentrancy_guard,
        has_zero_resume_guard: loop_info.has_zero_resume_guard,
        has_cleanup_delete: facts.has_cleanup_delete,
        cleanup_clears_partial: facts.cleanup_clears_partial || loop_info.loop_clears_partial,
        has_scoped_release: facts.scoped_release_span.is_some(),
        has_admission_check: facts.has_admission_check,
        sites,
        unknown_reasons,
    })
}

fn scope_owns_slot(semantic: &Semantic<'_>, scope_node: oxc_semantic::NodeId, slot: &StateSlot) -> bool {
    let StateSlot::Local(sym) = slot else { return false };
    let decl_node = semantic.scoping().symbol_declaration(*sym);
    let scope_span = semantic.nodes().kind(scope_node).span();
    let decl_span = semantic.nodes().kind(decl_node).span();
    decl_span.start >= scope_span.start && decl_span.end <= scope_span.end
}

fn is_reentrancy_guard_if(semantic: &Semantic<'_>, ifs: &oxc_ast::ast::IfStatement<'_>) -> bool {
    let Expression::UnaryExpression(u) = unwrap_expr(&ifs.test) else { return false };
    if u.operator != UnaryOperator::LogicalNot {
        return false;
    }
    let Some(guard_slot) = expr_to_slot(semantic, &u.argument) else { return false };
    let mut sets_true = false;
    let mut has_finally_false = false;
    visit_stmts_in_stmt(&ifs.consequent, &mut |s| {
        if let Statement::ExpressionStatement(es) = s
            && let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
            && target_to_slot(semantic, &a.left).as_ref() == Some(&guard_slot)
            && matches!(unwrap_expr(&a.right), Expression::BooleanLiteral(b) if b.value)
        {
            sets_true = true;
        }
        if let Statement::TryStatement(t) = s
            && let Some(fin) = &t.finalizer
        {
            for fs in &fin.body {
                if let Statement::ExpressionStatement(es) = fs
                    && let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
                    && target_to_slot(semantic, &a.left).as_ref() == Some(&guard_slot)
                    && matches!(unwrap_expr(&a.right), Expression::BooleanLiteral(b) if !b.value)
                {
                    has_finally_false = true;
                }
            }
        }
    });
    sets_true && has_finally_false
}

fn derive_container_name(semantic: &Semantic<'_>, node_id: oxc_semantic::NodeId) -> String {
    match semantic.nodes().kind(node_id) {
        AstKind::Function(f) => {
            if let Some(id) = &f.id {
                return id.name.to_string();
            }
        }
        AstKind::Class(c) => {
            if let Some(id) = &c.id {
                return id.name.to_string();
            }
        }
        _ => {}
    }
    match semantic.nodes().parent_kind(node_id) {
        AstKind::VariableDeclarator(vd) => {
            if let Some(id) = vd.id.get_binding_identifier() {
                return id.name.to_string();
            }
        }
        AstKind::MethodDefinition(m) => {
            if let Some(name) = prop_key_name(&m.key) {
                return name;
            }
        }
        AstKind::ObjectProperty(p) => {
            if let Some(name) = prop_key_name(&p.key) {
                return name;
            }
        }
        _ => {}
    }
    "permitPool".to_string()
}

fn derive_function_slot(semantic: &Semantic<'_>, node_id: oxc_semantic::NodeId) -> Option<StateSlot> {
    if let AstKind::Function(f) = semantic.nodes().kind(node_id)
        && let Some(id) = &f.id
        && let Some(sym) = id.symbol_id.get()
    {
        return Some(StateSlot::Local(sym));
    }
    match semantic.nodes().parent_kind(node_id) {
        AstKind::VariableDeclarator(vd) => binding_symbol(&vd.id).map(StateSlot::Local),
        AstKind::MethodDefinition(m) => prop_key_name(&m.key).map(StateSlot::Field),
        _ => None,
    }
}

#[derive(Default)]
struct PoolBodyFacts {
    has_pending_increment: bool,
    has_waiter_literal: bool,
    waiter_literal_span: Option<Span>,
    has_cleanup_delete: bool,
    cleanup_span: Option<Span>,
    cleanup_clears_partial: bool,
    scoped_release_span: Option<Span>,
    has_admission_check: bool,
    release_has_await: bool,
    release_in_scheduler: bool,
    external_wake_reason: Option<String>,
    fractional_reason: Option<String>,
    capacity_resize_reason: Option<String>,
}

fn collect_pool_facts(
    semantic: &Semantic<'_>,
    pool_node_id: oxc_semantic::NodeId,
    loop_info: &AllocatorLoopAnalysis,
    release_span: Span,
    release_slot: Option<&StateSlot>,
    facts: &mut PoolBodyFacts,
) {
    let mut waiter_entry_syms: BTreeSet<SymbolId> = BTreeSet::new();
    let mut waiter_resume_spans: Vec<Span> = Vec::new();
    let mut capacity_ceiling_slots: BTreeSet<StateSlot> = BTreeSet::new();
    let mut capacity_ceiling_props: BTreeSet<(SymbolId, String)> = BTreeSet::new();
    let mut slot_write_spans: Vec<(StateSlot, Span, bool)> = Vec::new();
    let mut prop_write_spans: Vec<(SymbolId, String, Span)> = Vec::new();
    let mut acquire_fastpath_slots: BTreeSet<StateSlot> = BTreeSet::new();

    let pool_span = semantic.nodes().kind(pool_node_id).span();
    let mut constructor_span: Option<Span> = None;

    match semantic.nodes().kind(pool_node_id) {
        AstKind::Function(f) => collect_param_capacity_candidates(&f.params.items, &mut capacity_ceiling_slots),
        AstKind::ArrowFunctionExpression(f) => collect_param_capacity_candidates(&f.params.items, &mut capacity_ceiling_slots),
        AstKind::Class(c) => {
            for el in &c.body.body {
                if let ClassElement::MethodDefinition(m) = el
                    && m.kind == MethodDefinitionKind::Constructor
                {
                    constructor_span = Some(m.span);
                    collect_param_capacity_candidates(&m.value.params.items, &mut capacity_ceiling_slots);
                }
            }
        }
        _ => {}
    }

    for node in semantic.nodes().iter() {
        let span = node.kind().span();
        if span.start < pool_span.start || span.end > pool_span.end {
            continue;
        }
        let in_loop = span.start >= loop_info.loop_span.start && span.end <= loop_info.loop_span.end;
        let in_release = span.start >= release_span.start && span.end <= release_span.end;
        let in_constructor = constructor_span.is_some_and(|cs| span.start >= cs.start && span.end <= cs.end);

        match node.kind() {
            AstKind::AwaitExpression(_) if in_release => {
                facts.release_has_await = true;
            }
            AstKind::ObjectExpression(obj) => {
                let mut has_need = false;
                let mut resume_span = None;
                for prop in &obj.properties {
                    match prop {
                        ObjectPropertyKind::ObjectProperty(p) => {
                            if let Some(k) = prop_key_name(&p.key) {
                                if k == loop_info.need_prop {
                                    has_need = true;
                                } else if k == loop_info.resume_prop {
                                    resume_span = Some(p.value.span());
                                }
                            }
                        }
                        ObjectPropertyKind::MethodProperty(m) => {
                            if let Some(k) = prop_key_name(&m.key)
                                && k == loop_info.resume_prop
                            {
                                resume_span = Some(m.span);
                            }
                        }
                        ObjectPropertyKind::SpreadProperty(_) => {}
                    }
                }
                if has_need && let Some(rspan) = resume_span {
                    facts.has_waiter_literal = true;
                    if facts.waiter_literal_span.is_none() {
                        facts.waiter_literal_span = Some(obj.span);
                    }
                    waiter_resume_spans.push(rspan);
                    if let AstKind::VariableDeclarator(vd) = semantic.nodes().parent_kind(node.id())
                        && let Some(sym) = binding_symbol(&vd.id)
                    {
                        waiter_entry_syms.insert(sym);
                    }
                }
            }
            AstKind::AssignmentExpression(a) => {
                if let Some(slot) = target_to_slot(semantic, &a.left) {
                    if !in_constructor {
                        slot_write_spans.push((slot.clone(), a.span, in_release));
                    }
                    if slot == loop_info.pending_slot {
                        if a.operator == AssignmentOperator::Addition
                            || (a.operator == AssignmentOperator::Assign
                                && matches!(unwrap_expr(&a.right), Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition))
                        {
                            facts.has_pending_increment = true;
                            if let Some(reason) = is_fractional_or_non_integer_expr(&a.right)
                                && facts.fractional_reason.is_none()
                            {
                                facts.fractional_reason = Some(reason);
                            }
                            if !in_release
                                && facts.external_wake_reason.is_none()
                                && ancestor_is_external_callback(semantic, node.id(), pool_node_id)
                            {
                                facts.external_wake_reason =
                                    Some("unknown external wake source mutates pending permit balance".to_string());
                            }
                        }
                    } else if loop_info.waiting_slot.as_ref() == Some(&slot)
                        && (a.operator == AssignmentOperator::Addition
                            || (a.operator == AssignmentOperator::Assign
                                && matches!(unwrap_expr(&a.right), Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition)))
                    {
                        facts.has_admission_check = true;
                    } else if loop_info.partial_slot.as_ref() == Some(&slot)
                        && a.operator == AssignmentOperator::Assign
                        && is_undefined_or_null(&a.right)
                        && !in_loop
                    {
                        facts.cleanup_clears_partial = true;
                    } else if !in_release && a.operator == AssignmentOperator::Subtraction {
                        acquire_fastpath_slots.insert(slot.clone());
                    }
                } else if let AssignmentTarget::StaticMemberExpression(m) = &a.left
                    && let Expression::Identifier(obj_id) = unwrap_expr(&m.object)
                    && let Some(obj_sym) = ref_symbol(semantic, obj_id)
                {
                    prop_write_spans.push((obj_sym, m.property.name.to_string(), a.span));
                }
            }
            AstKind::BinaryExpression(b) => {
                if !in_loop
                    && matches!(
                        b.operator,
                        BinaryOperator::GreaterThan
                            | BinaryOperator::GreaterEqualThan
                            | BinaryOperator::LessThan
                            | BinaryOperator::LessEqualThan
                    )
                {
                    facts.has_admission_check = true;
                    let ceiling_expr = match b.operator {
                        BinaryOperator::GreaterThan => Some(&b.right),
                        BinaryOperator::LessThan => Some(&b.left),
                        _ => None,
                    };
                    if let Some(ce) = ceiling_expr {
                        if let Some(s) = expr_to_slot(semantic, ce)
                            && s != loop_info.pending_slot
                            && loop_info.waiting_slot.as_ref() != Some(&s)
                        {
                            capacity_ceiling_slots.insert(s);
                        } else if let Expression::StaticMemberExpression(m) = unwrap_expr(ce)
                            && let Expression::Identifier(obj_id) = unwrap_expr(&m.object)
                            && let Some(obj_sym) = ref_symbol(semantic, obj_id)
                        {
                            capacity_ceiling_props.insert((obj_sym, m.property.name.to_string()));
                        }
                    }
                }
            }
            AstKind::CallExpression(call) => {
                if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) {
                    if (m.property.name == "delete" || m.property.name == "splice")
                        && call.arguments.first().and_then(|a| a.as_expression()).is_some_and(|arg| {
                            matches!(unwrap_expr(arg), Expression::Identifier(id) if ref_symbol(semantic, id).is_some_and(|s| waiter_entry_syms.contains(&s)))
                        })
                    {
                        facts.has_cleanup_delete = true;
                        if facts.cleanup_span.is_none() {
                            facts.cleanup_span = Some(call.span);
                        }
                    }
                    if m.property.name.as_str() == loop_info.resume_prop && !in_loop {
                        let inside_waiter_def = waiter_resume_spans.iter().any(|rs| span.start >= rs.start && span.end <= rs.end);
                        if !inside_waiter_def && facts.external_wake_reason.is_none() {
                            facts.external_wake_reason = Some(format!(
                                "unknown external wake source invokes `.{}()` outside the allocator loop",
                                loop_info.resume_prop
                            ));
                        }
                    }
                }
                if in_release && is_async_scheduler_call(call) {
                    facts.release_in_scheduler = true;
                }
                if let Some(rslot) = release_slot
                    && call_targets_slot(semantic, call, rslot)
                    && !in_release
                    && is_in_scoped_finalizer(semantic, node.id(), pool_node_id)
                    && facts.scoped_release_span.is_none()
                {
                    facts.scoped_release_span = Some(call.span);
                }
            }
            _ => {}
        }
    }

    if !facts.has_cleanup_delete && !waiter_entry_syms.is_empty() {
        for node in semantic.nodes().iter() {
            let span = node.kind().span();
            if span.start < pool_span.start || span.end > pool_span.end {
                continue;
            }
            if let AstKind::CallExpression(call) = node.kind()
                && let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && matches!(m.property.name.as_str(), "delete" | "splice")
                && call.arguments.first().and_then(|a| a.as_expression()).is_some_and(|arg| {
                    matches!(unwrap_expr(arg), Expression::Identifier(id) if ref_symbol(semantic, id).is_some_and(|s| waiter_entry_syms.contains(&s)))
                })
            {
                facts.has_cleanup_delete = true;
                facts.cleanup_span = Some(call.span);
                break;
            }
        }
    }

    for (slot, _wspan, in_rel) in &slot_write_spans {
        if *slot == loop_info.pending_slot
            || loop_info.waiting_slot.as_ref() == Some(slot)
            || loop_info.partial_slot.as_ref() == Some(slot)
            || loop_info.iter_slot.as_ref() == Some(slot)
            || *slot == loop_info.map_slot
        {
            continue;
        }
        if capacity_ceiling_slots.contains(slot) && !acquire_fastpath_slots.contains(slot) && !*in_rel {
            facts.capacity_resize_reason = Some("dynamic capacity resizing mutates total pool capacity after initialization".to_string());
            break;
        }
    }
    if facts.capacity_resize_reason.is_none() {
        for (obj_sym, prop, _) in &prop_write_spans {
            if capacity_ceiling_props.contains(&(*obj_sym, prop.clone())) {
                facts.capacity_resize_reason =
                    Some(format!("dynamic capacity resizing mutates pool capacity property `.{prop}` after initialization"));
                break;
            }
        }
    }
}

fn collect_param_capacity_candidates(params: &[oxc_ast::ast::FormalParameter<'_>], out: &mut BTreeSet<StateSlot>) {
    for p in params {
        if let Some(sym) = binding_symbol(&p.pattern) {
            out.insert(StateSlot::Local(sym));
        }
    }
}

fn call_targets_slot(semantic: &Semantic<'_>, call: &CallExpression<'_>, slot: &StateSlot) -> bool {
    expr_to_slot(semantic, &call.callee).as_ref() == Some(slot)
}

fn is_in_scoped_finalizer(semantic: &Semantic<'_>, node_id: oxc_semantic::NodeId, stop_at: oxc_semantic::NodeId) -> bool {
    for anc in semantic.nodes().ancestors(node_id) {
        if anc.id() == stop_at {
            break;
        }
        match anc.kind() {
            AstKind::TryStatement(t) => {
                if let Some(fin) = &t.finalizer {
                    let nspan = semantic.nodes().kind(node_id).span();
                    if nspan.start >= fin.span.start && nspan.end <= fin.span.end {
                        return true;
                    }
                }
            }
            AstKind::CallExpression(call) => {
                if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                    && matches!(
                        m.property.name.as_str(),
                        "ensuring" | "finally" | "onExit" | "acquireRelease" | "addFinalizer" | "withFinalizer"
                    )
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn ancestor_is_external_callback(semantic: &Semantic<'_>, node_id: oxc_semantic::NodeId, stop_at: oxc_semantic::NodeId) -> bool {
    for anc in semantic.nodes().ancestors(node_id) {
        if anc.id() == stop_at {
            break;
        }
        if let AstKind::CallExpression(call) = anc.kind() {
            if is_async_scheduler_call(call) {
                return true;
            }
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && matches!(m.property.name.as_str(), "on" | "once" | "addEventListener" | "subscribe")
            {
                return true;
            }
        }
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn verify_queue_order(
    semantic: &Semantic<'_>,
    pool_node_id: oxc_semantic::NodeId,
    map_slot: &StateSlot,
    imports: &BTreeMap<SymbolId, String>,
    backing_maps: &BTreeMap<String, BackingMapDelegation>,
    current_path: &str,
    backing_site: &mut Option<SemaphoreSite>,
    source_digests: &mut Vec<(String, String)>,
) -> QueueOrder {
    let init_expr = find_slot_initializer(semantic, pool_node_id, map_slot);
    let Some(init) = init_expr else {
        return QueueOrder::Unresolved { reason: "partition container initialization could not be resolved".to_string() };
    };
    let expr = unwrap_expr(init);
    if is_new_map_expr(expr) {
        return QueueOrder::InsertionOrder { backing: "ECMAScript Map".to_string() };
    }
    if is_new_set_expr(expr) {
        return QueueOrder::InsertionOrder { backing: "ECMAScript Set".to_string() };
    }
    if is_array_init_expr(expr) {
        return QueueOrder::InsertionOrder { backing: "ECMAScript Array".to_string() };
    }

    let callee_sym = match expr {
        Expression::CallExpression(call) => match unwrap_expr(&call.callee) {
            Expression::Identifier(id) => ref_symbol(semantic, id),
            Expression::StaticMemberExpression(m) => {
                if let Expression::Identifier(obj) = unwrap_expr(&m.object) {
                    ref_symbol(semantic, obj)
                } else {
                    None
                }
            }
            _ => None,
        },
        Expression::NewExpression(n) => match unwrap_expr(&n.callee) {
            Expression::Identifier(id) => ref_symbol(semantic, id),
            Expression::StaticMemberExpression(m) => {
                if let Expression::Identifier(obj) = unwrap_expr(&m.object) {
                    ref_symbol(semantic, obj)
                } else {
                    None
                }
            }
            _ => None,
        },
        _ => None,
    };

    if let Some(sym) = callee_sym {
        if let Some(target_path) = imports.get(&sym) {
            if let Some(info) = backing_maps.get(target_path) {
                *backing_site = Some(info.site.clone());
                if !source_digests.iter().any(|(p, _)| p == &info.path) {
                    source_digests.push((info.path.clone(), info.source_digest.clone()));
                }
                return QueueOrder::InsertionOrder { backing: format!("Map-delegated `[Symbol.iterator]` in `{}`", info.path) };
            }
            return QueueOrder::Unresolved {
                reason: format!("imported partition container from `{target_path}` has no verified Map `[Symbol.iterator]` delegation"),
            };
        }

        if let Some(info) = backing_maps.get(current_path) {
            *backing_site = Some(info.site.clone());
            return QueueOrder::InsertionOrder { backing: format!("Map-delegated `[Symbol.iterator]` (`this.{}`)", info.backing_field) };
        }
    }

    QueueOrder::Unresolved {
        reason: "partition container is not a built-in Map/Set/Array or a verified Map-delegated iterator".to_string(),
    }
}

fn find_slot_initializer<'a>(
    semantic: &'a Semantic<'a>,
    pool_node_id: oxc_semantic::NodeId,
    slot: &StateSlot,
) -> Option<&'a Expression<'a>> {
    match slot {
        StateSlot::Local(sym) => {
            let decl = semantic.scoping().symbol_declaration(*sym);
            if let AstKind::VariableDeclarator(vd) = semantic.nodes().kind(decl) {
                return vd.init.as_ref();
            }
            None
        }
        StateSlot::Field(name) => {
            let AstKind::Class(class) = semantic.nodes().kind(pool_node_id) else { return None };
            for el in &class.body.body {
                if let ClassElement::PropertyDefinition(p) = el
                    && prop_key_name(&p.key).as_deref() == Some(name.as_str())
                    && let Some(val) = &p.value
                {
                    return Some(val);
                }
                if let ClassElement::MethodDefinition(m) = el
                    && m.kind == MethodDefinitionKind::Constructor
                    && let Some(body) = &m.value.body
                {
                    for stmt in &body.statements {
                        if let Statement::ExpressionStatement(es) = stmt
                            && let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
                            && a.operator == AssignmentOperator::Assign
                            && target_to_slot(semantic, &a.left).as_ref() == Some(slot)
                        {
                            return Some(&a.right);
                        }
                    }
                }
            }
            None
        }
    }
}

// ---------------------------------------------------------------------------
// Generic Lightweight Statement / Expression Visitors
// ---------------------------------------------------------------------------

fn stmts_contain_await(stmts: &[Statement<'_>]) -> bool {
    let mut found = false;
    for s in stmts {
        visit_exprs_in_stmt(s, &mut |e| {
            if matches!(e, Expression::AwaitExpression(_)) {
                found = true;
            }
        });
    }
    found
}

fn stmts_contain_math_random(stmts: &[Statement<'_>]) -> bool {
    let mut found = false;
    for s in stmts {
        visit_exprs_in_stmt(s, &mut |e| {
            if is_math_random_call(e) {
                found = true;
            }
        });
    }
    found
}

fn visit_stmts_in_stmt<'a>(stmt: &'a Statement<'a>, f: &mut impl FnMut(&'a Statement<'a>)) {
    f(stmt);
    match stmt {
        Statement::BlockStatement(b) => {
            for s in &b.body {
                visit_stmts_in_stmt(s, f);
            }
        }
        Statement::IfStatement(ifs) => {
            visit_stmts_in_stmt(&ifs.consequent, f);
            if let Some(alt) = &ifs.alternate {
                visit_stmts_in_stmt(alt, f);
            }
        }
        Statement::TryStatement(t) => {
            for s in &t.block.body {
                visit_stmts_in_stmt(s, f);
            }
            if let Some(h) = &t.handler {
                for s in &h.body.body {
                    visit_stmts_in_stmt(s, f);
                }
            }
            if let Some(fin) = &t.finalizer {
                for s in &fin.body {
                    visit_stmts_in_stmt(s, f);
                }
            }
        }
        Statement::WhileStatement(w) => visit_stmts_in_stmt(&w.body, f),
        Statement::ForStatement(fs) => visit_stmts_in_stmt(&fs.body, f),
        Statement::ForOfStatement(fs) => visit_stmts_in_stmt(&fs.body, f),
        _ => {}
    }
}

fn visit_exprs_in_stmt<'a>(stmt: &'a Statement<'a>, f: &mut impl FnMut(&'a Expression<'a>)) {
    match stmt {
        Statement::ExpressionStatement(e) => visit_expr(f, &e.expression),
        Statement::VariableDeclaration(vd) => visit_var_decl(f, vd),
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                visit_expr(f, arg);
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                visit_exprs_in_stmt(s, f);
            }
        }
        Statement::IfStatement(ifs) => {
            visit_expr(f, &ifs.test);
            visit_exprs_in_stmt(&ifs.consequent, f);
            if let Some(alt) = &ifs.alternate {
                visit_exprs_in_stmt(alt, f);
            }
        }
        Statement::TryStatement(t) => {
            for s in &t.block.body {
                visit_exprs_in_stmt(s, f);
            }
            if let Some(h) = &t.handler {
                for s in &h.body.body {
                    visit_exprs_in_stmt(s, f);
                }
            }
            if let Some(fin) = &t.finalizer {
                for s in &fin.body {
                    visit_exprs_in_stmt(s, f);
                }
            }
        }
        Statement::WhileStatement(w) => {
            visit_expr(f, &w.test);
            visit_exprs_in_stmt(&w.body, f);
        }
        Statement::ForStatement(fs) => {
            if let Some(t) = &fs.test {
                visit_expr(f, t);
            }
            if let Some(u) = &fs.update {
                visit_expr(f, u);
            }
            visit_exprs_in_stmt(&fs.body, f);
        }
        Statement::ForOfStatement(fs) => {
            visit_expr(f, &fs.right);
            visit_exprs_in_stmt(&fs.body, f);
        }
        Statement::SwitchStatement(sw) => {
            visit_expr(f, &sw.discriminant);
            for case in &sw.cases {
                if let Some(t) = &case.test {
                    visit_expr(f, t);
                }
                for s in &case.consequent {
                    visit_exprs_in_stmt(s, f);
                }
            }
        }
        Statement::ThrowStatement(t) => visit_expr(f, &t.argument),
        _ => {}
    }
}

fn visit_var_decl<'a>(f: &mut impl FnMut(&'a Expression<'a>), vd: &'a VariableDeclaration<'a>) {
    for d in &vd.declarations {
        if let Some(init) = &d.init {
            visit_expr(f, init);
        }
    }
}

fn visit_expr<'a>(f: &mut impl FnMut(&'a Expression<'a>), expr: &'a Expression<'a>) {
    f(expr);
    match expr {
        Expression::ParenthesizedExpression(p) => visit_expr(f, &p.expression),
        Expression::TSAsExpression(t) => visit_expr(f, &t.expression),
        Expression::TSSatisfiesExpression(t) => visit_expr(f, &t.expression),
        Expression::TSNonNullExpression(t) => visit_expr(f, &t.expression),
        Expression::TSTypeAssertion(t) => visit_expr(f, &t.expression),
        Expression::UnaryExpression(u) => visit_expr(f, &u.argument),
        Expression::AwaitExpression(a) => visit_expr(f, &a.argument),
        Expression::BinaryExpression(b) => {
            visit_expr(f, &b.left);
            visit_expr(f, &b.right);
        }
        Expression::LogicalExpression(l) => {
            visit_expr(f, &l.left);
            visit_expr(f, &l.right);
        }
        Expression::ConditionalExpression(c) => {
            visit_expr(f, &c.test);
            visit_expr(f, &c.consequent);
            visit_expr(f, &c.alternate);
        }
        Expression::AssignmentExpression(a) => visit_expr(f, &a.right),
        Expression::SequenceExpression(seq) => {
            for e in &seq.expressions {
                visit_expr(f, e);
            }
        }
        Expression::CallExpression(c) => {
            visit_expr(f, &c.callee);
            for arg in &c.arguments {
                visit_arg(f, arg);
            }
        }
        Expression::NewExpression(n) => {
            visit_expr(f, &n.callee);
            for arg in &n.arguments {
                visit_arg(f, arg);
            }
        }
        Expression::StaticMemberExpression(m) => visit_expr(f, &m.object),
        Expression::ComputedMemberExpression(m) => {
            visit_expr(f, &m.object);
            visit_expr(f, &m.expression);
        }
        Expression::ArrayExpression(arr) => {
            for el in &arr.elements {
                if let Some(e) = el.as_expression() {
                    visit_expr(f, e);
                }
            }
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop {
                    visit_expr(f, &p.value);
                }
            }
        }
        Expression::ArrowFunctionExpression(af) => {
            visit_arrow_body(f, &af.body);
        }
        Expression::FunctionExpression(fe) => {
            visit_fn_body(f, fe);
        }
        _ => {}
    }
}

fn visit_arg<'a>(f: &mut impl FnMut(&'a Expression<'a>), arg: &'a Argument<'a>) {
    if let Some(e) = arg.as_expression() {
        visit_expr(f, e);
    }
}

fn visit_arrow_body<'a>(f: &mut impl FnMut(&'a Expression<'a>), body: &'a ArrowFunctionBody<'a>) {
    match body {
        ArrowFunctionBody::FunctionBody(fb) => {
            for s in &fb.statements {
                visit_exprs_in_stmt(s, f);
            }
        }
        other => {
            if let Some(e) = other.as_expression() {
                visit_expr(f, e);
            }
        }
    }
}

fn visit_fn_body<'a>(f: &mut impl FnMut(&'a Expression<'a>), func: &'a Function<'a>) {
    if let Some(body) = &func.body {
        visit_block_body(f, body);
    }
}

fn visit_block_body<'a>(f: &mut impl FnMut(&'a Expression<'a>), body: &'a FunctionBody<'a>) {
    for s in &body.statements {
        visit_exprs_in_stmt(s, f);
    }
}
