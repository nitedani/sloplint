//! Front-end Oxc AST + resolved-binding extractor for `spent-throttle-handle`.
//!
//! Structurally extracts trailing-delivery one-shot timer throttle wrappers using Oxc AST and
//! resolved `SymbolId` bindings (zero hardcoded repo, file, or identifier names):
//! - clock source (`Date.now()`, saved `Date.now` alias, `performance.now()`, or `globalThis` fallback),
//! - timer registrar (`setTimeout` / verified cross-file or same-file safe-timer adapter returning
//!   standard one-shot `setTimeout` from `globalThis`) and `clearTimeout`,
//! - throttle window constant `ms` (resolved from call sites, default parameters, or constants),
//! - elapsed-time comparison operator (`StrictGt`: `now - last > ms` vs `Gte`: `now - last >= ms`,
//!   plus equivalent rearranged and negated forms),
//! - stored handle variable (`timer`) and guard shape (`timer ??= setTimeout(...)` /
//!   `if (!timer) timer = setTimeout(...)` / `UnconditionalRearm`),
//! - callback clear ordering relative to wrapper re-entry (`ClearBeforeReentry`,
//!   `ClearOnlyOnDispatchBranch`, `ClearAfterReentry`, `NoClear`),
//! - trailing-delivery obligation evidence (buffered state drained by wrapped target or forwarded
//!   update arguments scheduled for deferred re-entry),
//! - soundness blockers (`Unknown`, silent in default CLI): deliberate leading-only throttle
//!   (no deferred `setTimeout`), `setInterval`, unknown/shadowed timer adapters or clock
//!   intrinsics, explicitly cancelled work, non-past `last` initializer, or missing
//!   trailing-delivery obligation.
//!
//! All Oxc AST/semantic inspection stays strictly inside `src/front/`; `src/study/spent_throttle.rs`
//! consumes only the parser-free IR types below.

use crate::front::local::{self, LineIndex};
use crate::model::{FileId, FileKind, Program, RepoPath, Resolution};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, Declaration,
    ExportDefaultDeclarationKind, Expression, FormalParameters, Function, FunctionBody, ImportDeclarationSpecifier, LogicalOperator,
    ObjectPropertyKind, Statement, UnaryOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_semantic::{Semantic, SemanticBuilder, SymbolId};
use oxc_span::{SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];
const MAX_CANDIDATE_FILES: usize = 64;
const DEFAULT_CANONICAL_WINDOW_MS: i64 = 100;

// ---------------------------------------------------------------------------
// Public Parser-Free IR (consumed by `src/study/spent_throttle.rs`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpentThrottleSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ElapsedComparison {
    /// Strict inequality: `now - last > ms` (false at exact deadline `T + ms`).
    StrictGt,
    /// Inclusive inequality: `now - last >= ms` (true at exact deadline `T + ms`).
    Gte,
}

impl ElapsedComparison {
    pub const fn label(self) -> &'static str {
        match self {
            Self::StrictGt => "now - last > ms",
            Self::Gte => "now - last >= ms",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HandleGuardShape {
    /// `timer ??= setTimeout(...)`, `timer ||= setTimeout(...)`, or `if (!timer) timer = setTimeout(...)`.
    NullishAssign,
    /// Unconditional `timer = setTimeout(...)` (or debounce `clearTimeout(timer); timer = setTimeout(...)`).
    UnconditionalRearm,
}

impl HandleGuardShape {
    pub const fn label(self) -> &'static str {
        match self {
            Self::NullishAssign => "nullish-assignment / !handle guard",
            Self::UnconditionalRearm => "unconditional rearm",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CallbackClearOrdering {
    /// Timer callback clears the stored handle before re-entering the throttle wrapper.
    ClearBeforeReentry,
    /// Timer callback re-enters the throttle wrapper without clearing the handle; only the dispatch branch clears it.
    ClearOnlyOnDispatchBranch,
    /// Timer callback re-enters the throttle wrapper first and clears the stored handle only after re-entry returns.
    ClearAfterReentry,
    /// Stored handle is never cleared in either the callback or the dispatch branch.
    NoClear,
}

impl CallbackClearOrdering {
    pub const fn label(self) -> &'static str {
        match self {
            Self::ClearBeforeReentry => "clear-before-reentry",
            Self::ClearOnlyOnDispatchBranch => "clear-only-on-dispatch-branch",
            Self::ClearAfterReentry => "clear-after-reentry",
            Self::NoClear => "no-clear",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClockSource {
    DateNow,
    PerformanceNow,
    GlobalFallbackNow,
}

impl ClockSource {
    pub const fn label(self) -> &'static str {
        match self {
            Self::DateNow => "Date.now()",
            Self::PerformanceNow => "performance.now()",
            Self::GlobalFallbackNow => "performance.now() / Date.now()",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TimerSource {
    GlobalSetTimeout,
    SafeTimerAdapter { helper_name: String, adapter_path: Option<String> },
}

impl TimerSource {
    pub fn label(&self) -> String {
        match self {
            Self::GlobalSetTimeout => "global setTimeout".to_string(),
            Self::SafeTimerAdapter { helper_name, adapter_path: Some(p) } => {
                format!("safe timer adapter `{helper_name}` ({p})")
            }
            Self::SafeTimerAdapter { helper_name, adapter_path: None } => {
                format!("safe timer adapter `{helper_name}`")
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpentThrottleIr {
    pub path: String,
    pub name: String,
    pub source_digests: Vec<(String, String)>,
    pub window_ms: i64,
    pub clock_source: ClockSource,
    pub timer_source: TimerSource,
    pub elapsed_cmp: ElapsedComparison,
    pub guard_shape: HandleGuardShape,
    pub clear_ordering: CallbackClearOrdering,
    pub dispatch_clears_timer: bool,
    pub trailing_obligation: String,
    pub sites: Vec<SpentThrottleSite>,
    pub unknown_reasons: Vec<String>,
}

#[derive(Debug, Clone, Default)]
pub struct SpentThrottleProgramIr {
    pub wrappers: Vec<SpentThrottleIr>,
}

// ---------------------------------------------------------------------------
// Cross-File Verified Safe-Timer Adapter Index
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct VerifiedAdapterExport {
    path: String,
    digest: String,
    helper_name: String,
    site: SpentThrottleSite,
}

struct AdapterIndex {
    /// `(normalized_path, exported_name) -> VerifiedAdapterExport`
    by_path_and_name: BTreeMap<(String, String), VerifiedAdapterExport>,
}

impl AdapterIndex {
    fn build(prod_files: &[(Option<FileId>, RepoPath, &str)]) -> Self {
        let mut by_path_and_name = BTreeMap::new();
        for (_, path, text) in prod_files {
            if !text.contains("setTimeout") || !text.contains("globalThis") {
                continue;
            }
            let allocator = Allocator::default();
            let source_type = SourceType::from_path(path.as_str()).unwrap_or_default();
            let parsed = Parser::new(&allocator, text, source_type).parse();
            if !parsed.diagnostics.is_empty() {
                continue;
            }
            let semantic = SemanticBuilder::new().build(&parsed.program).semantic;
            let lines = LineIndex::new(text);
            let digest = fnv1a_digest(text);
            let found = collect_verified_adapters_in_program(&parsed.program.body, &semantic, path.as_str(), text, &lines, &digest, true);
            for export in found {
                by_path_and_name.insert((path.as_str().to_string(), export.helper_name.clone()), export);
            }
        }
        Self { by_path_and_name }
    }

    fn resolve(&self, resolved_path: Option<&str>, specifier: &str, imported_name: &str) -> Option<VerifiedAdapterExport> {
        if let Some(p) = resolved_path
            && let Some(hit) = self.by_path_and_name.get(&(p.to_string(), imported_name.to_string()))
        {
            return Some(hit.clone());
        }
        // Workspace subpath fallback when no full monorepo package.json exports map is present:
        // accept only if a unique verified adapter file matches the specifier's trailing path segment(s).
        let tail = specifier_path_tail(specifier)?;
        let matches: Vec<&VerifiedAdapterExport> = self
            .by_path_and_name
            .iter()
            .filter(|((path, name), _)| name == imported_name && path_matches_tail(path, &tail))
            .map(|(_, exp)| exp)
            .collect();
        if matches.len() == 1 { Some(matches[0].clone()) } else { None }
    }
}

fn specifier_path_tail(specifier: &str) -> Option<String> {
    let trimmed = specifier.trim_start_matches("./").trim_start_matches("../");
    let stripped = trimmed
        .strip_suffix(".ts")
        .or_else(|| trimmed.strip_suffix(".tsx"))
        .or_else(|| trimmed.strip_suffix(".mts"))
        .or_else(|| trimmed.strip_suffix(".js"))
        .or_else(|| trimmed.strip_suffix(".mjs"))
        .unwrap_or(trimmed);
    let last_seg = stripped.rsplit('/').next()?;
    if last_seg.is_empty() || last_seg.starts_with('@') { None } else { Some(last_seg.to_string()) }
}

fn path_matches_tail(path: &str, tail: &str) -> bool {
    let without_ext = path
        .strip_suffix(".ts")
        .or_else(|| path.strip_suffix(".tsx"))
        .or_else(|| path.strip_suffix(".mts"))
        .or_else(|| path.strip_suffix(".cts"))
        .or_else(|| path.strip_suffix(".js"))
        .or_else(|| path.strip_suffix(".jsx"))
        .or_else(|| path.strip_suffix(".mjs"))
        .or_else(|| path.strip_suffix(".cjs"))
        .unwrap_or(path);
    without_ext == tail || without_ext.ends_with(&format!("/{tail}")) || without_ext.ends_with(&format!("/{tail}/index"))
}

fn collect_verified_adapters_in_program(
    stmts: &[Statement<'_>],
    semantic: &Semantic<'_>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    digest: &str,
    exported_only: bool,
) -> Vec<VerifiedAdapterExport> {
    let mut out = Vec::new();
    let mut local_by_sym: BTreeMap<SymbolId, VerifiedAdapterExport> = BTreeMap::new();

    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(func) => {
                if let Some(id) = &func.id
                    && let Some(body) = &func.body
                    && is_verified_safe_timer_adapter_body(body, semantic)
                {
                    let exp = VerifiedAdapterExport {
                        path: path.to_string(),
                        digest: digest.to_string(),
                        helper_name: id.name.to_string(),
                        site: make_site(path, text, lines, func.span, format!("safe timer adapter `{}`", id.name)),
                    };
                    if let Some(sym) = id.symbol_id.get() {
                        local_by_sym.insert(sym, exp.clone());
                    }
                    if !exported_only {
                        out.push(exp);
                    }
                }
            }
            Statement::VariableDeclaration(vd) => {
                collect_var_adapters(vd, semantic, path, text, lines, digest, exported_only, &mut local_by_sym, &mut out);
            }
            Statement::ExportDeclaration(exp_decl) => match &exp_decl.declaration {
                Declaration::FunctionDeclaration(func) => {
                    if let Some(id) = &func.id
                        && let Some(body) = &func.body
                        && is_verified_safe_timer_adapter_body(body, semantic)
                    {
                        let exp = VerifiedAdapterExport {
                            path: path.to_string(),
                            digest: digest.to_string(),
                            helper_name: id.name.to_string(),
                            site: make_site(path, text, lines, func.span, format!("safe timer adapter `{}`", id.name)),
                        };
                        if let Some(sym) = id.symbol_id.get() {
                            local_by_sym.insert(sym, exp.clone());
                        }
                        out.push(exp);
                    }
                }
                Declaration::VariableDeclaration(vd) => {
                    collect_var_adapters(vd.as_ref(), semantic, path, text, lines, digest, false, &mut local_by_sym, &mut out);
                }
                _ => {}
            },
            Statement::ExportNamedDeclaration(exp_decl) => {
                for spec in &exp_decl.specifiers {
                    if let Some(local_name) = module_export_name_str(&spec.local)
                        && let Some(exported_name) = module_export_name_str(&spec.exported)
                        && let Some(found) = local_by_sym.values().find(|e| e.helper_name == local_name).cloned()
                    {
                        out.push(VerifiedAdapterExport { helper_name: exported_name, ..found });
                    }
                }
            }
            Statement::ExportDefaultDeclaration(exp_def) => {
                if let ExportDefaultDeclarationKind::FunctionDeclaration(func) = &exp_def.declaration
                    && let Some(body) = &func.body
                    && is_verified_safe_timer_adapter_body(body, semantic)
                {
                    let name = func.id.as_ref().map_or_else(|| "default".to_string(), |i| i.name.to_string());
                    out.push(VerifiedAdapterExport {
                        path: path.to_string(),
                        digest: digest.to_string(),
                        helper_name: "default".to_string(),
                        site: make_site(path, text, lines, func.span, format!("safe timer adapter `{name}`")),
                    });
                }
            }
            _ => {}
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn collect_var_adapters(
    vd: &VariableDeclaration<'_>,
    semantic: &Semantic<'_>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    digest: &str,
    exported_only: bool,
    local_by_sym: &mut BTreeMap<SymbolId, VerifiedAdapterExport>,
    out: &mut Vec<VerifiedAdapterExport>,
) {
    for decl in &vd.declarations {
        let Some(init) = &decl.init else { continue };
        let Some(sym) = binding_symbol(&decl.id) else { continue };
        let Some(name) = decl.id.get_binding_identifier().map(|b| b.name.to_string()) else { continue };
        let verified = match unwrap_expr(init) {
            Expression::ArrowFunctionExpression(arrow) => is_verified_safe_timer_adapter_arrow(&arrow.body, semantic),
            Expression::FunctionExpression(func) => func.body.as_ref().is_some_and(|b| is_verified_safe_timer_adapter_body(b, semantic)),
            _ => false,
        };
        if verified {
            let exp = VerifiedAdapterExport {
                path: path.to_string(),
                digest: digest.to_string(),
                helper_name: name.clone(),
                site: make_site(path, text, lines, decl.span, format!("safe timer adapter `{name}`")),
            };
            local_by_sym.insert(sym, exp.clone());
            if !exported_only {
                out.push(exp);
            }
        }
    }
}

fn is_verified_safe_timer_adapter_arrow(body: &ArrowFunctionBody<'_>, semantic: &Semantic<'_>) -> bool {
    match body {
        ArrowFunctionBody::FunctionBody(fb) => is_verified_safe_timer_adapter_body(fb, semantic),
        other => other.as_expression().is_some_and(|expr| expr_is_verified_timer_object(expr, semantic, &BTreeSet::new())),
    }
}

fn expr_is_verified_timer_object(expr: &Expression<'_>, semantic: &Semantic<'_>, safe_set_timeout_syms: &BTreeSet<SymbolId>) -> bool {
    if let Expression::ObjectExpression(obj) = unwrap_expr(expr) {
        for prop in &obj.properties {
            if let ObjectPropertyKind::ObjectProperty(p) = prop
                && local::key_name(&p.key) == Some("setTimeout")
                && expr_is_global_timer_fn(&p.value, "setTimeout", semantic, safe_set_timeout_syms)
            {
                return true;
            }
        }
    }
    false
}

/// Verifies that a timer adapter function returns an object whose `setTimeout` property reads
/// standard one-shot `setTimeout` from unshadowed `globalThis` (including saved-symbol fallback
/// like `(globalThis as any)[SAFE_TIMERS_SYMBOL] || globalThis`).
fn is_verified_safe_timer_adapter_body(body: &FunctionBody<'_>, semantic: &Semantic<'_>) -> bool {
    let mut safe_set_timeout_syms = BTreeSet::new();

    for stmt in &body.statements {
        if let Statement::VariableDeclaration(vd) = stmt {
            for decl in &vd.declarations {
                let Some(init) = &decl.init else { continue };
                if let BindingPattern::ObjectPattern(obj) = &decl.id
                    && expr_is_global_timers_source(init, semantic)
                {
                    for prop in &obj.properties {
                        if local::key_name(&prop.key) == Some("setTimeout")
                            && let Some(sym) = binding_symbol(&prop.value)
                        {
                            safe_set_timeout_syms.insert(sym);
                        }
                    }
                } else if let Some(sym) = binding_symbol(&decl.id)
                    && expr_is_global_timer_fn(init, "setTimeout", semantic, &safe_set_timeout_syms)
                {
                    safe_set_timeout_syms.insert(sym);
                }
            }
        }
    }

    for stmt in &body.statements {
        let ret_expr = match stmt {
            Statement::ReturnStatement(r) => r.argument.as_ref(),
            Statement::ExpressionStatement(e) => Some(&e.expression),
            _ => None,
        };
        let Some(expr) = ret_expr else { continue };
        if expr_is_verified_timer_object(expr, semantic, &safe_set_timeout_syms) {
            return true;
        }
    }

    false
}

fn expr_is_global_timers_source(expr: &Expression<'_>, semantic: &Semantic<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => is_unshadowed_global(id, "globalThis", semantic) || is_unshadowed_global(id, "window", semantic),
        Expression::LogicalExpression(l) if matches!(l.operator, LogicalOperator::Or | LogicalOperator::Coalesce) => {
            expr_is_global_timers_source(&l.right, semantic) || expr_is_global_timers_source(&l.left, semantic)
        }
        Expression::ComputedMemberExpression(m) => expr_is_global_timers_source(&m.object, semantic),
        Expression::StaticMemberExpression(m) => expr_is_global_timers_source(&m.object, semantic),
        _ => false,
    }
}

fn expr_is_global_timer_fn(expr: &Expression<'_>, name: &str, semantic: &Semantic<'_>, safe_syms: &BTreeSet<SymbolId>) -> bool {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => {
            if let Some(sym) = ref_symbol(semantic, id) {
                safe_syms.contains(&sym)
            } else {
                id.name.as_str() == name
            }
        }
        Expression::StaticMemberExpression(m) => m.property.name.as_str() == name && expr_is_global_timers_source(&m.object, semantic),
        Expression::LogicalExpression(l) if matches!(l.operator, LogicalOperator::Or | LogicalOperator::Coalesce) => {
            expr_is_global_timer_fn(&l.right, name, semantic, safe_syms) || expr_is_global_timer_fn(&l.left, name, semantic, safe_syms)
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Public Entry Point
// ---------------------------------------------------------------------------

pub fn extract_program(program: &Program) -> SpentThrottleProgramIr {
    let mut out = SpentThrottleProgramIr::default();

    let path_to_fid: BTreeMap<&str, FileId> = program.files.iter().enumerate().map(|(i, f)| (f.path.as_str(), i)).collect();

    let prod_files: Vec<(Option<FileId>, RepoPath, &str)> = program
        .snapshot
        .texts()
        .filter(|(path, _)| is_candidate_source_path(program, path))
        .map(|(path, text)| (path_to_fid.get(path.as_str()).copied(), path.clone(), text.as_ref()))
        .collect();

    let adapter_index = AdapterIndex::build(&prod_files);

    let mut parsed_count = 0usize;
    for (fid, path, text) in &prod_files {
        if parsed_count >= MAX_CANDIDATE_FILES {
            break;
        }
        if !might_contain_throttle(text) {
            continue;
        }
        parsed_count += 1;
        let spec_map = fid.map(|id| build_spec_map(program, id)).unwrap_or_default();
        extract_file(path.as_str(), text, &spec_map, &adapter_index, &mut out.wrappers);
    }

    out.wrappers.sort_by(|a, b| a.path.cmp(&b.path).then_with(|| a.name.cmp(&b.name)));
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
    if let Some(f) = program.files.iter().find(|f| f.path == *path)
        && matches!(f.kind, FileKind::Generated | FileKind::Test | FileKind::Declaration)
    {
        return false;
    }
    true
}

fn might_contain_throttle(text: &str) -> bool {
    let has_clock = text.contains("Date") || text.contains("performance");
    let has_cmp = text.contains('>') || text.contains('<');
    has_clock && has_cmp
}

fn build_spec_map(program: &Program, fid: FileId) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    let Some(resolutions) = program.resolutions.get(fid) else { return out };
    let file_facts = &program.files[fid];
    for (imp, res) in file_facts.imports.iter().zip(resolutions.iter()) {
        if imp.type_only {
            continue;
        }
        if let Resolution::File(target_path) = res {
            out.insert(imp.specifier.clone(), target_path.as_str().to_string());
        }
    }
    out
}

// ---------------------------------------------------------------------------
// File-Level Resolution & Structural Throttle Extraction
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum ClockResolution {
    Valid(ClockSource),
    Shadowed(String),
}

#[derive(Debug, Clone)]
enum TimerResolution {
    Valid { source: TimerSource, adapter_digest: Option<(String, String)>, adapter_site: Option<SpentThrottleSite> },
    RepeatingInterval,
    ShadowedOrUnknown(String),
}

#[derive(Debug, Clone)]
enum ClearResolution {
    Valid,
    ShadowedOrUnknown(String),
}

#[derive(Debug, Clone)]
struct ImportedBinding {
    specifier: String,
    imported_name: String,
}

#[derive(Debug, Clone)]
struct FactoryCallInfo {
    target_fn_sym: Option<SymbolId>,
    wrapped_sym: Option<SymbolId>,
    wrapped_name: Option<String>,
    delay_ms: Option<i64>,
    delay_invalid: bool,
    call_span: Span,
}

#[derive(Debug, Clone, Default)]
struct FunctionBufferSummary {
    writes_slots: BTreeSet<SymbolId>,
    drains_slots: BTreeSet<SymbolId>,
    calls_syms: BTreeSet<SymbolId>,
}

struct FileEnv<'a> {
    path: &'a str,
    text: &'a str,
    lines: &'a LineIndex<'a>,
    digest: &'a str,
    semantic: &'a Semantic<'a>,
    spec_map: &'a BTreeMap<String, String>,
    adapter_index: &'a AdapterIndex,
    const_ints: BTreeMap<SymbolId, i64>,
    imports: BTreeMap<SymbolId, ImportedBinding>,
    same_file_adapters: BTreeMap<SymbolId, VerifiedAdapterExport>,
    clock_syms: BTreeMap<SymbolId, ClockResolution>,
    set_timeout_syms: BTreeMap<SymbolId, TimerResolution>,
    clear_timeout_syms: BTreeMap<SymbolId, ClearResolution>,
    adapter_obj_syms: BTreeMap<SymbolId, TimerResolution>,
    factory_calls: BTreeMap<SymbolId, Vec<FactoryCallInfo>>,
    fn_buffers: BTreeMap<SymbolId, FunctionBufferSummary>,
    /// Tracks top-level / module-level `let` variables and their initializer kind.
    var_init_is_past_sentinel: BTreeMap<SymbolId, bool>,
    var_decl_span: BTreeMap<SymbolId, Span>,
    /// Symbols whose property `.cancel` is assigned on them (`wrapped.cancel = ...`).
    has_cancel_method: BTreeSet<SymbolId>,
}

fn extract_file(path: &str, text: &str, spec_map: &BTreeMap<String, String>, adapter_index: &AdapterIndex, out: &mut Vec<SpentThrottleIr>) {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return;
    }

    let semantic = SemanticBuilder::new().build(&parsed.program).semantic;
    let lines = LineIndex::new(text);
    let digest = fnv1a_digest(text);

    let mut env = FileEnv {
        path,
        text,
        lines: &lines,
        digest: &digest,
        semantic: &semantic,
        spec_map,
        adapter_index,
        const_ints: BTreeMap::new(),
        imports: BTreeMap::new(),
        same_file_adapters: BTreeMap::new(),
        clock_syms: BTreeMap::new(),
        set_timeout_syms: BTreeMap::new(),
        clear_timeout_syms: BTreeMap::new(),
        adapter_obj_syms: BTreeMap::new(),
        factory_calls: BTreeMap::new(),
        fn_buffers: BTreeMap::new(),
        var_init_is_past_sentinel: BTreeMap::new(),
        var_decl_span: BTreeMap::new(),
        has_cancel_method: BTreeSet::new(),
    };

    // Pass 1: Collect imports, constants, same-file safe timer adapters, clock/timer aliases,
    // factory call sites, and function buffer summaries.
    collect_file_env(&parsed.program.body, &mut env);

    // Pass 2: Extract throttle wrappers (factories returning inner wrapper + standalone functions).
    let mut visited_inner_spans = BTreeSet::new();
    for stmt in &parsed.program.body {
        extract_from_stmt(stmt, &env, &mut visited_inner_spans, out);
    }
}

fn collect_file_env(stmts: &[Statement<'_>], env: &mut FileEnv<'_>) {
    // 1a. Imports & same-file adapters & scalar consts.
    for stmt in stmts {
        match stmt {
            Statement::ImportDeclaration(imp) => {
                if imp.import_kind.is_type() {
                    continue;
                }
                let Some(spec) = imp.source.value.as_str().map(str::to_string) else { continue };
                if let Some(specs) = &imp.specifiers {
                    for s in specs {
                        match s {
                            ImportDeclarationSpecifier::ImportSpecifier(named) => {
                                if named.import_kind.is_type() {
                                    continue;
                                }
                                if let Some(sym) = named.local.symbol_id.get()
                                    && let Some(imported_name) = module_export_name_str(&named.imported)
                                {
                                    env.imports.insert(sym, ImportedBinding { specifier: spec.clone(), imported_name });
                                }
                            }
                            ImportDeclarationSpecifier::ImportDefaultSpecifier(def) => {
                                if let Some(sym) = def.local.symbol_id.get() {
                                    env.imports
                                        .insert(sym, ImportedBinding { specifier: spec.clone(), imported_name: "default".to_string() });
                                }
                            }
                            ImportDeclarationSpecifier::ImportNamespaceSpecifier(_) => {}
                        }
                    }
                }
            }
            Statement::FunctionDeclaration(func) => {
                register_same_file_adapter_fn(func, env);
            }
            Statement::ExportDeclaration(exp) => {
                if let Declaration::FunctionDeclaration(func) = &exp.declaration {
                    register_same_file_adapter_fn(func.as_ref(), env);
                }
            }
            _ => {}
        }
    }

    // 1b. Variable declarations (constants, clock aliases, timer aliases, factory calls, cancel props).
    for stmt in stmts {
        collect_env_stmt(stmt, env);
    }

    // 1c. Function buffer summaries (for trailing-delivery obligation evidence).
    for stmt in stmts {
        collect_fn_buffers_stmt(stmt, env);
    }
}

fn register_same_file_adapter_fn(func: &Function<'_>, env: &mut FileEnv<'_>) {
    if let Some(id) = &func.id
        && let Some(sym) = id.symbol_id.get()
        && let Some(body) = &func.body
        && is_verified_safe_timer_adapter_body(body, env.semantic)
    {
        env.same_file_adapters.insert(
            sym,
            VerifiedAdapterExport {
                path: env.path.to_string(),
                digest: env.digest.to_string(),
                helper_name: id.name.to_string(),
                site: make_site(env.path, env.text, env.lines, func.span, format!("safe timer adapter `{}`", id.name)),
            },
        );
    }
}

fn collect_env_stmt(stmt: &Statement<'_>, env: &mut FileEnv<'_>) {
    match stmt {
        Statement::VariableDeclaration(vd) => collect_env_var_decl(vd, env),
        Statement::ExportDeclaration(exp) => {
            if let Declaration::VariableDeclaration(vd) = &exp.declaration {
                collect_env_var_decl(vd.as_ref(), env);
            }
        }
        Statement::ExpressionStatement(es) => {
            collect_env_expr(&es.expression, env);
        }
        Statement::FunctionDeclaration(func) => {
            if let Some(body) = &func.body {
                for s in &body.statements {
                    collect_env_stmt_shallow(s, env);
                }
            }
        }
        _ => {}
    }
}

fn collect_env_stmt_shallow(stmt: &Statement<'_>, env: &mut FileEnv<'_>) {
    match stmt {
        Statement::VariableDeclaration(vd) => {
            for decl in &vd.declarations {
                if let Some(sym) = binding_symbol(&decl.id) {
                    env.var_decl_span.insert(sym, decl.span);
                    env.var_init_is_past_sentinel.insert(sym, is_past_sentinel_init(decl.init.as_ref(), env));
                }
                if let Some(init) = &decl.init {
                    record_factory_call(decl.id.get_binding_identifier(), init, env);
                }
            }
        }
        Statement::ExpressionStatement(es) => collect_env_expr(&es.expression, env),
        _ => {}
    }
}

fn collect_env_expr(expr: &Expression<'_>, env: &mut FileEnv<'_>) {
    if let Expression::AssignmentExpression(assign) = unwrap_expr(expr)
        && let AssignmentTarget::StaticMemberExpression(m) = &assign.left
        && m.property.name.as_str() == "cancel"
        && let Expression::Identifier(id) = unwrap_expr(&m.object)
        && let Some(sym) = ref_symbol(env.semantic, id)
    {
        env.has_cancel_method.insert(sym);
    }
}

fn collect_env_var_decl(vd: &VariableDeclaration<'_>, env: &mut FileEnv<'_>) {
    for decl in &vd.declarations {
        if let Some(sym) = binding_symbol(&decl.id) {
            env.var_decl_span.insert(sym, decl.span);
            env.var_init_is_past_sentinel.insert(sym, is_past_sentinel_init(decl.init.as_ref(), env));
        }

        let Some(init) = &decl.init else { continue };

        // Same-file arrow/fn adapter declaration
        if let Some(sym) = binding_symbol(&decl.id)
            && let Some(name) = decl.id.get_binding_identifier().map(|b| b.name.to_string())
        {
            let verified_adapter = match unwrap_expr(init) {
                Expression::ArrowFunctionExpression(arrow) => is_verified_safe_timer_adapter_arrow(&arrow.body, env.semantic),
                Expression::FunctionExpression(func) => {
                    func.body.as_ref().is_some_and(|b| is_verified_safe_timer_adapter_body(b, env.semantic))
                }
                _ => false,
            };
            if verified_adapter {
                env.same_file_adapters.insert(
                    sym,
                    VerifiedAdapterExport {
                        path: env.path.to_string(),
                        digest: env.digest.to_string(),
                        helper_name: name.clone(),
                        site: make_site(env.path, env.text, env.lines, decl.span, format!("safe timer adapter `{name}`")),
                    },
                );
            }
        }

        // Scalar integer constants
        if let Some(sym) = binding_symbol(&decl.id)
            && let Some(val) = eval_const_int(init, env)
        {
            env.const_ints.insert(sym, val);
        }

        // Clock alias (`const unixNow = Date.now`, `const now = globalThis.performance ? ... : Date.now`)
        if let Some(sym) = binding_symbol(&decl.id)
            && let Some(clk) = resolve_clock_fn_expr(init, env)
        {
            env.clock_syms.insert(sym, clk);
        }

        // Direct timer alias (`const st = setTimeout`, `const ct = clearTimeout`)
        if let Some(sym) = binding_symbol(&decl.id) {
            if let Some(tr) = resolve_timer_fn_expr(init, env) {
                env.set_timeout_syms.insert(sym, tr);
            }
            if let Some(cr) = resolve_clear_fn_expr(init, env) {
                env.clear_timeout_syms.insert(sym, cr);
            }
            if let Some(ar) = resolve_adapter_call_expr(init, env) {
                env.adapter_obj_syms.insert(sym, ar);
            }
        }

        // Destructured timer adapter (`const { clearTimeout, setTimeout } = getSafeTimers()`)
        if let BindingPattern::ObjectPattern(obj) = &decl.id {
            let adapter_res = resolve_adapter_call_expr(init, env);
            let is_global_obj = expr_is_global_timers_source(init, env.semantic);
            for prop in &obj.properties {
                let Some(key) = local::key_name(&prop.key) else { continue };
                let Some(sym) = binding_symbol(&prop.value) else { continue };
                match key {
                    "setTimeout" => {
                        if let Some(res) = &adapter_res {
                            env.set_timeout_syms.insert(sym, res.clone());
                        } else if is_global_obj {
                            env.set_timeout_syms.insert(
                                sym,
                                TimerResolution::Valid { source: TimerSource::GlobalSetTimeout, adapter_digest: None, adapter_site: None },
                            );
                        } else {
                            env.set_timeout_syms.insert(
                                sym,
                                TimerResolution::ShadowedOrUnknown(
                                    "destructured `setTimeout` comes from an unverified timer adapter".to_string(),
                                ),
                            );
                        }
                    }
                    "setInterval" => {
                        env.set_timeout_syms.insert(sym, TimerResolution::RepeatingInterval);
                    }
                    "clearTimeout" => {
                        if matches!(adapter_res, Some(TimerResolution::Valid { .. })) || is_global_obj {
                            env.clear_timeout_syms.insert(sym, ClearResolution::Valid);
                        } else {
                            env.clear_timeout_syms.insert(
                                sym,
                                ClearResolution::ShadowedOrUnknown(
                                    "destructured `clearTimeout` comes from an unverified timer adapter".to_string(),
                                ),
                            );
                        }
                    }
                    _ => {}
                }
            }
        }

        // Throttle factory call sites (`const sendTasksUpdateThrottled = throttle(sendTasksUpdate, 100)`)
        record_factory_call(decl.id.get_binding_identifier(), init, env);
    }
}

fn record_factory_call(lhs_binding: Option<&oxc_ast::ast::BindingIdentifier<'_>>, init: &Expression<'_>, env: &mut FileEnv<'_>) {
    let Expression::CallExpression(call) = unwrap_expr(init) else { return };
    let Expression::Identifier(callee_id) = unwrap_expr(&call.callee) else { return };
    let Some(factory_sym) = ref_symbol(env.semantic, callee_id) else { return };

    let target_fn_sym = call.arguments.first().and_then(Argument::as_expression).and_then(|e| match unwrap_expr(e) {
        Expression::Identifier(id) => ref_symbol(env.semantic, id),
        _ => None,
    });

    let mut delay_ms = None;
    let mut delay_invalid = false;
    if let Some(arg1) = call.arguments.get(1).and_then(Argument::as_expression)
        && let Some(val) = eval_const_int(arg1, env)
    {
        if val > 1 {
            delay_ms = Some(val);
        } else {
            delay_invalid = true;
        }
    }

    let wrapped_sym = lhs_binding.and_then(|b| b.symbol_id.get());
    let wrapped_name = lhs_binding.map(|b| b.name.to_string());

    env.factory_calls.entry(factory_sym).or_default().push(FactoryCallInfo {
        target_fn_sym,
        wrapped_sym,
        wrapped_name,
        delay_ms,
        delay_invalid,
        call_span: call.span,
    });
}

fn collect_fn_buffers_stmt(stmt: &Statement<'_>, env: &mut FileEnv<'_>) {
    match stmt {
        Statement::FunctionDeclaration(func) => {
            if let Some(id) = &func.id
                && let Some(sym) = id.symbol_id.get()
                && let Some(body) = &func.body
            {
                let mut sum = FunctionBufferSummary::default();
                scan_stmts_for_buffer_ops(&body.statements, env.semantic, &mut sum);
                env.fn_buffers.insert(sym, sum);
            }
        }
        Statement::ExportDeclaration(exp) => match &exp.declaration {
            Declaration::FunctionDeclaration(func) => {
                if let Some(id) = &func.id
                    && let Some(sym) = id.symbol_id.get()
                    && let Some(body) = &func.body
                {
                    let mut sum = FunctionBufferSummary::default();
                    scan_stmts_for_buffer_ops(&body.statements, env.semantic, &mut sum);
                    env.fn_buffers.insert(sym, sum);
                }
            }
            Declaration::VariableDeclaration(vd) => {
                collect_fn_buffers_vd(vd.as_ref(), env);
            }
            _ => {}
        },
        Statement::VariableDeclaration(vd) => collect_fn_buffers_vd(vd, env),
        _ => {}
    }
}

fn collect_fn_buffers_vd(vd: &VariableDeclaration<'_>, env: &mut FileEnv<'_>) {
    for decl in &vd.declarations {
        let Some(sym) = binding_symbol(&decl.id) else { continue };
        let Some(init) = &decl.init else { continue };
        let mut sum = FunctionBufferSummary::default();
        match unwrap_expr(init) {
            Expression::ArrowFunctionExpression(a) => match &a.body {
                ArrowFunctionBody::FunctionBody(fb) => scan_stmts_for_buffer_ops(&fb.statements, env.semantic, &mut sum),
                other => {
                    if let Some(e) = other.as_expression() {
                        scan_expr_for_buffer_ops(e, env.semantic, &mut sum);
                    }
                }
            },
            Expression::FunctionExpression(f) => {
                if let Some(body) = &f.body {
                    scan_stmts_for_buffer_ops(&body.statements, env.semantic, &mut sum);
                }
            }
            _ => continue,
        }
        env.fn_buffers.insert(sym, sum);
    }
}

fn scan_stmts_for_buffer_ops(stmts: &[Statement<'_>], semantic: &Semantic<'_>, sum: &mut FunctionBufferSummary) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => scan_expr_for_buffer_ops(&es.expression, semantic, sum),
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    scan_expr_for_buffer_ops(arg, semantic, sum);
                }
            }
            Statement::IfStatement(if_s) => {
                scan_expr_for_buffer_ops(&if_s.test, semantic, sum);
                scan_stmts_for_buffer_ops(std::slice::from_ref(&if_s.consequent), semantic, sum);
                if let Some(alt) = &if_s.alternate {
                    scan_stmts_for_buffer_ops(std::slice::from_ref(alt), semantic, sum);
                }
            }
            Statement::BlockStatement(b) => scan_stmts_for_buffer_ops(&b.body, semantic, sum),
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let Some(init) = &decl.init {
                        scan_expr_for_buffer_ops(init, semantic, sum);
                    }
                }
            }
            Statement::TryStatement(t) => {
                scan_stmts_for_buffer_ops(&t.block.body, semantic, sum);
                if let Some(h) = &t.handler {
                    scan_stmts_for_buffer_ops(&h.body.body, semantic, sum);
                }
                if let Some(f) = &t.finalizer {
                    scan_stmts_for_buffer_ops(&f.body, semantic, sum);
                }
            }
            _ => {}
        }
    }
}

fn scan_expr_for_buffer_ops(expr: &Expression<'_>, semantic: &Semantic<'_>, sum: &mut FunctionBufferSummary) {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            if let Expression::Identifier(id) = unwrap_expr(&call.callee)
                && let Some(sym) = ref_symbol(semantic, id)
            {
                sum.calls_syms.insert(sym);
            }
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && let Expression::Identifier(obj_id) = unwrap_expr(&m.object)
                && let Some(sym) = ref_symbol(semantic, obj_id)
            {
                match m.property.name.as_str() {
                    "push" | "set" | "add" | "unshift" => {
                        sum.writes_slots.insert(sym);
                    }
                    "clear" | "splice" | "shift" | "pop" => {
                        sum.drains_slots.insert(sym);
                    }
                    _ => {}
                }
            }
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    scan_expr_for_buffer_ops(e, semantic, sum);
                }
            }
        }
        Expression::AssignmentExpression(assign) => {
            // `eventsPacks.length = 0` or `dirty = false` / `dirty = true`
            match &assign.left {
                AssignmentTarget::StaticMemberExpression(m) if m.property.name.as_str() == "length" => {
                    if let Expression::Identifier(obj_id) = unwrap_expr(&m.object)
                        && let Some(sym) = ref_symbol(semantic, obj_id)
                        && is_zero_literal(&assign.right)
                    {
                        sum.drains_slots.insert(sym);
                    }
                }
                AssignmentTarget::AssignmentTargetIdentifier(id) => {
                    if let Some(sym) = ref_symbol(semantic, id) {
                        if is_empty_or_false_reset(&assign.right) {
                            sum.drains_slots.insert(sym);
                        } else {
                            sum.writes_slots.insert(sym);
                        }
                    }
                }
                _ => {}
            }
            scan_expr_for_buffer_ops(&assign.right, semantic, sum);
        }
        Expression::BinaryExpression(b) => {
            scan_expr_for_buffer_ops(&b.left, semantic, sum);
            scan_expr_for_buffer_ops(&b.right, semantic, sum);
        }
        Expression::LogicalExpression(l) => {
            scan_expr_for_buffer_ops(&l.left, semantic, sum);
            scan_expr_for_buffer_ops(&l.right, semantic, sum);
        }
        _ => {}
    }
}

fn is_zero_literal(expr: &Expression<'_>) -> bool {
    matches!(unwrap_expr(expr), Expression::NumericLiteral(n) if n.value == 0.0)
}

fn is_empty_or_false_reset(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::BooleanLiteral(b) => !b.value,
        Expression::NullLiteral(_) => true,
        Expression::Identifier(id) => id.name.as_str() == "undefined",
        Expression::ArrayExpression(arr) => arr.elements.is_empty(),
        Expression::NumericLiteral(n) => n.value == 0.0,
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Clock, Timer, and Adapter Resolution
// ---------------------------------------------------------------------------

fn resolve_clock_fn_expr(expr: &Expression<'_>, env: &FileEnv<'_>) -> Option<ClockResolution> {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(m) if m.property.name.as_str() == "now" => {
            if let Expression::Identifier(obj) = unwrap_expr(&m.object) {
                if obj.name.as_str() == "Date" {
                    return Some(if ref_symbol(env.semantic, obj).is_none() {
                        ClockResolution::Valid(ClockSource::DateNow)
                    } else {
                        ClockResolution::Shadowed("`Date` is shadowed by a local binding".to_string())
                    });
                }
                if obj.name.as_str() == "performance" {
                    return Some(if ref_symbol(env.semantic, obj).is_none() {
                        ClockResolution::Valid(ClockSource::PerformanceNow)
                    } else {
                        ClockResolution::Shadowed("`performance` is shadowed by a local binding".to_string())
                    });
                }
            }
            if let Expression::StaticMemberExpression(inner) = unwrap_expr(&m.object)
                && inner.property.name.as_str() == "performance"
                && let Expression::Identifier(g) = unwrap_expr(&inner.object)
                && (g.name.as_str() == "globalThis" || g.name.as_str() == "window")
            {
                return Some(if ref_symbol(env.semantic, g).is_none() {
                    ClockResolution::Valid(ClockSource::PerformanceNow)
                } else {
                    ClockResolution::Shadowed(format!("`{}` is shadowed by a local binding", g.name))
                });
            }
            None
        }
        Expression::CallExpression(call) => {
            // `performance.now.bind(performance)` or `globalThis.performance.now.bind(...)`
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && m.property.name.as_str() == "bind"
            {
                return resolve_clock_fn_expr(&m.object, env);
            }
            None
        }
        Expression::ConditionalExpression(c) => {
            let cons = resolve_clock_fn_expr(&c.consequent, env);
            let alt = resolve_clock_fn_expr(&c.alternate, env);
            match (cons, alt) {
                (Some(ClockResolution::Shadowed(r)), _) | (_, Some(ClockResolution::Shadowed(r))) => Some(ClockResolution::Shadowed(r)),
                (Some(ClockResolution::Valid(_)), Some(ClockResolution::Valid(_))) => {
                    Some(ClockResolution::Valid(ClockSource::GlobalFallbackNow))
                }
                (Some(v), None) | (None, Some(v)) => Some(v),
                (None, None) => None,
            }
        }
        Expression::ArrowFunctionExpression(arrow) => {
            let expr = match &arrow.body {
                ArrowFunctionBody::FunctionBody(fb) => single_return_expr(fb)?,
                other => other.as_expression()?,
            };
            resolve_clock_call_expr(expr, env)
        }
        Expression::FunctionExpression(func) => {
            let expr = single_return_expr(func.body.as_ref()?)?;
            resolve_clock_call_expr(expr, env)
        }
        _ => None,
    }
}

fn resolve_clock_call_expr(expr: &Expression<'_>, env: &FileEnv<'_>) -> Option<ClockResolution> {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return None };
    if let Some(res) = resolve_clock_fn_expr(&call.callee, env) {
        return Some(res);
    }
    if let Expression::Identifier(id) = unwrap_expr(&call.callee)
        && let Some(sym) = ref_symbol(env.semantic, id)
        && let Some(res) = env.clock_syms.get(&sym)
    {
        return Some(res.clone());
    }
    None
}

fn resolve_adapter_call_expr(expr: &Expression<'_>, env: &FileEnv<'_>) -> Option<TimerResolution> {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return None };
    let Expression::Identifier(id) = unwrap_expr(&call.callee) else { return None };
    let sym = ref_symbol(env.semantic, id)?;

    if let Some(local_adapter) = env.same_file_adapters.get(&sym) {
        return Some(TimerResolution::Valid {
            source: TimerSource::SafeTimerAdapter { helper_name: local_adapter.helper_name.clone(), adapter_path: None },
            adapter_digest: None,
            adapter_site: Some(local_adapter.site.clone()),
        });
    }

    if let Some(imp) = env.imports.get(&sym) {
        let resolved_path = env.spec_map.get(&imp.specifier).map(String::as_str);
        if let Some(verified) = env.adapter_index.resolve(resolved_path, &imp.specifier, &imp.imported_name) {
            return Some(TimerResolution::Valid {
                source: TimerSource::SafeTimerAdapter {
                    helper_name: verified.helper_name.clone(),
                    adapter_path: Some(verified.path.clone()),
                },
                adapter_digest: Some((verified.path.clone(), verified.digest.clone())),
                adapter_site: Some(verified.site.clone()),
            });
        }
        return Some(TimerResolution::ShadowedOrUnknown(format!(
            "imported timer adapter `{}` from `{}` could not be verified as standard one-shot setTimeout",
            imp.imported_name, imp.specifier
        )));
    }

    Some(TimerResolution::ShadowedOrUnknown(format!(
        "local timer helper `{}` could not be verified as standard one-shot setTimeout",
        id.name
    )))
}

fn resolve_timer_fn_expr(expr: &Expression<'_>, env: &FileEnv<'_>) -> Option<TimerResolution> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => {
            if let Some(sym) = ref_symbol(env.semantic, id) {
                if let Some(res) = env.set_timeout_syms.get(&sym) {
                    return Some(res.clone());
                }
                if id.name.as_str() == "setInterval" {
                    return Some(TimerResolution::RepeatingInterval);
                }
                if id.name.as_str() == "setTimeout" {
                    return Some(TimerResolution::ShadowedOrUnknown("`setTimeout` is shadowed by an unverified local binding".to_string()));
                }
                return None;
            }
            match id.name.as_str() {
                "setTimeout" => {
                    Some(TimerResolution::Valid { source: TimerSource::GlobalSetTimeout, adapter_digest: None, adapter_site: None })
                }
                "setInterval" => Some(TimerResolution::RepeatingInterval),
                _ => None,
            }
        }
        Expression::StaticMemberExpression(m) => {
            if let Expression::Identifier(obj) = unwrap_expr(&m.object)
                && let Some(sym) = ref_symbol(env.semantic, obj)
                && let Some(adapter_res) = env.adapter_obj_syms.get(&sym)
            {
                return match m.property.name.as_str() {
                    "setTimeout" => Some(adapter_res.clone()),
                    "setInterval" => Some(TimerResolution::RepeatingInterval),
                    _ => None,
                };
            }
            if expr_is_global_timers_source(&m.object, env.semantic) {
                match m.property.name.as_str() {
                    "setTimeout" => {
                        Some(TimerResolution::Valid { source: TimerSource::GlobalSetTimeout, adapter_digest: None, adapter_site: None })
                    }
                    "setInterval" => Some(TimerResolution::RepeatingInterval),
                    _ => None,
                }
            } else if matches!(m.property.name.as_str(), "setTimeout" | "setInterval") {
                Some(TimerResolution::ShadowedOrUnknown(format!(
                    "timer registrar `.{}` comes from an unverified receiver",
                    m.property.name
                )))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn resolve_clear_fn_expr(expr: &Expression<'_>, env: &FileEnv<'_>) -> Option<ClearResolution> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => {
            if let Some(sym) = ref_symbol(env.semantic, id) {
                if let Some(res) = env.clear_timeout_syms.get(&sym) {
                    return Some(res.clone());
                }
                if id.name.as_str() == "clearTimeout" {
                    return Some(ClearResolution::ShadowedOrUnknown(
                        "`clearTimeout` is shadowed by an unverified local binding".to_string(),
                    ));
                }
                return None;
            }
            if id.name.as_str() == "clearTimeout" { Some(ClearResolution::Valid) } else { None }
        }
        Expression::StaticMemberExpression(m) if m.property.name.as_str() == "clearTimeout" => {
            if let Expression::Identifier(obj) = unwrap_expr(&m.object)
                && let Some(sym) = ref_symbol(env.semantic, obj)
                && matches!(env.adapter_obj_syms.get(&sym), Some(TimerResolution::Valid { .. }))
            {
                return Some(ClearResolution::Valid);
            }
            if expr_is_global_timers_source(&m.object, env.semantic) {
                Some(ClearResolution::Valid)
            } else {
                Some(ClearResolution::ShadowedOrUnknown("`clearTimeout` comes from an unverified receiver".to_string()))
            }
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Throttle Factory & Standalone Wrapper Extraction
// ---------------------------------------------------------------------------

fn extract_from_stmt(
    stmt: &Statement<'_>,
    env: &FileEnv<'_>,
    visited_inner_spans: &mut BTreeSet<(u32, u32)>,
    out: &mut Vec<SpentThrottleIr>,
) {
    match stmt {
        Statement::FunctionDeclaration(func) => {
            if let Some(body) = &func.body {
                let name = func.id.as_ref().map_or_else(|| "<anonymous>".to_string(), |i| i.name.to_string());
                let sym = func.id.as_ref().and_then(|i| i.symbol_id.get());
                try_extract_factory(&name, sym, &func.params, body, func.span, env, visited_inner_spans, out);
                if let Some(inner_sym) = sym
                    && !visited_inner_spans.contains(&(func.span.start, func.span.end))
                {
                    try_extract_standalone(&name, inner_sym, &func.params, body, func.span, env, visited_inner_spans, out);
                }
            }
        }
        Statement::VariableDeclaration(vd) => extract_from_var_decl(vd, env, visited_inner_spans, out),
        Statement::ExportDeclaration(exp) => match &exp.declaration {
            Declaration::FunctionDeclaration(func) => {
                if let Some(body) = &func.body {
                    let name = func.id.as_ref().map_or_else(|| "<anonymous>".to_string(), |i| i.name.to_string());
                    let sym = func.id.as_ref().and_then(|i| i.symbol_id.get());
                    try_extract_factory(&name, sym, &func.params, body, func.span, env, visited_inner_spans, out);
                    if let Some(inner_sym) = sym
                        && !visited_inner_spans.contains(&(func.span.start, func.span.end))
                    {
                        try_extract_standalone(&name, inner_sym, &func.params, body, func.span, env, visited_inner_spans, out);
                    }
                }
            }
            Declaration::VariableDeclaration(vd) => extract_from_var_decl(vd.as_ref(), env, visited_inner_spans, out),
            _ => {}
        },
        Statement::ExportDefaultDeclaration(exp_def) => match &exp_def.declaration {
            ExportDefaultDeclarationKind::FunctionDeclaration(func) => {
                if let Some(body) = &func.body {
                    let name = func.id.as_ref().map_or_else(|| "default".to_string(), |i| i.name.to_string());
                    let sym = func.id.as_ref().and_then(|i| i.symbol_id.get());
                    try_extract_factory(&name, sym, &func.params, body, func.span, env, visited_inner_spans, out);
                    if let Some(inner_sym) = sym
                        && !visited_inner_spans.contains(&(func.span.start, func.span.end))
                    {
                        try_extract_standalone(&name, inner_sym, &func.params, body, func.span, env, visited_inner_spans, out);
                    }
                }
            }
            ExportDefaultDeclarationKind::ArrowFunctionExpression(arrow) => {
                if let ArrowFunctionBody::FunctionBody(fb) = &arrow.body {
                    try_extract_factory("default", None, &arrow.params, fb, arrow.span, env, visited_inner_spans, out);
                }
            }
            ExportDefaultDeclarationKind::FunctionExpression(func) => {
                if let Some(body) = &func.body {
                    let name = func.id.as_ref().map_or_else(|| "default".to_string(), |i| i.name.to_string());
                    let sym = func.id.as_ref().and_then(|i| i.symbol_id.get());
                    try_extract_factory(&name, sym, &func.params, body, func.span, env, visited_inner_spans, out);
                }
            }
            _ => {}
        },
        _ => {}
    }
}

fn extract_from_var_decl(
    vd: &VariableDeclaration<'_>,
    env: &FileEnv<'_>,
    visited_inner_spans: &mut BTreeSet<(u32, u32)>,
    out: &mut Vec<SpentThrottleIr>,
) {
    for decl in &vd.declarations {
        let Some(init) = &decl.init else { continue };
        let Some(name) = decl.id.get_binding_identifier().map(|b| b.name.to_string()) else { continue };
        let sym = binding_symbol(&decl.id);
        match unwrap_expr(init) {
            Expression::ArrowFunctionExpression(arrow) => {
                if let ArrowFunctionBody::FunctionBody(fb) = &arrow.body {
                    try_extract_factory(&name, sym, &arrow.params, fb, arrow.span, env, visited_inner_spans, out);
                    if let Some(inner_sym) = sym
                        && !visited_inner_spans.contains(&(arrow.span.start, arrow.span.end))
                    {
                        try_extract_standalone(&name, inner_sym, &arrow.params, fb, arrow.span, env, visited_inner_spans, out);
                    }
                }
            }
            Expression::FunctionExpression(func) => {
                if let Some(body) = &func.body {
                    try_extract_factory(&name, sym, &func.params, body, func.span, env, visited_inner_spans, out);
                    if let Some(inner_sym) = sym
                        && !visited_inner_spans.contains(&(func.span.start, func.span.end))
                    {
                        try_extract_standalone(&name, inner_sym, &func.params, body, func.span, env, visited_inner_spans, out);
                    }
                }
            }
            _ => {}
        }
    }
}

struct InnerFnInfo<'a> {
    sym: Option<SymbolId>,
    params: &'a FormalParameters<'a>,
    body: &'a FunctionBody<'a>,
    span: Span,
}

#[allow(clippy::too_many_arguments)]
fn try_extract_factory(
    factory_name: &str,
    factory_sym: Option<SymbolId>,
    factory_params: &FormalParameters<'_>,
    factory_body: &FunctionBody<'_>,
    _factory_span: Span,
    env: &FileEnv<'_>,
    visited_inner_spans: &mut BTreeSet<(u32, u32)>,
    out: &mut Vec<SpentThrottleIr>,
) {
    // Collect closure state variables declared directly in `factory_body`.
    let mut closure_vars: BTreeMap<SymbolId, (Span, bool)> = BTreeMap::new();
    let mut local_fns: BTreeMap<SymbolId, InnerFnInfo<'_>> = BTreeMap::new();
    let mut factory_has_cancel = false;

    for stmt in &factory_body.statements {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let Some(sym) = binding_symbol(&decl.id) {
                        closure_vars.insert(sym, (decl.span, is_past_sentinel_init(decl.init.as_ref(), env)));
                        if let Some(init) = &decl.init {
                            match unwrap_expr(init) {
                                Expression::ArrowFunctionExpression(a) => {
                                    if let ArrowFunctionBody::FunctionBody(fb) = &a.body {
                                        local_fns.insert(sym, InnerFnInfo { sym: Some(sym), params: &a.params, body: fb, span: a.span });
                                    }
                                }
                                Expression::FunctionExpression(f) => {
                                    if let Some(b) = &f.body {
                                        let s = f.id.as_ref().and_then(|i| i.symbol_id.get()).unwrap_or(sym);
                                        local_fns.insert(sym, InnerFnInfo { sym: Some(s), params: &f.params, body: b, span: f.span });
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
            Statement::FunctionDeclaration(func) => {
                if let Some(id) = &func.id
                    && let Some(sym) = id.symbol_id.get()
                    && let Some(b) = &func.body
                {
                    local_fns.insert(sym, InnerFnInfo { sym: Some(sym), params: &func.params, body: b, span: func.span });
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::AssignmentExpression(assign) = unwrap_expr(&es.expression)
                    && let AssignmentTarget::StaticMemberExpression(m) = &assign.left
                    && m.property.name.as_str() == "cancel"
                {
                    factory_has_cancel = true;
                }
            }
            _ => {}
        }
    }

    // Find returned inner wrapper function (`return function call(...) { ... } as any`, `return call`, or `return (...) => { ... }`).
    let mut returned_inner: Option<InnerFnInfo<'_>> = None;
    for stmt in &factory_body.statements {
        let Statement::ReturnStatement(ret) = stmt else { continue };
        let Some(arg) = &ret.argument else { continue };
        match unwrap_expr(arg) {
            Expression::FunctionExpression(func) => {
                if let Some(body) = &func.body {
                    let sym = func.id.as_ref().and_then(|i| i.symbol_id.get());
                    returned_inner = Some(InnerFnInfo { sym, params: &func.params, body, span: func.span });
                    break;
                }
            }
            Expression::ArrowFunctionExpression(arrow) => {
                if let ArrowFunctionBody::FunctionBody(fb) = &arrow.body {
                    returned_inner = Some(InnerFnInfo { sym: None, params: &arrow.params, body: fb, span: arrow.span });
                    break;
                }
            }
            Expression::Identifier(id) => {
                if let Some(sym) = ref_symbol(env.semantic, id)
                    && let Some(info) = local_fns.get(&sym)
                {
                    returned_inner = Some(InnerFnInfo { sym: info.sym, params: info.params, body: info.body, span: info.span });
                    break;
                }
            }
            Expression::ObjectExpression(obj) => {
                // e.g. `return { call, cancel }` -> explicit cancellation surface
                for p in &obj.properties {
                    if let ObjectPropertyKind::ObjectProperty(prop) = p
                        && local::key_name(&prop.key) == Some("cancel")
                    {
                        factory_has_cancel = true;
                    }
                }
            }
            _ => {}
        }
    }

    let Some(inner) = returned_inner else { return };
    visited_inner_spans.insert((inner.span.start, inner.span.end));

    // Extract factory `fn` param and `ms` param (with optional default integer value).
    let fn_param_sym = factory_params.items.first().and_then(|p| binding_symbol(&p.pattern));
    let (ms_param_sym, ms_default) = factory_params
        .items
        .get(1)
        .map(|p| {
            let sym = binding_symbol(&p.pattern);
            let default_val = p.initializer.as_deref().and_then(|e| eval_const_int(e, env)).or_else(|| match &p.pattern {
                BindingPattern::AssignmentPattern(ap) => eval_const_int(&ap.right, env),
                _ => None,
            });
            (sym, default_val)
        })
        .unwrap_or((None, None));

    // Check if any factory call site attaches `.cancel` on the returned wrapper.
    let calls = factory_sym.and_then(|s| env.factory_calls.get(&s)).map(Vec::as_slice).unwrap_or(&[]);
    if calls.iter().any(|c| c.wrapped_sym.is_some_and(|ws| env.has_cancel_method.contains(&ws))) {
        factory_has_cancel = true;
    }

    if let Some(ir) = analyze_throttle_wrapper(
        factory_name,
        &inner,
        fn_param_sym,
        ms_param_sym,
        ms_default,
        &closure_vars,
        calls,
        factory_has_cancel,
        env,
    ) {
        out.push(ir);
    }
}

#[allow(clippy::too_many_arguments)]
fn try_extract_standalone(
    fn_name: &str,
    fn_sym: SymbolId,
    params: &FormalParameters<'_>,
    body: &FunctionBody<'_>,
    span: Span,
    env: &FileEnv<'_>,
    visited_inner_spans: &mut BTreeSet<(u32, u32)>,
    out: &mut Vec<SpentThrottleIr>,
) {
    let inner = InnerFnInfo { sym: Some(fn_sym), params, body, span };
    let module_vars: BTreeMap<SymbolId, (Span, bool)> =
        env.var_decl_span.iter().map(|(&s, &sp)| (s, (sp, env.var_init_is_past_sentinel.get(&s).copied().unwrap_or(true)))).collect();
    let has_cancel = env.has_cancel_method.contains(&fn_sym);
    if let Some(ir) = analyze_throttle_wrapper(fn_name, &inner, None, None, None, &module_vars, &[], has_cancel, env) {
        visited_inner_spans.insert((span.start, span.end));
        out.push(ir);
    }
}

// ---------------------------------------------------------------------------
// Core Structural Analysis of a Throttle Wrapper Body
// ---------------------------------------------------------------------------

struct ElapsedMatch<'a> {
    if_span: Span,
    last_sym: SymbolId,
    ms_expr: &'a Expression<'a>,
    elapsed_cmp: ElapsedComparison,
    dispatch_stmts: Vec<&'a Statement<'a>>,
    defer_stmts: Vec<&'a Statement<'a>>,
    inline_clock: Option<ClockResolution>,
}

struct TimerScheduleMatch<'a> {
    reg_span: Span,
    timer_sym: Option<SymbolId>,
    guard_shape: HandleGuardShape,
    timer_res: TimerResolution,
    call: &'a CallExpression<'a>,
}

#[allow(clippy::too_many_arguments)]
fn analyze_throttle_wrapper(
    wrapper_name: &str,
    inner: &InnerFnInfo<'_>,
    fn_param_sym: Option<SymbolId>,
    ms_param_sym: Option<SymbolId>,
    ms_default: Option<i64>,
    state_vars: &BTreeMap<SymbolId, (Span, bool)>,
    factory_calls: &[FactoryCallInfo],
    has_explicit_cancel: bool,
    env: &FileEnv<'_>,
) -> Option<SpentThrottleIr> {
    let mut blockers: Vec<String> = Vec::new();
    let mut clock_res: Option<ClockResolution> = None;
    let mut now_syms: BTreeSet<SymbolId> = BTreeSet::new();
    let mut elapsed_var_map: BTreeMap<SymbolId, (SymbolId, Span)> = BTreeMap::new(); // `const elapsed = now - last`

    // 1. Scan body for clock read (`const now = unixNow()` / `Date.now()` / `performance.now()`),
    //    `const elapsed = now - last`, and explicit cancellation checks (`if (cancelled) return` / `signal?.aborted`).
    let mut body_has_cancel_guard = has_explicit_cancel;
    for stmt in &inner.body.statements {
        if stmt_has_abort_or_cancel_guard(stmt) {
            body_has_cancel_guard = true;
        }
        if let Statement::VariableDeclaration(vd) = stmt {
            for decl in &vd.declarations {
                let Some(sym) = binding_symbol(&decl.id) else { continue };
                let Some(init) = &decl.init else { continue };
                if let Some(cr) = resolve_clock_call_expr(init, env) {
                    now_syms.insert(sym);
                    clock_res = Some(cr);
                } else if let Expression::BinaryExpression(b) = unwrap_expr(init)
                    && b.operator == BinaryOperator::Subtraction
                    && expr_is_now(&b.left, &now_syms, env).is_some()
                    && let Expression::Identifier(last_id) = unwrap_expr(&b.right)
                    && let Some(last_sym) = ref_symbol(env.semantic, last_id)
                    && state_vars.contains_key(&last_sym)
                {
                    elapsed_var_map.insert(sym, (last_sym, decl.span));
                }
            }
        }
    }

    // 2. Find elapsed-time `if` statement (`now - last > ms`, `now - last >= ms`, or negated).
    let elapsed_match = find_elapsed_branch(&inner.body.statements, &now_syms, &elapsed_var_map, state_vars, env)?;

    if clock_res.is_none() {
        clock_res = elapsed_match.inline_clock.clone();
    }

    let clock_source = match clock_res {
        Some(ClockResolution::Valid(src)) => src,
        Some(ClockResolution::Shadowed(reason)) => {
            blockers.push(reason);
            ClockSource::DateNow
        }
        None => return None,
    };

    // Verify `last` state variable is initialized to a past sentinel (e.g. `0`, `-Infinity`, `undefined`).
    if let Some((_, is_past)) = state_vars.get(&elapsed_match.last_sym)
        && !*is_past
    {
        blockers.push("last dispatch timestamp is not initialized to a past sentinel".to_string());
    }

    // 3. Verify dispatch branch updates `last` and invokes target `fn` (or drains buffered state).
    let dispatch_updates_last = stmts_assign_sym(&elapsed_match.dispatch_stmts, elapsed_match.last_sym, env.semantic);
    if !dispatch_updates_last {
        return None;
    }

    let dispatch_invokes_target = match fn_param_sym {
        Some(fn_sym) => stmts_call_sym(&elapsed_match.dispatch_stmts, fn_sym, env.semantic),
        None => stmts_have_any_call(&elapsed_match.dispatch_stmts),
    };
    if !dispatch_invokes_target {
        return None;
    }

    // 4. Resolve throttle window `W` (ms).
    let window_ms = resolve_window_ms(elapsed_match.ms_expr, ms_param_sym, ms_default, factory_calls, env, &mut blockers);

    // 5. Inspect deferred branch for timer registration (`setTimeout` / `setInterval` / leading-only).
    let schedule_opt = find_timer_schedule(&elapsed_match.defer_stmts, state_vars, env);

    let Some(schedule) = schedule_opt else {
        // Leading-only throttle (no deferred `setTimeout` at all) -> emit `Unknown` (`0` CLI findings).
        let primary_site =
            make_site(env.path, env.text, env.lines, elapsed_match.if_span, format!("leading-only elapsed check in `{wrapper_name}`"));
        return Some(SpentThrottleIr {
            path: env.path.to_string(),
            name: wrapper_name.to_string(),
            source_digests: vec![(env.path.to_string(), env.digest.to_string())],
            window_ms,
            clock_source,
            timer_source: TimerSource::GlobalSetTimeout,
            elapsed_cmp: elapsed_match.elapsed_cmp,
            guard_shape: HandleGuardShape::NullishAssign,
            clear_ordering: CallbackClearOrdering::ClearBeforeReentry,
            dispatch_clears_timer: false,
            trailing_obligation: "none (leading-only throttle)".to_string(),
            sites: vec![primary_site],
            unknown_reasons: vec!["leading-only throttle without deferred trailing setTimeout".to_string()],
        });
    };

    if body_has_cancel_guard {
        blockers.push("throttle work can be explicitly cancelled".to_string());
    }

    let mut source_digests = vec![(env.path.to_string(), env.digest.to_string())];
    let mut extra_sites: Vec<SpentThrottleSite> = Vec::new();

    let timer_source = match schedule.timer_res {
        TimerResolution::Valid { source, adapter_digest, adapter_site } => {
            if let Some(d) = adapter_digest {
                source_digests.push(d);
            }
            if let Some(s) = adapter_site {
                extra_sites.push(s);
            }
            source
        }
        TimerResolution::RepeatingInterval => {
            blockers.push("uses repeating setInterval instead of one-shot setTimeout".to_string());
            TimerSource::GlobalSetTimeout
        }
        TimerResolution::ShadowedOrUnknown(reason) => {
            blockers.push(reason);
            TimerSource::GlobalSetTimeout
        }
    };

    // 6. Verify timer delay argument matches the throttle window `ms`.
    let delay_arg_matches = schedule
        .call
        .arguments
        .get(1)
        .and_then(Argument::as_expression)
        .is_some_and(|arg| expr_matches_window(arg, elapsed_match.ms_expr, ms_param_sym, window_ms, env));
    if !delay_arg_matches {
        blockers.push("timer delay argument does not match the throttle window `ms`".to_string());
    }

    // 7. Inspect dispatch branch for `clearTimeout(timer)` and `timer = undefined/null`.
    let (dispatch_clears_timer, clear_blocker) = stmts_check_clear_timeout(&elapsed_match.dispatch_stmts, schedule.timer_sym, env);
    if let Some(b) = clear_blocker {
        blockers.push(b);
    }
    let dispatch_clears_handle =
        schedule.timer_sym.is_some_and(|tsym| stmts_clear_handle(&elapsed_match.dispatch_stmts, tsym, env.semantic));

    // 8. Analyze callback argument (`setTimeout(cb, ms, ...)`) for re-entry and handle-clear order.
    let cb_arg = schedule.call.arguments.first().and_then(Argument::as_expression);
    let clear_ordering = match cb_arg {
        Some(cb) => match classify_callback(cb, inner.sym, fn_param_sym, schedule.timer_sym, dispatch_clears_handle, env.semantic) {
            CallbackClass::Reentry(ord) => ord,
            CallbackClass::DirectTargetFlush { clears_handle } => {
                // Direct flush of `fn(...)` does not re-enter the elapsed-time check at `T + ms`.
                if clears_handle {
                    CallbackClearOrdering::ClearBeforeReentry
                } else {
                    blockers.push("timer callback flushes target directly without re-entering throttle wrapper".to_string());
                    CallbackClearOrdering::ClearBeforeReentry
                }
            }
            CallbackClass::CooldownOnly => {
                blockers.push("timer callback only resets cooldown handle without trailing delivery".to_string());
                CallbackClearOrdering::ClearBeforeReentry
            }
            CallbackClass::Unknown(reason) => {
                blockers.push(reason);
                CallbackClearOrdering::ClearBeforeReentry
            }
        },
        None => {
            blockers.push("setTimeout call is missing callback argument".to_string());
            CallbackClearOrdering::ClearBeforeReentry
        }
    };

    // 9. Verify trailing-delivery obligation evidence.
    let (trailing_obligation, obligation_site) = check_trailing_obligation(inner, schedule.call, factory_calls, env, &mut blockers);

    // Deduplicate blockers deterministically.
    let mut seen = BTreeSet::new();
    blockers.retain(|b| seen.insert(b.clone()));

    // Assemble evidence sites: primary at skipped-rearm / deferred `setTimeout`, then dispatch branch,
    // handle declaration, caller / obligation site, and cross-file adapter site.
    let mut sites = Vec::new();
    sites.push(make_site(
        env.path,
        env.text,
        env.lines,
        schedule.reg_span,
        format!("deferred one-shot timer registration in `{wrapper_name}`"),
    ));
    sites.push(make_site(
        env.path,
        env.text,
        env.lines,
        elapsed_match.if_span,
        format!("elapsed-time check (`{}`) and dispatch branch", elapsed_match.elapsed_cmp.label()),
    ));
    if let Some(tsym) = schedule.timer_sym
        && let Some((decl_span, _)) = state_vars.get(&tsym)
    {
        sites.push(make_site(env.path, env.text, env.lines, *decl_span, "stored timer handle slot".to_string()));
    }
    if let Some(site) = obligation_site {
        sites.push(site);
    }
    sites.extend(extra_sites);

    Some(SpentThrottleIr {
        path: env.path.to_string(),
        name: wrapper_name.to_string(),
        source_digests,
        window_ms,
        clock_source,
        timer_source,
        elapsed_cmp: elapsed_match.elapsed_cmp,
        guard_shape: schedule.guard_shape,
        clear_ordering,
        dispatch_clears_timer,
        trailing_obligation,
        sites,
        unknown_reasons: blockers,
    })
}

fn resolve_window_ms(
    ms_expr: &Expression<'_>,
    ms_param_sym: Option<SymbolId>,
    ms_default: Option<i64>,
    factory_calls: &[FactoryCallInfo],
    env: &FileEnv<'_>,
    blockers: &mut Vec<String>,
) -> i64 {
    if let Some(val) = eval_const_int(ms_expr, env) {
        if val > 1 {
            return val;
        }
        blockers.push(format!("throttle window `{val}ms` must be > 1ms"));
        return DEFAULT_CANONICAL_WINDOW_MS;
    }

    if let Some(ms_sym) = ms_param_sym
        && expr_is_symbol(ms_expr, ms_sym, env.semantic)
    {
        if factory_calls.iter().any(|c| c.delay_invalid) {
            blockers.push("throttle call site passes non-positive or <= 1ms delay".to_string());
            return DEFAULT_CANONICAL_WINDOW_MS;
        }
        if let Some(d) = factory_calls.iter().find_map(|c| c.delay_ms) {
            return d;
        }
        if let Some(d) = ms_default {
            if d > 1 {
                return d;
            }
            blockers.push(format!("default throttle window `{d}ms` must be > 1ms"));
        }
        return DEFAULT_CANONICAL_WINDOW_MS;
    }

    blockers.push("throttle window duration could not be resolved to a positive constant or parameter".to_string());
    DEFAULT_CANONICAL_WINDOW_MS
}

fn expr_matches_window(
    arg: &Expression<'_>,
    ms_expr: &Expression<'_>,
    ms_param_sym: Option<SymbolId>,
    window_ms: i64,
    env: &FileEnv<'_>,
) -> bool {
    if let Some(val) = eval_const_int(arg, env) {
        return val == window_ms;
    }
    if let Some(ms_sym) = ms_param_sym
        && expr_is_symbol(arg, ms_sym, env.semantic)
    {
        return true;
    }
    if let (Expression::Identifier(a), Expression::Identifier(b)) = (unwrap_expr(arg), unwrap_expr(ms_expr))
        && let (Some(sa), Some(sb)) = (ref_symbol(env.semantic, a), ref_symbol(env.semantic, b))
    {
        return sa == sb;
    }
    false
}

fn check_trailing_obligation(
    inner: &InnerFnInfo<'_>,
    timer_call: &CallExpression<'_>,
    factory_calls: &[FactoryCallInfo],
    env: &FileEnv<'_>,
    blockers: &mut Vec<String>,
) -> (String, Option<SpentThrottleSite>) {
    // 1. Strongest evidence: a factory call site binds `wrapped = throttle(targetFn, delay)` where
    //    `targetFn` drains a buffer written by a caller of `wrapped` (Vitest `run.ts` shape).
    for fc in factory_calls {
        let Some(target_sym) = fc.target_fn_sym else { continue };
        let Some(target_buf) = env.fn_buffers.get(&target_sym) else { continue };
        let has_matching_writer = fc.wrapped_sym.is_some_and(|wsym| {
            env.fn_buffers
                .values()
                .any(|caller_buf| caller_buf.calls_syms.contains(&wsym) && !caller_buf.writes_slots.is_disjoint(&target_buf.drains_slots))
        });
        if has_matching_writer {
            let label = match &fc.wrapped_name {
                Some(w) => format!("buffered updates flushed through `{w}`"),
                None => "buffered updates flushed through throttled wrapper".to_string(),
            };
            let site = make_site(env.path, env.text, env.lines, fc.call_span, label.clone());
            return (label, Some(site));
        }
        if !target_buf.drains_slots.is_empty() {
            let label = match &fc.wrapped_name {
                Some(w) => format!("deferred trailing flush via `{w}`"),
                None => "deferred trailing flush via throttled wrapper".to_string(),
            };
            let site = make_site(env.path, env.text, env.lines, fc.call_span, label.clone());
            return (label, Some(site));
        }
    }

    // 2. Standalone throttle whose own body drains a buffer written by another caller in the file.
    if let Some(inner_sym) = inner.sym
        && let Some(inner_buf) = env.fn_buffers.get(&inner_sym)
        && !inner_buf.drains_slots.is_empty()
    {
        let has_writer = env.fn_buffers.iter().any(|(&caller_sym, cb)| {
            caller_sym != inner_sym && cb.calls_syms.contains(&inner_sym) && !cb.writes_slots.is_disjoint(&inner_buf.drains_slots)
        });
        if has_writer {
            return ("buffered state written by callers and drained on throttled flush".to_string(), None);
        }
    }

    // 3. Wrapper forwards arguments (`...args` or parameters) into the deferred `setTimeout` callback.
    let inner_param_syms: BTreeSet<SymbolId> = inner
        .params
        .items
        .iter()
        .filter_map(|p| binding_symbol(&p.pattern))
        .chain(inner.params.rest.iter().filter_map(|r| binding_symbol(&r.rest.argument)))
        .collect();
    let forwards_args = !inner_param_syms.is_empty()
        && timer_call.arguments.iter().any(|arg| match arg {
            Argument::SpreadElement(s) => expr_refs_any_sym(&s.argument, &inner_param_syms, env.semantic),
            other => other.as_expression().is_some_and(|e| expr_refs_any_sym(e, &inner_param_syms, env.semantic)),
        });
    if forwards_args {
        let site = factory_calls
            .first()
            .map(|fc| make_site(env.path, env.text, env.lines, fc.call_span, "throttled wrapper instantiation".to_string()));
        return ("wrapper buffers call arguments for deferred trailing delivery".to_string(), site);
    }

    blockers.push("missing trailing-delivery obligation evidence (no buffered updates or forwarded arguments)".to_string());
    ("unverified trailing-delivery obligation".to_string(), None)
}

// ---------------------------------------------------------------------------
// Elapsed-Time Branch Matching
// ---------------------------------------------------------------------------

fn find_elapsed_branch<'a>(
    stmts: &'a [Statement<'a>],
    now_syms: &BTreeSet<SymbolId>,
    elapsed_var_map: &BTreeMap<SymbolId, (SymbolId, Span)>,
    state_vars: &BTreeMap<SymbolId, (Span, bool)>,
    env: &FileEnv<'_>,
) -> Option<ElapsedMatch<'a>> {
    for (idx, stmt) in stmts.iter().enumerate() {
        let Statement::IfStatement(if_s) = stmt else { continue };
        let Some((last_sym, ms_expr, cmp, dispatch_on_consequent, inline_clock)) =
            match_elapsed_test(&if_s.test, now_syms, elapsed_var_map, state_vars, env)
        else {
            continue;
        };

        let cons_stmts = flatten_stmt(&if_s.consequent);
        let tail_stmts: Vec<&Statement<'a>> = stmts[idx + 1..].iter().collect();

        let (dispatch_stmts, defer_stmts) = if dispatch_on_consequent {
            let mut defer = Vec::new();
            if let Some(alt) = &if_s.alternate {
                defer.extend(flatten_stmt(alt));
            }
            if stmts_always_return(&cons_stmts) || if_s.alternate.is_none() {
                defer.extend(tail_stmts);
            }
            (cons_stmts, defer)
        } else {
            // Negated condition: `if (now - last <= ms) { schedule; return } dispatch`
            let mut dispatch = Vec::new();
            if let Some(alt) = &if_s.alternate {
                dispatch.extend(flatten_stmt(alt));
            }
            if stmts_always_return(&cons_stmts) || if_s.alternate.is_none() {
                dispatch.extend(tail_stmts);
            }
            (dispatch, cons_stmts)
        };

        return Some(ElapsedMatch { if_span: if_s.span, last_sym, ms_expr, elapsed_cmp: cmp, dispatch_stmts, defer_stmts, inline_clock });
    }
    None
}

/// Returns `(last_sym, ms_expr, elapsed_cmp, dispatch_on_consequent, inline_clock)`.
#[allow(clippy::type_complexity)]
fn match_elapsed_test<'a>(
    expr: &'a Expression<'a>,
    now_syms: &BTreeSet<SymbolId>,
    elapsed_var_map: &BTreeMap<SymbolId, (SymbolId, Span)>,
    state_vars: &BTreeMap<SymbolId, (Span, bool)>,
    env: &FileEnv<'_>,
) -> Option<(SymbolId, &'a Expression<'a>, ElapsedComparison, bool, Option<ClockResolution>)> {
    match unwrap_expr(expr) {
        // Support `!last || now - last > ms` / `last === 0 || now - last > ms`
        Expression::LogicalExpression(l) if l.operator == LogicalOperator::Or => {
            match_elapsed_test(&l.right, now_syms, elapsed_var_map, state_vars, env)
                .or_else(|| match_elapsed_test(&l.left, now_syms, elapsed_var_map, state_vars, env))
        }
        Expression::BinaryExpression(b) => {
            // Pattern A: `(now - last) <op> ms` or `elapsed <op> ms`
            if let Some((last_sym, inline_clk)) = extract_now_minus_last(&b.left, now_syms, elapsed_var_map, state_vars, env) {
                return match b.operator {
                    BinaryOperator::GreaterThan => Some((last_sym, &b.right, ElapsedComparison::StrictGt, true, inline_clk)),
                    BinaryOperator::GreaterEqualThan => Some((last_sym, &b.right, ElapsedComparison::Gte, true, inline_clk)),
                    BinaryOperator::LessEqualThan => Some((last_sym, &b.right, ElapsedComparison::StrictGt, false, inline_clk)),
                    BinaryOperator::LessThan => Some((last_sym, &b.right, ElapsedComparison::Gte, false, inline_clk)),
                    _ => None,
                };
            }
            // Pattern B: `ms <op> (now - last)`
            if let Some((last_sym, inline_clk)) = extract_now_minus_last(&b.right, now_syms, elapsed_var_map, state_vars, env) {
                return match b.operator {
                    BinaryOperator::LessThan => Some((last_sym, &b.left, ElapsedComparison::StrictGt, true, inline_clk)),
                    BinaryOperator::LessEqualThan => Some((last_sym, &b.left, ElapsedComparison::Gte, true, inline_clk)),
                    BinaryOperator::GreaterEqualThan => Some((last_sym, &b.left, ElapsedComparison::StrictGt, false, inline_clk)),
                    BinaryOperator::GreaterThan => Some((last_sym, &b.left, ElapsedComparison::Gte, false, inline_clk)),
                    _ => None,
                };
            }
            // Pattern C: `now <op> (last + ms)`
            if let Some(inline_clk) = expr_is_now(&b.left, now_syms, env)
                && let Some((last_sym, ms_expr)) = extract_last_plus_ms(&b.right, state_vars, env)
            {
                return match b.operator {
                    BinaryOperator::GreaterThan => Some((last_sym, ms_expr, ElapsedComparison::StrictGt, true, inline_clk)),
                    BinaryOperator::GreaterEqualThan => Some((last_sym, ms_expr, ElapsedComparison::Gte, true, inline_clk)),
                    BinaryOperator::LessEqualThan => Some((last_sym, ms_expr, ElapsedComparison::StrictGt, false, inline_clk)),
                    BinaryOperator::LessThan => Some((last_sym, ms_expr, ElapsedComparison::Gte, false, inline_clk)),
                    _ => None,
                };
            }
            // Pattern D: `(last + ms) <op> now`
            if let Some(inline_clk) = expr_is_now(&b.right, now_syms, env)
                && let Some((last_sym, ms_expr)) = extract_last_plus_ms(&b.left, state_vars, env)
            {
                return match b.operator {
                    BinaryOperator::LessThan => Some((last_sym, ms_expr, ElapsedComparison::StrictGt, true, inline_clk)),
                    BinaryOperator::LessEqualThan => Some((last_sym, ms_expr, ElapsedComparison::Gte, true, inline_clk)),
                    BinaryOperator::GreaterEqualThan => Some((last_sym, ms_expr, ElapsedComparison::StrictGt, false, inline_clk)),
                    BinaryOperator::GreaterThan => Some((last_sym, ms_expr, ElapsedComparison::Gte, false, inline_clk)),
                    _ => None,
                };
            }
            None
        }
        _ => None,
    }
}

fn expr_is_now(expr: &Expression<'_>, now_syms: &BTreeSet<SymbolId>, env: &FileEnv<'_>) -> Option<Option<ClockResolution>> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) if ref_symbol(env.semantic, id).is_some_and(|s| now_syms.contains(&s)) => Some(None),
        other => resolve_clock_call_expr(other, env).map(Some),
    }
}

fn extract_now_minus_last(
    expr: &Expression<'_>,
    now_syms: &BTreeSet<SymbolId>,
    elapsed_var_map: &BTreeMap<SymbolId, (SymbolId, Span)>,
    state_vars: &BTreeMap<SymbolId, (Span, bool)>,
    env: &FileEnv<'_>,
) -> Option<(SymbolId, Option<ClockResolution>)> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => {
            let sym = ref_symbol(env.semantic, id)?;
            elapsed_var_map.get(&sym).map(|&(last_sym, _)| (last_sym, None))
        }
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Subtraction => {
            let inline_clk = expr_is_now(&b.left, now_syms, env)?;
            let Expression::Identifier(last_id) = unwrap_expr(&b.right) else { return None };
            let last_sym = ref_symbol(env.semantic, last_id)?;
            if state_vars.contains_key(&last_sym) { Some((last_sym, inline_clk)) } else { None }
        }
        _ => None,
    }
}

fn extract_last_plus_ms<'a>(
    expr: &'a Expression<'a>,
    state_vars: &BTreeMap<SymbolId, (Span, bool)>,
    env: &FileEnv<'_>,
) -> Option<(SymbolId, &'a Expression<'a>)> {
    let Expression::BinaryExpression(b) = unwrap_expr(expr) else { return None };
    if b.operator != BinaryOperator::Addition {
        return None;
    }
    if let Expression::Identifier(id) = unwrap_expr(&b.left)
        && let Some(sym) = ref_symbol(env.semantic, id)
        && state_vars.contains_key(&sym)
    {
        return Some((sym, &b.right));
    }
    if let Expression::Identifier(id) = unwrap_expr(&b.right)
        && let Some(sym) = ref_symbol(env.semantic, id)
        && state_vars.contains_key(&sym)
    {
        return Some((sym, &b.left));
    }
    None
}

// ---------------------------------------------------------------------------
// Timer Registration & Handle Guard Matching
// ---------------------------------------------------------------------------

fn find_timer_schedule<'a>(
    stmts: &[&'a Statement<'a>],
    state_vars: &BTreeMap<SymbolId, (Span, bool)>,
    env: &FileEnv<'_>,
) -> Option<TimerScheduleMatch<'a>> {
    let mut early_return_guarded_sym: Option<SymbolId> = None;

    for stmt in stmts {
        match stmt {
            Statement::IfStatement(if_s) => {
                // `if (pendingCall) return` / `if (pendingCall !== undefined) return`
                if let Some(gsym) = match_is_present_guard(&if_s.test, state_vars, env.semantic)
                    && stmts_always_return(&flatten_stmt(&if_s.consequent))
                {
                    early_return_guarded_sym = Some(gsym);
                    continue;
                }
                // `if (!pendingCall) { pendingCall = setTimeout(...) }`
                if let Some(gsym) = match_is_absent_guard(&if_s.test, state_vars, env.semantic) {
                    for inner in flatten_stmt(&if_s.consequent) {
                        if let Some(mut m) = match_timer_assignment_stmt(inner, state_vars, env) {
                            if m.timer_sym == Some(gsym) {
                                m.guard_shape = HandleGuardShape::NullishAssign;
                            }
                            return Some(m);
                        }
                    }
                }
            }
            _ => {
                if let Some(mut m) = match_timer_assignment_stmt(stmt, state_vars, env) {
                    if m.timer_sym.is_some() && m.timer_sym == early_return_guarded_sym {
                        m.guard_shape = HandleGuardShape::NullishAssign;
                    }
                    return Some(m);
                }
            }
        }
    }

    None
}

fn match_timer_assignment_stmt<'a>(
    stmt: &'a Statement<'a>,
    state_vars: &BTreeMap<SymbolId, (Span, bool)>,
    env: &FileEnv<'_>,
) -> Option<TimerScheduleMatch<'a>> {
    let expr = match stmt {
        Statement::ExpressionStatement(es) => &es.expression,
        Statement::ReturnStatement(r) => r.argument.as_ref()?,
        _ => return None,
    };

    match unwrap_expr(expr) {
        Expression::AssignmentExpression(assign) => {
            let target_sym = simple_target_sym(&assign.left, env.semantic)?;
            if !state_vars.contains_key(&target_sym) {
                return None;
            }
            match assign.operator {
                AssignmentOperator::LogicalNullish | AssignmentOperator::LogicalOr => {
                    let Expression::CallExpression(call) = unwrap_expr(&assign.right) else { return None };
                    let timer_res = resolve_timer_fn_expr(&call.callee, env)?;
                    Some(TimerScheduleMatch {
                        reg_span: assign.span,
                        timer_sym: Some(target_sym),
                        guard_shape: HandleGuardShape::NullishAssign,
                        timer_res,
                        call,
                    })
                }
                AssignmentOperator::Assign => {
                    // `timer = timer ?? setTimeout(...)` or `timer = timer || setTimeout(...)`
                    if let Expression::LogicalExpression(l) = unwrap_expr(&assign.right)
                        && matches!(l.operator, LogicalOperator::Coalesce | LogicalOperator::Or)
                        && expr_is_symbol(&l.left, target_sym, env.semantic)
                        && let Expression::CallExpression(call) = unwrap_expr(&l.right)
                        && let Some(timer_res) = resolve_timer_fn_expr(&call.callee, env)
                    {
                        return Some(TimerScheduleMatch {
                            reg_span: assign.span,
                            timer_sym: Some(target_sym),
                            guard_shape: HandleGuardShape::NullishAssign,
                            timer_res,
                            call,
                        });
                    }
                    // `timer = setTimeout(...)`
                    let Expression::CallExpression(call) = unwrap_expr(&assign.right) else { return None };
                    let timer_res = resolve_timer_fn_expr(&call.callee, env)?;
                    Some(TimerScheduleMatch {
                        reg_span: assign.span,
                        timer_sym: Some(target_sym),
                        guard_shape: HandleGuardShape::UnconditionalRearm,
                        timer_res,
                        call,
                    })
                }
                _ => None,
            }
        }
        Expression::CallExpression(call) => {
            let timer_res = resolve_timer_fn_expr(&call.callee, env)?;
            Some(TimerScheduleMatch {
                reg_span: call.span,
                timer_sym: None,
                guard_shape: HandleGuardShape::UnconditionalRearm,
                timer_res,
                call,
            })
        }
        _ => None,
    }
}

fn match_is_absent_guard(
    expr: &Expression<'_>,
    state_vars: &BTreeMap<SymbolId, (Span, bool)>,
    semantic: &Semantic<'_>,
) -> Option<SymbolId> {
    match unwrap_expr(expr) {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            let Expression::Identifier(id) = unwrap_expr(&u.argument) else { return None };
            let sym = ref_symbol(semantic, id)?;
            state_vars.contains_key(&sym).then_some(sym)
        }
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            if let Expression::Identifier(id) = unwrap_expr(&b.left)
                && is_nullish_literal(&b.right)
                && let Some(sym) = ref_symbol(semantic, id)
                && state_vars.contains_key(&sym)
            {
                return Some(sym);
            }
            if let Expression::Identifier(id) = unwrap_expr(&b.right)
                && is_nullish_literal(&b.left)
                && let Some(sym) = ref_symbol(semantic, id)
                && state_vars.contains_key(&sym)
            {
                return Some(sym);
            }
            None
        }
        _ => None,
    }
}

fn match_is_present_guard(
    expr: &Expression<'_>,
    state_vars: &BTreeMap<SymbolId, (Span, bool)>,
    semantic: &Semantic<'_>,
) -> Option<SymbolId> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => {
            let sym = ref_symbol(semantic, id)?;
            state_vars.contains_key(&sym).then_some(sym)
        }
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality) => {
            if let Expression::Identifier(id) = unwrap_expr(&b.left)
                && is_nullish_literal(&b.right)
                && let Some(sym) = ref_symbol(semantic, id)
                && state_vars.contains_key(&sym)
            {
                return Some(sym);
            }
            if let Expression::Identifier(id) = unwrap_expr(&b.right)
                && is_nullish_literal(&b.left)
                && let Some(sym) = ref_symbol(semantic, id)
                && state_vars.contains_key(&sym)
            {
                return Some(sym);
            }
            None
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Callback Re-Entry & Handle Clear Ordering Classification
// ---------------------------------------------------------------------------

enum CallbackClass {
    Reentry(CallbackClearOrdering),
    DirectTargetFlush { clears_handle: bool },
    CooldownOnly,
    Unknown(String),
}

fn classify_callback(
    cb_expr: &Expression<'_>,
    inner_sym: Option<SymbolId>,
    fn_param_sym: Option<SymbolId>,
    timer_sym: Option<SymbolId>,
    dispatch_clears_handle: bool,
    semantic: &Semantic<'_>,
) -> CallbackClass {
    match unwrap_expr(cb_expr) {
        // `setTimeout(call, ms, ...args)`
        Expression::Identifier(id) => {
            let sym = ref_symbol(semantic, id);
            if inner_sym.is_some() && sym == inner_sym {
                CallbackClass::Reentry(if dispatch_clears_handle {
                    CallbackClearOrdering::ClearOnlyOnDispatchBranch
                } else {
                    CallbackClearOrdering::NoClear
                })
            } else if fn_param_sym.is_some() && sym == fn_param_sym {
                CallbackClass::DirectTargetFlush { clears_handle: false }
            } else {
                CallbackClass::Unknown("setTimeout callback does not refer to the throttle wrapper".to_string())
            }
        }
        // `setTimeout(call.bind(this), ms, ...args)`
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && m.property.name.as_str() == "bind"
                && let Expression::Identifier(id) = unwrap_expr(&m.object)
            {
                let sym = ref_symbol(semantic, id);
                if inner_sym.is_some() && sym == inner_sym {
                    return CallbackClass::Reentry(if dispatch_clears_handle {
                        CallbackClearOrdering::ClearOnlyOnDispatchBranch
                    } else {
                        CallbackClearOrdering::NoClear
                    });
                }
                if fn_param_sym.is_some() && sym == fn_param_sym {
                    return CallbackClass::DirectTargetFlush { clears_handle: false };
                }
            }
            CallbackClass::Unknown("setTimeout callback call expression could not be resolved".to_string())
        }
        Expression::ArrowFunctionExpression(arrow) => match &arrow.body {
            ArrowFunctionBody::FunctionBody(fb) => {
                classify_callback_stmts(&fb.statements, inner_sym, fn_param_sym, timer_sym, dispatch_clears_handle, semantic)
            }
            other => {
                let Some(expr) = other.as_expression() else {
                    return CallbackClass::Unknown("empty arrow callback".to_string());
                };
                if let Some(isym) = inner_sym
                    && expr_invokes_sym(expr, isym, semantic)
                {
                    return CallbackClass::Reentry(if dispatch_clears_handle {
                        CallbackClearOrdering::ClearOnlyOnDispatchBranch
                    } else {
                        CallbackClearOrdering::NoClear
                    });
                }
                if let Some(fsym) = fn_param_sym
                    && expr_invokes_sym(expr, fsym, semantic)
                {
                    return CallbackClass::DirectTargetFlush { clears_handle: false };
                }
                if timer_sym.is_some_and(|ts| expr_clears_handle(expr, ts, semantic)) {
                    return CallbackClass::CooldownOnly;
                }
                CallbackClass::Unknown("arrow callback does not re-enter throttle wrapper".to_string())
            }
        },
        Expression::FunctionExpression(func) => {
            let Some(body) = &func.body else {
                return CallbackClass::Unknown("empty function callback".to_string());
            };
            classify_callback_stmts(&body.statements, inner_sym, fn_param_sym, timer_sym, dispatch_clears_handle, semantic)
        }
        _ => CallbackClass::Unknown("unsupported setTimeout callback shape".to_string()),
    }
}

fn classify_callback_stmts(
    stmts: &[Statement<'_>],
    inner_sym: Option<SymbolId>,
    fn_param_sym: Option<SymbolId>,
    timer_sym: Option<SymbolId>,
    dispatch_clears_handle: bool,
    semantic: &Semantic<'_>,
) -> CallbackClass {
    let mut events: Vec<CallbackEvent> = Vec::new();
    collect_callback_events(stmts, inner_sym, fn_param_sym, timer_sym, semantic, &mut events);

    let first_clear = events.iter().position(|e| *e == CallbackEvent::ClearHandle);
    let first_reentry = events.iter().position(|e| *e == CallbackEvent::ReenterWrapper);
    let has_direct_fn = events.contains(&CallbackEvent::DirectTargetCall);

    if let Some(r_idx) = first_reentry {
        let ord = match first_clear {
            Some(c_idx) if c_idx < r_idx => CallbackClearOrdering::ClearBeforeReentry,
            Some(_) => CallbackClearOrdering::ClearAfterReentry,
            None => {
                if dispatch_clears_handle {
                    CallbackClearOrdering::ClearOnlyOnDispatchBranch
                } else {
                    CallbackClearOrdering::NoClear
                }
            }
        };
        CallbackClass::Reentry(ord)
    } else if has_direct_fn {
        CallbackClass::DirectTargetFlush { clears_handle: first_clear.is_some() }
    } else if first_clear.is_some() {
        CallbackClass::CooldownOnly
    } else {
        CallbackClass::Unknown("timer callback neither re-enters throttle wrapper nor flushes target".to_string())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CallbackEvent {
    ClearHandle,
    ReenterWrapper,
    DirectTargetCall,
}

fn collect_callback_events(
    stmts: &[Statement<'_>],
    inner_sym: Option<SymbolId>,
    fn_param_sym: Option<SymbolId>,
    timer_sym: Option<SymbolId>,
    semantic: &Semantic<'_>,
    events: &mut Vec<CallbackEvent>,
) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                collect_callback_expr_events(&es.expression, inner_sym, fn_param_sym, timer_sym, semantic, events);
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    collect_callback_expr_events(arg, inner_sym, fn_param_sym, timer_sym, semantic, events);
                }
            }
            Statement::BlockStatement(b) => {
                collect_callback_events(&b.body, inner_sym, fn_param_sym, timer_sym, semantic, events);
            }
            Statement::TryStatement(t) => {
                collect_callback_events(&t.block.body, inner_sym, fn_param_sym, timer_sym, semantic, events);
                if let Some(f) = &t.finalizer {
                    collect_callback_events(&f.body, inner_sym, fn_param_sym, timer_sym, semantic, events);
                }
            }
            _ => {}
        }
    }
}

fn collect_callback_expr_events(
    expr: &Expression<'_>,
    inner_sym: Option<SymbolId>,
    fn_param_sym: Option<SymbolId>,
    timer_sym: Option<SymbolId>,
    semantic: &Semantic<'_>,
    events: &mut Vec<CallbackEvent>,
) {
    if let Some(ts) = timer_sym
        && expr_clears_handle(expr, ts, semantic)
    {
        events.push(CallbackEvent::ClearHandle);
        return;
    }
    if let Some(isym) = inner_sym
        && expr_invokes_sym(expr, isym, semantic)
    {
        events.push(CallbackEvent::ReenterWrapper);
        return;
    }
    if let Some(fsym) = fn_param_sym
        && expr_invokes_sym(expr, fsym, semantic)
    {
        events.push(CallbackEvent::DirectTargetCall);
        return;
    }
    if let Expression::SequenceExpression(seq) = unwrap_expr(expr) {
        for e in &seq.expressions {
            collect_callback_expr_events(e, inner_sym, fn_param_sym, timer_sym, semantic, events);
        }
    }
}

fn expr_invokes_sym(expr: &Expression<'_>, sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return false };
    match unwrap_expr(&call.callee) {
        Expression::Identifier(id) => ref_symbol(semantic, id) == Some(sym),
        Expression::StaticMemberExpression(m)
            if matches!(m.property.name.as_str(), "apply" | "call")
                && matches!(unwrap_expr(&m.object), Expression::Identifier(id) if ref_symbol(semantic, id) == Some(sym)) =>
        {
            true
        }
        _ => false,
    }
}

fn expr_clears_handle(expr: &Expression<'_>, timer_sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    let Expression::AssignmentExpression(assign) = unwrap_expr(expr) else { return false };
    assign.operator == AssignmentOperator::Assign
        && simple_target_sym(&assign.left, semantic) == Some(timer_sym)
        && is_nullish_literal(&assign.right)
}

// ---------------------------------------------------------------------------
// Statement & Expression Helpers
// ---------------------------------------------------------------------------

fn stmts_check_clear_timeout(stmts: &[&Statement<'_>], timer_sym: Option<SymbolId>, env: &FileEnv<'_>) -> (bool, Option<String>) {
    let mut cleared = false;
    let mut blocker = None;
    for stmt in stmts {
        if let Statement::ExpressionStatement(es) = stmt
            && let Expression::CallExpression(call) = unwrap_expr(&es.expression)
            && let Some(cres) = resolve_clear_fn_expr(&call.callee, env)
        {
            let args_match = timer_sym.is_none_or(|ts| {
                call.arguments.first().and_then(Argument::as_expression).is_some_and(|e| expr_is_symbol(e, ts, env.semantic))
            });
            if args_match {
                match cres {
                    ClearResolution::Valid => cleared = true,
                    ClearResolution::ShadowedOrUnknown(r) => blocker = Some(r),
                }
            }
        }
    }
    (cleared, blocker)
}

fn stmts_clear_handle(stmts: &[&Statement<'_>], timer_sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    stmts.iter().any(|stmt| match stmt {
        Statement::ExpressionStatement(es) => expr_clears_handle(&es.expression, timer_sym, semantic),
        Statement::IfStatement(if_s) => {
            stmts_clear_handle(&flatten_stmt(&if_s.consequent), timer_sym, semantic)
                || if_s.alternate.as_ref().is_some_and(|a| stmts_clear_handle(&flatten_stmt(a), timer_sym, semantic))
        }
        _ => false,
    })
}

fn stmts_assign_sym(stmts: &[&Statement<'_>], sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    stmts.iter().any(|stmt| match stmt {
        Statement::ExpressionStatement(es) => matches!(
            unwrap_expr(&es.expression),
            Expression::AssignmentExpression(a) if a.operator == AssignmentOperator::Assign && simple_target_sym(&a.left, semantic) == Some(sym)
        ),
        _ => false,
    })
}

fn stmts_call_sym(stmts: &[&Statement<'_>], sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    stmts.iter().any(|stmt| match stmt {
        Statement::ExpressionStatement(es) => expr_invokes_sym(&es.expression, sym, semantic),
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(|e| expr_invokes_sym(e, sym, semantic)),
        Statement::VariableDeclaration(vd) => {
            vd.declarations.iter().any(|d| d.init.as_ref().is_some_and(|e| expr_invokes_sym(e, sym, semantic)))
        }
        _ => false,
    })
}

fn stmts_have_any_call(stmts: &[&Statement<'_>]) -> bool {
    stmts.iter().any(|stmt| match stmt {
        Statement::ExpressionStatement(es) => matches!(unwrap_expr(&es.expression), Expression::CallExpression(_)),
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(|e| matches!(unwrap_expr(e), Expression::CallExpression(_))),
        _ => false,
    })
}

fn stmts_always_return(stmts: &[&Statement<'_>]) -> bool {
    stmts.iter().any(|s| matches!(s, Statement::ReturnStatement(_) | Statement::ThrowStatement(_)))
}

fn stmt_has_abort_or_cancel_guard(stmt: &Statement<'_>) -> bool {
    let Statement::IfStatement(if_s) = stmt else { return false };
    expr_mentions_cancel_or_abort(&if_s.test) && stmts_always_return(&flatten_stmt(&if_s.consequent))
}

fn expr_mentions_cancel_or_abort(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => {
            let low = id.name.as_str().to_ascii_lowercase();
            low.contains("cancel") || low.contains("abort") || low == "disposed" || low == "stopped"
        }
        Expression::StaticMemberExpression(m) => {
            let prop = m.property.name.as_str().to_ascii_lowercase();
            prop == "aborted" || prop.contains("cancel") || expr_mentions_cancel_or_abort(&m.object)
        }
        Expression::ChainExpression(c) => match &c.expression {
            oxc_ast::ast::ChainElement::StaticMemberExpression(m) => {
                let prop = m.property.name.as_str().to_ascii_lowercase();
                prop == "aborted" || prop.contains("cancel") || expr_mentions_cancel_or_abort(&m.object)
            }
            _ => false,
        },
        Expression::UnaryExpression(u) => expr_mentions_cancel_or_abort(&u.argument),
        Expression::LogicalExpression(l) => expr_mentions_cancel_or_abort(&l.left) || expr_mentions_cancel_or_abort(&l.right),
        _ => false,
    }
}

fn flatten_stmt<'a>(stmt: &'a Statement<'a>) -> Vec<&'a Statement<'a>> {
    match stmt {
        Statement::BlockStatement(b) => b.body.iter().collect(),
        other => vec![other],
    }
}

fn is_past_sentinel_init(init: Option<&Expression<'_>>, env: &FileEnv<'_>) -> bool {
    let Some(expr) = init else { return true }; // `let last;` -> undefined sentinel
    match unwrap_expr(expr) {
        Expression::NumericLiteral(n) => n.value <= 0.0,
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation => {
            matches!(unwrap_expr(&u.argument), Expression::NumericLiteral(_) | Expression::Identifier(_))
        }
        Expression::NullLiteral(_) => true,
        Expression::Identifier(id) => id.name.as_str() == "undefined" || eval_const_int(expr, env).is_some_and(|v| v <= 0),
        _ => false,
    }
}

fn eval_const_int(expr: &Expression<'_>, env: &FileEnv<'_>) -> Option<i64> {
    match unwrap_expr(expr) {
        Expression::NumericLiteral(n) if n.value.fract() == 0.0 && n.value.is_finite() => Some(n.value as i64),
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation => eval_const_int(&u.argument, env).map(|v| -v),
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryPlus => eval_const_int(&u.argument, env),
        Expression::Identifier(id) => ref_symbol(env.semantic, id).and_then(|s| env.const_ints.get(&s).copied()),
        Expression::BinaryExpression(b) => {
            let l = eval_const_int(&b.left, env)?;
            let r = eval_const_int(&b.right, env)?;
            match b.operator {
                BinaryOperator::Addition => l.checked_add(r),
                BinaryOperator::Subtraction => l.checked_sub(r),
                BinaryOperator::Multiplication => l.checked_mul(r),
                BinaryOperator::Division if r != 0 && l % r == 0 => Some(l / r),
                _ => None,
            }
        }
        _ => None,
    }
}

fn single_return_expr<'a>(body: &'a FunctionBody<'a>) -> Option<&'a Expression<'a>> {
    if body.statements.len() != 1 {
        return None;
    }
    match &body.statements[0] {
        Statement::ExpressionStatement(es) => Some(&es.expression),
        Statement::ReturnStatement(r) => r.argument.as_ref(),
        _ => None,
    }
}

fn is_nullish_literal(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::NullLiteral(_) => true,
        Expression::Identifier(id) => id.name.as_str() == "undefined",
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::Void => true,
        _ => false,
    }
}

fn is_unshadowed_global(id: &oxc_ast::ast::IdentifierReference<'_>, name: &str, semantic: &Semantic<'_>) -> bool {
    id.name.as_str() == name && ref_symbol(semantic, id).is_none()
}

fn simple_target_sym(target: &AssignmentTarget<'_>, semantic: &Semantic<'_>) -> Option<SymbolId> {
    match target {
        AssignmentTarget::AssignmentTargetIdentifier(id) => ref_symbol(semantic, id),
        _ => None,
    }
}

fn expr_refs_any_sym(expr: &Expression<'_>, syms: &BTreeSet<SymbolId>, semantic: &Semantic<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => ref_symbol(semantic, id).is_some_and(|s| syms.contains(&s)),
        Expression::CallExpression(c) => {
            expr_refs_any_sym(&c.callee, syms, semantic)
                || c.arguments.iter().any(|a| match a {
                    Argument::SpreadElement(s) => expr_refs_any_sym(&s.argument, syms, semantic),
                    other => other.as_expression().is_some_and(|e| expr_refs_any_sym(e, syms, semantic)),
                })
        }
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(fb) => stmts_refs_any_sym(&fb.statements, syms, semantic),
            other => other.as_expression().is_some_and(|e| expr_refs_any_sym(e, syms, semantic)),
        },
        Expression::FunctionExpression(f) => f.body.as_ref().is_some_and(|b| stmts_refs_any_sym(&b.statements, syms, semantic)),
        Expression::StaticMemberExpression(m) => expr_refs_any_sym(&m.object, syms, semantic),
        Expression::ArrayExpression(a) => a.elements.iter().any(|el| match el {
            oxc_ast::ast::ArrayExpressionElement::SpreadElement(s) => expr_refs_any_sym(&s.argument, syms, semantic),
            other => other.as_expression().is_some_and(|e| expr_refs_any_sym(e, syms, semantic)),
        }),
        _ => false,
    }
}

fn stmts_refs_any_sym(stmts: &[Statement<'_>], syms: &BTreeSet<SymbolId>, semantic: &Semantic<'_>) -> bool {
    stmts.iter().any(|stmt| match stmt {
        Statement::ExpressionStatement(es) => expr_refs_any_sym(&es.expression, syms, semantic),
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(|e| expr_refs_any_sym(e, syms, semantic)),
        Statement::BlockStatement(b) => stmts_refs_any_sym(&b.body, syms, semantic),
        Statement::TryStatement(t) => {
            stmts_refs_any_sym(&t.block.body, syms, semantic)
                || t.finalizer.as_ref().is_some_and(|f| stmts_refs_any_sym(&f.body, syms, semantic))
        }
        _ => false,
    })
}

fn expr_is_symbol(expr: &Expression<'_>, sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    matches!(unwrap_expr(expr), Expression::Identifier(id) if ref_symbol(semantic, id) == Some(sym))
}

fn ref_symbol(semantic: &Semantic<'_>, id: &oxc_ast::ast::IdentifierReference<'_>) -> Option<SymbolId> {
    id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id())
}

fn binding_symbol(pat: &BindingPattern<'_>) -> Option<SymbolId> {
    match pat {
        BindingPattern::AssignmentPattern(ap) => binding_symbol(&ap.left),
        other => other.get_binding_identifier().and_then(|b| b.symbol_id.get()),
    }
}

fn module_export_name_str(name: &oxc_ast::ast::ModuleExportName<'_>) -> Option<String> {
    match name {
        oxc_ast::ast::ModuleExportName::IdentifierName(i) => Some(i.name.to_string()),
        oxc_ast::ast::ModuleExportName::IdentifierReference(i) => Some(i.name.to_string()),
        oxc_ast::ast::ModuleExportName::StringLiteral(s) => s.value.as_str().map(str::to_string),
    }
}

fn unwrap_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(a) => expr = &a.expression,
            Expression::TSSatisfiesExpression(s) => expr = &s.expression,
            Expression::TSNonNullExpression(n) => expr = &n.expression,
            Expression::TSTypeAssertion(t) => expr = &t.expression,
            _ => return expr,
        }
    }
}

fn make_site(path: &str, text: &str, lines: &LineIndex<'_>, span: Span, label: String) -> SpentThrottleSite {
    let loc = lines.span(span.start, span.end);
    let excerpt =
        text.get(span.start as usize..span.end as usize).unwrap_or("").lines().next().unwrap_or("").trim().chars().take(120).collect();
    SpentThrottleSite { path: path.to_string(), line: loc.line, column: loc.column, label, excerpt }
}

fn fnv1a_digest(text: &str) -> String {
    let mut hash: u64 = 0xcbf29ce484222325;
    for b in text.as_bytes() {
        hash ^= u64::from(*b);
        hash = hash.wrapping_mul(0x100000001b3);
    }
    format!("{hash:016x}")
}
