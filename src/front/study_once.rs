//! Front-end Oxc AST extractor for `--study once` (Reentrant One-Shot Callback Prover).
//!
//! Structurally locates one-shot callback wrappers (closures wrapping a saved user callback
//! with pre-callout or post-callout/`finally` disposal/stop cleanup), joins them across files
//! via import resolution to their reactive effect/scheduler trigger loop, and lowers the
//! registration, claim flag, comparison/old-value update order, active/running/notified flag
//! transitions, and synchronous vs async scheduler routes into a parser-free IR (`OnceProgramIr`).
//!
//! Zero repository, file-path, or identifier names are hardcoded. All Oxc AST inspection stays
//! inside `src/front/`; `src/study/once.rs` consumes only the parser-free IR below.

use crate::front::local::LineIndex;
use crate::model::{FileId, FileKind, Program, Resolution};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    ArrowFunctionBody, AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern, ChainElement, Class, ClassElement,
    Declaration, ExportDefaultDeclarationKind, Expression, FormalParameters, FunctionBody, ImportDeclarationSpecifier, LogicalOperator,
    MethodDefinitionKind, ObjectPropertyKind, PropertyKey, Statement, UnaryOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];
const MAX_CANDIDATE_FILES: usize = 64;
const MAX_RESOLVE_DEPTH: usize = 6;

// ---------------------------------------------------------------------------
// Public Parser-Free IR (consumed by `src/study/once.rs`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OnceSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CleanupTiming {
    /// Disposal/stop runs unconditionally before invoking the saved user callback.
    PreCalloutStop,
    /// Disposal/stop runs inside `finally` after `try { saved_cb(...) }`.
    PostCalloutFinally,
    /// Disposal/stop runs after `saved_cb(...)` without `try`/`finally` protection.
    PostCalloutUnprotected,
}

impl CleanupTiming {
    pub fn label(self) -> &'static str {
        match self {
            Self::PreCalloutStop => "pre-callout stop before invoking callback",
            Self::PostCalloutFinally => "post-callout finally cleanup",
            Self::PostCalloutUnprotected => "post-callout unprotected cleanup (no finally)",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClaimCheckLocation {
    JobEntrance,
    WrapperEntrance,
    Both,
}

impl ClaimCheckLocation {
    pub fn label(self) -> &'static str {
        match self {
            Self::JobEntrance => "job entrance",
            Self::WrapperEntrance => "wrapper entrance",
            Self::Both => "job and wrapper entrance",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PreCalloutClaim {
    /// No pre-callout claim flag protects the wrapper.
    None,
    /// Claim flag is initialized, assigned the blocking boolean before callout, and checked on reentry.
    SetsBlockingAndChecked { flag_name: String, checked_at: ClaimCheckLocation },
    /// Claim flag is checked on reentry, but pre-callout assignment sets the non-blocking constant.
    SetsNonBlockingBroken { flag_name: String, assigned_expr: String },
    /// Claim flag is assigned before callout, but never tested at job or wrapper entrance.
    AssignedButUnchecked { flag_name: String },
    /// Claim assignment is not statically reducible to a boolean constant.
    Opaque { flag_name: String, reason: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SchedulerRoute {
    /// Direct synchronous attachment (`effect.scheduler = job` or `() => job()`).
    SyncDirect,
    /// Conditional scheduler with an enabled synchronous default/fallback branch.
    SyncDefaultBranch,
    /// Async/microtask/timer-only scheduling without any synchronous branch.
    AsyncOnly { mechanism: String },
    /// Unresolved external scheduler without a synchronous branch.
    Unresolved { reason: String },
    /// Dynamic scheduler or handler replacement after setup.
    DynamicReplacement { reason: String },
    /// No verifiable feedback edge from effect/scheduler back to the job.
    MissingFeedbackEdge,
}

impl SchedulerRoute {
    pub fn is_sync_enabled(&self) -> bool {
        matches!(self, Self::SyncDirect | Self::SyncDefaultBranch)
    }

    pub fn label(&self) -> String {
        match self {
            Self::SyncDirect => "synchronous direct scheduler".to_string(),
            Self::SyncDefaultBranch => "synchronous default scheduler branch".to_string(),
            Self::AsyncOnly { mechanism } => format!("async-only scheduler ({mechanism})"),
            Self::Unresolved { reason } => format!("unresolved scheduler ({reason})"),
            Self::DynamicReplacement { reason } => format!("dynamic replacement ({reason})"),
            Self::MissingFeedbackEdge => "missing synchronous feedback edge".to_string(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OnceCandidateIr {
    pub wrapper_path: String,
    pub effect_path: String,
    pub registration_name: String,
    pub wrapper_cb_name: String,
    pub saved_cb_name: String,
    pub effect_var_name: String,
    pub effect_class_name: String,
    pub job_name: String,
    pub cleanup_timing: CleanupTiming,
    pub pre_callout_claim: PreCalloutClaim,
    pub scheduler_route: SchedulerRoute,
    pub has_change_comparison: bool,
    pub updates_old_value_before_callout: bool,
    pub running_guard_cleared_before_callout: bool,
    pub notified_guard_cleared_before_trigger: bool,
    pub effect_holds_scheduler_reentrancy_lock: bool,
    pub active_checked_on_reentry: bool,
    pub blocking_reasons: Vec<String>,
    pub sites: Vec<OnceSite>,
    pub source_digests: Vec<(String, String)>,
}

impl OnceCandidateIr {
    pub fn protection_summary(&self) -> String {
        match (&self.cleanup_timing, &self.pre_callout_claim) {
            (CleanupTiming::PreCalloutStop, _) => "pre-callout stop before callback".to_string(),
            (CleanupTiming::PostCalloutFinally, PreCalloutClaim::SetsBlockingAndChecked { flag_name, checked_at }) => {
                format!("pre-callout claim `{flag_name}` (tested at {}) + finally cleanup", checked_at.label())
            }
            (CleanupTiming::PostCalloutFinally, PreCalloutClaim::SetsNonBlockingBroken { flag_name, assigned_expr }) => {
                format!("broken claim `{flag_name} = {assigned_expr}` + post-callout finally cleanup")
            }
            (CleanupTiming::PostCalloutFinally, PreCalloutClaim::AssignedButUnchecked { flag_name }) => {
                format!("unchecked claim `{flag_name}` + post-callout finally cleanup")
            }
            (CleanupTiming::PostCalloutFinally, PreCalloutClaim::Opaque { flag_name, .. }) => {
                format!("opaque claim `{flag_name}` + post-callout finally cleanup")
            }
            (CleanupTiming::PostCalloutFinally, PreCalloutClaim::None) => {
                "post-callout finally cleanup only (no pre-callout claim)".to_string()
            }
            (CleanupTiming::PostCalloutUnprotected, PreCalloutClaim::SetsBlockingAndChecked { flag_name, checked_at }) => {
                format!("pre-callout claim `{flag_name}` (tested at {}) + unprotected post-callout stop", checked_at.label())
            }
            (CleanupTiming::PostCalloutUnprotected, _) => "post-callout unprotected cleanup (no finally, no claim)".to_string(),
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct OnceProgramIr {
    pub candidates: Vec<OnceCandidateIr>,
}

// ---------------------------------------------------------------------------
// Internal Module Index & AST Views
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum ImportTarget {
    Resolved { file_id: FileId, exported_name: String },
    Namespace { file_id: FileId },
    Unresolved { specifier: String, imported_name: String },
}

#[derive(Clone, Copy)]
enum FnBodyRef<'a> {
    Block(&'a FunctionBody<'a>),
    Expr(&'a Expression<'a>),
}

#[derive(Clone)]
struct FnView<'a> {
    file_id: FileId,
    name: String,
    is_async: bool,
    params: &'a FormalParameters<'a>,
    body: FnBodyRef<'a>,
}

#[derive(Clone)]
struct ClassView<'a> {
    file_id: FileId,
    name: String,
    class: &'a Class<'a>,
}

struct ParsedModule<'a> {
    file_id: FileId,
    path: String,
    text: &'a str,
    digest: String,
    lines: LineIndex<'a>,
    stmts: &'a [Statement<'a>],
    imports: BTreeMap<String, ImportTarget>,
    named_reexports: BTreeMap<String, ImportTarget>,
    star_reexports: Vec<FileId>,
    top_fns: BTreeMap<String, FnView<'a>>,
    exported_fns: BTreeMap<String, FnView<'a>>,
    top_classes: BTreeMap<String, ClassView<'a>>,
    exported_classes: BTreeMap<String, ClassView<'a>>,
}

impl<'a> ParsedModule<'a> {
    fn site(&self, span: Span, label: impl Into<String>) -> OnceSite {
        let loc = self.lines.span(span.start, span.end);
        let raw = self.text.get(span.start as usize..span.end as usize).unwrap_or("");
        let excerpt = raw.lines().next().unwrap_or("").trim().chars().take(120).collect();
        OnceSite { path: self.path.clone(), line: loc.line, column: loc.column, label: label.into(), excerpt }
    }

    fn snippet(&self, span: Span) -> String {
        let raw = self.text.get(span.start as usize..span.end as usize).unwrap_or("");
        raw.lines().next().unwrap_or("").trim().chars().take(80).collect()
    }
}

#[derive(Debug, Clone)]
enum CleanupTarget {
    LocalCall { callee: String, span: Span },
    MemberCall { receiver: String, method: String, span: Span },
    AsyncCleanup { mechanism: String, span: Span },
    Opaque { snippet: String, span: Span },
}

#[derive(Debug, Clone)]
struct ClaimAssignment {
    var_name: String,
    value: Option<bool>,
    expr_snippet: String,
    span: Span,
}

#[derive(Debug, Clone)]
struct WrapperGuardCheck {
    var_name: String,
    /// `true` if `if (flag) return`, `false` if `if (!flag) return`.
    returns_when_true: bool,
    span: Span,
}

#[derive(Debug, Clone)]
struct WrapperExtract {
    wrapper_cb_name: String,
    saved_cb_name: String,
    wrapper_span: Span,
    callout_span: Span,
    cleanup_timing: CleanupTiming,
    cleanup_target: CleanupTarget,
    pre_callout_assignments: Vec<ClaimAssignment>,
    wrapper_guards: Vec<WrapperGuardCheck>,
    enclosing_bool_inits: BTreeMap<String, (Option<bool>, Span)>,
    is_async_wrapper: bool,
}

#[derive(Debug, Clone)]
enum ActiveMechanism {
    Bitmask { member_name: String },
    BoolField { field_name: String },
}

#[derive(Debug, Clone)]
struct EffectAnalysis {
    effect_file_id: FileId,
    effect_class_name: String,
    stop_site: Option<OnceSite>,
    run_clears_running_site: Option<OnceSite>,
    running_guard_cleared: bool,
    notified_clears_before_trigger_site: Option<OnceSite>,
    notified_guard_cleared: bool,
    trigger_invokes_scheduler_sync: bool,
    trigger_site: Option<OnceSite>,
    holds_scheduler_reentrancy_lock: bool,
    checks_active_before_trigger: bool,
    blocking_reasons: Vec<String>,
}

#[derive(Debug, Clone)]
struct JobAnalysis {
    job_name: String,
    job_span: Span,
    run_method_name: Option<String>,
    has_change_comparison: bool,
    updates_old_value_before_callout: bool,
    old_value_update_site: Option<OnceSite>,
    checks_active_at_entry: bool,
    entry_bool_guards: Vec<WrapperGuardCheck>,
    pre_callout_assignments: Vec<ClaimAssignment>,
    is_async_job: bool,
}

// ---------------------------------------------------------------------------
// Public Entry Point
// ---------------------------------------------------------------------------

pub fn extract_program(program: &Program) -> OnceProgramIr {
    let mut path_to_id: BTreeMap<&str, FileId> = BTreeMap::new();
    let mut prod_files: Vec<FileId> = Vec::new();
    for (fid, file) in program.files.iter().enumerate() {
        path_to_id.insert(file.path.as_str(), fid);
        if file.kind == FileKind::Source && file.parsed && !is_non_prod_path(file.path.as_str()) {
            prod_files.push(fid);
        }
    }

    // 1. Structural prefilter (zero identifier hardcoding): a registration file containing a
    // one-shot wrapper has a closure (`=>` or `function`) alongside `finally`, `new `, or
    // boolean guard state (`true`/`false`).
    let mut seed_files: BTreeSet<FileId> = BTreeSet::new();
    for &fid in &prod_files {
        let Some(text) = program.snapshot.text(&program.files[fid].path) else {
            continue;
        };
        if looks_like_wrapper_candidate(text) {
            seed_files.insert(fid);
        }
    }
    if seed_files.is_empty() {
        return OnceProgramIr::default();
    }

    // 2. Expand to transitively imported files so cross-file reactive effects and helpers resolve.
    let mut files_to_parse: BTreeSet<FileId> = BTreeSet::new();
    let mut queue: Vec<FileId> = seed_files.iter().copied().collect();
    while let Some(fid) = queue.pop() {
        if files_to_parse.len() >= MAX_CANDIDATE_FILES || !files_to_parse.insert(fid) {
            continue;
        }
        if let Some(resolutions) = program.resolutions.get(fid) {
            for res in resolutions {
                if let Resolution::File(p) = res
                    && let Some(&tid) = path_to_id.get(p.as_str())
                    && prod_files.contains(&tid)
                    && !files_to_parse.contains(&tid)
                {
                    queue.push(tid);
                }
            }
        }
        for imp in &program.files[fid].imports {
            if imp.type_only || imp.specifier.starts_with('.') || imp.specifier.starts_with('/') {
                continue;
            }
            if let Some(pkg_seg) = package_tail_segment(&imp.specifier) {
                for &cand in &prod_files {
                    if !files_to_parse.contains(&cand) && path_has_dir_segment(program.files[cand].path.as_str(), pkg_seg) {
                        queue.push(cand);
                    }
                }
            }
        }
    }

    // 3. Parse all selected files in one Oxc allocator so AST slices share `'a`.
    let allocator = Allocator::default();
    let mut modules: BTreeMap<FileId, ParsedModule<'_>> = BTreeMap::new();
    for &fid in &files_to_parse {
        let path = program.files[fid].path.as_str();
        let Some(text) = program.snapshot.text(&program.files[fid].path) else {
            continue;
        };
        let source_type = SourceType::from_path(path).unwrap_or_default();
        let parsed = Parser::new(&allocator, text, source_type).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let stmts: &[_] = allocator.alloc(parsed.program).body.as_slice();
        modules.insert(fid, index_module(program, fid, path, text, stmts, &path_to_id));
    }

    resolve_package_tail_imports(&mut modules);

    // 4. Inspect every function in seed modules for one-shot callback wrapper + reactive effect joins.
    let mut candidates = Vec::new();
    let mut seen_keys: BTreeSet<(String, String, String)> = BTreeSet::new();

    for (&fid, module) in &modules {
        if !seed_files.contains(&fid) {
            continue;
        }
        let fns = collect_module_functions(fid, module.stmts);
        for func in &fns {
            for cand in extract_from_registration_fn(func, module, &modules) {
                let key = (cand.wrapper_path.clone(), cand.registration_name.clone(), cand.wrapper_cb_name.clone());
                if seen_keys.insert(key) {
                    candidates.push(cand);
                }
            }
        }
    }

    candidates.sort_by(|a, b| {
        a.wrapper_path
            .cmp(&b.wrapper_path)
            .then_with(|| a.registration_name.cmp(&b.registration_name))
            .then_with(|| a.wrapper_cb_name.cmp(&b.wrapper_cb_name))
    });
    OnceProgramIr { candidates }
}

fn looks_like_wrapper_candidate(text: &str) -> bool {
    let has_closure = text.contains("=>") || text.contains("function");
    if !has_closure {
        return false;
    }
    text.contains("finally") || text.contains("new ") || (text.contains("return") && (text.contains("true") || text.contains("false")))
}

// ---------------------------------------------------------------------------
// Module Indexing & Cross-File Resolution
// ---------------------------------------------------------------------------

fn index_module<'a>(
    program: &Program,
    file_id: FileId,
    path: &str,
    text: &'a str,
    stmts: &'a [Statement<'a>],
    path_to_id: &BTreeMap<&str, FileId>,
) -> ParsedModule<'a> {
    let lines = LineIndex::new(text);
    let mut spec_to_target: BTreeMap<&str, FileId> = BTreeMap::new();
    let file = &program.files[file_id];
    if let Some(resolutions) = program.resolutions.get(file_id) {
        for (imp, res) in file.imports.iter().zip(resolutions.iter()) {
            if imp.type_only {
                continue;
            }
            if let Resolution::File(p) = res
                && let Some(&tid) = path_to_id.get(p.as_str())
            {
                spec_to_target.insert(imp.specifier.as_str(), tid);
            }
        }
    }

    let mut imports = BTreeMap::new();
    let mut named_reexports = BTreeMap::new();
    let mut star_reexports = Vec::new();
    let mut top_fns = BTreeMap::new();
    let mut exported_fns = BTreeMap::new();
    let mut top_classes = BTreeMap::new();
    let mut exported_classes = BTreeMap::new();

    for stmt in stmts {
        match stmt {
            Statement::ImportDeclaration(imp) => {
                if imp.import_kind.is_type() {
                    continue;
                }
                let Some(spec) = imp.source.value.as_str() else { continue };
                let resolved_tid = spec_to_target.get(spec).copied();
                if let Some(specifiers) = &imp.specifiers {
                    for item in specifiers {
                        match item {
                            ImportDeclarationSpecifier::ImportSpecifier(s) if !s.import_kind.is_type() => {
                                let local = s.local.name.to_string();
                                let imported = s.imported.name().to_string();
                                let target = match resolved_tid {
                                    Some(tid) => ImportTarget::Resolved { file_id: tid, exported_name: imported },
                                    None => ImportTarget::Unresolved { specifier: spec.to_string(), imported_name: imported },
                                };
                                imports.insert(local, target);
                            }
                            ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                                let local = s.local.name.to_string();
                                let target = match resolved_tid {
                                    Some(tid) => ImportTarget::Resolved { file_id: tid, exported_name: "default".to_string() },
                                    None => ImportTarget::Unresolved { specifier: spec.to_string(), imported_name: "default".to_string() },
                                };
                                imports.insert(local, target);
                            }
                            ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => {
                                let local = s.local.name.to_string();
                                let target = match resolved_tid {
                                    Some(tid) => ImportTarget::Namespace { file_id: tid },
                                    None => ImportTarget::Unresolved { specifier: spec.to_string(), imported_name: "*".to_string() },
                                };
                                imports.insert(local, target);
                            }
                            _ => {}
                        }
                    }
                }
            }
            Statement::ExportAllDeclaration(exp) => {
                if !exp.export_kind.is_type()
                    && let Some(spec) = exp.source.value.as_str()
                    && let Some(&tid) = spec_to_target.get(spec)
                {
                    star_reexports.push(tid);
                }
            }
            Statement::ExportDeclaration(exp) => {
                index_decl(file_id, &exp.declaration, true, &mut top_fns, &mut exported_fns, &mut top_classes, &mut exported_classes);
            }
            Statement::ExportFromDeclaration(ef) => {
                if ef.export_kind.is_type() {
                    continue;
                }
                let Some(spec) = ef.source.value.as_str() else { continue };
                let resolved_tid = spec_to_target.get(spec).copied();
                for s in &ef.specifiers {
                    if s.export_kind.is_type() {
                        continue;
                    }
                    let local = s.local.name().to_string();
                    let exported = s.exported.name().to_string();
                    let target = match resolved_tid {
                        Some(tid) => ImportTarget::Resolved { file_id: tid, exported_name: local },
                        None => ImportTarget::Unresolved { specifier: spec.to_string(), imported_name: local },
                    };
                    named_reexports.insert(exported, target);
                }
            }
            Statement::ExportNamedDeclaration(exp) => {
                if exp.export_kind.is_type() {
                    continue;
                }
                for spec in &exp.specifiers {
                    if spec.export_kind.is_type() {
                        continue;
                    }
                    let exported = spec.exported.name().to_string();
                    let local = spec.local.name().to_string();
                    if let Some(f) = top_fns.get(&local) {
                        exported_fns.insert(exported.clone(), f.clone());
                    }
                    if let Some(c) = top_classes.get(&local) {
                        exported_classes.insert(exported, c.clone());
                    }
                }
            }
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    if let Some(body) = &f.body {
                        let name = f.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.to_string());
                        let view =
                            FnView { file_id, name: name.clone(), is_async: f.r#async, params: &f.params, body: FnBodyRef::Block(body) };
                        if name != "default" {
                            top_fns.insert(name, view.clone());
                        }
                        exported_fns.insert("default".to_string(), view);
                    }
                }
                ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                    let name = c.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.to_string());
                    let view = ClassView { file_id, name: name.clone(), class: c };
                    if name != "default" {
                        top_classes.insert(name, view.clone());
                    }
                    exported_classes.insert("default".to_string(), view);
                }
                _ => {}
            },
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id
                    && let Some(body) = &f.body
                {
                    let name = id.name.to_string();
                    top_fns.insert(
                        name.clone(),
                        FnView { file_id, name, is_async: f.r#async, params: &f.params, body: FnBodyRef::Block(body) },
                    );
                }
            }
            Statement::ClassDeclaration(c) => {
                if let Some(id) = &c.id {
                    let name = id.name.to_string();
                    top_classes.insert(name.clone(), ClassView { file_id, name, class: c });
                }
            }
            Statement::VariableDeclaration(var) => {
                index_var_decl(file_id, var, false, &mut top_fns, &mut exported_fns, &mut top_classes, &mut exported_classes);
            }
            _ => {}
        }
    }

    ParsedModule {
        file_id,
        path: path.to_string(),
        text,
        digest: digest_text(text),
        lines,
        stmts,
        imports,
        named_reexports,
        star_reexports,
        top_fns,
        exported_fns,
        top_classes,
        exported_classes,
    }
}

fn index_decl<'a>(
    file_id: FileId,
    decl: &'a Declaration<'a>,
    exported: bool,
    top_fns: &mut BTreeMap<String, FnView<'a>>,
    exported_fns: &mut BTreeMap<String, FnView<'a>>,
    top_classes: &mut BTreeMap<String, ClassView<'a>>,
    exported_classes: &mut BTreeMap<String, ClassView<'a>>,
) {
    match decl {
        Declaration::FunctionDeclaration(f) => {
            if let Some(id) = &f.id
                && let Some(body) = &f.body
            {
                let name = id.name.to_string();
                let view = FnView { file_id, name: name.clone(), is_async: f.r#async, params: &f.params, body: FnBodyRef::Block(body) };
                top_fns.insert(name.clone(), view.clone());
                if exported {
                    exported_fns.insert(name, view);
                }
            }
        }
        Declaration::ClassDeclaration(c) => {
            if let Some(id) = &c.id {
                let name = id.name.to_string();
                let view = ClassView { file_id, name: name.clone(), class: c };
                top_classes.insert(name.clone(), view.clone());
                if exported {
                    exported_classes.insert(name, view);
                }
            }
        }
        Declaration::VariableDeclaration(var) => {
            index_var_decl(file_id, var, exported, top_fns, exported_fns, top_classes, exported_classes);
        }
        _ => {}
    }
}

fn index_var_decl<'a>(
    file_id: FileId,
    var: &'a VariableDeclaration<'a>,
    exported: bool,
    top_fns: &mut BTreeMap<String, FnView<'a>>,
    exported_fns: &mut BTreeMap<String, FnView<'a>>,
    top_classes: &mut BTreeMap<String, ClassView<'a>>,
    exported_classes: &mut BTreeMap<String, ClassView<'a>>,
) {
    for d in &var.declarations {
        let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
        let Some(init) = &d.init else { continue };
        let name = id.name.to_string();
        let unwrapped = unwrap_expr(init);
        if let Some(view) = expr_to_fn_view(file_id, &name, unwrapped) {
            top_fns.insert(name.clone(), view.clone());
            if exported {
                exported_fns.insert(name.clone(), view);
            }
        } else if let Expression::ClassExpression(c) = unwrapped {
            let view = ClassView { file_id, name: name.clone(), class: c };
            top_classes.insert(name.clone(), view.clone());
            if exported {
                exported_classes.insert(name, view);
            }
        }
    }
}

fn resolve_package_tail_imports(modules: &mut BTreeMap<FileId, ParsedModule<'_>>) {
    let mut updates: Vec<(FileId, String, ImportTarget)> = Vec::new();
    for (&fid, module) in modules.iter() {
        for (local, target) in &module.imports {
            let ImportTarget::Unresolved { specifier, imported_name } = target else { continue };
            if specifier.starts_with('.') || specifier.starts_with('/') {
                continue;
            }
            let Some(pkg_seg) = package_tail_segment(specifier) else { continue };
            let mut matches: Vec<FileId> = Vec::new();
            for (&cand_fid, cand_mod) in modules.iter() {
                if cand_fid == fid || !path_has_dir_segment(&cand_mod.path, pkg_seg) {
                    continue;
                }
                if cand_mod.exported_classes.contains_key(imported_name)
                    || cand_mod.exported_fns.contains_key(imported_name)
                    || cand_mod.named_reexports.contains_key(imported_name)
                {
                    matches.push(cand_fid);
                }
            }
            if matches.len() == 1 {
                updates.push((fid, local.clone(), ImportTarget::Resolved { file_id: matches[0], exported_name: imported_name.clone() }));
            }
        }
    }
    for (fid, local, resolved) in updates {
        if let Some(m) = modules.get_mut(&fid) {
            m.imports.insert(local, resolved);
        }
    }
}

enum ResolvedSymbol<'a> {
    Class(ClassView<'a>),
    Function(FnView<'a>),
    Unresolved { name: String, specifier: Option<String> },
}

fn resolve_local_symbol<'a>(file_id: FileId, name: &str, modules: &BTreeMap<FileId, ParsedModule<'a>>, depth: usize) -> ResolvedSymbol<'a> {
    if depth >= MAX_RESOLVE_DEPTH {
        return ResolvedSymbol::Unresolved { name: name.to_string(), specifier: None };
    }
    let Some(module) = modules.get(&file_id) else {
        return ResolvedSymbol::Unresolved { name: name.to_string(), specifier: None };
    };
    if let Some(c) = module.top_classes.get(name) {
        return ResolvedSymbol::Class(c.clone());
    }
    if let Some(f) = module.top_fns.get(name) {
        return ResolvedSymbol::Function(f.clone());
    }
    if let Some(target) = module.imports.get(name) {
        return resolve_import_target(target, modules, depth + 1);
    }
    ResolvedSymbol::Unresolved { name: name.to_string(), specifier: None }
}

fn resolve_exported_symbol<'a>(
    file_id: FileId,
    exported_name: &str,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    depth: usize,
) -> ResolvedSymbol<'a> {
    if depth >= MAX_RESOLVE_DEPTH {
        return ResolvedSymbol::Unresolved { name: exported_name.to_string(), specifier: None };
    }
    let Some(module) = modules.get(&file_id) else {
        return ResolvedSymbol::Unresolved { name: exported_name.to_string(), specifier: None };
    };
    if let Some(c) = module.exported_classes.get(exported_name) {
        return ResolvedSymbol::Class(c.clone());
    }
    if let Some(f) = module.exported_fns.get(exported_name) {
        return ResolvedSymbol::Function(f.clone());
    }
    if let Some(target) = module.named_reexports.get(exported_name) {
        return resolve_import_target(target, modules, depth + 1);
    }
    for &star_fid in &module.star_reexports {
        let res = resolve_exported_symbol(star_fid, exported_name, modules, depth + 1);
        if !matches!(res, ResolvedSymbol::Unresolved { .. }) {
            return res;
        }
    }
    ResolvedSymbol::Unresolved { name: exported_name.to_string(), specifier: None }
}

fn resolve_import_target<'a>(target: &ImportTarget, modules: &BTreeMap<FileId, ParsedModule<'a>>, depth: usize) -> ResolvedSymbol<'a> {
    match target {
        ImportTarget::Resolved { file_id, exported_name } => resolve_exported_symbol(*file_id, exported_name, modules, depth),
        ImportTarget::Namespace { .. } => ResolvedSymbol::Unresolved { name: "*".to_string(), specifier: None },
        ImportTarget::Unresolved { specifier, imported_name } => {
            ResolvedSymbol::Unresolved { name: imported_name.clone(), specifier: Some(specifier.clone()) }
        }
    }
}

fn resolve_member_symbol<'a>(
    file_id: FileId,
    ns_name: &str,
    member_name: &str,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> ResolvedSymbol<'a> {
    let Some(module) = modules.get(&file_id) else {
        return ResolvedSymbol::Unresolved { name: format!("{ns_name}.{member_name}"), specifier: None };
    };
    match module.imports.get(ns_name) {
        Some(ImportTarget::Namespace { file_id: tid }) => resolve_exported_symbol(*tid, member_name, modules, 1),
        Some(ImportTarget::Unresolved { specifier, .. }) => {
            ResolvedSymbol::Unresolved { name: format!("{ns_name}.{member_name}"), specifier: Some(specifier.clone()) }
        }
        _ => ResolvedSymbol::Unresolved { name: format!("{ns_name}.{member_name}"), specifier: None },
    }
}

fn collect_module_functions<'a>(file_id: FileId, stmts: &'a [Statement<'a>]) -> Vec<FnView<'a>> {
    let mut out = Vec::new();
    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    let name = f.id.as_ref().map_or_else(|| "<anonymous>".to_string(), |id| id.name.to_string());
                    out.push(FnView { file_id, name, is_async: f.r#async, params: &f.params, body: FnBodyRef::Block(body) });
                }
            }
            Statement::ExportDeclaration(exp) => {
                collect_decl_functions(file_id, &exp.declaration, &mut out);
            }
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    if let Some(body) = &f.body {
                        let name = f.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.to_string());
                        out.push(FnView { file_id, name, is_async: f.r#async, params: &f.params, body: FnBodyRef::Block(body) });
                    }
                }
                ExportDefaultDeclarationKind::ClassDeclaration(c) => collect_class_methods(file_id, c, &mut out),
                _ => {}
            },
            Statement::ClassDeclaration(c) => collect_class_methods(file_id, c, &mut out),
            Statement::VariableDeclaration(var) => collect_var_functions(file_id, var, &mut out),
            _ => {}
        }
    }
    out
}

fn collect_decl_functions<'a>(file_id: FileId, decl: &'a Declaration<'a>, out: &mut Vec<FnView<'a>>) {
    match decl {
        Declaration::FunctionDeclaration(f) => {
            if let Some(body) = &f.body {
                let name = f.id.as_ref().map_or_else(|| "<anonymous>".to_string(), |id| id.name.to_string());
                out.push(FnView { file_id, name, is_async: f.r#async, params: &f.params, body: FnBodyRef::Block(body) });
            }
        }
        Declaration::ClassDeclaration(c) => collect_class_methods(file_id, c, out),
        Declaration::VariableDeclaration(var) => collect_var_functions(file_id, var, out),
        _ => {}
    }
}

fn collect_var_functions<'a>(file_id: FileId, var: &'a VariableDeclaration<'a>, out: &mut Vec<FnView<'a>>) {
    for d in &var.declarations {
        let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
        let Some(init) = &d.init else { continue };
        let unwrapped = unwrap_expr(init);
        if let Some(view) = expr_to_fn_view(file_id, id.name.as_str(), unwrapped) {
            out.push(view);
        } else if let Expression::ClassExpression(c) = unwrapped {
            collect_class_methods(file_id, c, out);
        }
    }
}

fn collect_class_methods<'a>(file_id: FileId, class: &'a Class<'a>, out: &mut Vec<FnView<'a>>) {
    let class_name = class.id.as_ref().map_or("<class>", |id| id.name.as_str());
    for elem in &class.body.body {
        if let ClassElement::MethodDefinition(m) = elem
            && let Some(body) = &m.value.body
            && let Some(mname) = property_key_name(&m.key)
        {
            out.push(FnView {
                file_id,
                name: format!("{class_name}.{mname}"),
                is_async: m.value.r#async,
                params: &m.value.params,
                body: FnBodyRef::Block(body),
            });
        }
    }
}

// ---------------------------------------------------------------------------
// Step 1: Registration Function Extraction
// ---------------------------------------------------------------------------

struct LocalScope<'a> {
    param_names: BTreeSet<String>,
    bool_inits: BTreeMap<String, (Option<bool>, Span)>,
    local_closures: BTreeMap<String, (FnView<'a>, Span)>,
    object_inits: BTreeMap<String, (&'a Expression<'a>, Span)>,
    var_assignments: BTreeMap<String, Vec<(&'a Expression<'a>, Span)>>,
    member_assignments: Vec<(String, String, &'a Expression<'a>, Span)>,
}

fn extract_from_registration_fn<'a>(
    func: &FnView<'a>,
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> Vec<OnceCandidateIr> {
    let FnBodyRef::Block(body) = func.body else {
        return Vec::new();
    };

    let mut scope = LocalScope {
        param_names: collect_param_names(func.params),
        bool_inits: BTreeMap::new(),
        local_closures: BTreeMap::new(),
        object_inits: BTreeMap::new(),
        var_assignments: BTreeMap::new(),
        member_assignments: Vec::new(),
    };
    collect_local_scope(&body.statements, func.file_id, &mut scope);

    let mut wrappers = Vec::new();
    find_wrappers_in_stmts(&body.statements, &scope.param_names, &BTreeMap::new(), module, &mut wrappers);
    if wrappers.is_empty() {
        return Vec::new();
    }

    let mut out = Vec::new();
    for wrapper in wrappers {
        if let Some(cand) = assemble_candidate(func, &wrapper, &scope, module, modules) {
            out.push(cand);
        }
    }
    out
}

fn collect_param_names(params: &FormalParameters<'_>) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    for p in &params.items {
        collect_binding_names(&p.pattern, &mut names);
    }
    if let Some(rest) = &params.rest {
        collect_binding_names(&rest.rest.argument, &mut names);
    }
    names
}

fn collect_binding_names(pat: &BindingPattern<'_>, out: &mut BTreeSet<String>) {
    match pat {
        BindingPattern::BindingIdentifier(id) => {
            out.insert(id.name.to_string());
        }
        BindingPattern::AssignmentPattern(a) => collect_binding_names(&a.left, out),
        BindingPattern::ObjectPattern(obj) => {
            for prop in &obj.properties {
                collect_binding_names(&prop.value, out);
            }
            if let Some(rest) = &obj.rest {
                collect_binding_names(&rest.argument, out);
            }
        }
        BindingPattern::ArrayPattern(arr) => {
            for elem in &arr.elements {
                if let Some(pat) = elem.as_binding_pattern() {
                    collect_binding_names(pat, out);
                }
            }
            if let Some(rest) = &arr.rest {
                collect_binding_names(&rest.argument, out);
            }
        }
    }
}

fn collect_local_scope<'a>(stmts: &'a [Statement<'a>], file_id: FileId, scope: &mut LocalScope<'a>) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(var) => {
                for d in &var.declarations {
                    let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
                    let name = id.name.to_string();
                    if let Some(init) = &d.init {
                        let unwrapped = unwrap_expr(init);
                        if let Some(b) = eval_const_bool(unwrapped) {
                            scope.bool_inits.insert(name.clone(), (Some(b), d.span));
                        }
                        if let Some(fv) = expr_to_fn_view(file_id, &name, unwrapped) {
                            scope.local_closures.insert(name.clone(), (fv, d.span));
                        }
                        if matches!(
                            unwrapped,
                            Expression::NewExpression(_) | Expression::CallExpression(_) | Expression::ObjectExpression(_)
                        ) {
                            scope.object_inits.insert(name.clone(), (unwrapped, d.span));
                        }
                    }
                }
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id
                    && let Some(body) = &f.body
                {
                    let name = id.name.to_string();
                    scope.local_closures.insert(
                        name.clone(),
                        (FnView { file_id, name, is_async: f.r#async, params: &f.params, body: FnBodyRef::Block(body) }, f.span),
                    );
                }
            }
            Statement::ExpressionStatement(es) => {
                collect_assign_in_expr(&es.expression, file_id, scope);
            }
            Statement::IfStatement(if_s) => {
                collect_local_scope_single(&if_s.consequent, file_id, scope);
                if let Some(alt) = &if_s.alternate {
                    collect_local_scope_single(alt, file_id, scope);
                }
            }
            Statement::BlockStatement(b) => collect_local_scope(&b.body, file_id, scope),
            Statement::TryStatement(t) => {
                collect_local_scope(&t.block.body, file_id, scope);
                if let Some(h) = &t.handler {
                    collect_local_scope(&h.body.body, file_id, scope);
                }
                if let Some(f) = &t.finalizer {
                    collect_local_scope(&f.body, file_id, scope);
                }
            }
            Statement::SwitchStatement(sw) => {
                for case in &sw.cases {
                    collect_local_scope(&case.consequent, file_id, scope);
                }
            }
            _ => {}
        }
    }
}

fn collect_local_scope_single<'a>(stmt: &'a Statement<'a>, file_id: FileId, scope: &mut LocalScope<'a>) {
    match stmt {
        Statement::BlockStatement(b) => collect_local_scope(&b.body, file_id, scope),
        other => collect_local_scope(std::slice::from_ref(other), file_id, scope),
    }
}

fn collect_assign_in_expr<'a>(expr: &'a Expression<'a>, file_id: FileId, scope: &mut LocalScope<'a>) {
    let expr = unwrap_expr(expr);
    if let Expression::AssignmentExpression(a) = expr
        && a.operator == AssignmentOperator::Assign
    {
        let rhs = unwrap_expr(&a.right);
        match &a.left {
            AssignmentTarget::AssignmentTargetIdentifier(id) => {
                let name = id.name.to_string();
                scope.var_assignments.entry(name.clone()).or_default().push((rhs, a.span));
                if let Some(fv) = expr_to_fn_view(file_id, &name, rhs) {
                    scope.local_closures.entry(name).or_insert((fv, a.span));
                }
            }
            AssignmentTarget::StaticMemberExpression(m) => {
                if let Expression::Identifier(obj) = unwrap_expr(&m.object) {
                    scope.member_assignments.push((obj.name.to_string(), m.property.name.to_string(), rhs, a.span));
                }
            }
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// Step 2: One-Shot Wrapper Discovery
// ---------------------------------------------------------------------------

fn find_wrappers_in_stmts<'a>(
    stmts: &'a [Statement<'a>],
    param_names: &BTreeSet<String>,
    outer_bools: &BTreeMap<String, (Option<bool>, Span)>,
    module: &ParsedModule<'a>,
    out: &mut Vec<WrapperExtract>,
) {
    let mut block_aliases: BTreeMap<String, String> = BTreeMap::new();
    let mut block_bools = outer_bools.clone();

    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(var) => {
                for d in &var.declarations {
                    let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
                    let Some(init) = &d.init else { continue };
                    let unwrapped = unwrap_expr(init);
                    let lhs_name = id.name.to_string();

                    if let Some(b) = eval_const_bool(unwrapped) {
                        block_bools.insert(lhs_name.clone(), (Some(b), d.span));
                    }

                    if let Expression::Identifier(rhs_id) = unwrapped {
                        block_aliases.insert(lhs_name.clone(), rhs_id.name.to_string());
                    }

                    if let Expression::ConditionalExpression(cond) = unwrapped {
                        try_extract_wrapper_from_closure(
                            &lhs_name,
                            unwrap_expr(&cond.consequent),
                            &block_aliases,
                            param_names,
                            &block_bools,
                            module,
                            out,
                        );
                        try_extract_wrapper_from_closure(
                            &lhs_name,
                            unwrap_expr(&cond.alternate),
                            &block_aliases,
                            param_names,
                            &block_bools,
                            module,
                            out,
                        );
                    } else {
                        try_extract_wrapper_from_closure(&lhs_name, unwrapped, &block_aliases, param_names, &block_bools, module, out);
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
                    && a.operator == AssignmentOperator::Assign
                    && let AssignmentTarget::AssignmentTargetIdentifier(lhs) = &a.left
                {
                    let lhs_name = lhs.name.to_string();
                    try_extract_wrapper_from_closure(
                        &lhs_name,
                        unwrap_expr(&a.right),
                        &block_aliases,
                        param_names,
                        &block_bools,
                        module,
                        out,
                    );
                }
            }
            Statement::IfStatement(if_s) => {
                find_wrappers_in_single(&if_s.consequent, param_names, &block_bools, module, out);
                if let Some(alt) = &if_s.alternate {
                    find_wrappers_in_single(alt, param_names, &block_bools, module, out);
                }
            }
            Statement::BlockStatement(b) => {
                find_wrappers_in_stmts(&b.body, param_names, &block_bools, module, out);
            }
            _ => {}
        }
    }
}

fn find_wrappers_in_single<'a>(
    stmt: &'a Statement<'a>,
    param_names: &BTreeSet<String>,
    outer_bools: &BTreeMap<String, (Option<bool>, Span)>,
    module: &ParsedModule<'a>,
    out: &mut Vec<WrapperExtract>,
) {
    match stmt {
        Statement::BlockStatement(b) => find_wrappers_in_stmts(&b.body, param_names, outer_bools, module, out),
        other => find_wrappers_in_stmts(std::slice::from_ref(other), param_names, outer_bools, module, out),
    }
}

fn try_extract_wrapper_from_closure<'a>(
    wrapper_cb_name: &str,
    expr: &'a Expression<'a>,
    block_aliases: &BTreeMap<String, String>,
    param_names: &BTreeSet<String>,
    block_bools: &BTreeMap<String, (Option<bool>, Span)>,
    module: &ParsedModule<'a>,
    out: &mut Vec<WrapperExtract>,
) {
    let Some((is_async, body_stmts, closure_span)) = extract_closure_block(expr) else {
        return;
    };

    let mut candidate_saved: BTreeSet<String> = BTreeSet::new();
    for (alias, orig) in block_aliases {
        if orig == wrapper_cb_name || param_names.contains(orig) {
            candidate_saved.insert(alias.clone());
        }
    }
    for p in param_names {
        if p != wrapper_cb_name {
            candidate_saved.insert(p.clone());
        }
    }
    if candidate_saved.is_empty() {
        return;
    }

    let mut pre_callout_assignments = Vec::new();
    let mut wrapper_guards = Vec::new();
    let mut pre_callout_calls: Vec<CleanupTarget> = Vec::new();
    let mut post_callout_calls: Vec<CleanupTarget> = Vec::new();

    let mut found_callout: Option<(String, Span)> = None;
    let mut finally_cleanup: Option<CleanupTarget> = None;

    for stmt in body_stmts {
        if found_callout.is_none() {
            if let Some(guard) = extract_early_return_bool_guard(stmt) {
                wrapper_guards.push(guard);
                continue;
            }
            if let Statement::TryStatement(try_s) = stmt
                && let Some((saved_name, call_span)) = find_saved_cb_call_in_stmts(&try_s.block.body, &candidate_saved)
            {
                found_callout = Some((saved_name, call_span));
                if let Some(fin) = &try_s.finalizer {
                    finally_cleanup = find_cleanup_call_in_stmts(&fin.body, &candidate_saved, module);
                }
                collect_pre_callout_assigns_before_span(&try_s.block.body, call_span.start, module, &mut pre_callout_assignments);
                continue;
            }
            if let Some((saved_name, call_span)) = find_saved_cb_call_in_stmts(std::slice::from_ref(stmt), &candidate_saved) {
                found_callout = Some((saved_name, call_span));
                continue;
            }
            collect_claim_assigns_in_stmt(stmt, module, &mut pre_callout_assignments);
            if let Some(ct) = find_cleanup_call_in_stmts(std::slice::from_ref(stmt), &candidate_saved, module) {
                pre_callout_calls.push(ct);
            }
        } else if let Some(ct) = find_cleanup_call_in_stmts(std::slice::from_ref(stmt), &candidate_saved, module) {
            post_callout_calls.push(ct);
        }
    }

    let Some((saved_cb_name, callout_span)) = found_callout else {
        return;
    };

    let (cleanup_timing, cleanup_target) = if let Some(pre) = pre_callout_calls.into_iter().next() {
        (CleanupTiming::PreCalloutStop, pre)
    } else if let Some(fin) = finally_cleanup {
        (CleanupTiming::PostCalloutFinally, fin)
    } else if let Some(post) = post_callout_calls.into_iter().next() {
        (CleanupTiming::PostCalloutUnprotected, post)
    } else {
        return;
    };

    out.push(WrapperExtract {
        wrapper_cb_name: wrapper_cb_name.to_string(),
        saved_cb_name,
        wrapper_span: closure_span,
        callout_span,
        cleanup_timing,
        cleanup_target,
        pre_callout_assignments,
        wrapper_guards,
        enclosing_bool_inits: block_bools.clone(),
        is_async_wrapper: is_async,
    });
}

fn extract_closure_block<'a>(expr: &'a Expression<'a>) -> Option<(bool, &'a [Statement<'a>], Span)> {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(b) => Some((a.r#async, b.statements.as_slice(), a.span)),
            _ => None,
        },
        Expression::FunctionExpression(f) => f.body.as_ref().map(|b| (f.r#async, b.statements.as_slice(), f.span)),
        _ => None,
    }
}

fn find_saved_cb_call_in_stmts(stmts: &[Statement<'_>], candidates: &BTreeSet<String>) -> Option<(String, Span)> {
    for stmt in stmts {
        if let Some(found) = find_saved_cb_call_in_stmt(stmt, candidates) {
            return Some(found);
        }
    }
    None
}

fn find_saved_cb_call_in_stmt(stmt: &Statement<'_>, candidates: &BTreeSet<String>) -> Option<(String, Span)> {
    match stmt {
        Statement::ReturnStatement(r) => r.argument.as_ref().and_then(|e| find_saved_cb_call_in_expr(e, candidates)),
        Statement::ExpressionStatement(e) => find_saved_cb_call_in_expr(&e.expression, candidates),
        Statement::VariableDeclaration(v) => {
            v.declarations.iter().filter_map(|d| d.init.as_ref()).find_map(|e| find_saved_cb_call_in_expr(e, candidates))
        }
        Statement::BlockStatement(b) => find_saved_cb_call_in_stmts(&b.body, candidates),
        Statement::IfStatement(i) => find_saved_cb_call_in_stmt(&i.consequent, candidates)
            .or_else(|| i.alternate.as_ref().and_then(|a| find_saved_cb_call_in_stmt(a, candidates))),
        Statement::TryStatement(t) => find_saved_cb_call_in_stmts(&t.block.body, candidates),
        _ => None,
    }
}

fn find_saved_cb_call_in_expr(expr: &Expression<'_>, candidates: &BTreeSet<String>) -> Option<(String, Span)> {
    let expr = unwrap_expr(expr);
    match expr {
        Expression::CallExpression(call) => {
            let callee = unwrap_expr(&call.callee);
            if let Expression::Identifier(id) = callee
                && candidates.contains(id.name.as_str())
            {
                return Some((id.name.to_string(), call.span));
            }
            if let Expression::StaticMemberExpression(m) = callee
                && let Expression::Identifier(obj) = unwrap_expr(&m.object)
                && candidates.contains(obj.name.as_str())
                && matches!(m.property.name.as_str(), "call" | "apply")
            {
                return Some((obj.name.to_string(), call.span));
            }
            for arg in &call.arguments {
                if let Some(arg_expr) = arg.as_expression()
                    && let Expression::Identifier(id) = unwrap_expr(arg_expr)
                    && candidates.contains(id.name.as_str())
                {
                    return Some((id.name.to_string(), call.span));
                }
            }
            None
        }
        Expression::ChainExpression(c) => match &c.expression {
            ChainElement::CallExpression(call) => {
                if let Expression::Identifier(id) = unwrap_expr(&call.callee)
                    && candidates.contains(id.name.as_str())
                {
                    return Some((id.name.to_string(), call.span));
                }
                None
            }
            _ => None,
        },
        Expression::AwaitExpression(a) => find_saved_cb_call_in_expr(&a.argument, candidates),
        Expression::ConditionalExpression(c) => {
            find_saved_cb_call_in_expr(&c.consequent, candidates).or_else(|| find_saved_cb_call_in_expr(&c.alternate, candidates))
        }
        Expression::AssignmentExpression(a) => find_saved_cb_call_in_expr(&a.right, candidates),
        _ => None,
    }
}

fn find_cleanup_call_in_stmts(stmts: &[Statement<'_>], saved_cbs: &BTreeSet<String>, module: &ParsedModule<'_>) -> Option<CleanupTarget> {
    for stmt in stmts {
        if let Some(found) = find_cleanup_call_in_stmt(stmt, saved_cbs, module) {
            return Some(found);
        }
    }
    None
}

fn find_cleanup_call_in_stmt(stmt: &Statement<'_>, saved_cbs: &BTreeSet<String>, module: &ParsedModule<'_>) -> Option<CleanupTarget> {
    match stmt {
        Statement::ExpressionStatement(es) => classify_cleanup_expr(&es.expression, saved_cbs, module),
        Statement::BlockStatement(b) => find_cleanup_call_in_stmts(&b.body, saved_cbs, module),
        Statement::IfStatement(i) => find_cleanup_call_in_stmt(&i.consequent, saved_cbs, module)
            .or_else(|| i.alternate.as_ref().and_then(|a| find_cleanup_call_in_stmt(a, saved_cbs, module))),
        Statement::ReturnStatement(r) => r.argument.as_ref().and_then(|e| classify_cleanup_expr(e, saved_cbs, module)),
        _ => None,
    }
}

fn classify_cleanup_expr(expr: &Expression<'_>, saved_cbs: &BTreeSet<String>, module: &ParsedModule<'_>) -> Option<CleanupTarget> {
    let expr = unwrap_expr(expr);
    if let Expression::AwaitExpression(a) = expr {
        return Some(CleanupTarget::AsyncCleanup { mechanism: "await".to_string(), span: a.span });
    }
    if let Some(mech) = detect_async_scheduling_expr(expr) {
        return Some(CleanupTarget::AsyncCleanup { mechanism: mech, span: expr.span() });
    }
    match expr {
        Expression::CallExpression(call) => {
            let callee = unwrap_expr(&call.callee);
            match callee {
                Expression::Identifier(id) if !saved_cbs.contains(id.name.as_str()) => {
                    Some(CleanupTarget::LocalCall { callee: id.name.to_string(), span: call.span })
                }
                Expression::StaticMemberExpression(m) => {
                    if let Expression::Identifier(obj) = unwrap_expr(&m.object)
                        && !saved_cbs.contains(obj.name.as_str())
                    {
                        Some(CleanupTarget::MemberCall {
                            receiver: obj.name.to_string(),
                            method: m.property.name.to_string(),
                            span: call.span,
                        })
                    } else {
                        Some(CleanupTarget::Opaque { snippet: module.snippet(call.span), span: call.span })
                    }
                }
                _ => Some(CleanupTarget::Opaque { snippet: module.snippet(call.span), span: call.span }),
            }
        }
        Expression::ChainExpression(c) => match &c.expression {
            ChainElement::CallExpression(call) => {
                let callee = unwrap_expr(&call.callee);
                match callee {
                    Expression::Identifier(id) if !saved_cbs.contains(id.name.as_str()) => {
                        Some(CleanupTarget::LocalCall { callee: id.name.to_string(), span: call.span })
                    }
                    Expression::StaticMemberExpression(m) => {
                        if let Expression::Identifier(obj) = unwrap_expr(&m.object)
                            && !saved_cbs.contains(obj.name.as_str())
                        {
                            Some(CleanupTarget::MemberCall {
                                receiver: obj.name.to_string(),
                                method: m.property.name.to_string(),
                                span: call.span,
                            })
                        } else {
                            Some(CleanupTarget::Opaque { snippet: module.snippet(call.span), span: call.span })
                        }
                    }
                    _ => Some(CleanupTarget::Opaque { snippet: module.snippet(call.span), span: call.span }),
                }
            }
            _ => None,
        },
        _ => None,
    }
}

fn collect_pre_callout_assigns_before_span(
    stmts: &[Statement<'_>],
    cutoff_start: u32,
    module: &ParsedModule<'_>,
    out: &mut Vec<ClaimAssignment>,
) {
    for stmt in stmts {
        if stmt.span().start >= cutoff_start {
            break;
        }
        collect_claim_assigns_in_stmt(stmt, module, out);
    }
}

fn collect_claim_assigns_in_stmt(stmt: &Statement<'_>, module: &ParsedModule<'_>, out: &mut Vec<ClaimAssignment>) {
    if let Statement::ExpressionStatement(es) = stmt
        && let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
        && a.operator == AssignmentOperator::Assign
        && let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left
    {
        let rhs = unwrap_expr(&a.right);
        out.push(ClaimAssignment {
            var_name: id.name.to_string(),
            value: eval_const_bool(rhs),
            expr_snippet: module.snippet(rhs.span()),
            span: a.span,
        });
    }
}

fn extract_early_return_bool_guard(stmt: &Statement<'_>) -> Option<WrapperGuardCheck> {
    let Statement::IfStatement(if_s) = stmt else { return None };
    if if_s.alternate.is_some() || !is_early_return_stmt(&if_s.consequent) {
        return None;
    }
    let test = unwrap_expr(&if_s.test);
    match test {
        Expression::Identifier(id) => Some(WrapperGuardCheck { var_name: id.name.to_string(), returns_when_true: true, span: if_s.span }),
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            if let Expression::Identifier(id) = unwrap_expr(&u.argument) {
                Some(WrapperGuardCheck { var_name: id.name.to_string(), returns_when_true: false, span: if_s.span })
            } else {
                None
            }
        }
        _ => None,
    }
}

fn is_early_return_stmt(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ReturnStatement(_) => true,
        Statement::BlockStatement(b) => b.body.len() == 1 && matches!(b.body[0], Statement::ReturnStatement(_)),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Step 3: Joining Wrapper -> Stop Handle -> Effect Class -> Job -> Scheduler
// ---------------------------------------------------------------------------

fn assemble_candidate<'a>(
    func: &FnView<'a>,
    wrapper: &WrapperExtract,
    scope: &LocalScope<'a>,
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> Option<OnceCandidateIr> {
    let mut blocking_reasons: Vec<String> = Vec::new();
    let mut sites: Vec<OnceSite> = Vec::new();
    let mut source_digests: Vec<(String, String)> = Vec::new();
    push_unique_digest(&mut source_digests, &module.path, &module.digest);

    sites.push(module.site(wrapper.wrapper_span, format!("One-shot wrapper ({})", wrapper.cleanup_timing.label())));
    sites.push(module.site(wrapper.callout_span, format!("User callback callout `{}`", wrapper.saved_cb_name)));

    if wrapper.is_async_wrapper {
        blocking_reasons.push("one-shot wrapper closure is async (unmodeled async cleanup/reentrancy)".to_string());
    }

    if let Some(assigns) = scope.var_assignments.get(&wrapper.wrapper_cb_name) {
        let extra = assigns.iter().filter(|(_, sp)| *sp != wrapper.wrapper_span && !span_contains(*sp, wrapper.wrapper_span)).count();
        if extra > 0 {
            blocking_reasons.push(format!("dynamic handler replacement of `{}` outside one-shot wrapper", wrapper.wrapper_cb_name));
        }
    }

    // 1. Resolve cleanup target -> `(effect_var, stop_method)` or direct local active variable.
    let mut stop_effect_var: Option<String> = None;
    let mut stop_method_name: Option<String> = None;
    let mut local_active_var: Option<String> = None;

    match &wrapper.cleanup_target {
        CleanupTarget::AsyncCleanup { mechanism, span } => {
            sites.push(module.site(*span, format!("Async cleanup ({mechanism})")));
            blocking_reasons.push(format!("async cleanup via `{mechanism}` precludes synchronous termination proof"));
        }
        CleanupTarget::Opaque { snippet, span } => {
            sites.push(module.site(*span, "Unresolved cleanup expression"));
            blocking_reasons.push(format!("unresolved cleanup expression `{snippet}`"));
        }
        CleanupTarget::MemberCall { receiver, method, span } => {
            sites.push(module.site(*span, format!("Stop call `{receiver}.{method}()`")));
            stop_effect_var = Some(receiver.clone());
            stop_method_name = Some(method.clone());
        }
        CleanupTarget::LocalCall { callee, span } => {
            sites.push(module.site(*span, format!("Stop handle call `{callee}()`")));
            if let Some((stop_fn, stop_decl_span)) = scope.local_closures.get(callee) {
                sites.push(module.site(*stop_decl_span, format!("Stop handle `{callee}`")));
                if stop_fn.is_async {
                    blocking_reasons.push(format!("stop handle `{callee}` is async"));
                } else {
                    inspect_stop_handle(stop_fn, &mut stop_effect_var, &mut stop_method_name, &mut local_active_var, &mut blocking_reasons);
                }
            } else {
                blocking_reasons.push(format!("unresolved stop handle `{callee}`"));
            }
        }
    }

    // 2. Locate the job closure that invokes `wrapper.wrapper_cb_name`.
    let job_analysis =
        find_job_invoking_cb(&wrapper.wrapper_cb_name, stop_effect_var.as_deref(), local_active_var.as_deref(), scope, module);

    // Require connection to either a trigger job or a local constructed effect/subscription.
    if job_analysis.is_none() && stop_effect_var.is_none() {
        return None;
    }

    let Some(job) = job_analysis else {
        let eff_var = stop_effect_var.unwrap_or_else(|| "<unknown>".to_string());
        if !scope.object_inits.contains_key(&eff_var) {
            return None;
        }
        blocking_reasons.push(format!("unresolved job/trigger function invoking wrapped callback `{}`", wrapper.wrapper_cb_name));
        return Some(OnceCandidateIr {
            wrapper_path: module.path.clone(),
            effect_path: module.path.clone(),
            registration_name: func.name.clone(),
            wrapper_cb_name: wrapper.wrapper_cb_name.clone(),
            saved_cb_name: wrapper.saved_cb_name.clone(),
            effect_var_name: eff_var,
            effect_class_name: "<unresolved>".to_string(),
            job_name: "<unresolved>".to_string(),
            cleanup_timing: wrapper.cleanup_timing,
            pre_callout_claim: PreCalloutClaim::None,
            scheduler_route: SchedulerRoute::MissingFeedbackEdge,
            has_change_comparison: true,
            updates_old_value_before_callout: true,
            running_guard_cleared_before_callout: true,
            notified_guard_cleared_before_trigger: true,
            effect_holds_scheduler_reentrancy_lock: false,
            active_checked_on_reentry: false,
            blocking_reasons,
            sites,
            source_digests,
        });
    };

    sites.push(module.site(job.job_span, format!("Trigger job `{}`", job.job_name)));
    if let Some(ref ov_site) = job.old_value_update_site {
        sites.push(ov_site.clone());
    }
    if job.is_async_job {
        blocking_reasons.push(format!("trigger job `{}` is async", job.job_name));
    }

    // 3. Determine scheduler route attaching `job` to `effect_var`.
    let (scheduler_field_name, scheduler_route, sched_site) =
        find_scheduler_route(&job.job_name, stop_effect_var.as_deref(), scope, module, modules);
    if let Some(s) = sched_site {
        sites.push(s);
    }

    // 4. Resolve the effect class / factory across files (if `stop_effect_var` is present).
    let effect_var_name = stop_effect_var.clone().unwrap_or_else(|| "<local>".to_string());
    let effect_analysis = if let Some(ref eff_var) = stop_effect_var {
        analyze_effect_object(
            eff_var,
            stop_method_name.as_deref(),
            job.run_method_name.as_deref(),
            scheduler_field_name.as_deref(),
            scope,
            module,
            modules,
        )
    } else {
        EffectAnalysis {
            effect_file_id: module.file_id,
            effect_class_name: "<closure>".to_string(),
            stop_site: None,
            run_clears_running_site: None,
            running_guard_cleared: true,
            notified_clears_before_trigger_site: None,
            notified_guard_cleared: true,
            trigger_invokes_scheduler_sync: scheduler_route.is_sync_enabled(),
            trigger_site: None,
            holds_scheduler_reentrancy_lock: false,
            checks_active_before_trigger: false,
            blocking_reasons: Vec::new(),
        }
    };

    if let Some(eff_mod) = modules.get(&effect_analysis.effect_file_id) {
        push_unique_digest(&mut source_digests, &eff_mod.path, &eff_mod.digest);
    }
    if let Some(s) = effect_analysis.stop_site {
        sites.push(s);
    }
    if let Some(s) = effect_analysis.run_clears_running_site {
        sites.push(s);
    }
    if let Some(s) = effect_analysis.notified_clears_before_trigger_site {
        sites.push(s);
    }
    if let Some(s) = effect_analysis.trigger_site {
        sites.push(s);
    }
    for r in effect_analysis.blocking_reasons {
        push_unique_reason(&mut blocking_reasons, r);
    }

    if !scheduler_route.is_sync_enabled() {
        push_unique_reason(&mut blocking_reasons, scheduler_route.label());
    } else if !effect_analysis.trigger_invokes_scheduler_sync {
        push_unique_reason(
            &mut blocking_reasons,
            format!("effect `{}` has no verifiable synchronous scheduler trigger path", effect_analysis.effect_class_name),
        );
    }

    // 5. Evaluate pre-callout claim flag.
    let mut all_bool_inits = scope.bool_inits.clone();
    for (k, v) in &wrapper.enclosing_bool_inits {
        all_bool_inits.entry(k.clone()).or_insert(*v);
    }
    let (pre_callout_claim, claim_sites) = resolve_pre_callout_claim(wrapper, &job, &all_bool_inits, scope, module, &mut blocking_reasons);
    sites.extend(claim_sites);

    let active_checked_on_reentry = job.checks_active_at_entry || effect_analysis.checks_active_before_trigger;
    let effect_path = modules.get(&effect_analysis.effect_file_id).map_or_else(|| module.path.clone(), |m| m.path.clone());

    Some(OnceCandidateIr {
        wrapper_path: module.path.clone(),
        effect_path,
        registration_name: func.name.clone(),
        wrapper_cb_name: wrapper.wrapper_cb_name.clone(),
        saved_cb_name: wrapper.saved_cb_name.clone(),
        effect_var_name,
        effect_class_name: effect_analysis.effect_class_name,
        job_name: job.job_name,
        cleanup_timing: wrapper.cleanup_timing,
        pre_callout_claim,
        scheduler_route,
        has_change_comparison: job.has_change_comparison,
        updates_old_value_before_callout: job.updates_old_value_before_callout,
        running_guard_cleared_before_callout: effect_analysis.running_guard_cleared,
        notified_guard_cleared_before_trigger: effect_analysis.notified_guard_cleared,
        effect_holds_scheduler_reentrancy_lock: effect_analysis.holds_scheduler_reentrancy_lock,
        active_checked_on_reentry,
        blocking_reasons,
        sites,
        source_digests,
    })
}

fn inspect_stop_handle(
    stop_fn: &FnView<'_>,
    stop_effect_var: &mut Option<String>,
    stop_method_name: &mut Option<String>,
    local_active_var: &mut Option<String>,
    blocking_reasons: &mut Vec<String>,
) {
    let mut inspect_expr = |e: &Expression<'_>| {
        let e = unwrap_expr(e);
        if let Some(mech) = detect_async_scheduling_expr(e) {
            push_unique_reason(blocking_reasons, format!("stop handle `{}` defers cleanup via `{mech}`", stop_fn.name));
            return;
        }
        match e {
            Expression::CallExpression(call) => {
                if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                    && let Expression::Identifier(obj) = unwrap_expr(&m.object)
                    && stop_effect_var.is_none()
                {
                    *stop_effect_var = Some(obj.name.to_string());
                    *stop_method_name = Some(m.property.name.to_string());
                }
            }
            Expression::AssignmentExpression(a) if a.operator == AssignmentOperator::Assign => {
                if let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left
                    && eval_const_bool(unwrap_expr(&a.right)) == Some(false)
                    && local_active_var.is_none()
                {
                    *local_active_var = Some(id.name.to_string());
                }
            }
            _ => {}
        }
    };

    match stop_fn.body {
        FnBodyRef::Expr(e) => inspect_expr(e),
        FnBodyRef::Block(b) => {
            walk_stmts_shallow(&b.statements, &mut |stmt| match stmt {
                Statement::ExpressionStatement(es) => inspect_expr(&es.expression),
                Statement::ReturnStatement(r) => {
                    if let Some(arg) = &r.argument {
                        inspect_expr(arg);
                    }
                }
                _ => {}
            });
        }
    }
}

// ---------------------------------------------------------------------------
// Step 4: Job Analysis
// ---------------------------------------------------------------------------

fn find_job_invoking_cb<'a>(
    cb_name: &str,
    effect_var: Option<&str>,
    local_active_var: Option<&str>,
    scope: &LocalScope<'a>,
    module: &ParsedModule<'a>,
) -> Option<JobAnalysis> {
    let cb_set = BTreeSet::from([cb_name.to_string()]);
    for (name, (fv, decl_span)) in &scope.local_closures {
        let FnBodyRef::Block(body) = fv.body else { continue };
        let Some((_, callout_span)) = find_saved_cb_call_in_stmts(&body.statements, &cb_set) else {
            continue;
        };
        return Some(analyze_job_body(name, *decl_span, fv.is_async, &body.statements, callout_span, effect_var, local_active_var, module));
    }
    for (obj, prop, rhs, span) in &scope.member_assignments {
        if let Some(ev) = effect_var
            && obj != ev
        {
            continue;
        }
        if let Some((is_async, stmts, _)) = extract_closure_block(rhs)
            && let Some((_, callout_span)) = find_saved_cb_call_in_stmts(stmts, &cb_set)
        {
            let name = format!("{obj}.{prop}");
            return Some(analyze_job_body(&name, *span, is_async, stmts, callout_span, effect_var, local_active_var, module));
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn analyze_job_body(
    job_name: &str,
    job_span: Span,
    is_async_job: bool,
    stmts: &[Statement<'_>],
    callout_span: Span,
    effect_var: Option<&str>,
    local_active_var: Option<&str>,
    module: &ParsedModule<'_>,
) -> JobAnalysis {
    let mut entry_bool_guards = Vec::new();
    let mut checks_active_at_entry = false;
    let mut run_method_name: Option<String> = None;
    let mut new_value_var: Option<String> = None;
    let mut old_value_assign_span: Option<Span> = None;
    let mut old_value_var: Option<String> = None;
    let mut pre_callout_assignments = Vec::new();

    for stmt in stmts {
        if stmt.span().start >= callout_span.start {
            break;
        }
        if let Statement::IfStatement(if_s) = stmt {
            if if_s.alternate.is_none() && is_early_return_stmt(&if_s.consequent) {
                collect_or_guard_terms(&if_s.test, effect_var, local_active_var, &mut checks_active_at_entry, &mut entry_bool_guards);
            } else if span_contains(if_s.consequent.span(), callout_span) {
                collect_positive_guard_terms(&if_s.test, effect_var, local_active_var, &mut checks_active_at_entry, &mut entry_bool_guards);
            }
        }
    }

    walk_stmts_shallow(stmts, &mut |stmt| match stmt {
        Statement::VariableDeclaration(var) => {
            for d in &var.declarations {
                let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
                let Some(init) = &d.init else { continue };
                if let Expression::CallExpression(call) = unwrap_expr(init)
                    && let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                    && let Expression::Identifier(obj) = unwrap_expr(&m.object)
                    && effect_var.is_none_or(|ev| ev == obj.name.as_str())
                {
                    run_method_name = Some(m.property.name.to_string());
                    new_value_var = Some(id.name.to_string());
                }
            }
        }
        Statement::ExpressionStatement(es) => {
            if let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
                && a.operator == AssignmentOperator::Assign
                && let AssignmentTarget::AssignmentTargetIdentifier(lhs) = &a.left
            {
                let rhs = unwrap_expr(&a.right);
                if let Some(ref nv) = new_value_var
                    && expr_references_ident(rhs, nv)
                {
                    old_value_var = Some(lhs.name.to_string());
                    old_value_assign_span = Some(a.span);
                } else if a.span.start < callout_span.start {
                    pre_callout_assignments.push(ClaimAssignment {
                        var_name: lhs.name.to_string(),
                        value: eval_const_bool(rhs),
                        expr_snippet: module.snippet(rhs.span()),
                        span: a.span,
                    });
                }
            }
        }
        _ => {}
    });

    let has_change_comparison =
        if let (Some(nv), Some(ov)) = (&new_value_var, &old_value_var) { stmts_compare_pair(stmts, nv, ov) } else { false };

    let updates_old_value_before_callout = old_value_assign_span.is_none_or(|sp| sp.start < callout_span.start);
    let old_value_update_site = old_value_assign_span.map(|sp| {
        let label = if updates_old_value_before_callout {
            "Comparison value updated before callout"
        } else {
            "Comparison value updated after callout"
        };
        module.site(sp, label)
    });

    JobAnalysis {
        job_name: job_name.to_string(),
        job_span,
        run_method_name,
        has_change_comparison,
        updates_old_value_before_callout,
        old_value_update_site,
        checks_active_at_entry,
        entry_bool_guards,
        pre_callout_assignments,
        is_async_job,
    }
}

fn collect_or_guard_terms(
    expr: &Expression<'_>,
    effect_var: Option<&str>,
    local_active_var: Option<&str>,
    checks_active: &mut bool,
    bool_guards: &mut Vec<WrapperGuardCheck>,
) {
    let expr = unwrap_expr(expr);
    if let Expression::LogicalExpression(l) = expr
        && l.operator == LogicalOperator::Or
    {
        collect_or_guard_terms(&l.left, effect_var, local_active_var, checks_active, bool_guards);
        collect_or_guard_terms(&l.right, effect_var, local_active_var, checks_active, bool_guards);
        return;
    }

    match expr {
        Expression::Identifier(id) => {
            if local_active_var.is_some_and(|la| la == id.name.as_str()) {
                *checks_active = true;
            } else {
                bool_guards.push(WrapperGuardCheck { var_name: id.name.to_string(), returns_when_true: true, span: id.span });
            }
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            let arg = unwrap_expr(&u.argument);
            if let Expression::Identifier(id) = arg {
                if local_active_var.is_some_and(|la| la == id.name.as_str()) {
                    *checks_active = true;
                } else {
                    bool_guards.push(WrapperGuardCheck { var_name: id.name.to_string(), returns_when_true: false, span: u.span });
                }
            } else if effect_var.is_some_and(|ev| expr_references_ident(arg, ev)) {
                *checks_active = true;
            }
        }
        Expression::BinaryExpression(b)
            if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality)
                && effect_var.is_some_and(|ev| expr_references_ident(&b.left, ev) || expr_references_ident(&b.right, ev)) =>
        {
            *checks_active = true;
        }
        _ => {}
    }
}

fn collect_positive_guard_terms(
    expr: &Expression<'_>,
    effect_var: Option<&str>,
    local_active_var: Option<&str>,
    checks_active: &mut bool,
    bool_guards: &mut Vec<WrapperGuardCheck>,
) {
    let expr = unwrap_expr(expr);
    if let Expression::LogicalExpression(l) = expr
        && l.operator == LogicalOperator::And
    {
        collect_positive_guard_terms(&l.left, effect_var, local_active_var, checks_active, bool_guards);
        collect_positive_guard_terms(&l.right, effect_var, local_active_var, checks_active, bool_guards);
        return;
    }

    match expr {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            if let Expression::Identifier(id) = unwrap_expr(&u.argument) {
                bool_guards.push(WrapperGuardCheck { var_name: id.name.to_string(), returns_when_true: true, span: u.span });
            }
        }
        Expression::Identifier(id) => {
            if local_active_var.is_some_and(|la| la == id.name.as_str()) {
                *checks_active = true;
            } else {
                bool_guards.push(WrapperGuardCheck { var_name: id.name.to_string(), returns_when_true: false, span: id.span });
            }
        }
        other if effect_var.is_some_and(|ev| expr_references_ident(other, ev)) => {
            *checks_active = true;
        }
        _ => {}
    }
}

fn stmts_compare_pair(stmts: &[Statement<'_>], a: &str, b: &str) -> bool {
    let mut found = false;
    walk_stmts_shallow(stmts, &mut |stmt| {
        if found {
            return;
        }
        if let Statement::IfStatement(if_s) = stmt
            && expr_references_ident(&if_s.test, a)
            && expr_references_ident(&if_s.test, b)
        {
            found = true;
        }
    });
    found
}

// ---------------------------------------------------------------------------
// Step 5: Scheduler / Feedback Edge Analysis
// ---------------------------------------------------------------------------

fn find_scheduler_route<'a>(
    job_name: &str,
    effect_var: Option<&str>,
    scope: &LocalScope<'a>,
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> (Option<String>, SchedulerRoute, Option<OnceSite>) {
    let mut matching_assigns: Vec<(&str, &'a Expression<'a>, Span)> = Vec::new();
    for (obj, prop, rhs, span) in &scope.member_assignments {
        if effect_var.is_some_and(|ev| ev != obj) {
            continue;
        }
        if expr_references_ident(rhs, job_name) || job_name == format!("{obj}.{prop}") {
            matching_assigns.push((prop.as_str(), *rhs, *span));
        }
    }

    if !matching_assigns.is_empty() {
        let field = matching_assigns[0].0.to_string();
        let all_same_prop: Vec<_> =
            scope.member_assignments.iter().filter(|(o, p, _, _)| effect_var.is_none_or(|ev| ev == o) && p == &field).collect();
        let mut saw_sync_direct = false;
        let mut saw_sync_branch = false;
        let mut async_mech: Option<String> = None;
        let mut dynamic_reason: Option<String> = None;
        let first_span = matching_assigns[0].2;

        for (_, _, rhs, _) in &all_same_prop {
            match classify_scheduler_rhs(rhs, job_name, module, modules) {
                SchedulerRoute::SyncDirect => saw_sync_direct = true,
                SchedulerRoute::SyncDefaultBranch => saw_sync_branch = true,
                SchedulerRoute::AsyncOnly { mechanism } => {
                    if async_mech.is_none() {
                        async_mech = Some(mechanism);
                    }
                }
                SchedulerRoute::DynamicReplacement { reason } => dynamic_reason = Some(reason),
                SchedulerRoute::Unresolved { reason } => {
                    if dynamic_reason.is_none() {
                        dynamic_reason = Some(reason);
                    }
                }
                SchedulerRoute::MissingFeedbackEdge => {}
            }
        }

        let route = if all_same_prop.len() > 1 && dynamic_reason.is_some() {
            SchedulerRoute::DynamicReplacement { reason: dynamic_reason.unwrap_or_default() }
        } else if saw_sync_branch || (saw_sync_direct && all_same_prop.len() > 1) {
            SchedulerRoute::SyncDefaultBranch
        } else if saw_sync_direct {
            SchedulerRoute::SyncDirect
        } else if let Some(mech) = async_mech {
            SchedulerRoute::AsyncOnly { mechanism: mech }
        } else if let Some(reason) = dynamic_reason {
            SchedulerRoute::Unresolved { reason }
        } else {
            SchedulerRoute::MissingFeedbackEdge
        };

        let site = module.site(first_span, format!("Scheduler attachment ({})", route.label()));
        return (Some(field), route, Some(site));
    }

    if let Some(ev) = effect_var
        && let Some((init_expr, init_span)) = scope.object_inits.get(ev)
        && let Expression::NewExpression(ne) = unwrap_expr(init_expr)
    {
        for arg in ne.arguments.iter().skip(1) {
            if let Some(arg_expr) = arg.as_expression()
                && expr_references_ident(arg_expr, job_name)
            {
                let route = classify_scheduler_rhs(arg_expr, job_name, module, modules);
                let site = module.site(*init_span, format!("Constructor scheduler attachment ({})", route.label()));
                return (None, route, Some(site));
            }
        }
    }

    (None, SchedulerRoute::MissingFeedbackEdge, None)
}

fn classify_scheduler_rhs<'a>(
    rhs: &'a Expression<'a>,
    job_name: &str,
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> SchedulerRoute {
    let rhs = unwrap_expr(rhs);
    match rhs {
        Expression::Identifier(id) if id.name.as_str() == job_name => SchedulerRoute::SyncDirect,
        Expression::ConditionalExpression(c) => {
            let l = classify_scheduler_rhs(&c.consequent, job_name, module, modules);
            let r = classify_scheduler_rhs(&c.alternate, job_name, module, modules);
            if l.is_sync_enabled() || r.is_sync_enabled() {
                SchedulerRoute::SyncDefaultBranch
            } else if let SchedulerRoute::AsyncOnly { mechanism } = l {
                SchedulerRoute::AsyncOnly { mechanism }
            } else if let SchedulerRoute::AsyncOnly { mechanism } = r {
                SchedulerRoute::AsyncOnly { mechanism }
            } else {
                l
            }
        }
        Expression::LogicalExpression(l) if matches!(l.operator, LogicalOperator::Or | LogicalOperator::Coalesce) => {
            let left = classify_scheduler_rhs(&l.left, job_name, module, modules);
            let right = classify_scheduler_rhs(&l.right, job_name, module, modules);
            if left.is_sync_enabled() || right.is_sync_enabled() { SchedulerRoute::SyncDefaultBranch } else { right }
        }
        Expression::ArrowFunctionExpression(a) => {
            if a.r#async {
                return SchedulerRoute::AsyncOnly { mechanism: "async arrow scheduler".to_string() };
            }
            match &a.body {
                ArrowFunctionBody::FunctionBody(b) => classify_scheduler_block(&b.statements, job_name, module, modules),
                other => {
                    if let Some(expr) = other.as_expression() {
                        classify_scheduler_body_expr(expr, job_name, module, modules)
                    } else {
                        SchedulerRoute::Unresolved { reason: "empty expression scheduler".to_string() }
                    }
                }
            }
        }
        Expression::FunctionExpression(f) => {
            if f.r#async {
                return SchedulerRoute::AsyncOnly { mechanism: "async function scheduler".to_string() };
            }
            if let Some(body) = &f.body {
                classify_scheduler_block(&body.statements, job_name, module, modules)
            } else {
                SchedulerRoute::Unresolved { reason: "empty function scheduler".to_string() }
            }
        }
        Expression::CallExpression(call) => {
            if let Some(mech) = detect_async_scheduling_expr(rhs) {
                return SchedulerRoute::AsyncOnly { mechanism: mech };
            }
            SchedulerRoute::Unresolved { reason: format!("unresolved scheduler call `{}`", module.snippet(call.span)) }
        }
        _ => SchedulerRoute::Unresolved { reason: format!("unresolved scheduler expression `{}`", module.snippet(rhs.span())) },
    }
}

fn classify_scheduler_block<'a>(
    stmts: &'a [Statement<'a>],
    job_name: &str,
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> SchedulerRoute {
    if stmts.iter().any(|s| matches!(s, Statement::IfStatement(_) | Statement::VariableDeclaration(_)))
        && !stmts.iter().any(stmt_has_async_scheduling)
        && !stmts.iter().any(|s| stmt_references_ident(s, job_name))
    {
        return SchedulerRoute::SyncDirect;
    }
    let mut async_mech: Option<String> = None;
    let mut direct_sync = false;
    let mut unresolved_call: Option<String> = None;

    walk_stmts_shallow(stmts, &mut |stmt| {
        let maybe_expr = match stmt {
            Statement::ExpressionStatement(es) => Some(&es.expression),
            Statement::ReturnStatement(r) => r.argument.as_ref(),
            _ => None,
        };
        if let Some(expr) = maybe_expr {
            match classify_scheduler_body_expr(expr, job_name, module, modules) {
                SchedulerRoute::SyncDirect | SchedulerRoute::SyncDefaultBranch => direct_sync = true,
                SchedulerRoute::AsyncOnly { mechanism } => {
                    async_mech.get_or_insert(mechanism);
                }
                SchedulerRoute::Unresolved { reason } => {
                    unresolved_call.get_or_insert(reason);
                }
                _ => {}
            }
        }
    });

    if direct_sync {
        SchedulerRoute::SyncDirect
    } else if let Some(mech) = async_mech {
        SchedulerRoute::AsyncOnly { mechanism: mech }
    } else if let Some(reason) = unresolved_call {
        SchedulerRoute::Unresolved { reason }
    } else {
        SchedulerRoute::Unresolved { reason: "scheduler wrapper does not invoke job synchronously".to_string() }
    }
}

fn classify_scheduler_body_expr<'a>(
    expr: &'a Expression<'a>,
    job_name: &str,
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> SchedulerRoute {
    let expr = unwrap_expr(expr);
    if let Some(mech) = detect_async_scheduling_expr(expr) {
        return SchedulerRoute::AsyncOnly { mechanism: mech };
    }
    if let Expression::CallExpression(call) = expr
        && let Expression::Identifier(id) = unwrap_expr(&call.callee)
    {
        if id.name.as_str() == job_name {
            return SchedulerRoute::SyncDirect;
        }
        if let ResolvedSymbol::Function(fv) = resolve_local_symbol(module.file_id, id.name.as_str(), modules, 0) {
            if fv.is_async {
                return SchedulerRoute::AsyncOnly { mechanism: format!("async helper `{}`", fv.name) };
            }
            if fn_body_is_async_only(&fv) {
                return SchedulerRoute::AsyncOnly { mechanism: format!("microtask/timer helper `{}`", fv.name) };
            }
            if fn_body_invokes_first_param_sync(&fv) {
                return SchedulerRoute::SyncDirect;
            }
        }
        return SchedulerRoute::Unresolved { reason: format!("unresolved external scheduler `{}`", id.name) };
    }
    SchedulerRoute::Unresolved { reason: format!("unresolved scheduler body `{}`", module.snippet(expr.span())) }
}

fn fn_body_is_async_only(fv: &FnView<'_>) -> bool {
    match fv.body {
        FnBodyRef::Expr(e) => detect_async_scheduling_expr(unwrap_expr(e)).is_some(),
        FnBodyRef::Block(b) => b.statements.iter().any(stmt_has_async_scheduling),
    }
}

fn fn_body_invokes_first_param_sync(fv: &FnView<'_>) -> bool {
    let Some(first) = fv.params.items.first() else { return false };
    let BindingPattern::BindingIdentifier(id) = &first.pattern else { return false };
    let pname = id.name.as_str();
    match fv.body {
        FnBodyRef::Expr(e) => {
            if let Expression::CallExpression(c) = unwrap_expr(e)
                && let Expression::Identifier(cid) = unwrap_expr(&c.callee)
            {
                return cid.name.as_str() == pname;
            }
            false
        }
        FnBodyRef::Block(b) => {
            if b.statements.iter().any(stmt_has_async_scheduling) {
                return false;
            }
            let mut invoked = false;
            walk_stmts_shallow(&b.statements, &mut |stmt| {
                if let Statement::ExpressionStatement(es) = stmt
                    && let Expression::CallExpression(c) = unwrap_expr(&es.expression)
                    && let Expression::Identifier(cid) = unwrap_expr(&c.callee)
                    && cid.name.as_str() == pname
                {
                    invoked = true;
                }
            });
            invoked
        }
    }
}

fn detect_async_scheduling_expr(expr: &Expression<'_>) -> Option<String> {
    let expr = unwrap_expr(expr);
    match expr {
        Expression::AwaitExpression(_) => Some("await".to_string()),
        Expression::CallExpression(call) => {
            let callee = unwrap_expr(&call.callee);
            match callee {
                Expression::Identifier(id) => match id.name.as_str() {
                    "queueMicrotask" => Some("queueMicrotask".to_string()),
                    "setTimeout" => Some("setTimeout".to_string()),
                    "setImmediate" => Some("setImmediate".to_string()),
                    "requestAnimationFrame" => Some("requestAnimationFrame".to_string()),
                    _ => None,
                },
                Expression::StaticMemberExpression(m) => {
                    let prop = m.property.name.as_str();
                    if prop == "then" {
                        return Some("Promise.then".to_string());
                    }
                    if prop == "nextTick" {
                        return Some("process.nextTick".to_string());
                    }
                    if matches!(prop, "queueMicrotask" | "setTimeout" | "setImmediate" | "requestAnimationFrame") {
                        return Some(prop.to_string());
                    }
                    None
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn stmt_has_async_scheduling(stmt: &Statement<'_>) -> bool {
    let mut found = false;
    walk_stmts_shallow(std::slice::from_ref(stmt), &mut |s| {
        if found {
            return;
        }
        match s {
            Statement::ExpressionStatement(es) if detect_async_scheduling_expr(&es.expression).is_some() => found = true,
            Statement::ReturnStatement(r) if r.argument.as_ref().is_some_and(|e| detect_async_scheduling_expr(e).is_some()) => found = true,
            _ => {}
        }
    });
    found
}

// ---------------------------------------------------------------------------
// Step 6: Cross-File Effect Class & Batch Flush Analysis
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn analyze_effect_object<'a>(
    eff_var: &str,
    stop_method: Option<&str>,
    run_method: Option<&str>,
    scheduler_field: Option<&str>,
    scope: &LocalScope<'a>,
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> EffectAnalysis {
    let Some((init_expr, _)) = scope.object_inits.get(eff_var) else {
        return unresolved_effect_analysis(module.file_id, "<unresolved>", format!("unresolved effect construction for `{eff_var}`"));
    };

    match unwrap_expr(init_expr) {
        Expression::NewExpression(ne) => {
            let resolved = resolve_callee_symbol(&ne.callee, module, modules);
            match resolved {
                ResolvedSymbol::Class(cv) => analyze_effect_class(&cv, stop_method, run_method, scheduler_field, modules),
                ResolvedSymbol::Function(fv) => analyze_effect_factory(&fv, stop_method, scheduler_field, modules),
                ResolvedSymbol::Unresolved { name, specifier } => {
                    let msg = match specifier {
                        Some(spec) => format!("unresolved effect class `{name}` imported from `{spec}`"),
                        None => format!("unresolved effect class `{name}`"),
                    };
                    unresolved_effect_analysis(module.file_id, &name, msg)
                }
            }
        }
        Expression::CallExpression(call) => {
            let resolved = resolve_callee_symbol(&call.callee, module, modules);
            match resolved {
                ResolvedSymbol::Function(fv) => analyze_effect_factory(&fv, stop_method, scheduler_field, modules),
                ResolvedSymbol::Class(cv) => analyze_effect_class(&cv, stop_method, run_method, scheduler_field, modules),
                ResolvedSymbol::Unresolved { name, specifier } => {
                    let msg = match specifier {
                        Some(spec) => format!("unresolved effect factory `{name}` imported from `{spec}`"),
                        None => format!("unresolved effect factory `{name}`"),
                    };
                    unresolved_effect_analysis(module.file_id, &name, msg)
                }
            }
        }
        _ => unresolved_effect_analysis(module.file_id, "<inline>", format!("unmodeled effect initializer for `{eff_var}`")),
    }
}

fn unresolved_effect_analysis(file_id: FileId, class_name: &str, reason: String) -> EffectAnalysis {
    EffectAnalysis {
        effect_file_id: file_id,
        effect_class_name: class_name.to_string(),
        stop_site: None,
        run_clears_running_site: None,
        running_guard_cleared: true,
        notified_clears_before_trigger_site: None,
        notified_guard_cleared: true,
        trigger_invokes_scheduler_sync: false,
        trigger_site: None,
        holds_scheduler_reentrancy_lock: false,
        checks_active_before_trigger: false,
        blocking_reasons: vec![reason],
    }
}

fn resolve_callee_symbol<'a>(
    callee: &'a Expression<'a>,
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> ResolvedSymbol<'a> {
    match unwrap_expr(callee) {
        Expression::Identifier(id) => resolve_local_symbol(module.file_id, id.name.as_str(), modules, 0),
        Expression::StaticMemberExpression(m) => {
            if let Expression::Identifier(ns) = unwrap_expr(&m.object) {
                resolve_member_symbol(module.file_id, ns.name.as_str(), m.property.name.as_str(), modules)
            } else {
                ResolvedSymbol::Unresolved { name: module.snippet(callee.span()), specifier: None }
            }
        }
        _ => ResolvedSymbol::Unresolved { name: module.snippet(callee.span()), specifier: None },
    }
}

fn analyze_effect_class<'a>(
    cv: &ClassView<'a>,
    stop_method: Option<&str>,
    run_method: Option<&str>,
    scheduler_field: Option<&str>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> EffectAnalysis {
    let eff_mod = &modules[&cv.file_id];
    let mut blocking_reasons = Vec::new();
    let mut active_mechanism: Option<ActiveMechanism> = None;
    let mut stop_site: Option<OnceSite> = None;
    let mut run_clears_running_site: Option<OnceSite> = None;
    let mut running_guard_cleared = true;
    let mut trigger_method_name: Option<String> = None;
    let mut trigger_invokes_scheduler_sync = false;
    let mut trigger_site: Option<OnceSite> = None;
    let mut holds_scheduler_reentrancy_lock = false;
    let mut checks_active_before_trigger = false;

    let mut inferred_sched_field: Option<String> = scheduler_field.map(ToString::to_string);
    if inferred_sched_field.is_none() {
        for elem in &cv.class.body.body {
            if let ClassElement::MethodDefinition(m) = elem
                && m.kind == MethodDefinitionKind::Constructor
                && let Some(body) = &m.value.body
                && let Some(second_param) = m.value.params.items.get(1)
                && let BindingPattern::BindingIdentifier(pid) = &second_param.pattern
            {
                walk_stmts_shallow(&body.statements, &mut |stmt| {
                    if let Statement::ExpressionStatement(es) = stmt
                        && let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
                        && let AssignmentTarget::StaticMemberExpression(lhs) = &a.left
                        && matches!(unwrap_expr(&lhs.object), Expression::ThisExpression(_))
                        && expr_references_ident(&a.right, pid.name.as_str())
                    {
                        inferred_sched_field = Some(lhs.property.name.to_string());
                    }
                });
            }
        }
    }

    for elem in &cv.class.body.body {
        let ClassElement::MethodDefinition(m) = elem else { continue };
        let Some(mname) = property_key_name(&m.key) else { continue };
        let Some(body) = &m.value.body else { continue };

        if stop_method.is_some_and(|sm| sm == mname) {
            if m.value.r#async {
                blocking_reasons.push(format!("effect stop method `{}.{mname}` is async", cv.name));
            }
            if let Some((mech, sp)) = find_this_deactivate(&body.statements) {
                active_mechanism = Some(mech);
                stop_site = Some(eff_mod.site(sp, format!("Effect `{}.{mname}` clears active flag", cv.name)));
            }
        }

        if run_method.is_some_and(|rm| rm == mname)
            && let Some(clear_sp) = find_this_flag_clear_in_run(&body.statements)
        {
            running_guard_cleared = true;
            run_clears_running_site =
                Some(eff_mod.site(clear_sp, format!("Effect `{}.{mname}` clears running flag before return", cv.name)));
        }

        if let Some(ref sfield) = inferred_sched_field
            && let Some(sched_call_info) = find_this_scheduler_call(&body.statements, sfield)
        {
            trigger_method_name = Some(mname.clone());
            if m.value.r#async || sched_call_info.is_async {
                blocking_reasons.push(format!("effect `{}.{mname}` invokes scheduler `{sfield}` asynchronously", cv.name));
            } else {
                trigger_invokes_scheduler_sync = true;
                trigger_site = Some(
                    eff_mod.site(sched_call_info.span, format!("Effect `{}.{mname}` invokes `this.{sfield}()` synchronously", cv.name)),
                );
                if sched_call_info.held_under_reentrancy_lock {
                    holds_scheduler_reentrancy_lock = true;
                }
                if sched_call_info.guarded_by_active {
                    checks_active_before_trigger = true;
                }
            }
        }
    }

    if active_mechanism.is_none()
        && let Some(sm) = stop_method
    {
        blocking_reasons.push(format!("effect `{}.{sm}` does not visibly clear an active flag/field", cv.name));
    }

    let mut notified_clears_before_trigger_site: Option<OnceSite> = None;
    let mut notified_guard_cleared = true;
    if let Some(ref tname) = trigger_method_name {
        for fv in eff_mod.top_fns.values() {
            let FnBodyRef::Block(body) = fv.body else { continue };
            if let Some(batch_info) = inspect_batch_flush_for_trigger(&body.statements, tname, &active_mechanism) {
                if batch_info.is_async_flush {
                    blocking_reasons.push(format!("batch flush `{}` dispatches `.{tname}()` asynchronously", fv.name));
                    trigger_invokes_scheduler_sync = false;
                } else {
                    if let Some(sp) = batch_info.clears_notified_before_trigger {
                        notified_guard_cleared = true;
                        notified_clears_before_trigger_site =
                            Some(eff_mod.site(sp, format!("Batch flush `{}` clears notified flag before `.{tname}()`", fv.name)));
                    }
                    if batch_info.checks_active_before_trigger {
                        checks_active_before_trigger = true;
                    }
                }
                break;
            }
        }
    }

    EffectAnalysis {
        effect_file_id: cv.file_id,
        effect_class_name: cv.name.clone(),
        stop_site,
        run_clears_running_site,
        running_guard_cleared,
        notified_clears_before_trigger_site,
        notified_guard_cleared,
        trigger_invokes_scheduler_sync,
        trigger_site,
        holds_scheduler_reentrancy_lock,
        checks_active_before_trigger,
        blocking_reasons,
    }
}

fn analyze_effect_factory<'a>(
    fv: &FnView<'a>,
    stop_method: Option<&str>,
    scheduler_field: Option<&str>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> EffectAnalysis {
    let eff_mod = &modules[&fv.file_id];
    let mut blocking_reasons = Vec::new();
    let mut stop_site = None;
    let mut trigger_site = None;
    let mut trigger_invokes_scheduler_sync = false;

    if let FnBodyRef::Block(body) = fv.body {
        walk_stmts_shallow(&body.statements, &mut |stmt| {
            if let Statement::ReturnStatement(r) = stmt
                && let Some(Expression::ObjectExpression(obj)) = r.argument.as_ref().map(|e| unwrap_expr(e))
            {
                for prop in &obj.properties {
                    let ObjectPropertyKind::ObjectProperty(p) = prop else { continue };
                    let Some(pname) = property_key_name(&p.key) else { continue };
                    if stop_method.is_some_and(|sm| sm == pname) {
                        stop_site = Some(eff_mod.site(p.span, format!("Factory stop method `{pname}`")));
                    }
                    if let Some(sfield) = scheduler_field
                        && let Some((is_async, stmts, sp)) = extract_closure_block(&p.value)
                        && stmts.iter().any(|s| stmt_references_ident(s, sfield))
                    {
                        if is_async || stmts.iter().any(stmt_has_async_scheduling) {
                            blocking_reasons.push(format!("factory trigger `{pname}` invokes scheduler asynchronously"));
                        } else {
                            trigger_invokes_scheduler_sync = true;
                            trigger_site = Some(eff_mod.site(sp, format!("Factory trigger `{pname}` invokes scheduler synchronously")));
                        }
                    }
                }
            }
        });
    }

    EffectAnalysis {
        effect_file_id: fv.file_id,
        effect_class_name: fv.name.clone(),
        stop_site,
        run_clears_running_site: None,
        running_guard_cleared: true,
        notified_clears_before_trigger_site: None,
        notified_guard_cleared: true,
        trigger_invokes_scheduler_sync,
        trigger_site,
        holds_scheduler_reentrancy_lock: false,
        checks_active_before_trigger: false,
        blocking_reasons,
    }
}

fn find_this_deactivate(stmts: &[Statement<'_>]) -> Option<(ActiveMechanism, Span)> {
    let mut found = None;
    walk_stmts_shallow(stmts, &mut |stmt| {
        if found.is_some() {
            return;
        }
        if let Statement::ExpressionStatement(es) = stmt
            && let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
            && let AssignmentTarget::StaticMemberExpression(m) = &a.left
            && matches!(unwrap_expr(&m.object), Expression::ThisExpression(_))
        {
            match a.operator {
                AssignmentOperator::BitwiseAnd => {
                    if let Expression::UnaryExpression(u) = unwrap_expr(&a.right)
                        && u.operator == UnaryOperator::BitwiseNot
                    {
                        let member_name = match unwrap_expr(&u.argument) {
                            Expression::StaticMemberExpression(em) => em.property.name.to_string(),
                            Expression::Identifier(id) => id.name.to_string(),
                            _ => "<mask>".to_string(),
                        };
                        found = Some((ActiveMechanism::Bitmask { member_name }, a.span));
                    }
                }
                AssignmentOperator::Assign if eval_const_bool(unwrap_expr(&a.right)) == Some(false) => {
                    found = Some((ActiveMechanism::BoolField { field_name: m.property.name.to_string() }, a.span));
                }
                _ => {}
            }
        }
    });
    found
}

fn find_this_flag_clear_in_run(stmts: &[Statement<'_>]) -> Option<Span> {
    let mut found = None;
    walk_stmts_shallow(stmts, &mut |stmt| {
        if found.is_some() {
            return;
        }
        if let Statement::TryStatement(t) = stmt
            && let Some(fin) = &t.finalizer
            && let Some((_, sp)) = find_this_deactivate(&fin.body)
        {
            found = Some(sp);
        }
    });
    found.or_else(|| find_this_deactivate(stmts).map(|(_, sp)| sp))
}

struct SchedulerCallInfo {
    span: Span,
    is_async: bool,
    held_under_reentrancy_lock: bool,
    guarded_by_active: bool,
}

fn find_this_scheduler_call(stmts: &[Statement<'_>], sfield: &str) -> Option<SchedulerCallInfo> {
    let mut call_span: Option<Span> = None;
    let mut is_async = false;
    let mut guarded_by_active = false;
    let mut sets_lock_before_call = false;
    let mut clears_lock_after_call = false;

    walk_stmts_shallow(stmts, &mut |stmt| {
        if let Statement::IfStatement(if_s) = stmt {
            let test_prop = expr_uses_this_prop(&if_s.test);
            if test_prop.is_some()
                && !is_early_return_stmt(&if_s.consequent)
                && stmt_calls_this_method(&if_s.consequent, sfield)
                && test_prop.as_deref() != Some(sfield)
            {
                guarded_by_active = true;
            }
        }
        if let Statement::ExpressionStatement(es) = stmt {
            let e = unwrap_expr(&es.expression);
            if let Some(sp) = expr_calls_this_method_span(e, sfield) {
                call_span = Some(sp);
                if detect_async_scheduling_expr(e).is_some() {
                    is_async = true;
                }
            } else if stmt_has_async_scheduling(stmt) && stmt_references_ident(stmt, sfield) {
                call_span = Some(stmt.span());
                is_async = true;
            }
        }
    });

    let span = call_span?;

    let mut has_early_lock_guard = false;
    walk_stmts_shallow(stmts, &mut |stmt| {
        if let Statement::IfStatement(if_s) = stmt
            && stmt.span().start < span.start
            && is_early_return_stmt(&if_s.consequent)
            && expr_uses_this_prop(&if_s.test).is_some_and(|p| p != sfield)
        {
            has_early_lock_guard = true;
        }
        if let Statement::ExpressionStatement(es) = stmt
            && let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
            && let AssignmentTarget::StaticMemberExpression(m) = &a.left
            && matches!(unwrap_expr(&m.object), Expression::ThisExpression(_))
        {
            if a.span.start < span.start
                && (a.operator == AssignmentOperator::BitwiseOR || eval_const_bool(unwrap_expr(&a.right)) == Some(true))
            {
                sets_lock_before_call = true;
            }
            if a.span.start > span.start
                && (a.operator == AssignmentOperator::BitwiseAnd || eval_const_bool(unwrap_expr(&a.right)) == Some(false))
            {
                clears_lock_after_call = true;
            }
        }
    });

    let held_under_reentrancy_lock = has_early_lock_guard && sets_lock_before_call && clears_lock_after_call;
    Some(SchedulerCallInfo { span, is_async, held_under_reentrancy_lock, guarded_by_active })
}

struct BatchFlushInfo {
    is_async_flush: bool,
    clears_notified_before_trigger: Option<Span>,
    checks_active_before_trigger: bool,
}

fn inspect_batch_flush_for_trigger(
    stmts: &[Statement<'_>],
    trigger_method: &str,
    active_mech: &Option<ActiveMechanism>,
) -> Option<BatchFlushInfo> {
    let mut trigger_call_span: Option<Span> = None;
    let mut is_async_flush = false;
    let mut clear_span: Option<Span> = None;
    let mut checks_active = false;

    let active_member = match active_mech {
        Some(ActiveMechanism::Bitmask { member_name }) => Some(member_name.as_str()),
        Some(ActiveMechanism::BoolField { field_name }) => Some(field_name.as_str()),
        None => None,
    };

    walk_stmts_shallow(stmts, &mut |stmt| {
        if let Statement::ExpressionStatement(es) = stmt {
            let e = unwrap_expr(&es.expression);
            if let Some(sp) = expr_calls_member_name(e, trigger_method) {
                trigger_call_span = Some(sp);
                if detect_async_scheduling_expr(e).is_some() {
                    is_async_flush = true;
                }
            } else if stmt_has_async_scheduling(stmt) && expr_mentions_member_name(e, trigger_method) {
                trigger_call_span = Some(stmt.span());
                is_async_flush = true;
            }
            if let Expression::AssignmentExpression(a) = e
                && a.operator == AssignmentOperator::BitwiseAnd
                && let Expression::UnaryExpression(u) = unwrap_expr(&a.right)
                && u.operator == UnaryOperator::BitwiseNot
            {
                let cleared_name = match unwrap_expr(&u.argument) {
                    Expression::StaticMemberExpression(em) => Some(em.property.name.as_str()),
                    Expression::Identifier(id) => Some(id.name.as_str()),
                    _ => None,
                };
                if cleared_name.is_some() && cleared_name != active_member {
                    clear_span = Some(a.span);
                }
            }
        } else if let Statement::IfStatement(if_s) = stmt
            && let Some(am) = active_member
            && expr_mentions_member_name(&if_s.test, am)
        {
            checks_active = true;
        }
    });

    let tspan = trigger_call_span?;
    let clears_notified_before_trigger = clear_span.filter(|sp| sp.start < tspan.start);
    Some(BatchFlushInfo { is_async_flush, clears_notified_before_trigger, checks_active_before_trigger: checks_active })
}

// ---------------------------------------------------------------------------
// Step 7: Pre-Callout Claim Flag Resolution
// ---------------------------------------------------------------------------

fn resolve_pre_callout_claim(
    wrapper: &WrapperExtract,
    job: &JobAnalysis,
    bool_inits: &BTreeMap<String, (Option<bool>, Span)>,
    scope: &LocalScope<'_>,
    module: &ParsedModule<'_>,
    blocking_reasons: &mut Vec<String>,
) -> (PreCalloutClaim, Vec<OnceSite>) {
    let mut sites = Vec::new();
    let all_assigns: Vec<&ClaimAssignment> = wrapper.pre_callout_assignments.iter().chain(job.pre_callout_assignments.iter()).collect();

    for assign in all_assigns {
        let Some((init_val, init_span)) = bool_inits.get(&assign.var_name) else {
            continue;
        };
        let Some(initial_bool) = *init_val else {
            blocking_reasons.push(format!("claim flag `{}` has non-constant initial value", assign.var_name));
            return (
                PreCalloutClaim::Opaque { flag_name: assign.var_name.clone(), reason: "non-constant initial value".to_string() },
                sites,
            );
        };

        sites.push(module.site(*init_span, format!("Claim flag `{}` initialized to `{initial_bool}`", assign.var_name)));
        sites.push(module.site(assign.span, format!("Pre-callout claim assignment `{} = {}`", assign.var_name, assign.expr_snippet)));

        let Some(assigned_bool) = assign.value else {
            blocking_reasons
                .push(format!("pre-callout claim `{}` assigned non-constant expression `{}`", assign.var_name, assign.expr_snippet));
            return (
                PreCalloutClaim::Opaque {
                    flag_name: assign.var_name.clone(),
                    reason: format!("non-constant expression `{}`", assign.expr_snippet),
                },
                sites,
            );
        };

        if let Some(other_assigns) = scope.var_assignments.get(&assign.var_name) {
            for (rhs, sp) in other_assigns {
                if *sp == assign.span {
                    continue;
                }
                if eval_const_bool(rhs).is_none() {
                    blocking_reasons.push(format!("claim flag `{}` has dynamic reassignment", assign.var_name));
                    return (
                        PreCalloutClaim::Opaque { flag_name: assign.var_name.clone(), reason: "dynamic reassignment".to_string() },
                        sites,
                    );
                }
            }
        }

        let job_guard = job.entry_bool_guards.iter().find(|g| g.var_name == assign.var_name);
        let wrap_guard = wrapper.wrapper_guards.iter().find(|g| g.var_name == assign.var_name);

        let check_loc = match (job_guard, wrap_guard) {
            (Some(jg), Some(wg)) => {
                sites.push(module.site(jg.span, format!("Job entrance checks claim `{}`", assign.var_name)));
                sites.push(module.site(wg.span, format!("Wrapper entrance checks claim `{}`", assign.var_name)));
                Some((ClaimCheckLocation::Both, jg.returns_when_true))
            }
            (Some(jg), None) => {
                sites.push(module.site(jg.span, format!("Job entrance checks claim `{}`", assign.var_name)));
                Some((ClaimCheckLocation::JobEntrance, jg.returns_when_true))
            }
            (None, Some(wg)) => {
                sites.push(module.site(wg.span, format!("Wrapper entrance checks claim `{}`", assign.var_name)));
                Some((ClaimCheckLocation::WrapperEntrance, wg.returns_when_true))
            }
            (None, None) => None,
        };

        let Some((loc, returns_when_true)) = check_loc else {
            return (PreCalloutClaim::AssignedButUnchecked { flag_name: assign.var_name.clone() }, sites);
        };

        if initial_bool != returns_when_true && assigned_bool == returns_when_true {
            return (PreCalloutClaim::SetsBlockingAndChecked { flag_name: assign.var_name.clone(), checked_at: loc }, sites);
        }
        return (
            PreCalloutClaim::SetsNonBlockingBroken { flag_name: assign.var_name.clone(), assigned_expr: assign.expr_snippet.clone() },
            sites,
        );
    }

    (PreCalloutClaim::None, sites)
}

// ---------------------------------------------------------------------------
// AST Utility Helpers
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

fn eval_const_bool(expr: &Expression<'_>) -> Option<bool> {
    match unwrap_expr(expr) {
        Expression::BooleanLiteral(b) => Some(b.value),
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => eval_const_bool(&u.argument).map(|b| !b),
        Expression::NumericLiteral(n) => Some(n.value != 0.0 && !n.value.is_nan()),
        Expression::CallExpression(c) => {
            if let Expression::Identifier(id) = unwrap_expr(&c.callee)
                && id.name.as_str() == "Boolean"
                && c.arguments.len() == 1
                && let Some(arg) = c.arguments[0].as_expression()
            {
                return eval_const_bool(arg);
            }
            None
        }
        Expression::BinaryExpression(b) => {
            let l = eval_const_bool(&b.left)?;
            let r = eval_const_bool(&b.right)?;
            match b.operator {
                BinaryOperator::StrictEquality | BinaryOperator::Equality => Some(l == r),
                BinaryOperator::StrictInequality | BinaryOperator::Inequality => Some(l != r),
                _ => None,
            }
        }
        Expression::LogicalExpression(l) => {
            let lv = eval_const_bool(&l.left)?;
            let rv = eval_const_bool(&l.right)?;
            match l.operator {
                LogicalOperator::And => Some(lv && rv),
                LogicalOperator::Or => Some(lv || rv),
                LogicalOperator::Coalesce => Some(lv),
            }
        }
        _ => None,
    }
}

fn expr_to_fn_view<'a>(file_id: FileId, name: &str, expr: &'a Expression<'a>) -> Option<FnView<'a>> {
    match unwrap_expr(expr) {
        Expression::FunctionExpression(f) => f.body.as_ref().map(|body| FnView {
            file_id,
            name: name.to_string(),
            is_async: f.r#async,
            params: &f.params,
            body: FnBodyRef::Block(body),
        }),
        Expression::ArrowFunctionExpression(a) => {
            let body = match &a.body {
                ArrowFunctionBody::FunctionBody(b) => FnBodyRef::Block(b),
                other => FnBodyRef::Expr(other.as_expression()?),
            };
            Some(FnView { file_id, name: name.to_string(), is_async: a.r#async, params: &a.params, body })
        }
        _ => None,
    }
}

fn property_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.to_string()),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(ToString::to_string),
        _ => None,
    }
}

fn walk_stmts_shallow<'a>(stmts: &'a [Statement<'a>], visit: &mut impl FnMut(&'a Statement<'a>)) {
    for stmt in stmts {
        visit(stmt);
        match stmt {
            Statement::BlockStatement(b) => walk_stmts_shallow(&b.body, visit),
            Statement::IfStatement(i) => {
                walk_stmts_shallow(std::slice::from_ref(&i.consequent), visit);
                if let Some(alt) = &i.alternate {
                    walk_stmts_shallow(std::slice::from_ref(alt), visit);
                }
            }
            Statement::TryStatement(t) => {
                walk_stmts_shallow(&t.block.body, visit);
                if let Some(h) = &t.handler {
                    walk_stmts_shallow(&h.body.body, visit);
                }
                if let Some(f) = &t.finalizer {
                    walk_stmts_shallow(&f.body, visit);
                }
            }
            Statement::WhileStatement(w) => walk_stmts_shallow(std::slice::from_ref(&w.body), visit),
            Statement::ForStatement(f) => walk_stmts_shallow(std::slice::from_ref(&f.body), visit),
            Statement::ForOfStatement(f) => walk_stmts_shallow(std::slice::from_ref(&f.body), visit),
            Statement::ForInStatement(f) => walk_stmts_shallow(std::slice::from_ref(&f.body), visit),
            Statement::SwitchStatement(sw) => {
                for case in &sw.cases {
                    walk_stmts_shallow(&case.consequent, visit);
                }
            }
            _ => {}
        }
    }
}

fn expr_references_ident(expr: &Expression<'_>, name: &str) -> bool {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => id.name.as_str() == name,
        Expression::CallExpression(c) => {
            expr_references_ident(&c.callee, name)
                || c.arguments.iter().any(|a| a.as_expression().is_some_and(|e| expr_references_ident(e, name)))
        }
        Expression::NewExpression(n) => {
            expr_references_ident(&n.callee, name)
                || n.arguments.iter().any(|a| a.as_expression().is_some_and(|e| expr_references_ident(e, name)))
        }
        Expression::StaticMemberExpression(m) => expr_references_ident(&m.object, name),
        Expression::ComputedMemberExpression(m) => expr_references_ident(&m.object, name) || expr_references_ident(&m.expression, name),
        Expression::BinaryExpression(b) => expr_references_ident(&b.left, name) || expr_references_ident(&b.right, name),
        Expression::LogicalExpression(l) => expr_references_ident(&l.left, name) || expr_references_ident(&l.right, name),
        Expression::UnaryExpression(u) => expr_references_ident(&u.argument, name),
        Expression::ConditionalExpression(c) => {
            expr_references_ident(&c.test, name) || expr_references_ident(&c.consequent, name) || expr_references_ident(&c.alternate, name)
        }
        Expression::AssignmentExpression(a) => expr_references_ident(&a.right, name),
        Expression::SequenceExpression(s) => s.expressions.iter().any(|e| expr_references_ident(e, name)),
        Expression::ArrayExpression(a) => a.elements.iter().any(|el| el.as_expression().is_some_and(|e| expr_references_ident(e, name))),
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(b) => b.statements.iter().any(|s| stmt_references_ident(s, name)),
            other => other.as_expression().is_some_and(|e| expr_references_ident(e, name)),
        },
        Expression::FunctionExpression(f) => f.body.as_ref().is_some_and(|b| b.statements.iter().any(|s| stmt_references_ident(s, name))),
        Expression::AwaitExpression(a) => expr_references_ident(&a.argument, name),
        Expression::ChainExpression(c) => match &c.expression {
            ChainElement::CallExpression(call) => {
                expr_references_ident(&call.callee, name)
                    || call.arguments.iter().any(|a| a.as_expression().is_some_and(|e| expr_references_ident(e, name)))
            }
            ChainElement::StaticMemberExpression(m) => expr_references_ident(&m.object, name),
            _ => false,
        },
        _ => false,
    }
}

fn stmt_references_ident(stmt: &Statement<'_>, name: &str) -> bool {
    let mut found = false;
    walk_stmts_shallow(std::slice::from_ref(stmt), &mut |s| {
        if found {
            return;
        }
        match s {
            Statement::ExpressionStatement(e) if expr_references_ident(&e.expression, name) => found = true,
            Statement::ReturnStatement(r) if r.argument.as_ref().is_some_and(|e| expr_references_ident(e, name)) => found = true,
            Statement::VariableDeclaration(v)
                if v.declarations.iter().any(|d| d.init.as_ref().is_some_and(|e| expr_references_ident(e, name))) =>
            {
                found = true
            }
            Statement::IfStatement(i) if expr_references_ident(&i.test, name) => found = true,
            _ => {}
        }
    });
    found
}

fn expr_uses_this_prop(expr: &Expression<'_>) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some(m.property.name.to_string())
        }
        Expression::UnaryExpression(u) => expr_uses_this_prop(&u.argument),
        Expression::BinaryExpression(b) => expr_uses_this_prop(&b.left).or_else(|| expr_uses_this_prop(&b.right)),
        Expression::LogicalExpression(l) => expr_uses_this_prop(&l.left).or_else(|| expr_uses_this_prop(&l.right)),
        _ => None,
    }
}

fn stmt_calls_this_method(stmt: &Statement<'_>, method: &str) -> bool {
    let mut found = false;
    walk_stmts_shallow(std::slice::from_ref(stmt), &mut |s| {
        if let Statement::ExpressionStatement(es) = s
            && expr_calls_this_method_span(&es.expression, method).is_some()
        {
            found = true;
        }
    });
    found
}

fn expr_calls_this_method_span(expr: &Expression<'_>, method: &str) -> Option<Span> {
    match unwrap_expr(expr) {
        Expression::CallExpression(c) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&c.callee)
                && matches!(unwrap_expr(&m.object), Expression::ThisExpression(_))
                && m.property.name.as_str() == method
            {
                return Some(c.span);
            }
            None
        }
        Expression::ChainExpression(c) => match &c.expression {
            ChainElement::CallExpression(call) => {
                if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                    && matches!(unwrap_expr(&m.object), Expression::ThisExpression(_))
                    && m.property.name.as_str() == method
                {
                    return Some(call.span);
                }
                None
            }
            _ => None,
        },
        _ => None,
    }
}

fn expr_calls_member_name(expr: &Expression<'_>, method: &str) -> Option<Span> {
    match unwrap_expr(expr) {
        Expression::CallExpression(c) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&c.callee)
                && m.property.name.as_str() == method
            {
                return Some(c.span);
            }
            None
        }
        _ => None,
    }
}

fn expr_mentions_member_name(expr: &Expression<'_>, name: &str) -> bool {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(m) => m.property.name.as_str() == name || expr_mentions_member_name(&m.object, name),
        Expression::BinaryExpression(b) => expr_mentions_member_name(&b.left, name) || expr_mentions_member_name(&b.right, name),
        Expression::LogicalExpression(l) => expr_mentions_member_name(&l.left, name) || expr_mentions_member_name(&l.right, name),
        Expression::UnaryExpression(u) => expr_mentions_member_name(&u.argument, name),
        Expression::CallExpression(c) => {
            expr_mentions_member_name(&c.callee, name)
                || c.arguments.iter().any(|a| a.as_expression().is_some_and(|e| expr_mentions_member_name(e, name)))
        }
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(b) => b.statements.iter().any(|s| match s {
                Statement::ExpressionStatement(es) => expr_mentions_member_name(&es.expression, name),
                Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(|e| expr_mentions_member_name(e, name)),
                _ => false,
            }),
            other => other.as_expression().is_some_and(|e| expr_mentions_member_name(e, name)),
        },
        _ => false,
    }
}

fn span_contains(outer: Span, inner: Span) -> bool {
    outer.start <= inner.start && inner.end <= outer.end
}

fn push_unique_reason(list: &mut Vec<String>, reason: String) {
    if !list.contains(&reason) {
        list.push(reason);
    }
}

fn is_non_prod_path(path: &str) -> bool {
    path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn package_tail_segment(specifier: &str) -> Option<&str> {
    let tail = specifier.rsplit('/').next()?;
    (!tail.is_empty() && !tail.starts_with('.')).then_some(tail)
}

fn path_has_dir_segment(path: &str, seg: &str) -> bool {
    path.split('/').any(|s| s == seg)
}

fn digest_text(text: &str) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in text.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    format!("fnv1a:{hash:016x}")
}

fn push_unique_digest(list: &mut Vec<(String, String)>, path: &str, digest: &str) {
    if !list.iter().any(|(p, _)| p == path) {
        list.push((path.to_string(), digest.to_string()));
    }
}
