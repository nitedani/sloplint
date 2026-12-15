//! Front-end Oxc AST extractor for `--study invalidation` (Reactive Array-Length
//! Invalidation Prover).
//!
//! Joins Proxy read-trap dependency registration (`get` -> `track(target, key)`) to
//! write-trap array-length dispatch (`set` -> `Reflect.set` + `trigger(target, 'length', newValue)`
//! -> iterating tracked dependency keys and comparing `key >= newLength` / `key > newLength`)
//! across files via import resolution, resolving runtime numeric coercion helpers (such as
//! `Number(v)`, `parseFloat(v)`, `+v`, `toNumber(v)`) versus erased TypeScript assertions
//! (`v as number`).
//!
//! All Oxc AST inspection stays inside `src/front/`; `src/study/invalidation.rs` consumes only
//! the parser-free IR below.

use crate::front::local::LineIndex;
use crate::model::{FileId, FileKind, Program, Resolution};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, ChainElement, Class, ClassElement,
    Declaration, ExportDefaultDeclarationKind, Expression, ForStatementLeft, FormalParameters, FunctionBody, ImportDeclarationSpecifier,
    LogicalOperator, ObjectPropertyKind, PropertyKey, Statement, UnaryOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];
const MAX_CANDIDATE_FILES: usize = 64;
const MAX_RESOLVE_DEPTH: usize = 6;
const MAX_HELPER_DEPTH: usize = 4;

// ---------------------------------------------------------------------------
// Public Parser-Free IR (consumed by `src/study/invalidation.rs`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InvalidationSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompareOp {
    Ge,
    Gt,
    Le,
    Lt,
}

impl CompareOp {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Ge => ">=",
            Self::Gt => ">",
            Self::Le => "<=",
            Self::Lt => "<",
        }
    }

    pub fn flip(self) -> Self {
        match self {
            Self::Ge => Self::Le,
            Self::Gt => Self::Lt,
            Self::Le => Self::Ge,
            Self::Lt => Self::Gt,
        }
    }

    pub fn negate(self) -> Self {
        match self {
            Self::Ge => Self::Lt,
            Self::Gt => Self::Le,
            Self::Le => Self::Gt,
            Self::Lt => Self::Ge,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CoercionKind {
    /// Raw uncoerced value (including erased TypeScript assertions like `v as number`).
    Raw { has_type_assertion: bool, assertion_excerpt: Option<String> },
    /// Runtime numeric coercion proven equivalent to ECMA-262 ToNumber on canonical decimals `0..64`.
    Numeric { mechanism: String, helper_site: Option<InvalidationSite> },
    /// Unresolved or unmodeled coercion helper/expression — forces `StudyStatus::Unknown`.
    Opaque { reason: String, site: Option<InvalidationSite> },
}

impl CoercionKind {
    pub fn is_numeric(&self) -> bool {
        matches!(self, Self::Numeric { .. })
    }

    pub fn display_label(&self) -> String {
        match self {
            Self::Raw { has_type_assertion: true, assertion_excerpt: Some(ex) } => {
                format!("raw string/value (`{ex}`, TS assertion erased at runtime)")
            }
            Self::Raw { has_type_assertion: true, assertion_excerpt: None } => {
                "raw string/value (TS type assertion erased at runtime)".to_string()
            }
            Self::Raw { has_type_assertion: false, .. } => "raw uncoerced value".to_string(),
            Self::Numeric { mechanism, .. } => format!("numeric ({mechanism})"),
            Self::Opaque { reason, .. } => format!("opaque ({reason})"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InvalidationPipelineIr {
    pub handler_path: String,
    pub trigger_path: String,
    pub getter_name: String,
    pub setter_name: String,
    pub track_name: String,
    pub trigger_name: String,
    pub dep_map_name: String,
    pub compare_op: Option<CompareOp>,
    pub key_coercion: CoercionKind,
    pub length_coercion: CoercionKind,
    pub blocking_reasons: Vec<String>,
    pub sites: Vec<InvalidationSite>,
    pub source_digests: Vec<(String, String)>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct InvalidationProgramIr {
    pub pipelines: Vec<InvalidationPipelineIr>,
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
    params: &'a FormalParameters<'a>,
    body: FnBodyRef<'a>,
    span: Span,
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
    top_consts: BTreeMap<String, &'a Expression<'a>>,
    exported_consts: BTreeMap<String, &'a Expression<'a>>,
    local_value_names: BTreeSet<String>,
    declared_identity_fns: BTreeSet<String>,
    custom_primitive_sites: Vec<InvalidationSite>,
}

impl<'a> ParsedModule<'a> {
    fn site(&self, span: Span, label: impl Into<String>) -> InvalidationSite {
        let loc = self.lines.span(span.start, span.end);
        let raw = self.text.get(span.start as usize..span.end as usize).unwrap_or("");
        let excerpt = raw.lines().next().unwrap_or("").trim().chars().take(120).collect();
        InvalidationSite { path: self.path.clone(), line: loc.line, column: loc.column, label: label.into(), excerpt }
    }

    fn snippet(&self, span: Span) -> String {
        let raw = self.text.get(span.start as usize..span.end as usize).unwrap_or("");
        raw.lines().next().unwrap_or("").trim().chars().take(80).collect()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct MapIdentity {
    file_id: FileId,
    name: String,
}

#[derive(Debug, Clone)]
enum TrackTarget {
    Resolved { fn_file_id: FileId, fn_name: String, dep_map: MapIdentity, track_fn_site: InvalidationSite, dep_set_site: InvalidationSite },
    Inline { dep_map: MapIdentity, dep_set_site: InvalidationSite },
    Unresolved { callee_name: String, call_site: InvalidationSite },
}

#[derive(Debug, Clone)]
struct ReadTrap {
    file_id: FileId,
    getter_name: String,
    read_site: InvalidationSite,
    track_call_site: InvalidationSite,
    track_target: TrackTarget,
    blocking_reasons: Vec<String>,
}

#[derive(Debug, Clone)]
enum TriggerCallTarget {
    Resolved {
        fn_file_id: FileId,
        fn_name: String,
        target_arg_idx: usize,
        key_arg_idx: usize,
        value_arg_idx: usize,
        value_coercion_at_call: CoercionKind,
        call_site: InvalidationSite,
    },
    Inline {
        dep_map: MapIdentity,
        dispatch: Box<LengthDispatchInfo>,
    },
    Unresolved {
        callee_name: String,
        call_site: InvalidationSite,
    },
}

#[derive(Debug, Clone)]
struct WriteTrap {
    file_id: FileId,
    setter_name: String,
    write_site: InvalidationSite,
    has_explicit_length_logic: bool,
    trigger_target: TriggerCallTarget,
    blocking_reasons: Vec<String>,
}

#[derive(Debug, Clone)]
struct LengthDispatchInfo {
    dep_map: MapIdentity,
    length_guard_site: InvalidationSite,
    compare_site: Option<InvalidationSite>,
    compare_op: Option<CompareOp>,
    key_coercion: CoercionKind,
    length_coercion: CoercionKind,
    extra_sites: Vec<InvalidationSite>,
    extra_files: Vec<FileId>,
    blocking_reasons: Vec<String>,
}

enum ResolvedCallee<'a> {
    Function(FnView<'a>),
    ConstExpr { file_id: FileId, name: String, expr: &'a Expression<'a> },
    Unresolved { name: String, specifier: Option<String> },
}

// ---------------------------------------------------------------------------
// Public Entry Point
// ---------------------------------------------------------------------------

pub fn extract_program(program: &Program) -> InvalidationProgramIr {
    let mut path_to_id: BTreeMap<&str, FileId> = BTreeMap::new();
    let mut prod_files: Vec<FileId> = Vec::new();
    for (fid, file) in program.files.iter().enumerate() {
        path_to_id.insert(file.path.as_str(), fid);
        if file.kind == FileKind::Source && file.parsed && !is_non_prod_path(file.path.as_str()) {
            prod_files.push(fid);
        }
    }

    // 1. Cheap text prefilter for handler / trigger candidates.
    let mut seed_files: BTreeSet<FileId> = BTreeSet::new();
    for &fid in &prod_files {
        let Some(text) = program.snapshot.text(&program.files[fid].path) else {
            continue;
        };
        if looks_like_handler_file(text) || looks_like_trigger_file(text) {
            seed_files.insert(fid);
        }
    }
    if seed_files.is_empty() {
        return InvalidationProgramIr::default();
    }

    // 2. Expand to transitively imported files (via `program.resolutions` and unique package-tail fallback).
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

    // 3. Parse all selected files in one Oxc allocator so AST references share lifetime `'a`.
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
        let module = index_module(program, fid, path, text, stmts, &path_to_id);
        modules.insert(fid, module);
    }

    // Resolve any bare workspace package imports that `program.resolutions` left unresolved,
    // strictly when a unique parsed module under the matching package segment exports that symbol.
    resolve_package_tail_imports(&mut modules);

    // 4. Extract read traps (`get` -> `track`) and write traps (`set` -> `Reflect.set` + `trigger`).
    let mut read_traps: Vec<ReadTrap> = Vec::new();
    let mut write_traps: Vec<WriteTrap> = Vec::new();
    for (&fid, module) in &modules {
        if !looks_like_handler_file(module.text) {
            continue;
        }
        let candidates = collect_all_functions(fid, module.stmts);
        for func in &candidates {
            if let Some(rt) = try_extract_read_trap(func, &modules) {
                read_traps.push(rt);
            }
            if let Some(wt) = try_extract_write_trap(func, &modules) {
                write_traps.push(wt);
            }
        }
    }

    // 5. Join write traps to read traps and analyze trigger array-length dispatch.
    let mut pipelines: Vec<InvalidationPipelineIr> = Vec::new();
    let mut seen_keys: BTreeSet<(String, String, String, String)> = BTreeSet::new();

    for wt in &write_traps {
        if let Some(pipe) = build_pipeline(wt, &read_traps, &modules) {
            let dedup = (pipe.trigger_path.clone(), pipe.trigger_name.clone(), pipe.handler_path.clone(), pipe.setter_name.clone());
            if seen_keys.insert(dedup) {
                pipelines.push(pipe);
            }
        }
    }

    pipelines.sort_by(|a, b| {
        a.trigger_path
            .cmp(&b.trigger_path)
            .then_with(|| a.trigger_name.cmp(&b.trigger_name))
            .then_with(|| a.handler_path.cmp(&b.handler_path))
            .then_with(|| a.setter_name.cmp(&b.setter_name))
    });
    InvalidationProgramIr { pipelines }
}

// ---------------------------------------------------------------------------
// Module Indexing & Cross-File Symbol Resolution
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

    let mut imports: BTreeMap<String, ImportTarget> = BTreeMap::new();
    let mut named_reexports: BTreeMap<String, ImportTarget> = BTreeMap::new();
    let mut star_reexports: Vec<FileId> = Vec::new();
    let mut top_fns: BTreeMap<String, FnView<'a>> = BTreeMap::new();
    let mut exported_fns: BTreeMap<String, FnView<'a>> = BTreeMap::new();
    let mut top_consts: BTreeMap<String, &'a Expression<'a>> = BTreeMap::new();
    let mut exported_consts: BTreeMap<String, &'a Expression<'a>> = BTreeMap::new();
    let mut local_value_names: BTreeSet<String> = BTreeSet::new();
    let mut declared_identity_fns: BTreeSet<String> = BTreeSet::new();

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
                                local_value_names.insert(local.clone());
                                let target = match resolved_tid {
                                    Some(tid) => ImportTarget::Resolved { file_id: tid, exported_name: imported },
                                    None => ImportTarget::Unresolved { specifier: spec.to_string(), imported_name: imported },
                                };
                                imports.insert(local, target);
                            }
                            ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                                let local = s.local.name.to_string();
                                local_value_names.insert(local.clone());
                                let target = match resolved_tid {
                                    Some(tid) => ImportTarget::Resolved { file_id: tid, exported_name: "default".to_string() },
                                    None => ImportTarget::Unresolved { specifier: spec.to_string(), imported_name: "default".to_string() },
                                };
                                imports.insert(local, target);
                            }
                            ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => {
                                let local = s.local.name.to_string();
                                local_value_names.insert(local.clone());
                                if let Some(tid) = resolved_tid {
                                    imports.insert(local, ImportTarget::Namespace { file_id: tid });
                                } else {
                                    imports.insert(
                                        local,
                                        ImportTarget::Unresolved { specifier: spec.to_string(), imported_name: "*".to_string() },
                                    );
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            Statement::FunctionDeclaration(f) => {
                register_fn_decl(file_id, f, false, &mut top_fns, &mut exported_fns, &mut local_value_names, &mut declared_identity_fns);
            }
            Statement::VariableDeclaration(vd) => {
                register_var_decl(
                    file_id,
                    vd,
                    false,
                    &mut top_fns,
                    &mut exported_fns,
                    &mut top_consts,
                    &mut exported_consts,
                    &mut local_value_names,
                );
            }
            Statement::ClassDeclaration(c) => {
                if let Some(id) = &c.id {
                    local_value_names.insert(id.name.to_string());
                }
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => {
                    register_fn_decl(file_id, f, true, &mut top_fns, &mut exported_fns, &mut local_value_names, &mut declared_identity_fns);
                }
                Declaration::VariableDeclaration(vd) => {
                    register_var_decl(
                        file_id,
                        vd,
                        true,
                        &mut top_fns,
                        &mut exported_fns,
                        &mut top_consts,
                        &mut exported_consts,
                        &mut local_value_names,
                    );
                }
                Declaration::ClassDeclaration(c) => {
                    if let Some(id) = &c.id {
                        local_value_names.insert(id.name.to_string());
                    }
                }
                _ => {}
            },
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
            Statement::ExportNamedDeclaration(en) => {
                if en.export_kind.is_type() {
                    continue;
                }
                for s in &en.specifiers {
                    if s.export_kind.is_type() {
                        continue;
                    }
                    let local = s.local.name().as_str();
                    let exported = s.exported.name().to_string();
                    if let Some(fv) = top_fns.get(local).cloned() {
                        exported_fns.insert(exported.clone(), fv);
                    }
                    if let Some(&expr) = top_consts.get(local) {
                        exported_consts.insert(exported.clone(), expr);
                    }
                    if let Some(imp) = imports.get(local).cloned() {
                        named_reexports.insert(exported, imp);
                    }
                }
            }
            Statement::ExportAllDeclaration(ea) => {
                if !ea.export_kind.is_type()
                    && let Some(spec) = ea.source.value.as_str()
                    && let Some(&tid) = spec_to_target.get(spec)
                {
                    star_reexports.push(tid);
                }
            }
            Statement::ExportDefaultDeclaration(ed) => match &ed.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    if let Some(body) = &f.body {
                        let name = f.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.to_string());
                        let fv = FnView { file_id, name: name.clone(), params: &f.params, body: FnBodyRef::Block(body), span: f.span };
                        if name != "default" {
                            local_value_names.insert(name.clone());
                            top_fns.insert(name, fv.clone());
                        }
                        exported_fns.insert("default".to_string(), fv);
                    }
                }
                _ => {
                    if let Some(expr) = ed.declaration.as_expression() {
                        if let Some(fv) = expr_as_fn_view(file_id, "default", expr) {
                            exported_fns.insert("default".to_string(), fv);
                        } else {
                            exported_consts.insert("default".to_string(), expr);
                        }
                    }
                }
            },
            _ => {}
        }
    }

    let mut custom_primitive_sites = Vec::new();
    let tmp_mod = ParsedModule {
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
        top_consts,
        exported_consts,
        local_value_names,
        declared_identity_fns,
        custom_primitive_sites: Vec::new(),
    };
    scan_custom_primitive_overrides(&tmp_mod, stmts, &mut custom_primitive_sites);
    ParsedModule { custom_primitive_sites, ..tmp_mod }
}

fn register_fn_decl<'a>(
    file_id: FileId,
    f: &'a oxc_ast::ast::Function<'a>,
    is_exported: bool,
    top_fns: &mut BTreeMap<String, FnView<'a>>,
    exported_fns: &mut BTreeMap<String, FnView<'a>>,
    local_value_names: &mut BTreeSet<String>,
    declared_identity_fns: &mut BTreeSet<String>,
) {
    let Some(id) = &f.id else { return };
    let name = id.name.to_string();
    local_value_names.insert(name.clone());
    if let Some(body) = &f.body {
        let fv = FnView { file_id, name: name.clone(), params: &f.params, body: FnBodyRef::Block(body), span: f.span };
        top_fns.insert(name.clone(), fv.clone());
        if is_exported {
            exported_fns.insert(name, fv);
        }
    } else if f.declare && is_generic_identity_signature(f) {
        declared_identity_fns.insert(name);
    }
}

/// Checks `declare function fn<T>(x: T): T` where the single parameter and return type share a generic type parameter.
fn is_generic_identity_signature(f: &oxc_ast::ast::Function<'_>) -> bool {
    let Some(tp) = &f.type_parameters else { return false };
    if tp.params.is_empty() || f.params.items.len() != 1 {
        return false;
    }
    let Some(p_ann) = &f.params.items[0].type_annotation else { return false };
    let Some(r_ann) = &f.return_type else { return false };
    let (oxc_ast::ast::TSType::TSTypeReference(pt), oxc_ast::ast::TSType::TSTypeReference(rt)) =
        (&p_ann.type_annotation, &r_ann.type_annotation)
    else {
        return false;
    };
    let (oxc_ast::ast::TSTypeName::IdentifierReference(pn), oxc_ast::ast::TSTypeName::IdentifierReference(rn)) =
        (&pt.type_name, &rt.type_name)
    else {
        return false;
    };
    pn.name == rn.name && tp.params.iter().any(|p| p.name.name == pn.name)
}

#[allow(clippy::too_many_arguments)]
fn register_var_decl<'a>(
    file_id: FileId,
    vd: &'a VariableDeclaration<'a>,
    is_exported: bool,
    top_fns: &mut BTreeMap<String, FnView<'a>>,
    exported_fns: &mut BTreeMap<String, FnView<'a>>,
    top_consts: &mut BTreeMap<String, &'a Expression<'a>>,
    exported_consts: &mut BTreeMap<String, &'a Expression<'a>>,
    local_value_names: &mut BTreeSet<String>,
) {
    for decl in &vd.declarations {
        let BindingPattern::BindingIdentifier(id) = &decl.id else { continue };
        let name = id.name.to_string();
        local_value_names.insert(name.clone());
        let Some(init) = &decl.init else { continue };
        if let Some(fv) = expr_as_fn_view(file_id, &name, init) {
            top_fns.insert(name.clone(), fv.clone());
            if is_exported {
                exported_fns.insert(name, fv);
            }
        } else {
            top_consts.insert(name.clone(), init);
            if is_exported {
                exported_consts.insert(name, init);
            }
        }
    }
}

fn expr_as_fn_view<'a>(file_id: FileId, name: &str, expr: &'a Expression<'a>) -> Option<FnView<'a>> {
    match strip_wrappers(expr) {
        Expression::ArrowFunctionExpression(af) => {
            let body = match &af.body {
                ArrowFunctionBody::FunctionBody(b) => FnBodyRef::Block(b),
                other => FnBodyRef::Expr(other.as_expression()?),
            };
            Some(FnView { file_id, name: name.to_string(), params: &af.params, body, span: af.span })
        }
        Expression::FunctionExpression(fe) => fe.body.as_ref().map(|b| FnView {
            file_id,
            name: name.to_string(),
            params: &fe.params,
            body: FnBodyRef::Block(b),
            span: fe.span,
        }),
        _ => None,
    }
}

fn resolve_package_tail_imports(modules: &mut BTreeMap<FileId, ParsedModule<'_>>) {
    let exports_index: Vec<(FileId, String, BTreeSet<String>)> = modules
        .values()
        .map(|m| {
            let mut names = BTreeSet::new();
            names.extend(m.exported_fns.keys().cloned());
            names.extend(m.exported_consts.keys().cloned());
            names.extend(m.named_reexports.keys().cloned());
            (m.file_id, m.path.clone(), names)
        })
        .collect();

    for m in modules.values_mut() {
        for target in m.imports.values_mut() {
            let ImportTarget::Unresolved { specifier, imported_name } = target else {
                continue;
            };
            if specifier.starts_with('.') || specifier.starts_with('/') || imported_name == "*" {
                continue;
            }
            let Some(pkg_seg) = package_tail_segment(specifier) else { continue };
            let matches: Vec<FileId> = exports_index
                .iter()
                .filter(|(fid, path, names)| *fid != m.file_id && path_has_dir_segment(path, pkg_seg) && names.contains(imported_name))
                .map(|(fid, _, _)| *fid)
                .collect();
            if matches.len() == 1 {
                *target = ImportTarget::Resolved { file_id: matches[0], exported_name: imported_name.clone() };
            }
        }
    }
}

fn resolve_local_or_imported<'a>(
    file_id: FileId,
    name: &str,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    depth: usize,
) -> ResolvedCallee<'a> {
    if depth >= MAX_RESOLVE_DEPTH {
        return ResolvedCallee::Unresolved { name: name.to_string(), specifier: None };
    }
    let Some(module) = modules.get(&file_id) else {
        return ResolvedCallee::Unresolved { name: name.to_string(), specifier: None };
    };
    if let Some(fv) = module.top_fns.get(name) {
        return ResolvedCallee::Function(fv.clone());
    }
    if let Some(&expr) = module.top_consts.get(name) {
        if let Expression::Identifier(id) = strip_wrappers(expr) {
            return resolve_local_or_imported(file_id, id.name.as_str(), modules, depth + 1);
        }
        return ResolvedCallee::ConstExpr { file_id, name: name.to_string(), expr };
    }
    if let Some(imp) = module.imports.get(name) {
        return match imp {
            ImportTarget::Resolved { file_id: tid, exported_name } => resolve_export(*tid, exported_name, modules, depth + 1),
            ImportTarget::Unresolved { specifier, imported_name } => {
                ResolvedCallee::Unresolved { name: imported_name.clone(), specifier: Some(specifier.clone()) }
            }
            ImportTarget::Namespace { .. } => ResolvedCallee::Unresolved { name: name.to_string(), specifier: None },
        };
    }
    ResolvedCallee::Unresolved { name: name.to_string(), specifier: None }
}

fn resolve_export<'a>(
    file_id: FileId,
    exported_name: &str,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    depth: usize,
) -> ResolvedCallee<'a> {
    if depth >= MAX_RESOLVE_DEPTH {
        return ResolvedCallee::Unresolved { name: exported_name.to_string(), specifier: None };
    }
    let Some(module) = modules.get(&file_id) else {
        return ResolvedCallee::Unresolved { name: exported_name.to_string(), specifier: None };
    };
    if let Some(fv) = module.exported_fns.get(exported_name) {
        return ResolvedCallee::Function(fv.clone());
    }
    if let Some(&expr) = module.exported_consts.get(exported_name) {
        if let Expression::Identifier(id) = strip_wrappers(expr) {
            return resolve_local_or_imported(file_id, id.name.as_str(), modules, depth + 1);
        }
        return ResolvedCallee::ConstExpr { file_id, name: exported_name.to_string(), expr };
    }
    if let Some(re) = module.named_reexports.get(exported_name) {
        return match re {
            ImportTarget::Resolved { file_id: tid, exported_name: next } => resolve_export(*tid, next, modules, depth + 1),
            ImportTarget::Unresolved { specifier, imported_name } => {
                ResolvedCallee::Unresolved { name: imported_name.clone(), specifier: Some(specifier.clone()) }
            }
            ImportTarget::Namespace { .. } => ResolvedCallee::Unresolved { name: exported_name.to_string(), specifier: None },
        };
    }
    for &star_tid in &module.star_reexports {
        let res = resolve_export(star_tid, exported_name, modules, depth + 1);
        if !matches!(res, ResolvedCallee::Unresolved { .. }) {
            return res;
        }
    }
    ResolvedCallee::Unresolved { name: exported_name.to_string(), specifier: None }
}

fn resolve_callee_expr<'a>(
    file_id: FileId,
    callee: &'a Expression<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> ResolvedCallee<'a> {
    match strip_wrappers(callee) {
        Expression::Identifier(id) => resolve_local_or_imported(file_id, id.name.as_str(), modules, 0),
        Expression::StaticMemberExpression(m) => {
            if let Expression::Identifier(obj) = strip_wrappers(&m.object)
                && let Some(module) = modules.get(&file_id)
                && let Some(ImportTarget::Namespace { file_id: tid }) = module.imports.get(obj.name.as_str())
            {
                return resolve_export(*tid, m.property.name.as_str(), modules, 0);
            }
            ResolvedCallee::Unresolved { name: expr_callee_name(callee).unwrap_or_else(|| "<expr>".to_string()), specifier: None }
        }
        _ => ResolvedCallee::Unresolved { name: expr_callee_name(callee).unwrap_or_else(|| "<expr>".to_string()), specifier: None },
    }
}

fn resolve_map_identity(file_id: FileId, map_name: &str, modules: &BTreeMap<FileId, ParsedModule<'_>>) -> MapIdentity {
    if let Some(module) = modules.get(&file_id)
        && let Some(ImportTarget::Resolved { file_id: tid, exported_name }) = module.imports.get(map_name)
    {
        return MapIdentity { file_id: *tid, name: exported_name.clone() };
    }
    MapIdentity { file_id, name: map_name.to_string() }
}

// ---------------------------------------------------------------------------
// Collecting Candidate Handler Functions (top-level, factory-returned, objects, classes)
// ---------------------------------------------------------------------------

fn collect_all_functions<'a>(file_id: FileId, stmts: &'a [Statement<'a>]) -> Vec<FnView<'a>> {
    let mut out = Vec::new();
    for stmt in stmts {
        collect_fns_in_stmt(file_id, stmt, None, &mut out);
    }
    out
}

fn collect_fns_in_stmt<'a>(file_id: FileId, stmt: &'a Statement<'a>, hint: Option<&str>, out: &mut Vec<FnView<'a>>) {
    match stmt {
        Statement::FunctionDeclaration(f) => {
            let name = f.id.as_ref().map_or_else(|| hint.unwrap_or("anonymous").to_string(), |id| id.name.to_string());
            if let Some(body) = &f.body {
                out.push(FnView { file_id, name: name.clone(), params: &f.params, body: FnBodyRef::Block(body), span: f.span });
                for inner in &body.statements {
                    collect_fns_in_stmt(file_id, inner, Some(&name), out);
                }
            }
        }
        Statement::VariableDeclaration(vd) => {
            for decl in &vd.declarations {
                let var_name = match &decl.id {
                    BindingPattern::BindingIdentifier(id) => Some(id.name.as_str()),
                    _ => hint,
                };
                if let Some(init) = &decl.init {
                    collect_fns_in_expr(file_id, init, var_name, out);
                }
            }
        }
        Statement::ClassDeclaration(c) => collect_fns_in_class(file_id, c, out),
        Statement::ExportDeclaration(exp) => match &exp.declaration {
            Declaration::FunctionDeclaration(f) => {
                let name = f.id.as_ref().map_or_else(|| "exported".to_string(), |id| id.name.to_string());
                if let Some(body) = &f.body {
                    out.push(FnView { file_id, name: name.clone(), params: &f.params, body: FnBodyRef::Block(body), span: f.span });
                    for inner in &body.statements {
                        collect_fns_in_stmt(file_id, inner, Some(&name), out);
                    }
                }
            }
            Declaration::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    let var_name = match &decl.id {
                        BindingPattern::BindingIdentifier(id) => Some(id.name.as_str()),
                        _ => None,
                    };
                    if let Some(init) = &decl.init {
                        collect_fns_in_expr(file_id, init, var_name, out);
                    }
                }
            }
            Declaration::ClassDeclaration(c) => collect_fns_in_class(file_id, c, out),
            _ => {}
        },
        Statement::ExportDefaultDeclaration(ed) => match &ed.declaration {
            ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    let name = f.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.to_string());
                    out.push(FnView { file_id, name: name.clone(), params: &f.params, body: FnBodyRef::Block(body), span: f.span });
                    for inner in &body.statements {
                        collect_fns_in_stmt(file_id, inner, Some(&name), out);
                    }
                }
            }
            ExportDefaultDeclarationKind::ClassDeclaration(c) => collect_fns_in_class(file_id, c, out),
            _ => {
                if let Some(expr) = ed.declaration.as_expression() {
                    collect_fns_in_expr(file_id, expr, Some("default"), out);
                }
            }
        },
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                collect_fns_in_expr(file_id, arg, hint, out);
            }
        }
        Statement::ExpressionStatement(es) => collect_fns_in_expr(file_id, &es.expression, hint, out),
        Statement::BlockStatement(b) => {
            for s in &b.body {
                collect_fns_in_stmt(file_id, s, hint, out);
            }
        }
        Statement::IfStatement(i) => {
            collect_fns_in_stmt(file_id, &i.consequent, hint, out);
            if let Some(alt) = &i.alternate {
                collect_fns_in_stmt(file_id, alt, hint, out);
            }
        }
        _ => {}
    }
}

fn collect_fns_in_class<'a>(file_id: FileId, class: &'a Class<'a>, out: &mut Vec<FnView<'a>>) {
    let cls_name = class.id.as_ref().map_or("Class", |id| id.name.as_str());
    for el in &class.body.body {
        match el {
            ClassElement::MethodDefinition(m) => {
                if let Some(body) = &m.value.body
                    && let Some(mname) = property_key_name(&m.key)
                {
                    let full = format!("{cls_name}.{mname}");
                    out.push(FnView { file_id, name: full.clone(), params: &m.value.params, body: FnBodyRef::Block(body), span: m.span });
                    for s in &body.statements {
                        collect_fns_in_stmt(file_id, s, Some(&full), out);
                    }
                }
            }
            ClassElement::PropertyDefinition(p) => {
                if let Some(val) = &p.value {
                    let pname = property_key_name(&p.key).map(|n| format!("{cls_name}.{n}"));
                    collect_fns_in_expr(file_id, val, pname.as_deref(), out);
                }
            }
            _ => {}
        }
    }
}

fn collect_fns_in_expr<'a>(file_id: FileId, expr: &'a Expression<'a>, hint: Option<&str>, out: &mut Vec<FnView<'a>>) {
    match strip_wrappers(expr) {
        Expression::FunctionExpression(fe) => {
            if let Some(body) = &fe.body {
                let name = fe.id.as_ref().map_or_else(|| hint.unwrap_or("anonymous").to_string(), |id| id.name.to_string());
                out.push(FnView { file_id, name: name.clone(), params: &fe.params, body: FnBodyRef::Block(body), span: fe.span });
                for s in &body.statements {
                    collect_fns_in_stmt(file_id, s, Some(&name), out);
                }
            }
        }
        Expression::ArrowFunctionExpression(af) => {
            let name = hint.unwrap_or("arrow").to_string();
            match &af.body {
                ArrowFunctionBody::FunctionBody(body) => {
                    out.push(FnView { file_id, name: name.clone(), params: &af.params, body: FnBodyRef::Block(body), span: af.span });
                    for s in &body.statements {
                        collect_fns_in_stmt(file_id, s, Some(&name), out);
                    }
                }
                other => {
                    if let Some(e) = other.as_expression() {
                        out.push(FnView { file_id, name: name.clone(), params: &af.params, body: FnBodyRef::Expr(e), span: af.span });
                        collect_fns_in_expr(file_id, e, Some(&name), out);
                    }
                }
            }
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                match prop {
                    ObjectPropertyKind::ObjectProperty(op) => {
                        let pname = property_key_name(&op.key);
                        collect_fns_in_expr(file_id, &op.value, pname.as_deref().or(hint), out);
                    }
                    ObjectPropertyKind::MethodProperty(mp) => {
                        if let Some(body) = &mp.value.body {
                            let pname = property_key_name(&mp.key).unwrap_or_else(|| hint.unwrap_or("method").to_string());
                            out.push(FnView {
                                file_id,
                                name: pname.clone(),
                                params: &mp.value.params,
                                body: FnBodyRef::Block(body),
                                span: mp.span,
                            });
                            for s in &body.statements {
                                collect_fns_in_stmt(file_id, s, Some(&pname), out);
                            }
                        }
                    }
                    ObjectPropertyKind::SpreadProperty(_) => {}
                }
            }
        }
        Expression::NewExpression(ne) => {
            for arg in &ne.arguments {
                if let Some(e) = arg.as_expression() {
                    collect_fns_in_expr(file_id, e, hint, out);
                }
            }
        }
        Expression::CallExpression(ce) => {
            for arg in &ce.arguments {
                if let Some(e) = arg.as_expression() {
                    collect_fns_in_expr(file_id, e, hint, out);
                }
            }
        }
        Expression::ClassExpression(c) => collect_fns_in_class(file_id, c, out),
        Expression::AssignmentExpression(a) => collect_fns_in_expr(file_id, &a.right, hint, out),
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Stage A: Proxy Read Trap (`get` -> `track`)
// ---------------------------------------------------------------------------

fn try_extract_read_trap<'a>(func: &FnView<'a>, modules: &BTreeMap<FileId, ParsedModule<'a>>) -> Option<ReadTrap> {
    let FnBodyRef::Block(body) = func.body else { return None };
    let target_param = param_name(func.params, 0)?;
    let key_param = param_name(func.params, 1)?;
    let module = modules.get(&func.file_id)?;

    // Require `Reflect.get(target, key, ...)` (or `target[key]` inside a handler method named `get`).
    let is_named_get = func.name == "get" || func.name.ends_with(".get");
    let read_span = find_reflect_get_span(&body.statements, &target_param, &key_param)
        .or_else(|| if is_named_get { find_indexed_read_span(&body.statements, &target_param, &key_param) } else { None })?;

    let mut blocking_reasons = Vec::new();
    if module.local_value_names.contains("Reflect") {
        push_unique_reason(
            &mut blocking_reasons,
            "shadowed intrinsic `Reflect` invalidates standard Proxy read trap semantics".to_string(),
        );
    }

    // Collect all calls passing `target_param` and an expression referencing `key_param`.
    let mut calls: Vec<&CallExpression<'a>> = Vec::new();
    collect_calls_in_stmts(&body.statements, &mut calls);

    let mut resolved_track: Option<(TrackTarget, InvalidationSite, CoercionKind)> = None;
    let mut unresolved_track: Option<(String, InvalidationSite)> = None;

    for call in calls {
        if is_reflect_call(call, "get") || is_reflect_call(call, "set") || is_builtin_non_track_call(call) {
            continue;
        }
        let Some(t_idx) = call.arguments.iter().position(|a| a.as_expression().is_some_and(|e| is_ident(e, &target_param))) else {
            continue;
        };
        let Some((k_idx, key_expr)) = call.arguments.iter().enumerate().find_map(|(idx, a)| {
            (idx != t_idx).then(|| a.as_expression().filter(|e| expr_mentions_ident(e, &key_param)).map(|e| (idx, e))).flatten()
        }) else {
            continue;
        };

        let key_coercion = if is_ident_stripped(key_expr, &key_param) {
            CoercionKind::Raw { has_type_assertion: has_ts_assertion(key_expr), assertion_excerpt: None }
        } else {
            let mut env = BTreeMap::new();
            env.insert(key_param.clone(), CoercionKind::Raw { has_type_assertion: false, assertion_excerpt: None });
            classify_coercion(func.file_id, key_expr, &env, modules, 0)
        };

        let call_site = module.site(call.span, "read-trap dependency registration call");
        match resolve_callee_expr(func.file_id, &call.callee, modules) {
            ResolvedCallee::Function(callee_fn) => {
                if let Some((dep_map, dep_set_site)) = verify_track_body(&callee_fn, t_idx, k_idx, modules) {
                    let track_fn_site =
                        modules[&callee_fn.file_id].site(callee_fn.span, format!("dependency registration `{}`", callee_fn.name));
                    resolved_track = Some((
                        TrackTarget::Resolved {
                            fn_file_id: callee_fn.file_id,
                            fn_name: callee_fn.name,
                            dep_map,
                            track_fn_site,
                            dep_set_site,
                        },
                        call_site,
                        key_coercion,
                    ));
                    break;
                }
            }
            ResolvedCallee::Unresolved { name, .. } => {
                if unresolved_track.is_none() && !is_known_global_helper(&name) {
                    unresolved_track = Some((name, call_site));
                }
            }
            ResolvedCallee::ConstExpr { .. } => {}
        }
    }

    if let Some((track_target, track_call_site, key_coercion)) = resolved_track {
        if !matches!(key_coercion, CoercionKind::Raw { .. }) {
            push_unique_reason(
                &mut blocking_reasons,
                format!("read trap transforms property key before dependency registration ({})", key_coercion.display_label()),
            );
        }
        return Some(ReadTrap {
            file_id: func.file_id,
            getter_name: func.name.clone(),
            read_site: module.site(read_span, "Proxy read trap (`Reflect.get`)"),
            track_call_site,
            track_target,
            blocking_reasons,
        });
    }

    // Check inline dependency map registration inside `get` trap.
    if let Some((dep_map, dep_set_site)) = find_dep_map_registration(func.file_id, &body.statements, &target_param, &key_param, modules) {
        return Some(ReadTrap {
            file_id: func.file_id,
            getter_name: func.name.clone(),
            read_site: module.site(read_span, "Proxy read trap (`Reflect.get`)"),
            track_call_site: dep_set_site.clone(),
            track_target: TrackTarget::Inline { dep_map, dep_set_site },
            blocking_reasons,
        });
    }

    if let Some((callee_name, call_site)) = unresolved_track {
        return Some(ReadTrap {
            file_id: func.file_id,
            getter_name: func.name.clone(),
            read_site: module.site(read_span, "Proxy read trap (`Reflect.get`)"),
            track_call_site: call_site.clone(),
            track_target: TrackTarget::Unresolved { callee_name, call_site },
            blocking_reasons,
        });
    }

    None
}

fn verify_track_body<'a>(
    callee_fn: &FnView<'a>,
    target_idx: usize,
    key_idx: usize,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> Option<(MapIdentity, InvalidationSite)> {
    let FnBodyRef::Block(body) = callee_fn.body else { return None };
    let target_param = param_name(callee_fn.params, target_idx)?;
    let key_param = param_name(callee_fn.params, key_idx)?;
    find_dep_map_registration(callee_fn.file_id, &body.statements, &target_param, &key_param, modules)
}

/// Finds `depsMap = <mapVar>.get(targetParam)` paired with `depsMap.get(keyParam)` / `depsMap.set(keyParam, ...)`.
fn find_dep_map_registration<'a>(
    file_id: FileId,
    stmts: &'a [Statement<'a>],
    target_param: &str,
    key_param: &str,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> Option<(MapIdentity, InvalidationSite)> {
    let module = modules.get(&file_id)?;
    let (deps_var, map_name, _) = find_deps_map_lookup(stmts, target_param)?;
    let dep_set_span = find_map_key_access(stmts, &deps_var, key_param)?;
    let dep_map = resolve_map_identity(file_id, &map_name, modules);
    let site = module.site(dep_set_span, format!("dependency registration in `{}`", dep_map.name));
    Some((dep_map, site))
}

// ---------------------------------------------------------------------------
// Stage B: Proxy Write Trap (`set` -> `Reflect.set` + `trigger`)
// ---------------------------------------------------------------------------

fn try_extract_write_trap<'a>(func: &FnView<'a>, modules: &BTreeMap<FileId, ParsedModule<'a>>) -> Option<WriteTrap> {
    let FnBodyRef::Block(body) = func.body else { return None };
    let target_param = param_name(func.params, 0)?;
    let key_param = param_name(func.params, 1)?;
    let value_param = param_name(func.params, 2)?;
    let module = modules.get(&func.file_id)?;

    let is_named_set = func.name == "set" || func.name.ends_with(".set");
    let reflect_set_span = find_reflect_set_span(&body.statements, &target_param, &key_param, &value_param);
    let indexed_write_span = if is_named_set { find_indexed_write_span(&body.statements, &target_param, &key_param) } else { None };
    let custom_length_trap_span = find_custom_length_write_trap(&body.statements, &target_param, &key_param);

    let write_span = reflect_set_span.or(indexed_write_span).or(custom_length_trap_span)?;
    let has_explicit_length_logic = stmts_check_key_length(&body.statements, &key_param) || custom_length_trap_span.is_some();

    let mut blocking_reasons = Vec::new();
    if module.local_value_names.contains("Reflect") {
        push_unique_reason(
            &mut blocking_reasons,
            "shadowed intrinsic `Reflect` invalidates standard Proxy write trap semantics".to_string(),
        );
    }
    if custom_length_trap_span.is_some() {
        push_unique_reason(
            &mut blocking_reasons,
            "non-standard array-length write trap semantics (custom `length` mutation instead of standard `Reflect.set`)".to_string(),
        );
    }

    // Track local value coercion / aliases inside the `set` trap.
    let mut env: BTreeMap<String, CoercionKind> = BTreeMap::new();
    env.insert(value_param.clone(), CoercionKind::Raw { has_type_assertion: false, assertion_excerpt: None });
    collect_setter_value_env(func.file_id, &body.statements, &value_param, &mut env, modules);

    // Check if `set` contains an inline array-length trigger loop directly.
    if let Some((deps_var, map_name, _)) = find_deps_map_lookup(&body.statements, &target_param) {
        let dep_map = resolve_map_identity(func.file_id, &map_name, modules);
        let value_coercion =
            env.get(&value_param).cloned().unwrap_or(CoercionKind::Raw { has_type_assertion: false, assertion_excerpt: None });
        if let Some(dispatch) = extract_length_dispatch(
            func.file_id,
            &body.statements,
            &target_param,
            &key_param,
            &value_param,
            &deps_var,
            dep_map.clone(),
            value_coercion,
            modules,
        ) {
            return Some(WriteTrap {
                file_id: func.file_id,
                setter_name: func.name.clone(),
                write_site: module.site(write_span, "Proxy write trap (`Reflect.set`)"),
                has_explicit_length_logic: true,
                trigger_target: TriggerCallTarget::Inline { dep_map, dispatch: Box::new(dispatch) },
                blocking_reasons,
            });
        }
    }

    // Otherwise find calls forwarding `(target_param, ..., key_param, value_expr)` to a trigger function.
    let mut calls: Vec<&CallExpression<'a>> = Vec::new();
    collect_calls_in_stmts(&body.statements, &mut calls);

    let mut resolved_trigger: Option<TriggerCallTarget> = None;
    let mut unresolved_trigger: Option<TriggerCallTarget> = None;

    for call in calls {
        if is_reflect_call(call, "set") || is_reflect_call(call, "get") || is_builtin_non_track_call(call) {
            continue;
        }
        let Some(t_idx) = call.arguments.iter().position(|a| a.as_expression().is_some_and(|e| is_ident(e, &target_param))) else {
            continue;
        };
        let Some(k_idx) = call
            .arguments
            .iter()
            .enumerate()
            .find_map(|(idx, a)| (idx != t_idx && a.as_expression().is_some_and(|e| is_ident(e, &key_param))).then_some(idx))
        else {
            continue;
        };
        let Some((v_idx, val_expr)) = call.arguments.iter().enumerate().find_map(|(idx, a)| {
            (idx != t_idx && idx != k_idx).then(|| a.as_expression().filter(|e| expr_mentions_any_key(e, &env)).map(|e| (idx, e))).flatten()
        }) else {
            continue;
        };

        let val_coercion = classify_coercion(func.file_id, val_expr, &env, modules, 0);
        let call_site = module.site(call.span, "write-trap trigger dispatch call");

        match resolve_callee_expr(func.file_id, &call.callee, modules) {
            ResolvedCallee::Function(callee_fn) => {
                if function_looks_like_trigger(&callee_fn, t_idx, k_idx) {
                    let replace = match &resolved_trigger {
                        None => true,
                        Some(TriggerCallTarget::Resolved { fn_file_id, fn_name, .. }) => {
                            *fn_file_id == callee_fn.file_id && *fn_name == callee_fn.name && call.arguments.len() >= 5
                        }
                        _ => false,
                    };
                    if replace {
                        resolved_trigger = Some(TriggerCallTarget::Resolved {
                            fn_file_id: callee_fn.file_id,
                            fn_name: callee_fn.name,
                            target_arg_idx: t_idx,
                            key_arg_idx: k_idx,
                            value_arg_idx: v_idx,
                            value_coercion_at_call: val_coercion,
                            call_site,
                        });
                    }
                }
            }
            ResolvedCallee::Unresolved { name, .. } => {
                if unresolved_trigger.is_none() && !is_known_global_helper(&name) {
                    unresolved_trigger = Some(TriggerCallTarget::Unresolved { callee_name: name, call_site });
                }
            }
            ResolvedCallee::ConstExpr { .. } => {}
        }
    }

    let trigger_target = resolved_trigger.or(unresolved_trigger)?;
    Some(WriteTrap {
        file_id: func.file_id,
        setter_name: func.name.clone(),
        write_site: module.site(write_span, "Proxy write trap (`Reflect.set`)"),
        has_explicit_length_logic,
        trigger_target,
        blocking_reasons,
    })
}

fn collect_setter_value_env<'a>(
    file_id: FileId,
    stmts: &'a [Statement<'a>],
    value_param: &str,
    env: &mut BTreeMap<String, CoercionKind>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let BindingPattern::BindingIdentifier(id) = &decl.id
                        && let Some(init) = &decl.init
                        && expr_mentions_any_key(init, env)
                    {
                        let c = classify_coercion(file_id, init, env, modules, 0);
                        env.insert(id.name.to_string(), c);
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::AssignmentExpression(assign) = strip_wrappers(&es.expression)
                    && let AssignmentTarget::AssignmentTargetIdentifier(id) = &assign.left
                    && id.name == value_param
                {
                    let c = classify_setter_reassignment(file_id, &assign.right, env, modules);
                    env.insert(value_param.to_string(), c);
                }
            }
            Statement::IfStatement(i) => {
                if let Some(alt) = &i.alternate {
                    let mut env_c = env.clone();
                    let mut env_a = env.clone();
                    collect_setter_value_env(file_id, std::slice::from_ref(&i.consequent), value_param, &mut env_c, modules);
                    collect_setter_value_env(file_id, std::slice::from_ref(alt), value_param, &mut env_a, modules);
                    if let (Some(c1), Some(c2)) = (env_c.get(value_param), env_a.get(value_param)) {
                        if (c1.is_numeric() && c2.is_numeric()) || matches!(c1, CoercionKind::Opaque { .. }) {
                            env.insert(value_param.to_string(), c1.clone());
                        } else if matches!(c2, CoercionKind::Opaque { .. }) {
                            env.insert(value_param.to_string(), c2.clone());
                        }
                    }
                }
            }
            Statement::BlockStatement(b) => collect_setter_value_env(file_id, &b.body, value_param, env, modules),
            _ => {}
        }
    }
}

fn classify_setter_reassignment<'a>(
    file_id: FileId,
    rhs: &'a Expression<'a>,
    env: &BTreeMap<String, CoercionKind>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> CoercionKind {
    // `declare function toRaw<T>(x: T): T` preserves primitive types unchanged.
    if let Expression::CallExpression(ce) = strip_wrappers(rhs)
        && let Expression::Identifier(id) = strip_wrappers(&ce.callee)
        && modules.get(&file_id).is_some_and(|m| m.declared_identity_fns.contains(id.name.as_str()))
    {
        return CoercionKind::Raw { has_type_assertion: false, assertion_excerpt: None };
    }
    classify_coercion(file_id, rhs, env, modules, 0)
}

fn function_looks_like_trigger(func: &FnView<'_>, target_idx: usize, key_idx: usize) -> bool {
    let FnBodyRef::Block(body) = func.body else { return false };
    let Some(target_param) = param_name(func.params, target_idx) else { return false };
    let Some(key_param) = param_name(func.params, key_idx) else { return false };
    find_deps_map_lookup(&body.statements, &target_param).is_some() || stmts_check_key_length(&body.statements, &key_param)
}

// ---------------------------------------------------------------------------
// Stage C: Trigger Array-Length Dispatch & Predicate Analysis
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn extract_length_dispatch<'a>(
    file_id: FileId,
    stmts: &'a [Statement<'a>],
    target_param: &str,
    key_param: &str,
    value_param: &str,
    deps_var: &str,
    dep_map: MapIdentity,
    initial_value_coercion: CoercionKind,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> Option<LengthDispatchInfo> {
    let module = modules.get(&file_id)?;
    let mut base_env: BTreeMap<String, CoercionKind> = BTreeMap::new();
    base_env.insert(value_param.to_string(), initial_value_coercion);
    collect_local_coercions(file_id, stmts, &mut base_env, modules);

    // Search for the `key === 'length'` branch (combined with or nested alongside `isArray(target)`).
    let branch = find_length_branch(file_id, stmts, target_param, key_param, false, modules)?;

    let mut blocking_reasons = branch.blocking_reasons;
    let mut extra_sites = branch.extra_sites;
    let mut extra_files = branch.extra_files;

    if module.local_value_names.contains("Array") {
        push_unique_reason(&mut blocking_reasons, "shadowed intrinsic `Array` invalidates `Array.isArray` check".to_string());
    }

    // Collect local variable bindings inside the length branch (e.g. `const newLength = toNumber(newValue)`).
    let mut branch_env = base_env;
    collect_local_coercions(file_id, branch.body_stmts, &mut branch_env, modules);

    // Find iteration over `deps_var` (`depsMap.forEach((dep, key) => ...)` or `for (const [key, dep] of depsMap)`).
    let iter = find_deps_iteration(branch.body_stmts, deps_var)?;

    // Inside the loop body, find the relational comparison between `iter.key_var` and an expression tracing to `value_param`.
    let cmp = find_key_length_comparison(file_id, iter.body_stmts, &iter.key_var, &branch_env, modules);

    match cmp {
        Some(found) => {
            if let CoercionKind::Numeric { helper_site: Some(ref s), .. } = found.length_coercion {
                push_unique_site(&mut extra_sites, s.clone());
            }
            if let CoercionKind::Opaque { site: Some(ref s), .. } = found.length_coercion {
                push_unique_site(&mut extra_sites, s.clone());
            }
            if let Some(hf) = found.helper_file {
                extra_files.push(hf);
            }
            Some(LengthDispatchInfo {
                dep_map,
                length_guard_site: branch.guard_site,
                compare_site: Some(found.site),
                compare_op: Some(found.op),
                key_coercion: found.key_coercion,
                length_coercion: found.length_coercion,
                extra_sites,
                extra_files,
                blocking_reasons,
            })
        }
        None => {
            push_unique_reason(
                &mut blocking_reasons,
                format!("length dispatch iterates `{deps_var}` without a lowerable relational predicate against `{value_param}`"),
            );
            Some(LengthDispatchInfo {
                dep_map,
                length_guard_site: branch.guard_site,
                compare_site: None,
                compare_op: None,
                key_coercion: CoercionKind::Raw { has_type_assertion: false, assertion_excerpt: None },
                length_coercion: CoercionKind::Opaque {
                    reason: format!("no lowerable index comparison found in `{deps_var}` length dispatch"),
                    site: None,
                },
                extra_sites,
                extra_files,
                blocking_reasons,
            })
        }
    }
}

struct LengthBranch<'a> {
    guard_site: InvalidationSite,
    body_stmts: &'a [Statement<'a>],
    extra_sites: Vec<InvalidationSite>,
    extra_files: Vec<FileId>,
    blocking_reasons: Vec<String>,
}

fn find_length_branch<'a>(
    file_id: FileId,
    stmts: &'a [Statement<'a>],
    target_param: &str,
    key_param: &str,
    array_already_checked: bool,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> Option<LengthBranch<'a>> {
    let module = modules.get(&file_id)?;
    for stmt in stmts {
        match stmt {
            Statement::IfStatement(ifs) => {
                let checks_len = expr_checks_eq_string(&ifs.test, key_param, "length");
                let array_check = check_array_guard(file_id, &ifs.test, target_param, modules);
                if checks_len {
                    let mut blocking_reasons = Vec::new();
                    let mut extra_sites = Vec::new();
                    let mut extra_files = Vec::new();
                    match array_check {
                        ArrayGuard::Verified { helper_site, helper_file } => {
                            if let Some(s) = helper_site {
                                extra_sites.push(s);
                            }
                            if let Some(f) = helper_file {
                                extra_files.push(f);
                            }
                        }
                        ArrayGuard::Unresolved { name, site } => {
                            push_unique_reason(&mut blocking_reasons, format!("unresolved array predicate `{name}` in length trigger"));
                            if let Some(s) = site {
                                extra_sites.push(s);
                            }
                        }
                        ArrayGuard::Absent if !array_already_checked => {
                            let inner_stmts = stmt_as_slice(&ifs.consequent);
                            if let Some(nested) = find_nested_array_if(file_id, inner_stmts, target_param, modules) {
                                return Some(nested);
                            }
                            push_unique_reason(
                                &mut blocking_reasons,
                                "length dispatch lacks a verified `Array.isArray(target)` guard".to_string(),
                            );
                        }
                        ArrayGuard::Absent => {}
                    }
                    let body_stmts = stmt_as_slice(&ifs.consequent);
                    return Some(LengthBranch {
                        guard_site: module.site(ifs.test.span(), "array length trigger guard"),
                        body_stmts,
                        extra_sites,
                        extra_files,
                        blocking_reasons,
                    });
                }
                let next_array_checked = array_already_checked || matches!(array_check, ArrayGuard::Verified { .. });
                let inner = stmt_as_slice(&ifs.consequent);
                if let Some(mut found) = find_length_branch(file_id, inner, target_param, key_param, next_array_checked, modules) {
                    if let ArrayGuard::Verified { helper_site: Some(s), helper_file } = array_check {
                        push_unique_site(&mut found.extra_sites, s);
                        if let Some(f) = helper_file {
                            found.extra_files.push(f);
                        }
                    }
                    return Some(found);
                }
                if let Some(alt) = &ifs.alternate
                    && let Some(found) =
                        find_length_branch(file_id, std::slice::from_ref(alt), target_param, key_param, array_already_checked, modules)
                {
                    return Some(found);
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(found) = find_length_branch(file_id, &b.body, target_param, key_param, array_already_checked, modules) {
                    return Some(found);
                }
            }
            _ => {}
        }
    }
    None
}

fn find_nested_array_if<'a>(
    file_id: FileId,
    stmts: &'a [Statement<'a>],
    target_param: &str,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> Option<LengthBranch<'a>> {
    let module = modules.get(&file_id)?;
    for stmt in stmts {
        let Statement::IfStatement(ifs) = stmt else { continue };
        match check_array_guard(file_id, &ifs.test, target_param, modules) {
            ArrayGuard::Verified { helper_site, helper_file } => {
                let body_stmts = stmt_as_slice(&ifs.consequent);
                let mut extra_sites = Vec::new();
                let mut extra_files = Vec::new();
                if let Some(s) = helper_site {
                    extra_sites.push(s);
                }
                if let Some(f) = helper_file {
                    extra_files.push(f);
                }
                return Some(LengthBranch {
                    guard_site: module.site(ifs.test.span(), "array length trigger guard"),
                    body_stmts,
                    extra_sites,
                    extra_files,
                    blocking_reasons: Vec::new(),
                });
            }
            ArrayGuard::Unresolved { name, site } => {
                let body_stmts = stmt_as_slice(&ifs.consequent);
                let mut extra_sites = Vec::new();
                if let Some(s) = site {
                    extra_sites.push(s);
                }
                return Some(LengthBranch {
                    guard_site: module.site(ifs.test.span(), "array length trigger guard"),
                    body_stmts,
                    extra_sites,
                    extra_files: Vec::new(),
                    blocking_reasons: vec![format!("unresolved array predicate `{name}` in length trigger")],
                });
            }
            ArrayGuard::Absent => {}
        }
    }
    None
}

enum ArrayGuard {
    Verified { helper_site: Option<InvalidationSite>, helper_file: Option<FileId> },
    Unresolved { name: String, site: Option<InvalidationSite> },
    Absent,
}

fn check_array_guard<'a>(
    file_id: FileId,
    expr: &'a Expression<'a>,
    target_param: &str,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> ArrayGuard {
    match strip_wrappers(expr) {
        Expression::LogicalExpression(l) if l.operator == LogicalOperator::And => {
            match check_array_guard(file_id, &l.left, target_param, modules) {
                ArrayGuard::Absent => check_array_guard(file_id, &l.right, target_param, modules),
                other => other,
            }
        }
        Expression::CallExpression(ce) => {
            let Some(first_arg) = ce.arguments.first().and_then(Argument::as_expression) else {
                return ArrayGuard::Absent;
            };
            if !is_ident_stripped(first_arg, target_param) {
                return ArrayGuard::Absent;
            }
            if is_array_is_array_callee(&ce.callee) {
                return ArrayGuard::Verified { helper_site: None, helper_file: None };
            }
            match resolve_callee_expr(file_id, &ce.callee, modules) {
                ResolvedCallee::ConstExpr { file_id: hf, expr: init, .. } => {
                    if is_array_is_array_callee(init) {
                        let site = modules.get(&hf).map(|m| m.site(init.span(), "`Array.isArray` alias"));
                        return ArrayGuard::Verified { helper_site: site, helper_file: Some(hf) };
                    }
                    let name = expr_callee_name(&ce.callee).unwrap_or_else(|| "isArray".to_string());
                    let site = modules.get(&hf).map(|m| m.site(init.span(), format!("array guard `{name}`")));
                    ArrayGuard::Unresolved { name, site }
                }
                ResolvedCallee::Function(fv) => {
                    if fn_is_array_is_array_wrapper(&fv) {
                        let site = modules.get(&fv.file_id).map(|m| m.site(fv.span, format!("`Array.isArray` helper `{}`", fv.name)));
                        return ArrayGuard::Verified { helper_site: site, helper_file: Some(fv.file_id) };
                    }
                    let site = modules.get(&fv.file_id).map(|m| m.site(fv.span, format!("array guard `{}`", fv.name)));
                    ArrayGuard::Unresolved { name: fv.name, site }
                }
                ResolvedCallee::Unresolved { name, .. } => {
                    let site = modules.get(&file_id).map(|m| m.site(ce.span, format!("unresolved array guard `{name}`")));
                    ArrayGuard::Unresolved { name, site }
                }
            }
        }
        Expression::BinaryExpression(b)
            if b.operator == BinaryOperator::Instanceof
                && is_ident_stripped(&b.left, target_param)
                && is_ident_stripped(&b.right, "Array") =>
        {
            ArrayGuard::Verified { helper_site: None, helper_file: None }
        }
        _ => ArrayGuard::Absent,
    }
}

fn is_array_is_array_callee(expr: &Expression<'_>) -> bool {
    let Expression::StaticMemberExpression(m) = strip_wrappers(expr) else { return false };
    if m.property.name != "isArray" {
        return false;
    }
    match strip_wrappers(&m.object) {
        Expression::Identifier(id) => id.name == "Array",
        Expression::StaticMemberExpression(inner) => inner.property.name == "Array" && is_ident_stripped(&inner.object, "globalThis"),
        _ => false,
    }
}

fn fn_is_array_is_array_wrapper(fv: &FnView<'_>) -> bool {
    let Some(p0) = param_name(fv.params, 0) else { return false };
    let ret_expr = match fv.body {
        FnBodyRef::Expr(e) => Some(e),
        FnBodyRef::Block(b) => single_return_expr(&b.statements),
    };
    let Some(Expression::CallExpression(ce)) = ret_expr.map(strip_wrappers) else {
        return false;
    };
    is_array_is_array_callee(&ce.callee)
        && ce.arguments.first().and_then(Argument::as_expression).is_some_and(|a| is_ident_stripped(a, &p0))
}

struct DepsIteration<'a> {
    key_var: String,
    body_stmts: &'a [Statement<'a>],
}

fn find_deps_iteration<'a>(stmts: &'a [Statement<'a>], deps_var: &str) -> Option<DepsIteration<'a>> {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                if let Expression::CallExpression(ce) = strip_wrappers(&es.expression)
                    && let Expression::StaticMemberExpression(m) = strip_wrappers(&ce.callee)
                    && m.property.name == "forEach"
                    && is_ident_stripped(&m.object, deps_var)
                    && let Some(cb) = ce.arguments.first().and_then(Argument::as_expression)
                {
                    match strip_wrappers(cb) {
                        Expression::ArrowFunctionExpression(af) => {
                            if let Some(key_var) = param_name(&af.params, 1)
                                && let ArrowFunctionBody::FunctionBody(body) = &af.body
                            {
                                return Some(DepsIteration { key_var, body_stmts: &body.statements });
                            }
                        }
                        Expression::FunctionExpression(fe) => {
                            if let Some(key_var) = param_name(&fe.params, 1)
                                && let Some(body) = &fe.body
                            {
                                return Some(DepsIteration { key_var, body_stmts: &body.statements });
                            }
                        }
                        _ => {}
                    }
                }
            }
            Statement::ForOfStatement(fo) => {
                let iterates_entries = is_ident_stripped(&fo.right, deps_var) || is_method_call_on(&fo.right, deps_var, "entries");
                let iterates_keys = is_method_call_on(&fo.right, deps_var, "keys");
                if (iterates_entries || iterates_keys)
                    && let ForStatementLeft::VariableDeclaration(vd) = &fo.left
                    && let Some(decl) = vd.declarations.first()
                {
                    let key_var = if iterates_keys {
                        match &decl.id {
                            BindingPattern::BindingIdentifier(id) => Some(id.name.to_string()),
                            _ => None,
                        }
                    } else {
                        match &decl.id {
                            BindingPattern::ArrayPattern(ap) => ap.elements.first().and_then(|el| {
                                el.as_binding_pattern().and_then(|p| match p {
                                    BindingPattern::BindingIdentifier(id) => Some(id.name.to_string()),
                                    _ => None,
                                })
                            }),
                            _ => None,
                        }
                    };
                    if let Some(key_var) = key_var {
                        return Some(DepsIteration { key_var, body_stmts: stmt_as_slice(&fo.body) });
                    }
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(found) = find_deps_iteration(&b.body, deps_var) {
                    return Some(found);
                }
            }
            Statement::IfStatement(i) => {
                if let Some(found) = find_deps_iteration(stmt_as_slice(&i.consequent), deps_var) {
                    return Some(found);
                }
                if let Some(alt) = &i.alternate
                    && let Some(found) = find_deps_iteration(std::slice::from_ref(alt), deps_var)
                {
                    return Some(found);
                }
            }
            _ => {}
        }
    }
    None
}

struct FoundComparison {
    op: CompareOp,
    key_coercion: CoercionKind,
    length_coercion: CoercionKind,
    site: InvalidationSite,
    helper_file: Option<FileId>,
}

fn find_key_length_comparison<'a>(
    file_id: FileId,
    stmts: &'a [Statement<'a>],
    key_var: &str,
    outer_env: &BTreeMap<String, CoercionKind>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> Option<FoundComparison> {
    let mut env = outer_env.clone();
    // Inner `key_var` shadows any outer parameter of the same name (e.g. `key` in `depsMap.forEach((dep, key) => ...)`).
    env.remove(key_var);
    collect_local_coercions(file_id, stmts, &mut env, modules);

    for stmt in stmts {
        match stmt {
            Statement::IfStatement(ifs) => {
                if let Some(mut found) = find_comparison_in_expr(file_id, &ifs.test, key_var, &env, modules) {
                    if is_pure_skip_consequent(&ifs.consequent) && ifs.alternate.is_none() {
                        found.op = found.op.negate();
                    }
                    return Some(found);
                }
                if let Some(found) = find_key_length_comparison(file_id, stmt_as_slice(&ifs.consequent), key_var, &env, modules) {
                    return Some(found);
                }
                if let Some(alt) = &ifs.alternate
                    && let Some(found) = find_key_length_comparison(file_id, std::slice::from_ref(alt), key_var, &env, modules)
                {
                    return Some(found);
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(found) = find_key_length_comparison(file_id, &b.body, key_var, &env, modules) {
                    return Some(found);
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Some(found) = find_comparison_in_expr(file_id, &es.expression, key_var, &env, modules) {
                    return Some(found);
                }
            }
            _ => {}
        }
    }
    None
}

fn find_comparison_in_expr<'a>(
    file_id: FileId,
    expr: &'a Expression<'a>,
    key_var: &str,
    env: &BTreeMap<String, CoercionKind>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> Option<FoundComparison> {
    let module = modules.get(&file_id)?;
    match strip_wrappers(expr) {
        Expression::LogicalExpression(l) => find_comparison_in_expr(file_id, &l.left, key_var, env, modules)
            .or_else(|| find_comparison_in_expr(file_id, &l.right, key_var, env, modules)),
        Expression::ConditionalExpression(c) => find_comparison_in_expr(file_id, &c.test, key_var, env, modules),
        Expression::BinaryExpression(b) => {
            let op = match b.operator {
                BinaryOperator::GreaterEqualThan => CompareOp::Ge,
                BinaryOperator::GreaterThan => CompareOp::Gt,
                BinaryOperator::LessEqualThan => CompareOp::Le,
                BinaryOperator::LessThan => CompareOp::Lt,
                _ => return None,
            };

            let left_has_key = expr_mentions_ident(&b.left, key_var);
            let right_has_key = expr_mentions_ident(&b.right, key_var);
            let left_has_val = expr_mentions_any_key(&b.left, env);
            let right_has_val = expr_mentions_any_key(&b.right, env);

            let (norm_op, key_expr, val_expr) = if left_has_key && right_has_val {
                (op, &b.left, &b.right)
            } else if right_has_key && left_has_val {
                (op.flip(), &b.right, &b.left)
            } else {
                return None;
            };

            let mut key_env = BTreeMap::new();
            key_env.insert(key_var.to_string(), CoercionKind::Raw { has_type_assertion: false, assertion_excerpt: None });
            let key_coercion = classify_coercion(file_id, key_expr, &key_env, modules, 0);
            let length_coercion = classify_coercion(file_id, val_expr, env, modules, 0);
            let helper_file = helper_file_from_coercion(&length_coercion, modules);

            Some(FoundComparison {
                op: norm_op,
                key_coercion,
                length_coercion,
                site: module.site(b.span, format!("index comparison predicate (`{}`)", norm_op.as_str())),
                helper_file,
            })
        }
        _ => None,
    }
}

fn helper_file_from_coercion(coercion: &CoercionKind, modules: &BTreeMap<FileId, ParsedModule<'_>>) -> Option<FileId> {
    let site = match coercion {
        CoercionKind::Numeric { helper_site: Some(s), .. } | CoercionKind::Opaque { site: Some(s), .. } => s,
        _ => return None,
    };
    modules.values().find(|m| m.path == site.path).map(|m| m.file_id)
}

// ---------------------------------------------------------------------------
// Coercion Classifier (Runtime Numeric Coercion vs Erased TS Cast vs Opaque)
// ---------------------------------------------------------------------------

fn collect_local_coercions<'a>(
    file_id: FileId,
    stmts: &'a [Statement<'a>],
    env: &mut BTreeMap<String, CoercionKind>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) {
    for stmt in stmts {
        if let Statement::VariableDeclaration(vd) = stmt {
            for decl in &vd.declarations {
                if let BindingPattern::BindingIdentifier(id) = &decl.id
                    && let Some(init) = &decl.init
                    && expr_mentions_any_key(init, env)
                {
                    let c = classify_coercion(file_id, init, env, modules, 0);
                    env.insert(id.name.to_string(), c);
                }
            }
        }
    }
}

fn classify_coercion<'a>(
    file_id: FileId,
    expr: &'a Expression<'a>,
    env: &BTreeMap<String, CoercionKind>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    depth: usize,
) -> CoercionKind {
    if depth >= MAX_HELPER_DEPTH {
        return CoercionKind::Opaque { reason: "coercion helper recursion depth exceeded".to_string(), site: None };
    }
    let module = modules.get(&file_id);
    match expr {
        Expression::ParenthesizedExpression(p) => classify_coercion(file_id, &p.expression, env, modules, depth),
        Expression::TSAsExpression(ts) => wrap_erased_assertion(file_id, &ts.expression, ts.span, env, modules, depth),
        Expression::TSTypeAssertion(ts) => wrap_erased_assertion(file_id, &ts.expression, ts.span, env, modules, depth),
        Expression::TSNonNullExpression(ts) => wrap_erased_assertion(file_id, &ts.expression, ts.span, env, modules, depth),
        Expression::TSSatisfiesExpression(ts) => wrap_erased_assertion(file_id, &ts.expression, ts.span, env, modules, depth),
        Expression::Identifier(id) => env.get(id.name.as_str()).cloned().unwrap_or_else(|| CoercionKind::Opaque {
            reason: format!("untracked identifier `{}` in length comparison", id.name),
            site: module.map(|m| m.site(id.span, "untracked length operand")),
        }),
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryPlus => {
            match classify_coercion(file_id, &u.argument, env, modules, depth) {
                CoercionKind::Opaque { reason, site } => CoercionKind::Opaque { reason, site },
                CoercionKind::Raw { .. } | CoercionKind::Numeric { .. } => {
                    CoercionKind::Numeric { mechanism: "unary `+`".to_string(), helper_site: None }
                }
            }
        }
        Expression::BinaryExpression(b) => {
            let is_numeric_op = match b.operator {
                BinaryOperator::ShiftRightZeroFill | BinaryOperator::BitwiseOR | BinaryOperator::Subtraction => {
                    is_numeric_literal(&b.right, 0.0)
                }
                BinaryOperator::Multiplication | BinaryOperator::Division => is_numeric_literal(&b.right, 1.0),
                _ => false,
            };
            if is_numeric_op {
                match classify_coercion(file_id, &b.left, env, modules, depth) {
                    CoercionKind::Opaque { reason, site } => CoercionKind::Opaque { reason, site },
                    CoercionKind::Raw { .. } | CoercionKind::Numeric { .. } => {
                        CoercionKind::Numeric { mechanism: format!("numeric operator `{:?}`", b.operator), helper_site: None }
                    }
                }
            } else {
                CoercionKind::Opaque {
                    reason: format!(
                        "unmodeled binary expression `{}` in length coercion",
                        module.map_or("expr".to_string(), |m| m.snippet(b.span))
                    ),
                    site: module.map(|m| m.site(b.span, "unmodeled length coercion expression")),
                }
            }
        }
        Expression::CallExpression(ce) => classify_call_coercion(file_id, ce, env, modules, depth),
        _ => CoercionKind::Opaque {
            reason: format!(
                "unmodeled expression `{}` in length comparison",
                module.map_or("expr".to_string(), |m| m.snippet(expr.span()))
            ),
            site: module.map(|m| m.site(expr.span(), "unmodeled length operand")),
        },
    }
}

fn wrap_erased_assertion<'a>(
    file_id: FileId,
    inner: &'a Expression<'a>,
    span: Span,
    env: &BTreeMap<String, CoercionKind>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    depth: usize,
) -> CoercionKind {
    match classify_coercion(file_id, inner, env, modules, depth) {
        CoercionKind::Raw { .. } => {
            CoercionKind::Raw { has_type_assertion: true, assertion_excerpt: modules.get(&file_id).map(|m| m.snippet(span)) }
        }
        other => other,
    }
}

fn classify_call_coercion<'a>(
    file_id: FileId,
    ce: &'a CallExpression<'a>,
    env: &BTreeMap<String, CoercionKind>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    depth: usize,
) -> CoercionKind {
    let module = modules.get(&file_id);
    let Some(first_arg) = ce.arguments.first().and_then(Argument::as_expression) else {
        return CoercionKind::Opaque {
            reason: "zero-argument call in length comparison".to_string(),
            site: module.map(|m| m.site(ce.span, "opaque coercion call")),
        };
    };

    // 1. Check built-in JS numeric coercions (`Number`, `parseFloat`, `parseInt(_, 10)`, `Math.trunc/floor/ceil/round`).
    if let Some(builtin_label) = builtin_numeric_coercion_label(ce) {
        if let Some(shadowed) = shadowed_builtin_in_call(file_id, ce, modules) {
            return CoercionKind::Opaque {
                reason: format!("shadowed intrinsic `{shadowed}` invalidates numeric coercion"),
                site: module.map(|m| m.site(ce.span, "shadowed numeric coercion intrinsic")),
            };
        }
        return match classify_coercion(file_id, first_arg, env, modules, depth) {
            CoercionKind::Opaque { reason, site } => CoercionKind::Opaque { reason, site },
            CoercionKind::Raw { .. } | CoercionKind::Numeric { .. } => {
                CoercionKind::Numeric { mechanism: builtin_label, helper_site: None }
            }
        };
    }

    // 2. Evaluate argument first; if opaque, propagate.
    let arg_coercion = classify_coercion(file_id, first_arg, env, modules, depth);
    if matches!(arg_coercion, CoercionKind::Opaque { .. }) {
        return arg_coercion;
    }

    // 3. Resolve user-defined / imported helper body.
    match resolve_callee_expr(file_id, &ce.callee, modules) {
        ResolvedCallee::Function(fv) => inspect_coercion_helper(&fv, arg_coercion, modules, depth + 1),
        ResolvedCallee::ConstExpr { file_id: hf, name, expr } => {
            if is_builtin_numeric_fn_ref(expr) {
                let site = modules.get(&hf).map(|m| m.site(expr.span(), format!("numeric coercion alias `{name}`")));
                CoercionKind::Numeric { mechanism: format!("alias `{name}`"), helper_site: site }
            } else {
                CoercionKind::Opaque {
                    reason: format!("opaque coercion helper `{name}`"),
                    site: modules.get(&hf).map(|m| m.site(expr.span(), format!("opaque coercion helper `{name}`"))),
                }
            }
        }
        ResolvedCallee::Unresolved { name, specifier } => {
            let reason = match specifier {
                Some(spec) => format!("unresolved coercion helper `{name}` imported from `{spec}`"),
                None => format!("unresolved coercion helper `{name}`"),
            };
            CoercionKind::Opaque { reason, site: module.map(|m| m.site(ce.span, format!("unresolved helper `{name}`"))) }
        }
    }
}

fn inspect_coercion_helper<'a>(
    fv: &FnView<'a>,
    arg_coercion: CoercionKind,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    depth: usize,
) -> CoercionKind {
    let Some(module) = modules.get(&fv.file_id) else {
        return CoercionKind::Opaque { reason: format!("missing module for helper `{}`", fv.name), site: None };
    };
    let helper_site = module.site(fv.span, format!("coercion helper `{}`", fv.name));
    let Some(p0) = param_name(fv.params, 0) else {
        return CoercionKind::Opaque { reason: format!("coercion helper `{}` has no parameter", fv.name), site: Some(helper_site) };
    };
    if !module.custom_primitive_sites.is_empty() {
        return CoercionKind::Opaque {
            reason: format!("coercion helper module `{}` defines custom `Symbol.toPrimitive` / `valueOf`", module.path),
            site: Some(module.custom_primitive_sites[0].clone()),
        };
    }

    let mut env = BTreeMap::new();
    env.insert(p0.clone(), arg_coercion);

    match fv.body {
        FnBodyRef::Expr(e) => match classify_coercion(fv.file_id, e, &env, modules, depth) {
            CoercionKind::Numeric { mechanism, .. } => {
                CoercionKind::Numeric { mechanism: format!("helper `{}` ({mechanism})", fv.name), helper_site: Some(helper_site) }
            }
            CoercionKind::Raw { has_type_assertion, assertion_excerpt } => CoercionKind::Raw { has_type_assertion, assertion_excerpt },
            CoercionKind::Opaque { reason, .. } => {
                CoercionKind::Opaque { reason: format!("opaque coercion helper `{}` ({reason})", fv.name), site: Some(helper_site) }
            }
        },
        FnBodyRef::Block(body) => {
            if is_primitive_identity_helper(&body.statements, &p0, &fv.name) {
                return CoercionKind::Raw { has_type_assertion: false, assertion_excerpt: None };
            }

            collect_local_coercions(fv.file_id, &body.statements, &mut env, modules);

            if let Some(ret) = single_return_expr(&body.statements) {
                if let Some(mech) = classify_nan_guarded_numeric_return(fv.file_id, ret, &env, modules, depth) {
                    return CoercionKind::Numeric { mechanism: format!("helper `{}` ({mech})", fv.name), helper_site: Some(helper_site) };
                }
                return match classify_coercion(fv.file_id, ret, &env, modules, depth) {
                    CoercionKind::Numeric { mechanism, .. } => {
                        CoercionKind::Numeric { mechanism: format!("helper `{}` ({mechanism})", fv.name), helper_site: Some(helper_site) }
                    }
                    CoercionKind::Raw { has_type_assertion, assertion_excerpt } => {
                        CoercionKind::Raw { has_type_assertion, assertion_excerpt }
                    }
                    CoercionKind::Opaque { reason, .. } => {
                        CoercionKind::Opaque { reason: format!("opaque coercion helper `{}` ({reason})", fv.name), site: Some(helper_site) }
                    }
                };
            }

            if let Some(mech) = classify_if_nan_return_block(fv.file_id, &body.statements, &env, modules, depth) {
                return CoercionKind::Numeric { mechanism: format!("helper `{}` ({mech})", fv.name), helper_site: Some(helper_site) };
            }

            CoercionKind::Opaque {
                reason: format!("opaque coercion helper `{}` body cannot be proved numeric on canonical decimals", fv.name),
                site: Some(helper_site),
            }
        }
    }
}

/// Checks `isNaN(n) ? val : n`, `Number.isNaN(n) ? val : n`, `!isNaN(n) ? n : val`, `Number.isFinite(n) ? n : val`.
fn classify_nan_guarded_numeric_return<'a>(
    file_id: FileId,
    ret: &'a Expression<'a>,
    env: &BTreeMap<String, CoercionKind>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    depth: usize,
) -> Option<String> {
    let Expression::ConditionalExpression(cond) = strip_wrappers(ret) else { return None };
    let (tested_var, true_means_nan) = parse_nan_or_finite_test(file_id, &cond.test, modules)?;
    let numeric_branch = if true_means_nan { &cond.alternate } else { &cond.consequent };
    if !is_ident_stripped(numeric_branch, &tested_var) {
        return None;
    }
    match classify_coercion(file_id, numeric_branch, env, modules, depth) {
        CoercionKind::Numeric { mechanism, .. } => Some(mechanism),
        _ => None,
    }
}

fn classify_if_nan_return_block<'a>(
    file_id: FileId,
    stmts: &'a [Statement<'a>],
    env: &BTreeMap<String, CoercionKind>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    depth: usize,
) -> Option<String> {
    let last_ret = stmts.last().and_then(|s| match s {
        Statement::ReturnStatement(r) => r.argument.as_ref(),
        _ => None,
    })?;
    let CoercionKind::Numeric { mechanism, .. } = classify_coercion(file_id, last_ret, env, modules, depth) else {
        return None;
    };
    let mut saw_nan_guard = false;
    for stmt in &stmts[..stmts.len().saturating_sub(1)] {
        match stmt {
            Statement::VariableDeclaration(_) => {}
            Statement::IfStatement(ifs) => {
                if let Some((tested, true_means_nan)) = parse_nan_or_finite_test(file_id, &ifs.test, modules)
                    && true_means_nan
                    && is_ident_stripped(last_ret, &tested)
                {
                    saw_nan_guard = true;
                } else {
                    return None;
                }
            }
            _ => return None,
        }
    }
    saw_nan_guard.then_some(mechanism)
}

fn parse_nan_or_finite_test(
    file_id: FileId,
    expr: &Expression<'_>,
    modules: &BTreeMap<FileId, ParsedModule<'_>>,
) -> Option<(String, bool)> {
    let module = modules.get(&file_id);
    if let Expression::UnaryExpression(u) = strip_wrappers(expr)
        && u.operator == UnaryOperator::LogicalNot
    {
        let (v, is_nan) = parse_nan_or_finite_test(file_id, &u.argument, modules)?;
        return Some((v, !is_nan));
    }
    let Expression::CallExpression(ce) = strip_wrappers(expr) else { return None };
    let arg = ce.arguments.first().and_then(Argument::as_expression)?;
    let Expression::Identifier(arg_id) = strip_wrappers(arg) else { return None };
    match strip_wrappers(&ce.callee) {
        Expression::Identifier(id) if id.name == "isNaN" && !module.is_some_and(|m| m.local_value_names.contains("isNaN")) => {
            Some((arg_id.name.to_string(), true))
        }
        Expression::Identifier(id) if id.name == "isFinite" && !module.is_some_and(|m| m.local_value_names.contains("isFinite")) => {
            Some((arg_id.name.to_string(), false))
        }
        Expression::StaticMemberExpression(m)
            if is_ident_stripped(&m.object, "Number") && !module.is_some_and(|md| md.local_value_names.contains("Number")) =>
        {
            match m.property.name.as_str() {
                "isNaN" => Some((arg_id.name.to_string(), true)),
                "isFinite" => Some((arg_id.name.to_string(), false)),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Recognizes primitive-identity unwrap helpers such as `toRaw`:
/// checks a property on `param` and returns `param` unchanged on primitives.
fn is_primitive_identity_helper(stmts: &[Statement<'_>], param: &str, fn_name: &str) -> bool {
    let Some(ret) = single_return_expr(stmts) else { return false };
    let Expression::ConditionalExpression(cond) = strip_wrappers(ret) else { return false };
    let Expression::Identifier(test_id) = strip_wrappers(&cond.test) else { return false };
    if !is_ident_stripped(&cond.alternate, param) {
        return false;
    }
    let consequent_ok = match strip_wrappers(&cond.consequent) {
        Expression::CallExpression(ce) => {
            is_ident_stripped(&ce.callee, fn_name)
                && ce.arguments.first().and_then(Argument::as_expression).is_some_and(|a| is_ident_stripped(a, test_id.name.as_str()))
        }
        other => is_ident_stripped(other, test_id.name.as_str()),
    };
    if !consequent_ok {
        return false;
    }
    for stmt in stmts {
        if let Statement::VariableDeclaration(vd) = stmt {
            for decl in &vd.declarations {
                if let BindingPattern::BindingIdentifier(id) = &decl.id
                    && id.name == test_id.name
                    && let Some(init) = &decl.init
                    && expr_mentions_ident(init, param)
                    && !expr_calls_numeric_coercion(init)
                {
                    return true;
                }
            }
        }
    }
    false
}

fn expr_calls_numeric_coercion(expr: &Expression<'_>) -> bool {
    match strip_wrappers(expr) {
        Expression::CallExpression(ce) => {
            let name = expr_callee_name(&ce.callee).unwrap_or_default();
            matches!(name.as_str(), "Number" | "parseFloat" | "parseInt" | "Number.parseFloat" | "Number.parseInt")
        }
        Expression::LogicalExpression(l) => expr_calls_numeric_coercion(&l.left) || expr_calls_numeric_coercion(&l.right),
        _ => false,
    }
}

fn builtin_numeric_coercion_label(ce: &CallExpression<'_>) -> Option<String> {
    match strip_wrappers(&ce.callee) {
        Expression::Identifier(id) => match id.name.as_str() {
            "Number" => Some("Number(...)".to_string()),
            "parseFloat" => Some("parseFloat(...)".to_string()),
            "parseInt" => {
                if ce.arguments.len() <= 1
                    || ce.arguments.get(1).and_then(Argument::as_expression).is_some_and(|e| is_numeric_literal(e, 10.0))
                {
                    Some("parseInt(..., 10)".to_string())
                } else {
                    None
                }
            }
            _ => None,
        },
        Expression::StaticMemberExpression(m) => {
            let prop = m.property.name.as_str();
            match strip_wrappers(&m.object) {
                Expression::Identifier(obj) if obj.name == "Number" && prop == "parseFloat" => Some("Number.parseFloat(...)".to_string()),
                Expression::Identifier(obj) if obj.name == "Number" && prop == "parseInt" => {
                    if ce.arguments.len() <= 1
                        || ce.arguments.get(1).and_then(Argument::as_expression).is_some_and(|e| is_numeric_literal(e, 10.0))
                    {
                        Some("Number.parseInt(..., 10)".to_string())
                    } else {
                        None
                    }
                }
                Expression::Identifier(obj) if obj.name == "Math" && matches!(prop, "trunc" | "floor" | "ceil" | "round") => {
                    Some(format!("Math.{prop}(...)"))
                }
                Expression::Identifier(obj) if obj.name == "globalThis" && matches!(prop, "Number" | "parseFloat") => {
                    Some(format!("globalThis.{prop}(...)"))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn is_builtin_numeric_fn_ref(expr: &Expression<'_>) -> bool {
    match strip_wrappers(expr) {
        Expression::Identifier(id) => matches!(id.name.as_str(), "Number" | "parseFloat"),
        Expression::StaticMemberExpression(m) => is_ident_stripped(&m.object, "Number") && matches!(m.property.name.as_str(), "parseFloat"),
        _ => false,
    }
}

fn shadowed_builtin_in_call(file_id: FileId, ce: &CallExpression<'_>, modules: &BTreeMap<FileId, ParsedModule<'_>>) -> Option<String> {
    let module = modules.get(&file_id)?;
    let root_name = match strip_wrappers(&ce.callee) {
        Expression::Identifier(id) => id.name.as_str(),
        Expression::StaticMemberExpression(m) => match strip_wrappers(&m.object) {
            Expression::Identifier(obj) => obj.name.as_str(),
            _ => return None,
        },
        _ => return None,
    };
    module.local_value_names.contains(root_name).then(|| root_name.to_string())
}

// ---------------------------------------------------------------------------
// Stage D: Joining Read Trap + Write Trap + Trigger Dispatch
// ---------------------------------------------------------------------------

fn build_pipeline<'a>(
    wt: &WriteTrap,
    read_traps: &[ReadTrap],
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> Option<InvalidationPipelineIr> {
    let handler_mod = modules.get(&wt.file_id)?;
    let mut blocking_reasons = wt.blocking_reasons.clone();
    let mut sites = vec![wt.write_site.clone()];
    let mut digests = Vec::new();
    push_unique_digest(&mut digests, &handler_mod.path, &handler_mod.digest);
    append_custom_primitive_blockers(handler_mod, &mut blocking_reasons, &mut sites);

    match &wt.trigger_target {
        TriggerCallTarget::Unresolved { callee_name, call_site } => {
            // Emit `Unknown` for an unresolved trigger target only when this handler participates in
            // reactive dependency tracking or explicit length handling, avoiding false positives on plain Proxies.
            let companion_rt = read_traps.iter().find(|rt| {
                rt.file_id == wt.file_id && matches!(rt.track_target, TrackTarget::Resolved { .. } | TrackTarget::Inline { .. })
            });
            if companion_rt.is_none() && !wt.has_explicit_length_logic {
                return None;
            }
            push_unique_site(&mut sites, call_site.clone());
            push_unique_reason(&mut blocking_reasons, format!("unresolved trigger target `{callee_name}`"));
            let (getter_name, track_name, dep_map_name) = if let Some(rt) = companion_rt {
                push_unique_site(&mut sites, rt.read_site.clone());
                push_unique_site(&mut sites, rt.track_call_site.clone());
                let (tn, mn) = match &rt.track_target {
                    TrackTarget::Resolved { fn_name, dep_map, track_fn_site, .. } => {
                        push_unique_site(&mut sites, track_fn_site.clone());
                        if let Some(tm) = modules.get(&dep_map.file_id) {
                            push_unique_digest(&mut digests, &tm.path, &tm.digest);
                        }
                        (fn_name.clone(), dep_map.name.clone())
                    }
                    TrackTarget::Inline { dep_map, .. } => ("<inline>".to_string(), dep_map.name.clone()),
                    TrackTarget::Unresolved { callee_name, .. } => (callee_name.clone(), "<unknown>".to_string()),
                };
                (rt.getter_name.clone(), tn, mn)
            } else {
                ("<none>".to_string(), "<none>".to_string(), "<unknown>".to_string())
            };
            digests.sort_by(|a, b| a.0.cmp(&b.0));
            Some(InvalidationPipelineIr {
                handler_path: handler_mod.path.clone(),
                trigger_path: handler_mod.path.clone(),
                getter_name,
                setter_name: wt.setter_name.clone(),
                track_name,
                trigger_name: callee_name.clone(),
                dep_map_name,
                compare_op: None,
                key_coercion: CoercionKind::Raw { has_type_assertion: false, assertion_excerpt: None },
                length_coercion: CoercionKind::Opaque {
                    reason: format!("unresolved trigger target `{callee_name}`"),
                    site: Some(call_site.clone()),
                },
                blocking_reasons,
                sites,
                source_digests: digests,
            })
        }
        TriggerCallTarget::Inline { dep_map, dispatch } => {
            let matching_rt = find_matching_read_trap(wt.file_id, dep_map, read_traps);
            finalize_joined_pipeline(
                wt,
                matching_rt,
                wt.file_id,
                wt.setter_name.clone(),
                None,
                dispatch,
                blocking_reasons,
                sites,
                digests,
                modules,
            )
        }
        TriggerCallTarget::Resolved {
            fn_file_id,
            fn_name,
            target_arg_idx,
            key_arg_idx,
            value_arg_idx,
            value_coercion_at_call,
            call_site,
        } => {
            let trigger_mod = modules.get(fn_file_id)?;
            let trigger_fn = trigger_mod.top_fns.get(fn_name).or_else(|| trigger_mod.exported_fns.get(fn_name))?;
            let FnBodyRef::Block(tbody) = trigger_fn.body else { return None };
            let t_param = param_name(trigger_fn.params, *target_arg_idx)?;
            let k_param = param_name(trigger_fn.params, *key_arg_idx)?;
            let v_param = param_name(trigger_fn.params, *value_arg_idx)?;

            let (deps_var, map_name, _) = find_deps_map_lookup(&tbody.statements, &t_param)?;
            let dep_map = resolve_map_identity(*fn_file_id, &map_name, modules);

            let dispatch = extract_length_dispatch(
                *fn_file_id,
                &tbody.statements,
                &t_param,
                &k_param,
                &v_param,
                &deps_var,
                dep_map.clone(),
                value_coercion_at_call.clone(),
                modules,
            )?;

            push_unique_site(&mut sites, call_site.clone());
            push_unique_digest(&mut digests, &trigger_mod.path, &trigger_mod.digest);
            append_custom_primitive_blockers(trigger_mod, &mut blocking_reasons, &mut sites);

            let matching_rt = find_matching_read_trap(wt.file_id, &dep_map, read_traps);
            finalize_joined_pipeline(
                wt,
                matching_rt,
                *fn_file_id,
                fn_name.clone(),
                Some(trigger_mod.site(trigger_fn.span, format!("trigger dispatch `{fn_name}`"))),
                &dispatch,
                blocking_reasons,
                sites,
                digests,
                modules,
            )
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn finalize_joined_pipeline<'a>(
    wt: &WriteTrap,
    matching_rt: Option<&ReadTrap>,
    trigger_file_id: FileId,
    trigger_name: String,
    trigger_fn_site: Option<InvalidationSite>,
    dispatch: &LengthDispatchInfo,
    mut blocking_reasons: Vec<String>,
    mut sites: Vec<InvalidationSite>,
    mut digests: Vec<(String, String)>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> Option<InvalidationPipelineIr> {
    let handler_mod = modules.get(&wt.file_id)?;
    let trigger_mod = modules.get(&trigger_file_id)?;

    let rt = matching_rt?;
    push_unique_site(&mut sites, rt.read_site.clone());
    push_unique_site(&mut sites, rt.track_call_site.clone());
    for r in &rt.blocking_reasons {
        push_unique_reason(&mut blocking_reasons, r.clone());
    }

    let track_name = match &rt.track_target {
        TrackTarget::Resolved { fn_file_id, fn_name, dep_map, track_fn_site, dep_set_site } => {
            push_unique_site(&mut sites, track_fn_site.clone());
            push_unique_site(&mut sites, dep_set_site.clone());
            if let Some(tm) = modules.get(fn_file_id) {
                push_unique_digest(&mut digests, &tm.path, &tm.digest);
                append_custom_primitive_blockers(tm, &mut blocking_reasons, &mut sites);
            }
            if dep_map != &dispatch.dep_map {
                push_unique_reason(
                    &mut blocking_reasons,
                    format!("read-trap dependency map `{}` differs from trigger dependency map `{}`", dep_map.name, dispatch.dep_map.name),
                );
            }
            fn_name.clone()
        }
        TrackTarget::Inline { dep_map, dep_set_site } => {
            push_unique_site(&mut sites, dep_set_site.clone());
            if dep_map != &dispatch.dep_map {
                push_unique_reason(
                    &mut blocking_reasons,
                    format!("read-trap dependency map `{}` differs from trigger dependency map `{}`", dep_map.name, dispatch.dep_map.name),
                );
            }
            "<inline>".to_string()
        }
        TrackTarget::Unresolved { callee_name, call_site } => {
            push_unique_site(&mut sites, call_site.clone());
            push_unique_reason(&mut blocking_reasons, format!("unresolved read-trap dependency registration `{callee_name}`"));
            callee_name.clone()
        }
    };

    if let Some(s) = trigger_fn_site {
        push_unique_site(&mut sites, s);
    }
    push_unique_site(&mut sites, dispatch.length_guard_site.clone());
    if let Some(ref s) = dispatch.compare_site {
        push_unique_site(&mut sites, s.clone());
    }
    for s in &dispatch.extra_sites {
        push_unique_site(&mut sites, s.clone());
    }
    for &fid in &dispatch.extra_files {
        if let Some(m) = modules.get(&fid) {
            push_unique_digest(&mut digests, &m.path, &m.digest);
            append_custom_primitive_blockers(m, &mut blocking_reasons, &mut sites);
        }
    }
    for r in &dispatch.blocking_reasons {
        push_unique_reason(&mut blocking_reasons, r.clone());
    }
    if let CoercionKind::Opaque { ref reason, .. } = dispatch.length_coercion {
        push_unique_reason(&mut blocking_reasons, reason.clone());
    }
    if let CoercionKind::Opaque { ref reason, .. } = dispatch.key_coercion {
        push_unique_reason(&mut blocking_reasons, reason.clone());
    }

    digests.sort_by(|a, b| a.0.cmp(&b.0));

    Some(InvalidationPipelineIr {
        handler_path: handler_mod.path.clone(),
        trigger_path: trigger_mod.path.clone(),
        getter_name: rt.getter_name.clone(),
        setter_name: wt.setter_name.clone(),
        track_name,
        trigger_name,
        dep_map_name: dispatch.dep_map.name.clone(),
        compare_op: dispatch.compare_op,
        key_coercion: dispatch.key_coercion.clone(),
        length_coercion: dispatch.length_coercion.clone(),
        blocking_reasons,
        sites,
        source_digests: digests,
    })
}

fn find_matching_read_trap<'a>(write_file_id: FileId, trigger_map: &MapIdentity, read_traps: &'a [ReadTrap]) -> Option<&'a ReadTrap> {
    if let Some(rt) = read_traps.iter().find(|rt| rt.file_id == write_file_id && read_trap_map(rt) == Some(trigger_map)) {
        return Some(rt);
    }
    if let Some(rt) = read_traps.iter().find(|rt| read_trap_map(rt) == Some(trigger_map)) {
        return Some(rt);
    }
    read_traps.iter().find(|rt| rt.file_id == write_file_id)
}

fn read_trap_map(rt: &ReadTrap) -> Option<&MapIdentity> {
    match &rt.track_target {
        TrackTarget::Resolved { dep_map, .. } | TrackTarget::Inline { dep_map, .. } => Some(dep_map),
        TrackTarget::Unresolved { .. } => None,
    }
}

fn append_custom_primitive_blockers(module: &ParsedModule<'_>, reasons: &mut Vec<String>, sites: &mut Vec<InvalidationSite>) {
    if let Some(first) = module.custom_primitive_sites.first() {
        push_unique_reason(
            reasons,
            format!("custom `Symbol.toPrimitive` / `valueOf` override in `{}` alters JS relational comparison semantics", module.path),
        );
        push_unique_site(sites, first.clone());
    }
}

// ---------------------------------------------------------------------------
// Custom `Symbol.toPrimitive` / `valueOf` Scanner
// ---------------------------------------------------------------------------

fn scan_custom_primitive_overrides(module: &ParsedModule<'_>, stmts: &[Statement<'_>], out: &mut Vec<InvalidationSite>) {
    for stmt in stmts {
        scan_primitive_stmt(module, stmt, out);
    }
}

fn scan_primitive_stmt(module: &ParsedModule<'_>, stmt: &Statement<'_>, out: &mut Vec<InvalidationSite>) {
    match stmt {
        Statement::ExpressionStatement(es) => scan_primitive_expr(module, &es.expression, out),
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(init) = &d.init {
                    scan_primitive_expr(module, init, out);
                }
            }
        }
        Statement::FunctionDeclaration(f) => {
            if let Some(b) = &f.body {
                scan_custom_primitive_overrides(module, &b.statements, out);
            }
        }
        Statement::ClassDeclaration(c) => scan_primitive_class(module, c, out),
        Statement::ExportDeclaration(e) => match &e.declaration {
            Declaration::FunctionDeclaration(f) => {
                if let Some(b) = &f.body {
                    scan_custom_primitive_overrides(module, &b.statements, out);
                }
            }
            Declaration::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let Some(init) = &d.init {
                        scan_primitive_expr(module, init, out);
                    }
                }
            }
            Declaration::ClassDeclaration(c) => scan_primitive_class(module, c, out),
            _ => {}
        },
        Statement::BlockStatement(b) => scan_custom_primitive_overrides(module, &b.body, out),
        Statement::IfStatement(i) => {
            scan_primitive_expr(module, &i.test, out);
            scan_primitive_stmt(module, &i.consequent, out);
            if let Some(alt) = &i.alternate {
                scan_primitive_stmt(module, alt, out);
            }
        }
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                scan_primitive_expr(module, arg, out);
            }
        }
        _ => {}
    }
}

fn scan_primitive_class(module: &ParsedModule<'_>, class: &Class<'_>, out: &mut Vec<InvalidationSite>) {
    for el in &class.body.body {
        match el {
            ClassElement::MethodDefinition(m) => {
                if is_primitive_override_key(&m.key) {
                    out.push(module.site(m.span, "custom primitive coercion override"));
                }
                if let Some(b) = &m.value.body {
                    scan_custom_primitive_overrides(module, &b.statements, out);
                }
            }
            ClassElement::PropertyDefinition(p) => {
                if is_primitive_override_key(&p.key) {
                    out.push(module.site(p.span, "custom primitive coercion override"));
                }
                if let Some(v) = &p.value {
                    scan_primitive_expr(module, v, out);
                }
            }
            _ => {}
        }
    }
}

fn scan_primitive_expr(module: &ParsedModule<'_>, expr: &Expression<'_>, out: &mut Vec<InvalidationSite>) {
    match strip_wrappers(expr) {
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                match prop {
                    ObjectPropertyKind::ObjectProperty(op) => {
                        if is_primitive_override_key(&op.key) {
                            out.push(module.site(op.span, "custom primitive coercion override"));
                        }
                        scan_primitive_expr(module, &op.value, out);
                    }
                    ObjectPropertyKind::MethodProperty(mp) => {
                        if is_primitive_override_key(&mp.key) {
                            out.push(module.site(mp.span, "custom primitive coercion override"));
                        }
                        if let Some(b) = &mp.value.body {
                            scan_custom_primitive_overrides(module, &b.statements, out);
                        }
                    }
                    ObjectPropertyKind::SpreadProperty(sp) => scan_primitive_expr(module, &sp.argument, out),
                }
            }
        }
        Expression::AssignmentExpression(a) => {
            match &a.left {
                AssignmentTarget::StaticMemberExpression(m) if m.property.name == "valueOf" => {
                    out.push(module.site(a.span, "custom `valueOf` assignment"));
                }
                AssignmentTarget::ComputedMemberExpression(m) if is_symbol_to_primitive_expr(&m.expression) => {
                    out.push(module.site(a.span, "custom `Symbol.toPrimitive` assignment"));
                }
                _ => {}
            }
            scan_primitive_expr(module, &a.right, out);
        }
        Expression::CallExpression(ce) => {
            if is_object_define_property(&ce.callee)
                && ce
                    .arguments
                    .get(1)
                    .and_then(Argument::as_expression)
                    .is_some_and(|e| is_symbol_to_primitive_expr(e) || string_literal_value(e) == Some("valueOf"))
            {
                out.push(module.site(ce.span, "custom primitive coercion via `Object.defineProperty`"));
            }
            for arg in &ce.arguments {
                if let Some(e) = arg.as_expression() {
                    scan_primitive_expr(module, e, out);
                }
            }
        }
        Expression::ArrowFunctionExpression(af) => match &af.body {
            ArrowFunctionBody::FunctionBody(b) => scan_custom_primitive_overrides(module, &b.statements, out),
            other => {
                if let Some(e) = other.as_expression() {
                    scan_primitive_expr(module, e, out);
                }
            }
        },
        Expression::FunctionExpression(fe) => {
            if let Some(b) = &fe.body {
                scan_custom_primitive_overrides(module, &b.statements, out);
            }
        }
        Expression::NewExpression(ne) => {
            for arg in &ne.arguments {
                if let Some(e) = arg.as_expression() {
                    scan_primitive_expr(module, e, out);
                }
            }
        }
        _ => {}
    }
}

fn is_primitive_override_key(key: &PropertyKey<'_>) -> bool {
    match key {
        PropertyKey::StaticIdentifier(id) => id.name == "valueOf",
        PropertyKey::StringLiteral(s) => s.value.as_str() == Some("valueOf"),
        _ => key.as_expression().is_some_and(is_symbol_to_primitive_expr),
    }
}

fn is_symbol_to_primitive_expr(expr: &Expression<'_>) -> bool {
    matches!(strip_wrappers(expr), Expression::StaticMemberExpression(m) if m.property.name == "toPrimitive" && is_ident_stripped(&m.object, "Symbol"))
}

fn is_object_define_property(expr: &Expression<'_>) -> bool {
    matches!(strip_wrappers(expr), Expression::StaticMemberExpression(m) if m.property.name == "defineProperty" && is_ident_stripped(&m.object, "Object"))
}

// ---------------------------------------------------------------------------
// Low-Level AST Pattern Helpers
// ---------------------------------------------------------------------------

fn find_reflect_get_span(stmts: &[Statement<'_>], target: &str, key: &str) -> Option<Span> {
    let mut calls = Vec::new();
    collect_calls_in_stmts(stmts, &mut calls);
    calls.into_iter().find_map(|c| {
        if is_reflect_call(c, "get")
            && c.arguments.first().and_then(Argument::as_expression).is_some_and(|e| is_ident_stripped(e, target))
            && c.arguments.get(1).and_then(Argument::as_expression).is_some_and(|e| is_ident_stripped(e, key))
        {
            Some(c.span)
        } else {
            None
        }
    })
}

fn find_reflect_set_span(stmts: &[Statement<'_>], target: &str, key: &str, value: &str) -> Option<Span> {
    let mut calls = Vec::new();
    collect_calls_in_stmts(stmts, &mut calls);
    calls.into_iter().find_map(|c| {
        if is_reflect_call(c, "set")
            && c.arguments.first().and_then(Argument::as_expression).is_some_and(|e| is_ident_stripped(e, target))
            && c.arguments.get(1).and_then(Argument::as_expression).is_some_and(|e| is_ident_stripped(e, key))
            && c.arguments.get(2).and_then(Argument::as_expression).is_some_and(|e| expr_mentions_ident(e, value))
        {
            Some(c.span)
        } else {
            None
        }
    })
}

fn find_indexed_read_span(stmts: &[Statement<'_>], target: &str, key: &str) -> Option<Span> {
    for stmt in stmts {
        if let Some(span) = find_indexed_read_in_stmt(stmt, target, key) {
            return Some(span);
        }
    }
    None
}

fn find_indexed_read_in_stmt(stmt: &Statement<'_>, target: &str, key: &str) -> Option<Span> {
    match stmt {
        Statement::ReturnStatement(r) => r.argument.as_ref().and_then(|e| find_indexed_read_in_expr(e, target, key)),
        Statement::VariableDeclaration(vd) => {
            vd.declarations.iter().find_map(|d| d.init.as_ref().and_then(|e| find_indexed_read_in_expr(e, target, key)))
        }
        Statement::BlockStatement(b) => find_indexed_read_span(&b.body, target, key),
        Statement::IfStatement(i) => find_indexed_read_in_stmt(&i.consequent, target, key)
            .or_else(|| i.alternate.as_ref().and_then(|a| find_indexed_read_in_stmt(a, target, key))),
        _ => None,
    }
}

fn find_indexed_read_in_expr(expr: &Expression<'_>, target: &str, key: &str) -> Option<Span> {
    match strip_wrappers(expr) {
        Expression::ComputedMemberExpression(m) if is_ident_stripped(&m.object, target) && is_ident_stripped(&m.expression, key) => {
            Some(m.span)
        }
        _ => None,
    }
}

fn find_indexed_write_span(stmts: &[Statement<'_>], target: &str, key: &str) -> Option<Span> {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                if let Expression::AssignmentExpression(a) = strip_wrappers(&es.expression)
                    && let AssignmentTarget::ComputedMemberExpression(m) = &a.left
                    && is_ident_stripped(&m.object, target)
                    && is_ident_stripped(&m.expression, key)
                {
                    return Some(a.span);
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(s) = find_indexed_write_span(&b.body, target, key) {
                    return Some(s);
                }
            }
            Statement::IfStatement(i) => {
                if let Some(s) = find_indexed_write_span(std::slice::from_ref(&i.consequent), target, key) {
                    return Some(s);
                }
                if let Some(alt) = &i.alternate
                    && let Some(s) = find_indexed_write_span(std::slice::from_ref(alt), target, key)
                {
                    return Some(s);
                }
            }
            _ => {}
        }
    }
    None
}

/// Detects a `set` trap that intercepts `key === 'length'` with custom non-`Reflect.set` array mutation
/// (such as `target.splice(...)`, manual `delete target[i]`, or `Object.defineProperty(target, 'length', ...)`).
fn find_custom_length_write_trap(stmts: &[Statement<'_>], target: &str, key: &str) -> Option<Span> {
    for stmt in stmts {
        if let Statement::IfStatement(ifs) = stmt
            && expr_checks_eq_string(&ifs.test, key, "length")
        {
            let body = stmt_as_slice(&ifs.consequent);
            let mut calls = Vec::new();
            collect_calls_in_stmts(body, &mut calls);
            let has_splice = calls.iter().any(|c| is_method_call_expr(&c.callee, target, "splice"));
            let has_define_prop = calls.iter().any(|c| is_object_define_property(&c.callee));
            let has_delete = stmts_have_delete_on(body, target);
            if has_splice || has_define_prop || has_delete {
                return Some(ifs.span);
            }
        }
    }
    None
}

fn stmts_have_delete_on(stmts: &[Statement<'_>], target: &str) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                if let Expression::UnaryExpression(u) = strip_wrappers(&es.expression)
                    && u.operator == UnaryOperator::Delete
                    && expr_mentions_ident(&u.argument, target)
                {
                    return true;
                }
            }
            Statement::ForStatement(f) => {
                if stmts_have_delete_on(std::slice::from_ref(&f.body), target) {
                    return true;
                }
            }
            Statement::WhileStatement(w) => {
                if stmts_have_delete_on(std::slice::from_ref(&w.body), target) {
                    return true;
                }
            }
            Statement::BlockStatement(b) => {
                if stmts_have_delete_on(&b.body, target) {
                    return true;
                }
            }
            Statement::IfStatement(i)
                if stmts_have_delete_on(std::slice::from_ref(&i.consequent), target)
                    || i.alternate.as_ref().is_some_and(|a| stmts_have_delete_on(std::slice::from_ref(a), target)) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

/// Finds `const/let depsMap = <mapVar>.get(targetParam)` in `stmts`, returning `(depsMapVar, mapVar, span)`.
fn find_deps_map_lookup(stmts: &[Statement<'_>], target_param: &str) -> Option<(String, String, Span)> {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    let BindingPattern::BindingIdentifier(id) = &decl.id else { continue };
                    let Some(init) = &decl.init else { continue };
                    if let Some(map_name) = match_map_get_call(init, target_param) {
                        return Some((id.name.to_string(), map_name, decl.span));
                    }
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(found) = find_deps_map_lookup(&b.body, target_param) {
                    return Some(found);
                }
            }
            Statement::IfStatement(i) => {
                if let Some(found) = find_deps_map_lookup(std::slice::from_ref(&i.consequent), target_param) {
                    return Some(found);
                }
                if let Some(alt) = &i.alternate
                    && let Some(found) = find_deps_map_lookup(std::slice::from_ref(alt), target_param)
                {
                    return Some(found);
                }
            }
            _ => {}
        }
    }
    None
}

fn match_map_get_call(expr: &Expression<'_>, target_param: &str) -> Option<String> {
    let Expression::CallExpression(ce) = strip_wrappers(expr) else { return None };
    let Expression::StaticMemberExpression(m) = strip_wrappers(&ce.callee) else { return None };
    if m.property.name != "get" {
        return None;
    }
    let first_arg = ce.arguments.first().and_then(Argument::as_expression)?;
    if !is_ident_stripped(first_arg, target_param) {
        return None;
    }
    match strip_wrappers(&m.object) {
        Expression::Identifier(id) => Some(id.name.to_string()),
        Expression::StaticMemberExpression(inner) => Some(inner.property.name.to_string()),
        _ => None,
    }
}

fn find_map_key_access(stmts: &[Statement<'_>], deps_var: &str, key_param: &str) -> Option<Span> {
    let mut calls = Vec::new();
    collect_calls_in_stmts(stmts, &mut calls);
    let set_span = calls.iter().find_map(|c| {
        (is_method_call_expr(&c.callee, deps_var, "set")
            && c.arguments.first().and_then(Argument::as_expression).is_some_and(|e| is_ident_stripped(e, key_param)))
        .then_some(c.span)
    });
    set_span.or_else(|| {
        calls.iter().find_map(|c| {
            (is_method_call_expr(&c.callee, deps_var, "get")
                && c.arguments.first().and_then(Argument::as_expression).is_some_and(|e| is_ident_stripped(e, key_param)))
            .then_some(c.span)
        })
    })
}

fn collect_calls_in_stmts<'a>(stmts: &'a [Statement<'a>], out: &mut Vec<&'a CallExpression<'a>>) {
    for stmt in stmts {
        collect_calls_in_stmt(stmt, out);
    }
}

fn collect_calls_in_stmt<'a>(stmt: &'a Statement<'a>, out: &mut Vec<&'a CallExpression<'a>>) {
    match stmt {
        Statement::ExpressionStatement(es) => collect_calls_in_expr(&es.expression, out),
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(init) = &d.init {
                    collect_calls_in_expr(init, out);
                }
            }
        }
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                collect_calls_in_expr(arg, out);
            }
        }
        Statement::BlockStatement(b) => collect_calls_in_stmts(&b.body, out),
        Statement::IfStatement(i) => {
            collect_calls_in_expr(&i.test, out);
            collect_calls_in_stmt(&i.consequent, out);
            if let Some(alt) = &i.alternate {
                collect_calls_in_stmt(alt, out);
            }
        }
        Statement::ForStatement(f) => collect_calls_in_stmt(&f.body, out),
        Statement::ForOfStatement(f) => {
            collect_calls_in_expr(&f.right, out);
            collect_calls_in_stmt(&f.body, out);
        }
        Statement::WhileStatement(w) => {
            collect_calls_in_expr(&w.test, out);
            collect_calls_in_stmt(&w.body, out);
        }
        Statement::SwitchStatement(s) => {
            collect_calls_in_expr(&s.discriminant, out);
            for case in &s.cases {
                collect_calls_in_stmts(&case.consequent, out);
            }
        }
        Statement::TryStatement(t) => {
            collect_calls_in_stmts(&t.block.body, out);
            if let Some(h) = &t.handler {
                collect_calls_in_stmts(&h.body.body, out);
            }
            if let Some(f) = &t.finalizer {
                collect_calls_in_stmts(&f.body, out);
            }
        }
        _ => {}
    }
}

fn collect_calls_in_expr<'a>(expr: &'a Expression<'a>, out: &mut Vec<&'a CallExpression<'a>>) {
    match expr {
        Expression::CallExpression(ce) => {
            out.push(ce);
            collect_calls_in_expr(&ce.callee, out);
            for arg in &ce.arguments {
                if let Some(e) = arg.as_expression() {
                    collect_calls_in_expr(e, out);
                }
            }
        }
        Expression::ChainExpression(ch) => {
            if let ChainElement::CallExpression(ce) = &ch.expression {
                out.push(ce);
                for arg in &ce.arguments {
                    if let Some(e) = arg.as_expression() {
                        collect_calls_in_expr(e, out);
                    }
                }
            }
        }
        Expression::ParenthesizedExpression(p) => collect_calls_in_expr(&p.expression, out),
        Expression::TSAsExpression(t) => collect_calls_in_expr(&t.expression, out),
        Expression::TSTypeAssertion(t) => collect_calls_in_expr(&t.expression, out),
        Expression::TSNonNullExpression(t) => collect_calls_in_expr(&t.expression, out),
        Expression::TSSatisfiesExpression(t) => collect_calls_in_expr(&t.expression, out),
        Expression::AssignmentExpression(a) => collect_calls_in_expr(&a.right, out),
        Expression::LogicalExpression(l) => {
            collect_calls_in_expr(&l.left, out);
            collect_calls_in_expr(&l.right, out);
        }
        Expression::BinaryExpression(b) => {
            collect_calls_in_expr(&b.left, out);
            collect_calls_in_expr(&b.right, out);
        }
        Expression::ConditionalExpression(c) => {
            collect_calls_in_expr(&c.test, out);
            collect_calls_in_expr(&c.consequent, out);
            collect_calls_in_expr(&c.alternate, out);
        }
        Expression::UnaryExpression(u) => collect_calls_in_expr(&u.argument, out),
        Expression::SequenceExpression(s) => {
            for e in &s.expressions {
                collect_calls_in_expr(e, out);
            }
        }
        Expression::ArrayExpression(a) => {
            for el in &a.elements {
                if let Some(e) = el.as_expression() {
                    collect_calls_in_expr(e, out);
                }
            }
        }
        Expression::StaticMemberExpression(m) => collect_calls_in_expr(&m.object, out),
        Expression::ComputedMemberExpression(m) => {
            collect_calls_in_expr(&m.object, out);
            collect_calls_in_expr(&m.expression, out);
        }
        _ => {}
    }
}

fn stmts_check_key_length(stmts: &[Statement<'_>], key_param: &str) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::IfStatement(i) => {
                if expr_checks_eq_string(&i.test, key_param, "length")
                    || stmts_check_key_length(std::slice::from_ref(&i.consequent), key_param)
                    || i.alternate.as_ref().is_some_and(|a| stmts_check_key_length(std::slice::from_ref(a), key_param))
                {
                    return true;
                }
            }
            Statement::BlockStatement(b) if stmts_check_key_length(&b.body, key_param) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn expr_checks_eq_string(expr: &Expression<'_>, ident: &str, literal: &str) -> bool {
    match strip_wrappers(expr) {
        Expression::LogicalExpression(l) if l.operator == LogicalOperator::And => {
            expr_checks_eq_string(&l.left, ident, literal) || expr_checks_eq_string(&l.right, ident, literal)
        }
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            (is_ident_stripped(&b.left, ident) && string_literal_value(&b.right) == Some(literal))
                || (is_ident_stripped(&b.right, ident) && string_literal_value(&b.left) == Some(literal))
        }
        _ => false,
    }
}

fn expr_mentions_ident(expr: &Expression<'_>, name: &str) -> bool {
    match strip_wrappers(expr) {
        Expression::Identifier(id) => id.name == name,
        Expression::CallExpression(ce) => ce.arguments.iter().any(|a| a.as_expression().is_some_and(|e| expr_mentions_ident(e, name))),
        Expression::UnaryExpression(u) => expr_mentions_ident(&u.argument, name),
        Expression::BinaryExpression(b) => expr_mentions_ident(&b.left, name) || expr_mentions_ident(&b.right, name),
        Expression::LogicalExpression(l) => expr_mentions_ident(&l.left, name) || expr_mentions_ident(&l.right, name),
        Expression::ConditionalExpression(c) => {
            expr_mentions_ident(&c.test, name) || expr_mentions_ident(&c.consequent, name) || expr_mentions_ident(&c.alternate, name)
        }
        Expression::StaticMemberExpression(m) => expr_mentions_ident(&m.object, name),
        Expression::ComputedMemberExpression(m) => expr_mentions_ident(&m.object, name) || expr_mentions_ident(&m.expression, name),
        _ => false,
    }
}

fn expr_mentions_any_key(expr: &Expression<'_>, env: &BTreeMap<String, CoercionKind>) -> bool {
    env.keys().any(|k| expr_mentions_ident(expr, k))
}

fn strip_wrappers<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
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

fn has_ts_assertion(expr: &Expression<'_>) -> bool {
    match expr {
        Expression::ParenthesizedExpression(p) => has_ts_assertion(&p.expression),
        Expression::TSAsExpression(_)
        | Expression::TSTypeAssertion(_)
        | Expression::TSNonNullExpression(_)
        | Expression::TSSatisfiesExpression(_) => true,
        _ => false,
    }
}

fn is_ident(expr: &Expression<'_>, name: &str) -> bool {
    matches!(expr, Expression::Identifier(id) if id.name == name)
}

fn is_ident_stripped(expr: &Expression<'_>, name: &str) -> bool {
    matches!(strip_wrappers(expr), Expression::Identifier(id) if id.name == name)
}

fn string_literal_value<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match strip_wrappers(expr) {
        Expression::StringLiteral(s) => s.value.as_str(),
        _ => None,
    }
}

fn is_numeric_literal(expr: &Expression<'_>, expected: f64) -> bool {
    matches!(strip_wrappers(expr), Expression::NumericLiteral(n) if (n.value - expected).abs() < f64::EPSILON)
}

fn is_reflect_call(call: &CallExpression<'_>, method: &str) -> bool {
    matches!(strip_wrappers(&call.callee), Expression::StaticMemberExpression(m) if m.property.name == method && is_ident_stripped(&m.object, "Reflect"))
}

fn is_method_call_on(expr: &Expression<'_>, obj: &str, method: &str) -> bool {
    matches!(strip_wrappers(expr), Expression::CallExpression(ce) if is_method_call_expr(&ce.callee, obj, method))
}

fn is_method_call_expr(callee: &Expression<'_>, obj: &str, method: &str) -> bool {
    matches!(strip_wrappers(callee), Expression::StaticMemberExpression(m) if m.property.name == method && is_ident_stripped(&m.object, obj))
}

fn is_builtin_non_track_call(call: &CallExpression<'_>) -> bool {
    match strip_wrappers(&call.callee) {
        Expression::StaticMemberExpression(m) => {
            is_ident_stripped(&m.object, "Object")
                || is_ident_stripped(&m.object, "Array")
                || is_ident_stripped(&m.object, "Reflect")
                || is_ident_stripped(&m.object, "console")
        }
        Expression::Identifier(id) => matches!(id.name.as_str(), "hasOwn" | "hasOwnProperty" | "isArray" | "isObject" | "isSymbol"),
        _ => false,
    }
}

fn is_known_global_helper(name: &str) -> bool {
    matches!(
        name,
        "hasOwn"
            | "hasOwnProperty"
            | "isArray"
            | "isObject"
            | "isSymbol"
            | "isIntegerKey"
            | "hasChanged"
            | "toRaw"
            | "warn"
            | "console.log"
    )
}

fn expr_callee_name(callee: &Expression<'_>) -> Option<String> {
    match strip_wrappers(callee) {
        Expression::Identifier(id) => Some(id.name.to_string()),
        Expression::StaticMemberExpression(m) => {
            let obj = expr_callee_name(&m.object)?;
            Some(format!("{obj}.{}", m.property.name))
        }
        _ => None,
    }
}

fn property_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.to_string()),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(str::to_string),
        _ => None,
    }
}

fn param_name(params: &FormalParameters<'_>, idx: usize) -> Option<String> {
    let item = params.items.get(idx)?;
    match &item.pattern {
        BindingPattern::BindingIdentifier(id) => Some(id.name.to_string()),
        BindingPattern::AssignmentPattern(ap) => match &ap.left {
            BindingPattern::BindingIdentifier(id) => Some(id.name.to_string()),
            _ => None,
        },
        _ => None,
    }
}

fn stmt_as_slice<'a>(stmt: &'a Statement<'a>) -> &'a [Statement<'a>] {
    match stmt {
        Statement::BlockStatement(b) => &b.body,
        other => std::slice::from_ref(other),
    }
}

fn is_pure_skip_consequent(stmt: &Statement<'_>) -> bool {
    let stmts = stmt_as_slice(stmt);
    stmts.len() == 1 && matches!(stmts[0], Statement::ReturnStatement(_) | Statement::ContinueStatement(_))
}

fn single_return_expr<'a>(stmts: &'a [Statement<'a>]) -> Option<&'a Expression<'a>> {
    let mut found = None;
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(_) => {}
            Statement::ReturnStatement(r) => {
                if found.is_some() {
                    return None;
                }
                found = r.argument.as_ref();
            }
            _ => return None,
        }
    }
    found
}

fn looks_like_handler_file(text: &str) -> bool {
    text.contains("Reflect.get") || text.contains("Reflect.set") || text.contains("new Proxy")
}

fn looks_like_trigger_file(text: &str) -> bool {
    (text.contains("'length'") || text.contains("\"length\""))
        && (text.contains(".forEach(") || text.contains(".entries(") || text.contains(".keys(") || text.contains(" of "))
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

fn push_unique_site(list: &mut Vec<InvalidationSite>, site: InvalidationSite) {
    if !list.iter().any(|s| s.path == site.path && s.line == site.line && s.column == site.column && s.label == site.label) {
        list.push(site);
    }
}

fn push_unique_reason(reasons: &mut Vec<String>, reason: String) {
    if !reasons.contains(&reason) {
        reasons.push(reason);
    }
}
