//! Front-end Oxc AST extractor for `--study subscribe-gap`
//! (Subscription-Gap Stale Snapshot Prover).
//!
//! Resolves across files (via imports, type-only imports, re-exports, and class
//! inheritance):
//! - an external-store adapter (`useSyncExternalStore` or generic subscribe +
//!   snapshot-getter pair) bound to a shared observer instance,
//! - the observer's cached-projection field vs direct store getter,
//! - the listener-collection attach path (`subscribe` -> `add` listener ->
//!   `onSubscribe` -> return unsubscribe disposer) and whether a dominating
//!   unconditional refresh closes the construct-to-subscribe gap, and
//! - the store write path mutating authoritative state before notifying
//!   registered observers.
//!
//! All Oxc AST inspection stays inside `src/front/`; `src/study/subscribe_gap.rs`
//! consumes only the parser-free IR defined below.

use crate::front::local::LineIndex;
use crate::model::{FileId, FileKind, Program, Resolution};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, ChainElement, Class, ClassElement,
    Declaration, ExportDefaultDeclarationKind, Expression, ForOfStatement, ForStatementLeft, FormalParameters, FunctionBody,
    ImportDeclarationSpecifier, LogicalOperator, MethodDefinitionKind, PropertyKey, Statement, TSType, TSTypeName, TSTypeQueryExprName,
    UnaryOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];
const MAX_CANDIDATE_FILES: usize = 96;
const MAX_RESOLVE_DEPTH: usize = 6;
const MAX_METHOD_DEPTH: usize = 4;

// ---------------------------------------------------------------------------
// Public Parser-Free IR (consumed by `src/study/subscribe_gap.rs`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SubscribeGapSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CachedProjectionIr {
    pub field_name: String,
    pub getter_name: String,
    pub getter_site: SubscribeGapSite,
    pub init_site: Option<SubscribeGapSite>,
    pub update_method: Option<String>,
    pub update_site: Option<SubscribeGapSite>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SnapshotSourceIr {
    /// Snapshot getter reads directly from authoritative store state on every call.
    DirectStoreRead { description: String, getter_site: SubscribeGapSite },
    /// Snapshot getter returns a cached projection field on the observer.
    CachedProjection(Box<CachedProjectionIr>),
    /// Projection depends on external/unmodeled state or getter cannot be resolved.
    Unmodeled { reason: String, site: Option<SubscribeGapSite> },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SubscribeRefreshIr {
    /// Dominating unconditional refresh of the cached projection in the subscribe callback
    /// before returning the disposer.
    DominatingCallbackRefresh { method_name: String, site: SubscribeGapSite },
    /// Synchronous unconditional refresh/replay of the cached projection on attach /
    /// first-listener (`subscribe`, `onSubscribe`, or `store.addObserver`).
    SynchronousAttachRefresh { mechanism: String, site: SubscribeGapSite },
    /// Observer attaches eagerly to the store in its constructor and updates on delivery.
    EagerConstructorAttach { site: SubscribeGapSite },
    /// Refresh call exists but is guarded by a condition that does NOT dominate the
    /// subscribe path (e.g., restoration flag or conditional fetch guard).
    GuardedRefresh { method_name: String, guard_excerpt: String, contradicts_subscribe: bool, site: SubscribeGapSite },
    /// No refresh occurs on subscribe/attach before returning the disposer.
    MissingRefresh,
    /// Not applicable (direct store read).
    NotNeeded,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SubscribeGapPipelineIr {
    pub adapter_path: String,
    pub adapter_fn: String,
    pub hook_name: String,
    pub observer_path: Option<String>,
    pub observer_name: String,
    pub subscribable_path: Option<String>,
    pub subscribable_name: Option<String>,
    pub subscribe_method: Option<String>,
    pub listener_field: Option<String>,
    pub store_path: Option<String>,
    pub store_name: Option<String>,
    pub store_write_method: Option<String>,
    pub store_state_field: Option<String>,
    pub snapshot_source: SnapshotSourceIr,
    pub subscribe_refresh: SubscribeRefreshIr,
    pub updates_on_delivery: bool,
    pub store_write_before_attach: bool,
    pub blocking_reasons: Vec<String>,
    pub sites: Vec<SubscribeGapSite>,
    pub source_digests: Vec<(String, String)>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SubscribeGapProgramIr {
    pub pipelines: Vec<SubscribeGapPipelineIr>,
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
    is_async: bool,
    span: Span,
}

#[derive(Clone)]
struct MethodView<'a> {
    file_id: FileId,
    name: String,
    params: &'a FormalParameters<'a>,
    body: &'a FunctionBody<'a>,
    is_async: bool,
    span: Span,
}

#[derive(Clone)]
struct PropView<'a> {
    type_name: Option<String>,
    init: Option<&'a Expression<'a>>,
    span: Span,
}

#[derive(Clone)]
struct ClassView<'a> {
    file_id: FileId,
    name: String,
    super_class: Option<(Option<String>, String)>,
    props: BTreeMap<String, PropView<'a>>,
    ctor: Option<MethodView<'a>>,
    methods: BTreeMap<String, MethodView<'a>>,
    getters: BTreeMap<String, MethodView<'a>>,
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
    classes: BTreeMap<String, ClassView<'a>>,
    exported_classes: BTreeMap<String, ClassView<'a>>,
    top_fns: BTreeMap<String, FnView<'a>>,
    exported_fns: BTreeMap<String, FnView<'a>>,
    top_consts: BTreeMap<String, &'a Expression<'a>>,
    exported_consts: BTreeMap<String, &'a Expression<'a>>,
    mutable_module_vars: BTreeSet<String>,
}

impl<'a> ParsedModule<'a> {
    fn site(&self, span: Span, label: impl Into<String>) -> SubscribeGapSite {
        let loc = self.lines.span(span.start, span.end);
        let raw = self.text.get(span.start as usize..span.end as usize).unwrap_or("");
        let excerpt = raw.lines().next().unwrap_or("").trim().chars().take(120).collect();
        SubscribeGapSite { path: self.path.clone(), line: loc.line, column: loc.column, label: label.into(), excerpt }
    }

    fn snippet(&self, span: Span) -> String {
        let raw = self.text.get(span.start as usize..span.end as usize).unwrap_or("");
        raw.lines().next().unwrap_or("").trim().chars().take(80).collect()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct GuardAtom {
    negated: bool,
    expr: String,
}

impl GuardAtom {
    fn negated(&self) -> Self {
        Self { negated: !self.negated, expr: self.expr.clone() }
    }

    fn display(&self) -> String {
        if self.negated { format!("!{}", self.expr) } else { self.expr.clone() }
    }
}

fn guard_covers(refresh_guard: &[GuardAtom], subscribe_guard: &[GuardAtom]) -> bool {
    refresh_guard.iter().all(|atom| subscribe_guard.contains(atom))
}

fn guard_contradicts(refresh_guard: &[GuardAtom], subscribe_guard: &[GuardAtom]) -> bool {
    refresh_guard.iter().any(|atom| subscribe_guard.contains(&atom.negated()))
}

fn format_guard(guard: &[GuardAtom]) -> String {
    if guard.is_empty() { "unconditional".to_string() } else { guard.iter().map(GuardAtom::display).collect::<Vec<_>>().join(" && ") }
}

// ---------------------------------------------------------------------------
// Public Entry Point
// ---------------------------------------------------------------------------

pub fn extract_program(program: &Program) -> SubscribeGapProgramIr {
    let mut path_to_id: BTreeMap<&str, FileId> = BTreeMap::new();
    let mut prod_files: Vec<FileId> = Vec::new();
    for (fid, file) in program.files.iter().enumerate() {
        path_to_id.insert(file.path.as_str(), fid);
        if file.kind == FileKind::Source && file.parsed && !is_non_prod_path(file.path.as_str()) {
            prod_files.push(fid);
        }
    }

    // 1. Cheap text prefilter for external-store adapter candidates.
    let mut seed_files: BTreeSet<FileId> = BTreeSet::new();
    for &fid in &prod_files {
        let Some(text) = program.snapshot.text(&program.files[fid].path) else {
            continue;
        };
        if looks_like_adapter_file(text) {
            seed_files.insert(fid);
        }
    }
    if seed_files.is_empty() {
        return SubscribeGapProgramIr::default();
    }

    // 2. Build reverse import adjacency so callers passing `Observer` into hooks are reachable too.
    let mut reverse_edges: BTreeMap<FileId, Vec<FileId>> = BTreeMap::new();
    for &fid in &prod_files {
        if let Some(resolutions) = program.resolutions.get(fid) {
            for res in resolutions {
                if let Resolution::File(p) = res
                    && let Some(&tid) = path_to_id.get(p.as_str())
                    && prod_files.contains(&tid)
                {
                    reverse_edges.entry(tid).or_default().push(fid);
                }
            }
        }
    }

    // 3. Expand transitively along imports (including type-only imports!) and package-tail fallbacks.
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
        // Include direct package-tail imports (including type-only `typeof QueryObserver` imports).
        for imp in &program.files[fid].imports {
            if imp.specifier.starts_with('.') || imp.specifier.starts_with('/') {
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
        if seed_files.contains(&fid)
            && let Some(callers) = reverse_edges.get(&fid)
        {
            for &caller in callers {
                if !files_to_parse.contains(&caller) {
                    queue.push(caller);
                }
            }
        }
    }

    // 4. Parse all selected files in one Oxc allocator so AST views share `'a`.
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
        let prog = allocator.alloc(parsed.program);
        let module = index_module(fid, path, text, &prog.body, program, &path_to_id, &files_to_parse);
        modules.insert(fid, module);
    }

    // 5. Discover caller-supplied class arguments for higher-order hooks (`useBaseQuery(opts, QueryObserver)`).
    let param_class_hints = collect_hook_param_class_hints(&modules);

    // 6. Inspect every function/method in every module for external-store adapter callsites.
    let mut pipelines = Vec::new();
    let mut seen_keys: BTreeSet<(String, String, u32, u32)> = BTreeSet::new();
    for (&fid, module) in &modules {
        extract_adapters_in_module(fid, module, &modules, &param_class_hints, &mut seen_keys, &mut pipelines);
    }

    pipelines.sort_by(|a, b| {
        a.adapter_path
            .cmp(&b.adapter_path)
            .then_with(|| a.adapter_fn.cmp(&b.adapter_fn))
            .then_with(|| a.observer_name.cmp(&b.observer_name))
    });
    SubscribeGapProgramIr { pipelines }
}

fn looks_like_adapter_file(text: &str) -> bool {
    if text.contains("useSyncExternalStore") {
        return true;
    }
    let has_ctor = text.contains("new ") || text.contains("create");
    let has_cb = text.contains("=>") || text.contains("function");
    let has_call = text.contains('(') && text.contains(',');
    has_ctor && has_cb && has_call
}

// ---------------------------------------------------------------------------
// Module Indexing
// ---------------------------------------------------------------------------

fn index_module<'a>(
    file_id: FileId,
    path: &str,
    text: &'a str,
    stmts: &'a [Statement<'a>],
    program: &Program,
    path_to_id: &BTreeMap<&str, FileId>,
    parsed_ids: &BTreeSet<FileId>,
) -> ParsedModule<'a> {
    let lines = LineIndex::new(text);
    let digest = digest_text(text);
    let mut imports = BTreeMap::new();
    let mut named_reexports = BTreeMap::new();
    let mut star_reexports = Vec::new();
    let mut classes = BTreeMap::new();
    let mut exported_classes = BTreeMap::new();
    let mut top_fns = BTreeMap::new();
    let mut exported_fns = BTreeMap::new();
    let mut top_consts = BTreeMap::new();
    let mut exported_consts = BTreeMap::new();
    let mut mutable_module_vars = BTreeSet::new();

    for stmt in stmts {
        match stmt {
            Statement::ImportDeclaration(imp) => {
                let Some(spec) = imp.source.value.as_str() else { continue };
                let target_fid = resolve_specifier(file_id, spec, program, path_to_id, parsed_ids);
                if let Some(specs) = &imp.specifiers {
                    for s in specs {
                        match s {
                            ImportDeclarationSpecifier::ImportSpecifier(named) => {
                                let local = named.local.name.to_string();
                                let imported = named.imported.name().to_string();
                                let entry = match target_fid {
                                    Some(tid) => ImportTarget::Resolved { file_id: tid, exported_name: imported },
                                    None => ImportTarget::Unresolved { specifier: spec.to_string(), imported_name: imported },
                                };
                                imports.insert(local, entry);
                            }
                            ImportDeclarationSpecifier::ImportDefaultSpecifier(def) => {
                                let local = def.local.name.to_string();
                                let entry = match target_fid {
                                    Some(tid) => ImportTarget::Resolved { file_id: tid, exported_name: "default".to_string() },
                                    None => ImportTarget::Unresolved { specifier: spec.to_string(), imported_name: "default".to_string() },
                                };
                                imports.insert(local, entry);
                            }
                            ImportDeclarationSpecifier::ImportNamespaceSpecifier(ns) => {
                                let local = ns.local.name.to_string();
                                let entry = match target_fid {
                                    Some(tid) => ImportTarget::Namespace { file_id: tid },
                                    None => ImportTarget::Unresolved { specifier: spec.to_string(), imported_name: "*".to_string() },
                                };
                                imports.insert(local, entry);
                            }
                        }
                    }
                }
            }
            Statement::ExportFromDeclaration(exp) => {
                let Some(spec) = exp.source.value.as_str() else { continue };
                let target_fid = resolve_specifier(file_id, spec, program, path_to_id, parsed_ids);
                for s in &exp.specifiers {
                    let exported = s.exported.name().to_string();
                    let local = s.local.name().to_string();
                    let entry = match target_fid {
                        Some(tid) => ImportTarget::Resolved { file_id: tid, exported_name: local },
                        None => ImportTarget::Unresolved { specifier: spec.to_string(), imported_name: local },
                    };
                    named_reexports.insert(exported, entry);
                }
            }
            Statement::ExportDeclaration(exp) => {
                index_declaration(
                    file_id,
                    &exp.declaration,
                    true,
                    &mut classes,
                    &mut exported_classes,
                    &mut top_fns,
                    &mut exported_fns,
                    &mut top_consts,
                    &mut exported_consts,
                    &mut mutable_module_vars,
                );
            }
            Statement::ExportNamedDeclaration(exp) => {
                for s in &exp.specifiers {
                    let exported = s.exported.name().to_string();
                    let local = s.local.name().to_string();
                    if let Some(c) = classes.get(&local).cloned() {
                        exported_classes.insert(exported.clone(), c);
                    }
                    if let Some(f) = top_fns.get(&local).cloned() {
                        exported_fns.insert(exported.clone(), f);
                    }
                    if let Some(&e) = top_consts.get(&local) {
                        exported_consts.insert(exported.clone(), e);
                    }
                    if let Some(imp) = imports.get(&local).cloned() {
                        named_reexports.insert(exported, imp);
                    }
                }
            }
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::ClassDeclaration(cls) => {
                    let name = cls.id.as_ref().map_or_else(|| "default".to_string(), |i| i.name.to_string());
                    let view = build_class_view(file_id, &name, cls);
                    classes.insert(name, view.clone());
                    exported_classes.insert("default".to_string(), view);
                }
                ExportDefaultDeclarationKind::FunctionDeclaration(func) => {
                    if let Some(body) = &func.body {
                        let name = func.id.as_ref().map_or_else(|| "default".to_string(), |i| i.name.to_string());
                        let view = FnView {
                            file_id,
                            name: name.clone(),
                            params: &func.params,
                            body: FnBodyRef::Block(body),
                            is_async: func.r#async,
                            span: func.span,
                        };
                        top_fns.insert(name, view.clone());
                        exported_fns.insert("default".to_string(), view);
                    }
                }
                _ => {
                    if let Some(expr) = exp.declaration.as_expression() {
                        exported_consts.insert("default".to_string(), expr);
                    }
                }
            },
            Statement::ExportAllDeclaration(exp) => {
                if let Some(spec) = exp.source.value.as_str()
                    && let Some(tid) = resolve_specifier(file_id, spec, program, path_to_id, parsed_ids)
                {
                    star_reexports.push(tid);
                }
            }
            _ => {
                if let Some(decl) = stmt.as_declaration() {
                    index_declaration(
                        file_id,
                        decl,
                        false,
                        &mut classes,
                        &mut exported_classes,
                        &mut top_fns,
                        &mut exported_fns,
                        &mut top_consts,
                        &mut exported_consts,
                        &mut mutable_module_vars,
                    );
                }
            }
        }
    }

    ParsedModule {
        file_id,
        path: path.to_string(),
        text,
        digest,
        lines,
        stmts,
        imports,
        named_reexports,
        star_reexports,
        classes,
        exported_classes,
        top_fns,
        exported_fns,
        top_consts,
        exported_consts,
        mutable_module_vars,
    }
}

#[allow(clippy::too_many_arguments)]
fn index_declaration<'a>(
    file_id: FileId,
    decl: &'a Declaration<'a>,
    exported: bool,
    classes: &mut BTreeMap<String, ClassView<'a>>,
    exported_classes: &mut BTreeMap<String, ClassView<'a>>,
    top_fns: &mut BTreeMap<String, FnView<'a>>,
    exported_fns: &mut BTreeMap<String, FnView<'a>>,
    top_consts: &mut BTreeMap<String, &'a Expression<'a>>,
    exported_consts: &mut BTreeMap<String, &'a Expression<'a>>,
    mutable_module_vars: &mut BTreeSet<String>,
) {
    match decl {
        Declaration::ClassDeclaration(cls) => {
            if let Some(id) = &cls.id {
                let name = id.name.to_string();
                let view = build_class_view(file_id, &name, cls);
                classes.insert(name.clone(), view.clone());
                if exported {
                    exported_classes.insert(name, view);
                }
            }
        }
        Declaration::FunctionDeclaration(func) => {
            if let (Some(id), Some(body)) = (&func.id, &func.body) {
                let name = id.name.to_string();
                let view = FnView {
                    file_id,
                    name: name.clone(),
                    params: &func.params,
                    body: FnBodyRef::Block(body),
                    is_async: func.r#async,
                    span: func.span,
                };
                top_fns.insert(name.clone(), view.clone());
                if exported {
                    exported_fns.insert(name, view);
                }
            }
        }
        Declaration::VariableDeclaration(var) => {
            let is_mutable = !var.kind.is_const();
            for d in &var.declarations {
                if let BindingPattern::BindingIdentifier(id) = &d.id {
                    let name = id.name.to_string();
                    if is_mutable {
                        mutable_module_vars.insert(name.clone());
                    }
                    if let Some(init) = &d.init {
                        let inner = unwrap_expr(init);
                        match inner {
                            Expression::ArrowFunctionExpression(arrow) => {
                                if let Some(body) = arrow_body_ref(&arrow.body) {
                                    let view = FnView {
                                        file_id,
                                        name: name.clone(),
                                        params: &arrow.params,
                                        body,
                                        is_async: arrow.r#async,
                                        span: arrow.span,
                                    };
                                    top_fns.insert(name.clone(), view.clone());
                                    if exported {
                                        exported_fns.insert(name.clone(), view);
                                    }
                                }
                            }
                            Expression::FunctionExpression(func) => {
                                if let Some(body) = &func.body {
                                    let view = FnView {
                                        file_id,
                                        name: name.clone(),
                                        params: &func.params,
                                        body: FnBodyRef::Block(body),
                                        is_async: func.r#async,
                                        span: func.span,
                                    };
                                    top_fns.insert(name.clone(), view.clone());
                                    if exported {
                                        exported_fns.insert(name.clone(), view);
                                    }
                                }
                            }
                            Expression::ClassExpression(cls) => {
                                let view = build_class_view(file_id, &name, cls);
                                classes.insert(name.clone(), view.clone());
                                if exported {
                                    exported_classes.insert(name.clone(), view);
                                }
                            }
                            _ => {
                                top_consts.insert(name.clone(), init);
                                if exported {
                                    exported_consts.insert(name, init);
                                }
                            }
                        }
                    }
                }
            }
        }
        _ => {}
    }
}

fn build_class_view<'a>(file_id: FileId, name: &str, cls: &'a Class<'a>) -> ClassView<'a> {
    let super_class = cls.heritage.as_ref().and_then(|h| match unwrap_expr(&h.expression) {
        Expression::Identifier(id) => Some((None, id.name.to_string())),
        Expression::StaticMemberExpression(m) => {
            if let Expression::Identifier(obj) = unwrap_expr(&m.object) {
                Some((Some(obj.name.to_string()), m.property.name.to_string()))
            } else {
                None
            }
        }
        _ => None,
    });

    let mut props = BTreeMap::new();
    let mut ctor = None;
    let mut methods = BTreeMap::new();
    let mut getters = BTreeMap::new();

    for el in &cls.body.body {
        match el {
            ClassElement::PropertyDefinition(p) => {
                if let Some(pname) = property_key_name(&p.key) {
                    let type_name = p.type_annotation.as_ref().and_then(|ann| extract_type_ref_name(&ann.type_annotation));
                    props.insert(pname, PropView { type_name, init: p.value.as_ref(), span: p.span });
                }
            }
            ClassElement::MethodDefinition(m) => {
                let Some(body) = &m.value.body else { continue };
                let Some(mname) = property_key_name(&m.key) else { continue };
                let view =
                    MethodView { file_id, name: mname.clone(), params: &m.value.params, body, is_async: m.value.r#async, span: m.span };
                match m.kind {
                    MethodDefinitionKind::Constructor => ctor = Some(view),
                    MethodDefinitionKind::Get => {
                        getters.insert(mname, view);
                    }
                    MethodDefinitionKind::Method => {
                        methods.insert(mname, view);
                    }
                    MethodDefinitionKind::Set => {}
                }
            }
            _ => {}
        }
    }

    ClassView { file_id, name: name.to_string(), super_class, props, ctor, methods, getters }
}

fn resolve_specifier(
    from_fid: FileId,
    spec: &str,
    program: &Program,
    path_to_id: &BTreeMap<&str, FileId>,
    parsed_ids: &BTreeSet<FileId>,
) -> Option<FileId> {
    if let (Some(imports), Some(resolutions)) = (program.files.get(from_fid).map(|f| &f.imports), program.resolutions.get(from_fid)) {
        for (imp, res) in imports.iter().zip(resolutions.iter()) {
            if imp.specifier == spec
                && let Resolution::File(p) = res
                && let Some(&tid) = path_to_id.get(p.as_str())
                && parsed_ids.contains(&tid)
            {
                return Some(tid);
            }
        }
    }
    if let Some(seg) = package_tail_segment(spec) {
        let mut matches: Vec<FileId> = parsed_ids
            .iter()
            .copied()
            .filter(|&fid| fid != from_fid && path_has_dir_segment(program.files[fid].path.as_str(), seg))
            .collect();
        matches.sort();
        if let Some(idx) = matches.iter().copied().find(|&fid| {
            let p = program.files[fid].path.as_str();
            p.ends_with("/index.ts") || p.ends_with("/index.tsx") || p.ends_with("/index.js")
        }) {
            return Some(idx);
        }
        if matches.len() == 1 {
            return Some(matches[0]);
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Cross-File Resolution Helpers
// ---------------------------------------------------------------------------

fn resolve_class<'a>(
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    file_id: FileId,
    ns: Option<&str>,
    name: &str,
    depth: usize,
) -> Option<(FileId, ClassView<'a>)> {
    if depth > MAX_RESOLVE_DEPTH {
        return None;
    }
    let m = modules.get(&file_id)?;
    if let Some(ns_name) = ns {
        if let Some(ImportTarget::Namespace { file_id: tid }) = m.imports.get(ns_name) {
            return resolve_exported_class(modules, *tid, name, depth + 1);
        }
        return None;
    }
    if let Some(cls) = m.classes.get(name) {
        return Some((file_id, cls.clone()));
    }
    if let Some(imp) = m.imports.get(name) {
        match imp {
            ImportTarget::Resolved { file_id: tid, exported_name } => {
                return resolve_exported_class(modules, *tid, exported_name, depth + 1);
            }
            ImportTarget::Namespace { .. } | ImportTarget::Unresolved { .. } => return None,
        }
    }
    None
}

fn resolve_exported_class<'a>(
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    file_id: FileId,
    exported_name: &str,
    depth: usize,
) -> Option<(FileId, ClassView<'a>)> {
    if depth > MAX_RESOLVE_DEPTH {
        return None;
    }
    let m = modules.get(&file_id)?;
    if let Some(cls) = m.exported_classes.get(exported_name) {
        return Some((file_id, cls.clone()));
    }
    if let Some(ImportTarget::Resolved { file_id: tid, exported_name: inner }) = m.named_reexports.get(exported_name) {
        return resolve_exported_class(modules, *tid, inner, depth + 1);
    }
    for &star_fid in &m.star_reexports {
        if let Some(found) = resolve_exported_class(modules, star_fid, exported_name, depth + 1) {
            return Some(found);
        }
    }
    None
}

fn resolve_superclass<'a>(modules: &BTreeMap<FileId, ParsedModule<'a>>, cls: &ClassView<'a>) -> Option<(FileId, ClassView<'a>)> {
    let (ns, name) = cls.super_class.as_ref()?;
    resolve_class(modules, cls.file_id, ns.as_deref(), name, 0)
}

fn class_hierarchy<'a>(modules: &BTreeMap<FileId, ParsedModule<'a>>, start: ClassView<'a>) -> Vec<ClassView<'a>> {
    let mut chain = Vec::new();
    let mut seen: BTreeSet<(FileId, String)> = BTreeSet::new();
    let mut cur = Some(start);
    while let Some(c) = cur {
        if chain.len() >= MAX_RESOLVE_DEPTH || !seen.insert((c.file_id, c.name.clone())) {
            break;
        }
        let next = resolve_superclass(modules, &c).map(|(_, sup)| sup);
        chain.push(c);
        cur = next;
    }
    chain
}

fn find_method_in_chain<'a>(chain: &[ClassView<'a>], name: &str) -> Option<(usize, MethodView<'a>)> {
    for (idx, cls) in chain.iter().enumerate() {
        if let Some(m) = cls.methods.get(name) {
            return Some((idx, m.clone()));
        }
    }
    None
}

fn find_getter_in_chain<'a>(chain: &[ClassView<'a>], name: &str) -> Option<(usize, MethodView<'a>)> {
    for (idx, cls) in chain.iter().enumerate() {
        if let Some(g) = cls.getters.get(name) {
            return Some((idx, g.clone()));
        }
    }
    None
}

fn resolve_fn<'a>(
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    file_id: FileId,
    ns: Option<&str>,
    name: &str,
    depth: usize,
) -> Option<FnView<'a>> {
    if depth > MAX_RESOLVE_DEPTH {
        return None;
    }
    let m = modules.get(&file_id)?;
    if let Some(ns_name) = ns {
        if let Some(ImportTarget::Namespace { file_id: tid }) = m.imports.get(ns_name) {
            return resolve_exported_fn(modules, *tid, name, depth + 1);
        }
        return None;
    }
    if let Some(f) = m.top_fns.get(name) {
        return Some(f.clone());
    }
    if let Some(ImportTarget::Resolved { file_id: tid, exported_name }) = m.imports.get(name) {
        return resolve_exported_fn(modules, *tid, exported_name, depth + 1);
    }
    None
}

fn resolve_exported_fn<'a>(
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    file_id: FileId,
    exported_name: &str,
    depth: usize,
) -> Option<FnView<'a>> {
    if depth > MAX_RESOLVE_DEPTH {
        return None;
    }
    let m = modules.get(&file_id)?;
    if let Some(f) = m.exported_fns.get(exported_name) {
        return Some(f.clone());
    }
    if let Some(ImportTarget::Resolved { file_id: tid, exported_name: inner }) = m.named_reexports.get(exported_name) {
        return resolve_exported_fn(modules, *tid, inner, depth + 1);
    }
    for &star_fid in &m.star_reexports {
        if let Some(found) = resolve_exported_fn(modules, star_fid, exported_name, depth + 1) {
            return Some(found);
        }
    }
    None
}

/// Scans callsites across modules to learn concrete class arguments passed into
/// higher-order hook parameters (e.g. `useBaseQuery(options, QueryObserver, client)`).
fn collect_hook_param_class_hints<'a>(modules: &BTreeMap<FileId, ParsedModule<'a>>) -> BTreeMap<(FileId, String, usize), (FileId, String)> {
    let mut hints = BTreeMap::new();
    for (&fid, module) in modules {
        let mut calls = Vec::new();
        collect_calls_in_stmts(module.stmts, &mut calls);
        for call in calls {
            let Some((ns, callee_name)) = callee_ident_or_member(&call.callee) else { continue };
            let Some(target_fn) = resolve_fn(modules, fid, ns.as_deref(), &callee_name, 0) else { continue };
            for (idx, arg) in call.arguments.iter().enumerate() {
                if let Some(expr) = arg.as_expression()
                    && let Expression::Identifier(id) = unwrap_expr(expr)
                    && let Some((cls_fid, cls)) = resolve_class(modules, fid, None, id.name.as_str(), 0)
                {
                    hints.entry((target_fn.file_id, target_fn.name.clone(), idx)).or_insert((cls_fid, cls.name));
                }
            }
        }
    }
    hints
}

// ---------------------------------------------------------------------------
// Local Binding Analysis Inside Adapter Functions
// ---------------------------------------------------------------------------

#[derive(Clone)]
enum ResolvedClassRef<'a> {
    Resolved(ClassView<'a>),
    Unresolved(String),
}

#[derive(Clone)]
struct LocalInstance<'a> {
    var_name: String,
    class_ref: ResolvedClassRef<'a>,
    construct_site: SubscribeGapSite,
    ctor_args: Vec<&'a Expression<'a>>,
}

#[derive(Clone)]
enum LocalCallback<'a> {
    Inline { body: FnBodyRef<'a>, is_async: bool, span: Span },
    BoundMethod { receiver: String, method: String, span: Span },
    FnRef(FnView<'a>),
}

struct FunctionScope<'a> {
    file_id: FileId,
    fn_name: String,
    instances: BTreeMap<String, LocalInstance<'a>>,
    callbacks: BTreeMap<String, LocalCallback<'a>>,
    param_typeof_classes: BTreeMap<String, (FileId, ClassView<'a>)>,
    param_type_classes: BTreeMap<String, (FileId, ClassView<'a>)>,
    pre_subscribe_calls: Vec<(String, String, SubscribeGapSite)>,
}

fn extract_adapters_in_module<'a>(
    file_id: FileId,
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    param_class_hints: &BTreeMap<(FileId, String, usize), (FileId, String)>,
    seen_keys: &mut BTreeSet<(String, String, u32, u32)>,
    out: &mut Vec<SubscribeGapPipelineIr>,
) {
    for f in module.top_fns.values() {
        let mut scope = build_function_scope(file_id, module, modules, &f.name, f.params, f.body, param_class_hints);
        scan_body_for_adapters(module, modules, f.body, &mut scope, seen_keys, out);
    }
    for cls in module.classes.values() {
        for m in cls.methods.values() {
            let fn_name = format!("{}.{}", cls.name, m.name);
            let body = FnBodyRef::Block(m.body);
            let mut scope = build_function_scope(file_id, module, modules, &fn_name, m.params, body, param_class_hints);
            scan_body_for_adapters(module, modules, body, &mut scope, seen_keys, out);
        }
    }
}

fn build_function_scope<'a>(
    file_id: FileId,
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    fn_name: &str,
    params: &'a FormalParameters<'a>,
    body: FnBodyRef<'a>,
    param_class_hints: &BTreeMap<(FileId, String, usize), (FileId, String)>,
) -> FunctionScope<'a> {
    let mut param_typeof_classes = BTreeMap::new();
    let mut param_type_classes = BTreeMap::new();

    for (idx, param) in params.items.iter().enumerate() {
        let Some(pname) = binding_ident(&param.pattern) else { continue };
        if let Some(ann) = &param.type_annotation {
            if let Some((ns, cname)) = extract_typeof_name(&ann.type_annotation)
                && let Some(resolved) = resolve_class(modules, file_id, ns.as_deref(), &cname, 0)
            {
                param_typeof_classes.insert(pname.clone(), resolved);
            } else if let Some(cname) = extract_type_ref_name(&ann.type_annotation)
                && let Some(resolved) = resolve_class(modules, file_id, None, &cname, 0)
            {
                param_type_classes.insert(pname.clone(), resolved);
            }
        }
        if !param_typeof_classes.contains_key(&pname)
            && let Some((cls_fid, cls_name)) = param_class_hints.get(&(file_id, fn_name.to_string(), idx))
            && let Some(cls) = modules.get(cls_fid).and_then(|m| m.classes.get(cls_name))
        {
            param_typeof_classes.insert(pname.clone(), (*cls_fid, cls.clone()));
        }
    }

    let mut scope = FunctionScope {
        file_id,
        fn_name: fn_name.to_string(),
        instances: BTreeMap::new(),
        callbacks: BTreeMap::new(),
        param_typeof_classes,
        param_type_classes,
        pre_subscribe_calls: Vec::new(),
    };

    if let FnBodyRef::Block(block) = body {
        collect_local_bindings_in_stmts(module, modules, &block.statements, &mut scope);
    }
    scope
}

fn collect_local_bindings_in_stmts<'a>(
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    stmts: &'a [Statement<'a>],
    scope: &mut FunctionScope<'a>,
) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(var) => {
                collect_local_bindings_in_var(module, modules, var, scope);
            }
            Statement::FunctionDeclaration(func) => {
                if let (Some(id), Some(body)) = (&func.id, &func.body) {
                    scope.callbacks.insert(
                        id.name.to_string(),
                        LocalCallback::Inline { body: FnBodyRef::Block(body), is_async: func.r#async, span: func.span },
                    );
                }
            }
            Statement::IfStatement(ifs) => {
                collect_ref_init_in_stmt(module, modules, &ifs.consequent, scope);
                if let Some(alt) = &ifs.alternate {
                    collect_ref_init_in_stmt(module, modules, alt, scope);
                }
            }
            Statement::ExpressionStatement(es) => {
                record_pre_subscribe_call(module, &es.expression, scope);
            }
            _ => {}
        }
    }
}

fn collect_ref_init_in_stmt<'a>(
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    stmt: &'a Statement<'a>,
    scope: &mut FunctionScope<'a>,
) {
    match stmt {
        Statement::BlockStatement(b) => {
            for s in &b.body {
                collect_ref_init_in_stmt(module, modules, s, scope);
            }
        }
        Statement::ExpressionStatement(es) => {
            if let Expression::AssignmentExpression(assign) = unwrap_expr(&es.expression)
                && let AssignmentTarget::StaticMemberExpression(m) = &assign.left
                && m.property.name == "current"
                && let Expression::Identifier(obj) = unwrap_expr(&m.object)
                && let Some(inst) = try_extract_new_instance(module, modules, &assign.right, &obj.name, scope)
            {
                scope.instances.insert(format!("{}.current", obj.name), inst.clone());
                scope.instances.insert(obj.name.to_string(), inst);
            }
        }
        _ => {}
    }
}

fn collect_local_bindings_in_var<'a>(
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    var: &'a VariableDeclaration<'a>,
    scope: &mut FunctionScope<'a>,
) {
    for d in &var.declarations {
        let Some(init) = &d.init else { continue };
        record_pre_subscribe_call(module, init, scope);
        let init_inner = unwrap_expr(init);
        match &d.id {
            BindingPattern::BindingIdentifier(id) => {
                let name = id.name.to_string();
                if let Some(inst) = try_extract_instance_expr(module, modules, init_inner, &name, scope) {
                    scope.instances.insert(name, inst);
                } else if let Some(cb) = try_extract_callback_expr(modules, init_inner, scope) {
                    scope.callbacks.insert(name, cb);
                }
            }
            BindingPattern::ArrayPattern(arr) => {
                // e.g. `const [observer] = React.useState(() => new Observer(...))`
                if let Some(first) = arr.elements.first().and_then(|e| e.as_binding_pattern())
                    && let Some(name) = binding_ident(first)
                    && let Some(inst) = try_extract_instance_expr(module, modules, init_inner, &name, scope)
                {
                    scope.instances.insert(name, inst);
                }
            }
            _ => {}
        }
    }
}

fn record_pre_subscribe_call<'a>(module: &ParsedModule<'a>, expr: &'a Expression<'a>, scope: &mut FunctionScope<'a>) {
    if let Expression::CallExpression(call) = unwrap_expr(expr)
        && let Some((recv, method)) = member_call_parts(&call.callee)
        && scope.instances.contains_key(&recv)
    {
        scope.pre_subscribe_calls.push((recv, method, module.site(call.span, "pre-subscribe setup")));
    }
}

fn try_extract_instance_expr<'a>(
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    expr: &'a Expression<'a>,
    var_name: &str,
    scope: &FunctionScope<'a>,
) -> Option<LocalInstance<'a>> {
    if let Some(inst) = try_extract_new_instance(module, modules, expr, var_name, scope) {
        return Some(inst);
    }
    if let Expression::CallExpression(call) = unwrap_expr(expr) {
        let callee_name = callee_leaf_name(&call.callee);
        if matches!(callee_name.as_deref(), Some("useState" | "useMemo" | "useRef"))
            && let Some(first_arg) = call.arguments.first().and_then(Argument::as_expression)
        {
            let inner = unwrap_expr(first_arg);
            if let Some(inst) = try_extract_new_instance(module, modules, inner, var_name, scope) {
                return Some(inst);
            }
            if let Some(ret_expr) = single_return_expr_of_fn_expr(inner)
                && let Some(inst) = try_extract_new_instance(module, modules, ret_expr, var_name, scope)
            {
                return Some(inst);
            }
        }
        // Factory function returning `new Obs(...)`.
        if let Some((ns, fname)) = callee_ident_or_member(&call.callee)
            && let Some(fn_view) = resolve_fn(modules, scope.file_id, ns.as_deref(), &fname, 0)
            && let Some(ret_expr) = single_return_expr_of_body(fn_view.body)
            && let Expression::NewExpression(ne) = unwrap_expr(ret_expr)
            && let Some((cns, cname)) = callee_ident_or_member(&ne.callee)
            && let Some((_, cls)) = resolve_class(modules, fn_view.file_id, cns.as_deref(), &cname, 0)
        {
            let ctor_args = call.arguments.iter().filter_map(Argument::as_expression).collect();
            return Some(LocalInstance {
                var_name: var_name.to_string(),
                class_ref: ResolvedClassRef::Resolved(cls),
                construct_site: module.site(call.span, "observer construction"),
                ctor_args,
            });
        }
    }
    None
}

fn try_extract_new_instance<'a>(
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    expr: &'a Expression<'a>,
    var_name: &str,
    scope: &FunctionScope<'a>,
) -> Option<LocalInstance<'a>> {
    let Expression::NewExpression(ne) = unwrap_expr(expr) else {
        return None;
    };
    let (ns, cname) = callee_ident_or_member(&ne.callee)?;
    let ctor_args: Vec<&'a Expression<'a>> = ne.arguments.iter().filter_map(Argument::as_expression).collect();
    let class_ref = if ns.is_none()
        && let Some((_, cls)) = scope.param_typeof_classes.get(&cname)
    {
        ResolvedClassRef::Resolved(cls.clone())
    } else if let Some((_, cls)) = resolve_class(modules, scope.file_id, ns.as_deref(), &cname, 0) {
        ResolvedClassRef::Resolved(cls)
    } else {
        ResolvedClassRef::Unresolved(cname)
    };
    Some(LocalInstance {
        var_name: var_name.to_string(),
        class_ref,
        construct_site: module.site(ne.span, "observer construction"),
        ctor_args,
    })
}

fn try_extract_callback_expr<'a>(
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    expr: &'a Expression<'a>,
    scope: &FunctionScope<'a>,
) -> Option<LocalCallback<'a>> {
    let inner = unwrap_expr(expr);
    match inner {
        Expression::ArrowFunctionExpression(arrow) => {
            arrow_body_ref(&arrow.body).map(|body| LocalCallback::Inline { body, is_async: arrow.r#async, span: arrow.span })
        }
        Expression::FunctionExpression(func) => {
            func.body.as_ref().map(|body| LocalCallback::Inline { body: FnBodyRef::Block(body), is_async: func.r#async, span: func.span })
        }
        Expression::CallExpression(call) => {
            if callee_leaf_name(&call.callee).as_deref() == Some("useCallback")
                && let Some(first) = call.arguments.first().and_then(Argument::as_expression)
            {
                return try_extract_callback_expr(modules, first, scope);
            }
            if let Some((recv_expr, method_name)) = static_member_parts(&call.callee)
                && method_name == "bind"
                && let Some((obj_name, prop_name)) = member_expr_ident_parts(recv_expr)
                && scope.instances.contains_key(&obj_name)
            {
                return Some(LocalCallback::BoundMethod { receiver: obj_name, method: prop_name, span: call.span });
            }
            None
        }
        Expression::StaticMemberExpression(m) => {
            let recv = expr_receiver_name(&m.object)?;
            if scope.instances.contains_key(&recv) {
                return Some(LocalCallback::BoundMethod { receiver: recv, method: m.property.name.to_string(), span: m.span });
            }
            None
        }
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            if let Some(cb) = scope.callbacks.get(name) {
                return Some(cb.clone());
            }
            if let Some(f) = resolve_fn(modules, scope.file_id, None, name, 0) {
                return Some(LocalCallback::FnRef(f));
            }
            None
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Scanning Adapter Callsites & Joining Across Files
// ---------------------------------------------------------------------------

fn scan_body_for_adapters<'a>(
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    body: FnBodyRef<'a>,
    scope: &mut FunctionScope<'a>,
    seen_keys: &mut BTreeSet<(String, String, u32, u32)>,
    out: &mut Vec<SubscribeGapPipelineIr>,
) {
    let mut calls = Vec::new();
    match body {
        FnBodyRef::Block(b) => collect_calls_in_stmts(&b.statements, &mut calls),
        FnBodyRef::Expr(e) => collect_calls_in_expr(e, &mut calls),
    }

    for call in calls {
        if call.arguments.len() < 2 {
            continue;
        }
        let Some(sub_arg) = call.arguments[0].as_expression() else { continue };
        let Some(get_arg) = call.arguments[1].as_expression() else { continue };
        let callee_leaf = callee_leaf_name(&call.callee).unwrap_or_default();
        let is_explicit_hook = matches!(callee_leaf.as_str(), "useSyncExternalStore" | "useSyncExternalStoreWithSelector");

        let sub_cb = try_extract_callback_expr(modules, sub_arg, scope);
        let get_cb = try_extract_callback_expr(modules, get_arg, scope);

        let sub_recv = sub_cb.as_ref().and_then(|cb| find_instance_receiver_in_cb(cb, scope));
        let get_recv = get_cb.as_ref().and_then(|cb| find_instance_receiver_in_cb(cb, scope));

        if !is_explicit_hook {
            // Skip React/framework memoization/lifecycle hooks (`useCallback(fn, deps)`, `useEffect(fn, deps)`, etc.)
            // and calls where either of the first two arguments is a literal, array, or object (not a callback).
            if matches!(
                callee_leaf.as_str(),
                "useCallback" | "useMemo" | "useEffect" | "useLayoutEffect" | "useInsertionEffect" | "useState" | "useRef" | "useReducer"
            ) {
                continue;
            }
            if !is_plausible_callback_arg(unwrap_expr(sub_arg)) || !is_plausible_callback_arg(unwrap_expr(get_arg)) {
                continue;
            }
            // Generic / renamed external-store adapter: require at least one callback to bind
            // a constructed observer/store whose class has a listener-set subscribe method.
            let candidate_recv = sub_recv.clone().or_else(|| get_recv.clone());
            let Some(ref recv_name) = candidate_recv else { continue };
            let Some(inst) = scope.instances.get(recv_name) else { continue };
            let ResolvedClassRef::Resolved(ref cls) = inst.class_ref else { continue };
            let chain = class_hierarchy(modules, cls.clone());
            if !class_has_listener_subscribe(&chain) {
                continue;
            }
        }

        let loc = module.lines.span(call.span.start, call.span.end);
        let dedup_key = (module.path.clone(), scope.fn_name.clone(), loc.line, loc.column);
        if !seen_keys.insert(dedup_key) {
            continue;
        }

        let hook_name = module.snippet(call.callee.span());
        let pipeline = analyze_adapter_call(
            module,
            modules,
            scope,
            call,
            &hook_name,
            is_explicit_hook && callee_leaf == "useSyncExternalStoreWithSelector",
            sub_arg,
            get_arg,
            sub_cb,
            get_cb,
            sub_recv.or(get_recv),
        );
        out.push(pipeline);
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_adapter_call<'a>(
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    scope: &FunctionScope<'a>,
    call: &'a CallExpression<'a>,
    hook_name: &str,
    has_selector_hook: bool,
    sub_arg: &'a Expression<'a>,
    get_arg: &'a Expression<'a>,
    sub_cb: Option<LocalCallback<'a>>,
    get_cb: Option<LocalCallback<'a>>,
    observer_var: Option<String>,
) -> SubscribeGapPipelineIr {
    let mut sites = vec![module.site(call.span, format!("external-store adapter `{hook_name}`"))];
    let mut digests = vec![(module.path.clone(), module.digest.clone())];
    let mut blocking_reasons = Vec::new();

    if has_selector_hook && call.arguments.len() >= 4 {
        push_unique_reason(&mut blocking_reasons, "external-store hook uses selector projection with unmodeled selector state".to_string());
    }

    if sub_cb.is_none() {
        let excerpt = module.snippet(sub_arg.span());
        push_unique_site(&mut sites, module.site(sub_arg.span(), "unresolved subscribe callback"));
        push_unique_reason(&mut blocking_reasons, format!("unresolved subscribe callback `{excerpt}`"));
    }
    if get_cb.is_none() {
        let excerpt = module.snippet(get_arg.span());
        push_unique_site(&mut sites, module.site(get_arg.span(), "unresolved snapshot getter callback"));
        push_unique_reason(&mut blocking_reasons, format!("unresolved snapshot getter callback `{excerpt}`"));
    }

    let instance = observer_var.as_deref().and_then(|name| scope.instances.get(name));
    let Some(inst) = instance else {
        let obs_name = observer_var.unwrap_or_else(|| "<unresolved>".to_string());
        if blocking_reasons.is_empty() {
            push_unique_reason(&mut blocking_reasons, format!("unproved observer construction / registration boundary for `{hook_name}`"));
        }
        return SubscribeGapPipelineIr {
            adapter_path: module.path.clone(),
            adapter_fn: scope.fn_name.clone(),
            hook_name: hook_name.to_string(),
            observer_path: None,
            observer_name: obs_name,
            subscribable_path: None,
            subscribable_name: None,
            subscribe_method: None,
            listener_field: None,
            store_path: None,
            store_name: None,
            store_write_method: None,
            store_state_field: None,
            snapshot_source: SnapshotSourceIr::Unmodeled {
                reason: blocking_reasons.first().cloned().unwrap_or_else(|| "unresolved observer".to_string()),
                site: Some(module.site(call.span, "adapter call")),
            },
            subscribe_refresh: SubscribeRefreshIr::MissingRefresh,
            updates_on_delivery: false,
            store_write_before_attach: false,
            blocking_reasons,
            sites,
            source_digests: digests,
        };
    };

    push_unique_site(&mut sites, inst.construct_site.clone());

    let obs_class = match &inst.class_ref {
        ResolvedClassRef::Resolved(cls) => cls.clone(),
        ResolvedClassRef::Unresolved(name) => {
            push_unique_reason(&mut blocking_reasons, format!("unresolved observer class `{name}`"));
            return SubscribeGapPipelineIr {
                adapter_path: module.path.clone(),
                adapter_fn: scope.fn_name.clone(),
                hook_name: hook_name.to_string(),
                observer_path: None,
                observer_name: name.clone(),
                subscribable_path: None,
                subscribable_name: None,
                subscribe_method: None,
                listener_field: None,
                store_path: None,
                store_name: None,
                store_write_method: None,
                store_state_field: None,
                snapshot_source: SnapshotSourceIr::Unmodeled {
                    reason: format!("unresolved observer class `{name}`"),
                    site: Some(inst.construct_site.clone()),
                },
                subscribe_refresh: SubscribeRefreshIr::MissingRefresh,
                updates_on_delivery: false,
                store_write_before_attach: false,
                blocking_reasons,
                sites,
                source_digests: digests,
            };
        }
    };

    let obs_chain = class_hierarchy(modules, obs_class.clone());
    for cls in &obs_chain {
        if let Some(m) = modules.get(&cls.file_id) {
            push_unique_digest(&mut digests, &m.path, &m.digest);
        }
    }
    let observer_path = modules.get(&obs_class.file_id).map(|m| m.path.clone());

    // 1. Analyze the snapshot getter (`get_cb`) on `obs_chain`.
    let mut final_snapshot_source = if let Some(ref gcb) = get_cb {
        analyze_snapshot_getter(module, modules, scope, inst, &obs_chain, gcb, &mut sites, &mut digests, &mut blocking_reasons)
    } else {
        SnapshotSourceIr::Unmodeled {
            reason: format!("unresolved snapshot getter callback `{}`", module.snippet(get_arg.span())),
            site: Some(module.site(get_arg.span(), "unresolved snapshot getter")),
        }
    };

    // 2. If `CachedProjection`, compute refresh methods, initial copy, and soundness checks.
    let mut refresh_methods: BTreeSet<String> = BTreeSet::new();
    if let SnapshotSourceIr::CachedProjection(ref mut proj) = final_snapshot_source {
        let analysis = analyze_cached_field_writers(
            modules,
            scope,
            inst,
            &obs_chain,
            &proj.field_name,
            &mut sites,
            &mut digests,
            &mut blocking_reasons,
        );
        refresh_methods = analysis.refresh_methods;
        proj.init_site = analysis.init_site;
        proj.update_method = analysis.primary_update_method;
        proj.update_site = analysis.primary_update_site;
    }

    // 3. Analyze subscribe callback (`sub_cb`) + `subscribe` method + `onSubscribe` hook.
    let is_direct_store = matches!(final_snapshot_source, SnapshotSourceIr::DirectStoreRead { .. });
    let sub_analysis = if let Some(ref scb) = sub_cb {
        analyze_subscribe_path(
            module,
            modules,
            inst,
            &obs_chain,
            scb,
            &refresh_methods,
            is_direct_store,
            &mut sites,
            &mut digests,
            &mut blocking_reasons,
        )
    } else {
        SubscribePathAnalysis::empty()
    };

    // 4. Resolve Store class, attach path, and store write path.
    let store_analysis = analyze_store_path(
        modules,
        scope,
        inst,
        &obs_chain,
        &sub_analysis,
        &refresh_methods,
        is_direct_store,
        &mut sites,
        &mut digests,
        &mut blocking_reasons,
    );

    // 5. Combine refresh semantics.
    let subscribe_refresh = if is_direct_store {
        SubscribeRefreshIr::NotNeeded
    } else if let Some(dom) = sub_analysis.dominating_refresh {
        dom
    } else if let Some(attach_ref) = sub_analysis.attach_refresh.or(store_analysis.attach_refresh) {
        attach_ref
    } else if let Some(eager_site) = store_analysis.eager_ctor_attach {
        SubscribeRefreshIr::EagerConstructorAttach { site: eager_site }
    } else if let Some(guarded) = sub_analysis.guarded_refresh {
        guarded
    } else {
        SubscribeRefreshIr::MissingRefresh
    };

    let updates_on_delivery = if is_direct_store { true } else { store_analysis.updates_on_delivery };
    let store_write_before_attach = if is_direct_store { true } else { store_analysis.store_write_before_attach };

    digests.sort_by(|a, b| a.0.cmp(&b.0));
    digests.dedup();

    SubscribeGapPipelineIr {
        adapter_path: module.path.clone(),
        adapter_fn: scope.fn_name.clone(),
        hook_name: hook_name.to_string(),
        observer_path,
        observer_name: obs_class.name,
        subscribable_path: sub_analysis.subscribable_path,
        subscribable_name: sub_analysis.subscribable_name,
        subscribe_method: sub_analysis.subscribe_method,
        listener_field: sub_analysis.listener_field,
        store_path: store_analysis.store_path,
        store_name: store_analysis.store_name,
        store_write_method: store_analysis.store_write_method,
        store_state_field: store_analysis.store_state_field,
        snapshot_source: final_snapshot_source,
        subscribe_refresh,
        updates_on_delivery,
        store_write_before_attach,
        blocking_reasons,
        sites,
        source_digests: digests,
    }
}

// ---------------------------------------------------------------------------
// Snapshot Getter Analysis
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn analyze_snapshot_getter<'a>(
    adapter_mod: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    scope: &FunctionScope<'a>,
    inst: &LocalInstance<'a>,
    obs_chain: &[ClassView<'a>],
    get_cb: &LocalCallback<'a>,
    sites: &mut Vec<SubscribeGapSite>,
    digests: &mut Vec<(String, String)>,
    blocking_reasons: &mut Vec<String>,
) -> SnapshotSourceIr {
    match get_cb {
        LocalCallback::BoundMethod { receiver, method, span } => {
            if receiver == &inst.var_name {
                return analyze_observer_getter_method(adapter_mod, modules, obs_chain, method, *span, sites, digests, blocking_reasons);
            }
            let site = adapter_mod.site(*span, "direct store getter");
            push_unique_site(sites, site.clone());
            SnapshotSourceIr::DirectStoreRead { description: format!("bound store getter `{receiver}.{method}`"), getter_site: site }
        }
        LocalCallback::Inline { body, span, is_async } => {
            if *is_async {
                let reason = "snapshot getter callback is async".to_string();
                push_unique_reason(blocking_reasons, reason.clone());
                return SnapshotSourceIr::Unmodeled { reason, site: Some(adapter_mod.site(*span, "async snapshot getter")) };
            }
            analyze_getter_body(adapter_mod, modules, scope, inst, obs_chain, *body, *span, sites, digests, blocking_reasons)
        }
        LocalCallback::FnRef(fn_view) => {
            let Some(fn_mod) = modules.get(&fn_view.file_id) else {
                let reason = format!("unresolved snapshot getter function `{}`", fn_view.name);
                push_unique_reason(blocking_reasons, reason.clone());
                return SnapshotSourceIr::Unmodeled { reason, site: None };
            };
            push_unique_digest(digests, &fn_mod.path, &fn_mod.digest);
            if fn_view.is_async {
                let reason = format!("snapshot getter `{}` is async", fn_view.name);
                push_unique_reason(blocking_reasons, reason.clone());
                return SnapshotSourceIr::Unmodeled { reason, site: Some(fn_mod.site(fn_view.span, "async snapshot getter")) };
            }
            analyze_getter_body(fn_mod, modules, scope, inst, obs_chain, fn_view.body, fn_view.span, sites, digests, blocking_reasons)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_getter_body<'a>(
    cb_mod: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    scope: &FunctionScope<'a>,
    inst: &LocalInstance<'a>,
    obs_chain: &[ClassView<'a>],
    body: FnBodyRef<'a>,
    span: Span,
    sites: &mut Vec<SubscribeGapSite>,
    digests: &mut Vec<(String, String)>,
    blocking_reasons: &mut Vec<String>,
) -> SnapshotSourceIr {
    let Some(ret_expr) = single_return_expr_of_body(body) else {
        let reason = "snapshot getter has complex control flow or missing return".to_string();
        push_unique_reason(blocking_reasons, reason.clone());
        return SnapshotSourceIr::Unmodeled { reason, site: Some(cb_mod.site(span, "snapshot getter")) };
    };
    if let Some(ext_reason) = check_expr_external_state(ret_expr, cb_mod, modules, &BTreeSet::new(), 0) {
        push_unique_reason(blocking_reasons, ext_reason.clone());
        return SnapshotSourceIr::Unmodeled { reason: ext_reason, site: Some(cb_mod.site(ret_expr.span(), "external state in getter")) };
    }
    let ret_inner = unwrap_expr(ret_expr);

    // Case 1: `observer.getCurrentResult()` or `store.getSnapshot()`
    if let Expression::CallExpression(call) = ret_inner
        && let Some((recv, method)) = member_call_parts(&call.callee)
    {
        if recv == inst.var_name {
            return analyze_observer_getter_method(cb_mod, modules, obs_chain, &method, call.span, sites, digests, blocking_reasons);
        }
        if is_store_arg_expr(&recv, inst, scope) {
            let site = cb_mod.site(call.span, "direct store snapshot getter");
            push_unique_site(sites, site.clone());
            return SnapshotSourceIr::DirectStoreRead { description: format!("direct store read `{recv}.{method}()`"), getter_site: site };
        }
    }

    // Case 2: Property read `observer.snapshot`, `observer.store.state`, `store.state.data`, or `observer.getCurrentQuery().state.data`
    if let Expression::StaticMemberExpression(m) = ret_inner {
        if let Some((base_recv, chain)) = member_chain_root(ret_inner) {
            if base_recv == inst.var_name {
                if chain.len() == 1 {
                    let field = &chain[0];
                    if find_getter_in_chain(obs_chain, field).is_some() {
                        return analyze_observer_getter_method(cb_mod, modules, obs_chain, field, m.span, sites, digests, blocking_reasons);
                    }
                    return classify_observer_field_read(cb_mod, modules, obs_chain, field, field, m.span, sites);
                }
                let site = cb_mod.site(m.span, "direct store snapshot getter");
                push_unique_site(sites, site.clone());
                return SnapshotSourceIr::DirectStoreRead {
                    description: format!("direct store property read `{}`", cb_mod.snippet(m.span)),
                    getter_site: site,
                };
            }
            if is_store_arg_expr(&base_recv, inst, scope) {
                let site = cb_mod.site(m.span, "direct store snapshot getter");
                push_unique_site(sites, site.clone());
                return SnapshotSourceIr::DirectStoreRead {
                    description: format!("direct store property read `{}`", cb_mod.snippet(m.span)),
                    getter_site: site,
                };
            }
        }
        if let Some((call_recv, call_method)) = root_method_call_of_member(ret_inner)
            && call_recv == inst.var_name
            && let Some((_, mview)) = find_method_in_chain(obs_chain, &call_method)
        {
            if method_returns_store_field(&mview, obs_chain) {
                let site = cb_mod.site(m.span, "direct store snapshot getter");
                push_unique_site(sites, site.clone());
                return SnapshotSourceIr::DirectStoreRead {
                    description: format!("direct store getter via `{call_recv}.{call_method}()`"),
                    getter_site: site,
                };
            }
            return analyze_observer_getter_method(cb_mod, modules, obs_chain, &call_method, m.span, sites, digests, blocking_reasons);
        }
    }

    let reason = format!("unresolved snapshot getter expression `{}`", cb_mod.snippet(ret_inner.span()));
    push_unique_reason(blocking_reasons, reason.clone());
    SnapshotSourceIr::Unmodeled { reason, site: Some(cb_mod.site(ret_inner.span(), "unmodeled snapshot getter")) }
}

#[allow(clippy::too_many_arguments)]
fn analyze_observer_getter_method<'a>(
    call_mod: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    obs_chain: &[ClassView<'a>],
    method_name: &str,
    call_span: Span,
    sites: &mut Vec<SubscribeGapSite>,
    digests: &mut Vec<(String, String)>,
    blocking_reasons: &mut Vec<String>,
) -> SnapshotSourceIr {
    let found = find_method_in_chain(obs_chain, method_name).or_else(|| find_getter_in_chain(obs_chain, method_name));
    let Some((_, mview)) = found else {
        let reason = format!("unresolved observer getter method `{method_name}`");
        push_unique_reason(blocking_reasons, reason.clone());
        return SnapshotSourceIr::Unmodeled { reason, site: Some(call_mod.site(call_span, "unresolved getter method")) };
    };
    let Some(m_mod) = modules.get(&mview.file_id) else {
        let reason = format!("missing module for getter `{method_name}`");
        push_unique_reason(blocking_reasons, reason.clone());
        return SnapshotSourceIr::Unmodeled { reason, site: None };
    };
    push_unique_digest(digests, &m_mod.path, &m_mod.digest);
    if mview.is_async {
        let reason = format!("snapshot getter `{method_name}` is async");
        push_unique_reason(blocking_reasons, reason.clone());
        return SnapshotSourceIr::Unmodeled { reason, site: Some(m_mod.site(mview.span, "async getter")) };
    }
    let Some(ret_expr) = single_return_expr_of_body(FnBodyRef::Block(mview.body)) else {
        let reason = format!("snapshot getter `{method_name}` has non-linear return paths");
        push_unique_reason(blocking_reasons, reason.clone());
        return SnapshotSourceIr::Unmodeled { reason, site: Some(m_mod.site(mview.span, "complex getter")) };
    };
    if let Some(ext_reason) = check_expr_external_state(ret_expr, m_mod, modules, &collect_class_method_names(obs_chain), 0) {
        push_unique_reason(blocking_reasons, ext_reason.clone());
        return SnapshotSourceIr::Unmodeled { reason: ext_reason, site: Some(m_mod.site(ret_expr.span(), "external state in getter")) };
    }

    let ret_inner = unwrap_expr(ret_expr);

    if let Some(field) = this_field_name(ret_inner) {
        return classify_observer_field_read(m_mod, modules, obs_chain, &field, method_name, mview.span, sites);
    }

    if is_direct_store_projection_expr(ret_inner, m_mod, modules, obs_chain, blocking_reasons) {
        let site = m_mod.site(mview.span, format!("direct store getter `{method_name}`"));
        push_unique_site(sites, site.clone());
        return SnapshotSourceIr::DirectStoreRead {
            description: format!("`{method_name}()` reads store directly without cached projection"),
            getter_site: site,
        };
    }

    if let Some((first_field, rest_len)) = this_field_chain(ret_inner)
        && rest_len > 0
    {
        if is_store_like_field(&first_field, obs_chain, modules) {
            let site = m_mod.site(mview.span, format!("direct store getter `{method_name}`"));
            push_unique_site(sites, site.clone());
            return SnapshotSourceIr::DirectStoreRead {
                description: format!("`{method_name}()` reads `this.{first_field}` directly"),
                getter_site: site,
            };
        }
        return classify_observer_field_read(m_mod, modules, obs_chain, &first_field, method_name, mview.span, sites);
    }

    let reason = format!("unmodeled snapshot getter `{method_name}` return `{}`", m_mod.snippet(ret_inner.span()));
    push_unique_reason(blocking_reasons, reason.clone());
    SnapshotSourceIr::Unmodeled { reason, site: Some(m_mod.site(mview.span, "unmodeled getter")) }
}

fn classify_observer_field_read<'a>(
    m_mod: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    obs_chain: &[ClassView<'a>],
    field_name: &str,
    getter_name: &str,
    span: Span,
    sites: &mut Vec<SubscribeGapSite>,
) -> SnapshotSourceIr {
    if is_single_class_direct_store(obs_chain, field_name, modules) {
        let site = m_mod.site(span, format!("direct store getter `{getter_name}`"));
        push_unique_site(sites, site.clone());
        return SnapshotSourceIr::DirectStoreRead {
            description: format!("`{getter_name}()` reads authoritative store field `this.{field_name}` directly"),
            getter_site: site,
        };
    }

    let site = m_mod.site(span, format!("cached snapshot getter `{getter_name}` -> `this.{field_name}`"));
    push_unique_site(sites, site.clone());
    SnapshotSourceIr::CachedProjection(Box::new(CachedProjectionIr {
        field_name: field_name.to_string(),
        getter_name: getter_name.to_string(),
        getter_site: site,
        init_site: None,
        update_method: None,
        update_site: None,
    }))
}

fn is_single_class_direct_store<'a>(obs_chain: &[ClassView<'a>], field_name: &str, modules: &BTreeMap<FileId, ParsedModule<'a>>) -> bool {
    if find_store_attach_in_chain(obs_chain, modules).is_some() {
        return false;
    }
    let listener_fields = find_listener_fields(obs_chain);
    if listener_fields.is_empty() {
        return false;
    }
    for cls in obs_chain {
        for m in cls.methods.values() {
            let writes_field = body_writes_this_field(m.body, field_name);
            let notifies_listeners = listener_fields.iter().any(|lf| body_iterates_this_field(m.body, lf));
            if writes_field && notifies_listeners {
                return true;
            }
        }
    }
    false
}

fn is_direct_store_projection_expr<'a>(
    expr: &'a Expression<'a>,
    m_mod: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    obs_chain: &[ClassView<'a>],
    blocking_reasons: &mut Vec<String>,
) -> bool {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && let Some(sf) = this_field_name(&m.object)
                && is_store_like_field(&sf, obs_chain, modules)
            {
                return true;
            }
            if let Some(callee_method) = this_method_call_name(call)
                && let Some((_, helper)) = find_method_in_chain(obs_chain, &callee_method)
                && let Some(hmod) = modules.get(&helper.file_id)
            {
                if let Some(ext) = check_body_external_state(helper.body, hmod, modules, &collect_class_method_names(obs_chain), 1) {
                    push_unique_reason(blocking_reasons, ext);
                    return false;
                }
                let reads_store_arg = call
                    .arguments
                    .iter()
                    .filter_map(Argument::as_expression)
                    .any(|a| this_field_name(a).is_some_and(|sf| is_store_like_field(&sf, obs_chain, modules)));
                if reads_store_arg || method_reads_any_store_field(helper.body, obs_chain, modules) {
                    return true;
                }
            }
            false
        }
        Expression::ObjectExpression(obj) => {
            let mut reads_store = false;
            for prop in &obj.properties {
                if let oxc_ast::ast::ObjectPropertyKind::ObjectProperty(p) = prop
                    && expr_reads_any_store_field(&p.value, obs_chain, modules)
                {
                    reads_store = true;
                }
            }
            if reads_store {
                if let Some(ext) = check_expr_external_state(expr, m_mod, modules, &collect_class_method_names(obs_chain), 0) {
                    push_unique_reason(blocking_reasons, ext);
                    return false;
                }
                return true;
            }
            false
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Cached Projection Field Writers, Constructor Init & Soundness Checks
// ---------------------------------------------------------------------------

struct CachedFieldAnalysis {
    refresh_methods: BTreeSet<String>,
    init_site: Option<SubscribeGapSite>,
    primary_update_method: Option<String>,
    primary_update_site: Option<SubscribeGapSite>,
}

#[allow(clippy::too_many_arguments)]
fn analyze_cached_field_writers<'a>(
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    scope: &FunctionScope<'a>,
    inst: &LocalInstance<'a>,
    obs_chain: &[ClassView<'a>],
    field_name: &str,
    sites: &mut Vec<SubscribeGapSite>,
    digests: &mut Vec<(String, String)>,
    blocking_reasons: &mut Vec<String>,
) -> CachedFieldAnalysis {
    let class_methods = collect_class_method_names(obs_chain);
    let mut direct_writers: BTreeMap<String, SubscribeGapSite> = BTreeMap::new();

    for cls in obs_chain {
        let Some(cmod) = modules.get(&cls.file_id) else { continue };
        for (mname, mview) in &cls.methods {
            let write_info = inspect_method_field_write(mview, field_name, cmod, modules, &class_methods);
            if write_info.async_write {
                push_unique_reason(
                    blocking_reasons,
                    format!("batched/async delivery updates cached projection `this.{field_name}` in `{}.{mname}`", cls.name),
                );
                push_unique_site(sites, cmod.site(mview.span, format!("async cached-field write `{mname}`")));
            }
            if let Some(ext_reason) = write_info.external_state_reason {
                push_unique_reason(blocking_reasons, ext_reason);
                push_unique_site(sites, cmod.site(mview.span, format!("external state in `{mname}`")));
            }
            if let Some(wspan) = write_info.sync_write_span {
                for callee_m in &write_info.helper_this_calls {
                    if let Some((_, hview)) = find_method_in_chain(obs_chain, callee_m)
                        && let Some(hmod) = modules.get(&hview.file_id)
                    {
                        push_unique_digest(digests, &hmod.path, &hmod.digest);
                        if hview.is_async {
                            push_unique_reason(blocking_reasons, format!("projection builder `{}.{callee_m}` is async", cls.name));
                        }
                        if let Some(ext) = check_body_external_state(hview.body, hmod, modules, &class_methods, 1) {
                            push_unique_reason(blocking_reasons, ext);
                            push_unique_site(sites, hmod.site(hview.span, format!("external state in `{callee_m}`")));
                        }
                    }
                }
                direct_writers.entry(mname.clone()).or_insert_with(|| cmod.site(wspan, format!("cached projection write `{mname}`")));
            }
        }
    }

    let mut refresh_methods: BTreeSet<String> = direct_writers.keys().cloned().collect();
    for _ in 0..MAX_METHOD_DEPTH {
        let mut added = false;
        for cls in obs_chain {
            let Some(cmod) = modules.get(&cls.file_id) else { continue };
            for (mname, mview) in &cls.methods {
                if refresh_methods.contains(mname) {
                    continue;
                }
                let call_check = method_calls_any_unconditionally(mview.body, &refresh_methods);
                if call_check.async_call {
                    push_unique_reason(
                        blocking_reasons,
                        format!("batched/async delivery defers cached projection refresh in `{}.{mname}`", cls.name),
                    );
                    push_unique_site(sites, cmod.site(mview.span, format!("async refresh wrapper `{mname}`")));
                } else if call_check.unconditional_sync_call {
                    refresh_methods.insert(mname.clone());
                    added = true;
                }
            }
        }
        if !added {
            break;
        }
    }

    let mut init_site = None;
    for cls in obs_chain {
        let Some(cmod) = modules.get(&cls.file_id) else { continue };
        if let Some(prop) = cls.props.get(field_name)
            && prop.init.is_some()
        {
            init_site = Some(cmod.site(prop.span, format!("initial projection field `this.{field_name}`")));
            break;
        }
        if let Some(ctor) = &cls.ctor {
            if let Some(wspan) = find_first_sync_field_write(ctor.body, field_name) {
                init_site = Some(cmod.site(wspan, "constructor initial projection copy"));
                break;
            }
            for (called, cspan) in collect_unconditional_this_calls(ctor.body) {
                if refresh_methods.contains(&called) {
                    init_site = Some(cmod.site(cspan, format!("constructor initial projection via `{called}()`")));
                    break;
                }
            }
            if init_site.is_some() {
                break;
            }
        }
    }
    if init_site.is_none() {
        for (recv, method, site) in &scope.pre_subscribe_calls {
            if recv == &inst.var_name && refresh_methods.contains(method) {
                init_site = Some(SubscribeGapSite { label: format!("pre-subscribe initial projection via `{method}()`"), ..site.clone() });
                break;
            }
        }
    }
    if let Some(ref isite) = init_site {
        push_unique_site(sites, isite.clone());
    }

    let (primary_update_method, primary_update_site) = direct_writers.into_iter().next().map_or((None, None), |(m, s)| {
        push_unique_site(sites, s.clone());
        (Some(m), Some(s))
    });

    CachedFieldAnalysis { refresh_methods, init_site, primary_update_method, primary_update_site }
}

struct FieldWriteInfo {
    sync_write_span: Option<Span>,
    async_write: bool,
    external_state_reason: Option<String>,
    helper_this_calls: BTreeSet<String>,
}

fn inspect_method_field_write<'a>(
    mview: &MethodView<'a>,
    field_name: &str,
    cmod: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    class_methods: &BTreeSet<String>,
) -> FieldWriteInfo {
    let mut info =
        FieldWriteInfo { sync_write_span: None, async_write: false, external_state_reason: None, helper_this_calls: BTreeSet::new() };
    let mut saw_await = false;
    walk_stmts_for_field_write(
        &mview.body.statements,
        field_name,
        false,
        mview.is_async,
        &mut saw_await,
        cmod,
        modules,
        class_methods,
        &mut info,
    );
    info
}

#[allow(clippy::too_many_arguments)]
fn walk_stmts_for_field_write<'a>(
    stmts: &'a [Statement<'a>],
    field_name: &str,
    in_async_cb: bool,
    in_async_fn: bool,
    saw_await: &mut bool,
    cmod: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    class_methods: &BTreeSet<String>,
    info: &mut FieldWriteInfo,
) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                walk_expr_for_field_write(
                    &es.expression,
                    field_name,
                    in_async_cb,
                    in_async_fn,
                    saw_await,
                    cmod,
                    modules,
                    class_methods,
                    info,
                );
            }
            Statement::VariableDeclaration(var) => {
                for d in &var.declarations {
                    if let Some(init) = &d.init {
                        walk_expr_for_field_write(
                            init,
                            field_name,
                            in_async_cb,
                            in_async_fn,
                            saw_await,
                            cmod,
                            modules,
                            class_methods,
                            info,
                        );
                        if info.external_state_reason.is_none()
                            && let Some(ext) = check_expr_external_state(init, cmod, modules, class_methods, 0)
                        {
                            info.external_state_reason = Some(ext);
                        }
                        collect_this_method_calls_in_expr(init, &mut info.helper_this_calls);
                    }
                }
            }
            Statement::BlockStatement(b) => {
                walk_stmts_for_field_write(&b.body, field_name, in_async_cb, in_async_fn, saw_await, cmod, modules, class_methods, info);
            }
            Statement::IfStatement(ifs) => {
                walk_expr_for_field_write(&ifs.test, field_name, in_async_cb, in_async_fn, saw_await, cmod, modules, class_methods, info);
                walk_stmts_for_field_write(
                    std::slice::from_ref(&ifs.consequent),
                    field_name,
                    in_async_cb,
                    in_async_fn,
                    saw_await,
                    cmod,
                    modules,
                    class_methods,
                    info,
                );
                if let Some(alt) = &ifs.alternate {
                    walk_stmts_for_field_write(
                        std::slice::from_ref(alt),
                        field_name,
                        in_async_cb,
                        in_async_fn,
                        saw_await,
                        cmod,
                        modules,
                        class_methods,
                        info,
                    );
                }
            }
            Statement::TryStatement(ts) => {
                walk_stmts_for_field_write(
                    &ts.block.body,
                    field_name,
                    in_async_cb,
                    in_async_fn,
                    saw_await,
                    cmod,
                    modules,
                    class_methods,
                    info,
                );
                if let Some(h) = &ts.handler {
                    walk_stmts_for_field_write(
                        &h.body.body,
                        field_name,
                        in_async_cb,
                        in_async_fn,
                        saw_await,
                        cmod,
                        modules,
                        class_methods,
                        info,
                    );
                }
                if let Some(f) = &ts.finalizer {
                    walk_stmts_for_field_write(
                        &f.body,
                        field_name,
                        in_async_cb,
                        in_async_fn,
                        saw_await,
                        cmod,
                        modules,
                        class_methods,
                        info,
                    );
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    walk_expr_for_field_write(arg, field_name, in_async_cb, in_async_fn, saw_await, cmod, modules, class_methods, info);
                }
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn walk_expr_for_field_write<'a>(
    expr: &'a Expression<'a>,
    field_name: &str,
    in_async_cb: bool,
    in_async_fn: bool,
    saw_await: &mut bool,
    cmod: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    class_methods: &BTreeSet<String>,
    info: &mut FieldWriteInfo,
) {
    match unwrap_expr(expr) {
        Expression::AwaitExpression(aw) => {
            *saw_await = true;
            walk_expr_for_field_write(&aw.argument, field_name, in_async_cb, in_async_fn, saw_await, cmod, modules, class_methods, info);
        }
        Expression::AssignmentExpression(assign) => {
            if assignment_target_this_field(&assign.left).as_deref() == Some(field_name) {
                if in_async_cb || (in_async_fn && *saw_await) {
                    info.async_write = true;
                } else {
                    info.sync_write_span.get_or_insert(assign.span);
                }
                if info.external_state_reason.is_none()
                    && let Some(ext) = check_expr_external_state(&assign.right, cmod, modules, class_methods, 0)
                {
                    info.external_state_reason = Some(ext);
                }
                collect_this_method_calls_in_expr(&assign.right, &mut info.helper_this_calls);
            }
            walk_expr_for_field_write(&assign.right, field_name, in_async_cb, in_async_fn, saw_await, cmod, modules, class_methods, info);
        }
        Expression::CallExpression(call) => {
            let is_deferred = is_async_scheduler_call(call, cmod, modules);
            for arg in &call.arguments {
                if let Some(a) = arg.as_expression() {
                    match unwrap_expr(a) {
                        Expression::ArrowFunctionExpression(arrow) => {
                            let mut sub_await = false;
                            match arrow_body_ref(&arrow.body) {
                                Some(FnBodyRef::Block(b)) => walk_stmts_for_field_write(
                                    &b.statements,
                                    field_name,
                                    in_async_cb || is_deferred,
                                    arrow.r#async,
                                    &mut sub_await,
                                    cmod,
                                    modules,
                                    class_methods,
                                    info,
                                ),
                                Some(FnBodyRef::Expr(e)) => walk_expr_for_field_write(
                                    e,
                                    field_name,
                                    in_async_cb || is_deferred,
                                    arrow.r#async,
                                    &mut sub_await,
                                    cmod,
                                    modules,
                                    class_methods,
                                    info,
                                ),
                                None => {}
                            }
                        }
                        Expression::FunctionExpression(f) => {
                            if let Some(body) = &f.body {
                                let mut sub_await = false;
                                walk_stmts_for_field_write(
                                    &body.statements,
                                    field_name,
                                    in_async_cb || is_deferred,
                                    f.r#async,
                                    &mut sub_await,
                                    cmod,
                                    modules,
                                    class_methods,
                                    info,
                                );
                            }
                        }
                        _ => walk_expr_for_field_write(
                            a,
                            field_name,
                            in_async_cb,
                            in_async_fn,
                            saw_await,
                            cmod,
                            modules,
                            class_methods,
                            info,
                        ),
                    }
                }
            }
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Subscribe Callback & Listener-Set Attach Analysis
// ---------------------------------------------------------------------------

struct SubscribePathAnalysis {
    subscribable_path: Option<String>,
    subscribable_name: Option<String>,
    subscribe_method: Option<String>,
    listener_field: Option<String>,
    dominating_refresh: Option<SubscribeRefreshIr>,
    guarded_refresh: Option<SubscribeRefreshIr>,
    attach_refresh: Option<SubscribeRefreshIr>,
    store_attach_field: Option<String>,
    store_attach_method: Option<String>,
}

impl SubscribePathAnalysis {
    fn empty() -> Self {
        Self {
            subscribable_path: None,
            subscribable_name: None,
            subscribe_method: None,
            listener_field: None,
            dominating_refresh: None,
            guarded_refresh: None,
            attach_refresh: None,
            store_attach_field: None,
            store_attach_method: None,
        }
    }
}

#[derive(Clone)]
struct GuardedCall {
    method: String,
    guard: Vec<GuardAtom>,
    site: SubscribeGapSite,
    deferred_async: bool,
}

#[allow(clippy::too_many_arguments)]
fn analyze_subscribe_path<'a>(
    adapter_mod: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    inst: &LocalInstance<'a>,
    obs_chain: &[ClassView<'a>],
    sub_cb: &LocalCallback<'a>,
    refresh_methods: &BTreeSet<String>,
    is_direct_store: bool,
    sites: &mut Vec<SubscribeGapSite>,
    digests: &mut Vec<(String, String)>,
    blocking_reasons: &mut Vec<String>,
) -> SubscribePathAnalysis {
    let mut result = SubscribePathAnalysis::empty();

    let (sub_calls, refresh_calls, unresolved_obs_calls, returns_disposer) = match sub_cb {
        LocalCallback::BoundMethod { receiver, method, span } => {
            if receiver != &inst.var_name {
                push_unique_reason(
                    blocking_reasons,
                    format!("subscribe callback binds `{receiver}.{method}` instead of `{}`", inst.var_name),
                );
                return result;
            }
            let site = adapter_mod.site(*span, format!("bound subscribe `{receiver}.{method}`"));
            let sc = vec![GuardedCall { method: method.clone(), guard: Vec::new(), site, deferred_async: false }];
            (sc, Vec::new(), Vec::new(), true)
        }
        LocalCallback::Inline { body, is_async, span } => {
            if *is_async {
                push_unique_reason(blocking_reasons, "subscribe callback is async".to_string());
                push_unique_site(sites, adapter_mod.site(*span, "async subscribe callback"));
                return result;
            }
            let trace = trace_subscribe_callback(adapter_mod, modules, &inst.var_name, obs_chain, refresh_methods, *body);
            (trace.sub_calls, trace.refresh_calls, trace.unresolved_obs_calls, trace.returns_disposer)
        }
        LocalCallback::FnRef(fn_view) => {
            let Some(fmod) = modules.get(&fn_view.file_id) else {
                push_unique_reason(blocking_reasons, format!("unresolved subscribe callback `{}`", fn_view.name));
                return result;
            };
            push_unique_digest(digests, &fmod.path, &fmod.digest);
            if fn_view.is_async {
                push_unique_reason(blocking_reasons, format!("subscribe callback `{}` is async", fn_view.name));
                return result;
            }
            let trace = trace_subscribe_callback(fmod, modules, &inst.var_name, obs_chain, refresh_methods, fn_view.body);
            (trace.sub_calls, trace.refresh_calls, trace.unresolved_obs_calls, trace.returns_disposer)
        }
    };

    for (excerpt, site) in unresolved_obs_calls {
        push_unique_site(sites, site);
        push_unique_reason(blocking_reasons, format!("unresolved callback `{excerpt}` on observer in subscribe path"));
    }

    let mut matched_sub: Option<(GuardedCall, usize, MethodView<'a>, String)> = None;
    for sc in &sub_calls {
        if let Some((chain_idx, mview)) = find_method_in_chain(obs_chain, &sc.method)
            && let Some(lfield) = inspect_subscribe_method(&mview)
        {
            matched_sub = Some((sc.clone(), chain_idx, mview, lfield));
            break;
        }
    }

    let Some((sub_call, chain_idx, sub_mview, listener_field)) = matched_sub else {
        if blocking_reasons.is_empty() {
            push_unique_reason(
                blocking_reasons,
                format!("unproved registration boundary: no listener-set subscribe method returning a disposer on `{}`", obs_chain[0].name),
            );
        }
        return result;
    };

    if !returns_disposer {
        push_unique_reason(blocking_reasons, "subscribe callback does not return the unsubscribe disposer".to_string());
    }
    if sub_call.deferred_async {
        push_unique_reason(blocking_reasons, "subscribe registration is deferred asynchronously".to_string());
    }

    push_unique_site(sites, sub_call.site.clone());
    let owner_cls = &obs_chain[chain_idx];
    if let Some(sub_mod) = modules.get(&owner_cls.file_id) {
        push_unique_digest(digests, &sub_mod.path, &sub_mod.digest);
        push_unique_site(sites, sub_mod.site(sub_mview.span, format!("listener attach `{}.{}`", owner_cls.name, sub_mview.name)));
        result.subscribable_path = Some(sub_mod.path.clone());
    }
    result.subscribable_name = Some(owner_cls.name.clone());
    result.subscribe_method = Some(sub_mview.name.clone());
    result.listener_field = Some(listener_field.clone());

    if !is_direct_store {
        for rc in &refresh_calls {
            if rc.deferred_async {
                push_unique_site(sites, rc.site.clone());
                push_unique_reason(blocking_reasons, format!("batched/async delivery defers subscribe refresh `{}`", rc.method));
                continue;
            }
            if guard_covers(&rc.guard, &sub_call.guard) {
                push_unique_site(sites, rc.site.clone());
                result.dominating_refresh =
                    Some(SubscribeRefreshIr::DominatingCallbackRefresh { method_name: rc.method.clone(), site: rc.site.clone() });
                break;
            } else if result.guarded_refresh.is_none() {
                push_unique_site(sites, rc.site.clone());
                result.guarded_refresh = Some(SubscribeRefreshIr::GuardedRefresh {
                    method_name: rc.method.clone(),
                    guard_excerpt: format_guard(&rc.guard),
                    contradicts_subscribe: guard_contradicts(&rc.guard, &sub_call.guard),
                    site: rc.site.clone(),
                });
            }
        }
    }

    // Inspect `subscribe` and virtually-dispatched `onSubscribe` hook on `obs_chain[0]`.
    let hook_names = collect_unconditional_this_calls(sub_mview.body);
    let mut attach_methods: Vec<MethodView<'a>> = vec![sub_mview.clone()];
    for (hname, _) in hook_names {
        if let Some((_, hview)) = find_method_in_chain(obs_chain, &hname) {
            attach_methods.push(hview);
        }
    }

    for am in &attach_methods {
        let Some(amod) = modules.get(&am.file_id) else { continue };
        push_unique_digest(digests, &amod.path, &amod.digest);
        let attach_info = inspect_attach_method(am, &listener_field, refresh_methods, amod, modules);
        if attach_info.async_refresh {
            push_unique_reason(blocking_reasons, format!("batched/async delivery defers attach refresh in `{}`", am.name));
        }
        if result.attach_refresh.is_none()
            && let Some((rmethod, rspan)) = attach_info.unconditional_refresh
        {
            let site = amod.site(rspan, format!("synchronous attach refresh `{rmethod}()` in `{}`", am.name));
            push_unique_site(sites, site.clone());
            result.attach_refresh = Some(SubscribeRefreshIr::SynchronousAttachRefresh {
                mechanism: format!("`{}()` calls `{}()` synchronously on attach", am.name, rmethod),
                site,
            });
        }
        if result.store_attach_field.is_none()
            && let Some((sfield, smethod, sspan)) = attach_info.store_attach
        {
            let site = amod.site(sspan, format!("store observer attach `this.{sfield}.{smethod}(this)`"));
            push_unique_site(sites, site);
            result.store_attach_field = Some(sfield);
            result.store_attach_method = Some(smethod);
        }
    }

    result
}

struct SubscribeCallbackTrace {
    sub_calls: Vec<GuardedCall>,
    refresh_calls: Vec<GuardedCall>,
    unresolved_obs_calls: Vec<(String, SubscribeGapSite)>,
    returns_disposer: bool,
}

fn trace_subscribe_callback<'a>(
    cb_mod: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    obs_var: &str,
    obs_chain: &[ClassView<'a>],
    refresh_methods: &BTreeSet<String>,
    body: FnBodyRef<'a>,
) -> SubscribeCallbackTrace {
    let mut trace = SubscribeCallbackTrace {
        sub_calls: Vec::new(),
        refresh_calls: Vec::new(),
        unresolved_obs_calls: Vec::new(),
        returns_disposer: false,
    };
    let mut guard = Vec::new();
    let mut disposer_vars: BTreeSet<String> = BTreeSet::new();
    match body {
        FnBodyRef::Expr(e) => {
            let returned_sub = trace_sub_expr(e, cb_mod, modules, obs_var, obs_chain, refresh_methods, &guard, false, &mut trace);
            if returned_sub || is_function_expr(e) {
                trace.returns_disposer = true;
            }
        }
        FnBodyRef::Block(b) => {
            trace_sub_stmts(
                &b.statements,
                cb_mod,
                modules,
                obs_var,
                obs_chain,
                refresh_methods,
                &mut guard,
                &mut disposer_vars,
                false,
                &mut trace,
            );
        }
    }
    trace
}

#[allow(clippy::too_many_arguments)]
fn trace_sub_stmts<'a>(
    stmts: &'a [Statement<'a>],
    cb_mod: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    obs_var: &str,
    obs_chain: &[ClassView<'a>],
    refresh_methods: &BTreeSet<String>,
    guard: &mut Vec<GuardAtom>,
    disposer_vars: &mut BTreeSet<String>,
    deferred_async: bool,
    trace: &mut SubscribeCallbackTrace,
) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(var) => {
                for d in &var.declarations {
                    if let Some(init) = &d.init {
                        let holds_sub =
                            trace_sub_expr(init, cb_mod, modules, obs_var, obs_chain, refresh_methods, guard, deferred_async, trace);
                        if holds_sub && let Some(name) = binding_ident(&d.id) {
                            disposer_vars.insert(name);
                        }
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                trace_sub_expr(&es.expression, cb_mod, modules, obs_var, obs_chain, refresh_methods, guard, deferred_async, trace);
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    let holds_sub = trace_sub_expr(arg, cb_mod, modules, obs_var, obs_chain, refresh_methods, guard, deferred_async, trace);
                    if holds_sub
                        || is_function_expr(arg)
                        || matches!(unwrap_expr(arg), Expression::Identifier(id) if disposer_vars.contains(id.name.as_str()))
                    {
                        trace.returns_disposer = true;
                    }
                }
                return true;
            }
            Statement::ThrowStatement(_) => return true,
            Statement::BlockStatement(b) => {
                if trace_sub_stmts(
                    &b.body,
                    cb_mod,
                    modules,
                    obs_var,
                    obs_chain,
                    refresh_methods,
                    guard,
                    disposer_vars,
                    deferred_async,
                    trace,
                ) {
                    return true;
                }
            }
            Statement::IfStatement(ifs) => {
                let cond_atoms = extract_guard_atoms(&ifs.test, cb_mod);
                let neg_atoms = negate_guard_atoms(&cond_atoms);

                let saved_len = guard.len();
                guard.extend(cond_atoms);
                let then_term = trace_sub_stmts(
                    std::slice::from_ref(&ifs.consequent),
                    cb_mod,
                    modules,
                    obs_var,
                    obs_chain,
                    refresh_methods,
                    guard,
                    disposer_vars,
                    deferred_async,
                    trace,
                );
                guard.truncate(saved_len);

                let else_term = if let Some(alt) = &ifs.alternate {
                    guard.extend(neg_atoms.clone());
                    let t = trace_sub_stmts(
                        std::slice::from_ref(alt),
                        cb_mod,
                        modules,
                        obs_var,
                        obs_chain,
                        refresh_methods,
                        guard,
                        disposer_vars,
                        deferred_async,
                        trace,
                    );
                    guard.truncate(saved_len);
                    t
                } else {
                    false
                };

                if then_term && else_term {
                    return true;
                } else if then_term && !neg_atoms.is_empty() {
                    guard.extend(neg_atoms);
                } else if else_term {
                    guard.extend(extract_guard_atoms(&ifs.test, cb_mod));
                }
            }
            Statement::TryStatement(ts) => {
                let try_term = trace_sub_stmts(
                    &ts.block.body,
                    cb_mod,
                    modules,
                    obs_var,
                    obs_chain,
                    refresh_methods,
                    guard,
                    disposer_vars,
                    deferred_async,
                    trace,
                );
                if let Some(f) = &ts.finalizer {
                    let _ = trace_sub_stmts(
                        &f.body,
                        cb_mod,
                        modules,
                        obs_var,
                        obs_chain,
                        refresh_methods,
                        guard,
                        disposer_vars,
                        deferred_async,
                        trace,
                    );
                }
                if try_term {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn trace_sub_expr<'a>(
    expr: &'a Expression<'a>,
    cb_mod: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    obs_var: &str,
    obs_chain: &[ClassView<'a>],
    refresh_methods: &BTreeSet<String>,
    guard: &[GuardAtom],
    deferred_async: bool,
    trace: &mut SubscribeCallbackTrace,
) -> bool {
    match unwrap_expr(expr) {
        Expression::ConditionalExpression(cond) => {
            let mut g_then = guard.to_vec();
            let pos = extract_guard_atoms(&cond.test, cb_mod);
            let neg = negate_guard_atoms(&pos);
            g_then.extend(pos);
            let a = trace_sub_expr(&cond.consequent, cb_mod, modules, obs_var, obs_chain, refresh_methods, &g_then, deferred_async, trace);
            let mut g_else = guard.to_vec();
            g_else.extend(neg);
            let b = trace_sub_expr(&cond.alternate, cb_mod, modules, obs_var, obs_chain, refresh_methods, &g_else, deferred_async, trace);
            a || b
        }
        Expression::LogicalExpression(log) => match log.operator {
            LogicalOperator::And => {
                let mut g_rhs = guard.to_vec();
                g_rhs.extend(extract_guard_atoms(&log.left, cb_mod));
                let a = trace_sub_expr(&log.left, cb_mod, modules, obs_var, obs_chain, refresh_methods, guard, deferred_async, trace);
                let b = trace_sub_expr(&log.right, cb_mod, modules, obs_var, obs_chain, refresh_methods, &g_rhs, deferred_async, trace);
                a || b
            }
            LogicalOperator::Or => {
                let mut g_rhs = guard.to_vec();
                g_rhs.extend(negate_guard_atoms(&extract_guard_atoms(&log.left, cb_mod)));
                let a = trace_sub_expr(&log.left, cb_mod, modules, obs_var, obs_chain, refresh_methods, guard, deferred_async, trace);
                let b = trace_sub_expr(&log.right, cb_mod, modules, obs_var, obs_chain, refresh_methods, &g_rhs, deferred_async, trace);
                a || b
            }
            LogicalOperator::Coalesce => {
                let a = trace_sub_expr(&log.left, cb_mod, modules, obs_var, obs_chain, refresh_methods, guard, deferred_async, trace);
                let b = trace_sub_expr(&log.right, cb_mod, modules, obs_var, obs_chain, refresh_methods, guard, deferred_async, trace);
                a || b
            }
        },
        Expression::CallExpression(call) => {
            if let Some((recv, method)) = member_call_parts(&call.callee)
                && recv == obs_var
            {
                if refresh_methods.contains(&method) {
                    trace.refresh_calls.push(GuardedCall {
                        method: method.clone(),
                        guard: guard.to_vec(),
                        site: cb_mod.site(call.span, format!("subscribe callback refresh `{obs_var}.{method}()`")),
                        deferred_async,
                    });
                    return false;
                }
                if find_method_in_chain(obs_chain, &method).is_some() {
                    trace.sub_calls.push(GuardedCall {
                        method: method.clone(),
                        guard: guard.to_vec(),
                        site: cb_mod.site(call.span, format!("subscribe call `{obs_var}.{method}(...)`")),
                        deferred_async,
                    });
                    return true;
                }
                trace.unresolved_obs_calls.push((cb_mod.snippet(call.span), cb_mod.site(call.span, "unresolved observer method")));
                return false;
            }

            let is_deferred = is_async_scheduler_call(call, cb_mod, modules);
            let mut passes_obs_directly = false;
            for arg in &call.arguments {
                if let Some(a) = arg.as_expression() {
                    if expr_receiver_name(a).as_deref() == Some(obs_var) {
                        passes_obs_directly = true;
                    }
                    match unwrap_expr(a) {
                        Expression::ArrowFunctionExpression(arrow) => {
                            let mut sub_guard = guard.to_vec();
                            let mut sub_disp = BTreeSet::new();
                            match arrow_body_ref(&arrow.body) {
                                Some(FnBodyRef::Block(b)) => {
                                    trace_sub_stmts(
                                        &b.statements,
                                        cb_mod,
                                        modules,
                                        obs_var,
                                        obs_chain,
                                        refresh_methods,
                                        &mut sub_guard,
                                        &mut sub_disp,
                                        deferred_async || is_deferred,
                                        trace,
                                    );
                                }
                                Some(FnBodyRef::Expr(e)) => {
                                    trace_sub_expr(
                                        e,
                                        cb_mod,
                                        modules,
                                        obs_var,
                                        obs_chain,
                                        refresh_methods,
                                        &sub_guard,
                                        deferred_async || is_deferred,
                                        trace,
                                    );
                                }
                                None => {}
                            }
                        }
                        Expression::FunctionExpression(f) => {
                            if let Some(body) = &f.body {
                                let mut sub_guard = guard.to_vec();
                                let mut sub_disp = BTreeSet::new();
                                trace_sub_stmts(
                                    &body.statements,
                                    cb_mod,
                                    modules,
                                    obs_var,
                                    obs_chain,
                                    refresh_methods,
                                    &mut sub_guard,
                                    &mut sub_disp,
                                    deferred_async || is_deferred,
                                    trace,
                                );
                            }
                        }
                        _ => {}
                    }
                }
            }
            if passes_obs_directly {
                trace.unresolved_obs_calls.push((cb_mod.snippet(call.span), cb_mod.site(call.span, "unresolved helper with observer")));
            }
            false
        }
        Expression::AssignmentExpression(assign) => {
            trace_sub_expr(&assign.right, cb_mod, modules, obs_var, obs_chain, refresh_methods, guard, deferred_async, trace)
        }
        _ => false,
    }
}

/// Checks whether a method adds a listener parameter to a collection field `this.<listeners>`
/// (`Set.add`, `Array.push`, `Map.set`) and returns an unsubscribe disposer function.
fn inspect_subscribe_method(mview: &MethodView<'_>) -> Option<String> {
    let listener_field = find_listener_add_field(mview.body)?;
    if method_returns_disposer(mview.body, &listener_field) { Some(listener_field) } else { None }
}

fn class_has_listener_subscribe(chain: &[ClassView<'_>]) -> bool {
    for cls in chain {
        for m in cls.methods.values() {
            if inspect_subscribe_method(m).is_some() {
                return true;
            }
        }
    }
    false
}

fn find_listener_fields(chain: &[ClassView<'_>]) -> Vec<String> {
    let mut fields = Vec::new();
    for cls in chain {
        for m in cls.methods.values() {
            if let Some(f) = find_listener_add_field(m.body)
                && !fields.contains(&f)
            {
                fields.push(f);
            }
        }
    }
    fields
}

fn find_listener_add_field(body: &FunctionBody<'_>) -> Option<String> {
    let mut calls = Vec::new();
    collect_calls_in_stmts(&body.statements, &mut calls);
    for call in calls {
        if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
            && matches!(m.property.name.as_str(), "add" | "push" | "set")
            && let Some(field) = this_field_name(&m.object)
        {
            return Some(field);
        }
    }
    None
}

fn method_returns_disposer(body: &FunctionBody<'_>, listener_field: &str) -> bool {
    for stmt in &body.statements {
        if let Statement::ReturnStatement(ret) = stmt
            && let Some(arg) = &ret.argument
        {
            let inner = unwrap_expr(arg);
            if let Some(ret_body) = fn_expr_body(inner) {
                let mut calls = Vec::new();
                match ret_body {
                    FnBodyRef::Block(b) => collect_calls_in_stmts(&b.statements, &mut calls),
                    FnBodyRef::Expr(e) => collect_calls_in_expr(e, &mut calls),
                }
                for call in calls {
                    if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                        && matches!(m.property.name.as_str(), "delete" | "splice" | "filter" | "remove")
                        && this_field_name(&m.object).as_deref() == Some(listener_field)
                    {
                        return true;
                    }
                }
                return true;
            }
        }
    }
    false
}

struct AttachMethodInfo {
    unconditional_refresh: Option<(String, Span)>,
    async_refresh: bool,
    store_attach: Option<(String, String, Span)>,
}

fn inspect_attach_method<'a>(
    am: &MethodView<'a>,
    listener_field: &str,
    refresh_methods: &BTreeSet<String>,
    amod: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> AttachMethodInfo {
    let mut info = AttachMethodInfo { unconditional_refresh: None, async_refresh: false, store_attach: None };
    walk_attach_stmts(&am.body.statements, listener_field, refresh_methods, amod, modules, true, false, &mut info);
    info
}

#[allow(clippy::too_many_arguments)]
fn walk_attach_stmts<'a>(
    stmts: &'a [Statement<'a>],
    listener_field: &str,
    refresh_methods: &BTreeSet<String>,
    amod: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    on_first_listener_path: bool,
    in_async: bool,
    info: &mut AttachMethodInfo,
) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                inspect_attach_expr(&es.expression, listener_field, refresh_methods, amod, modules, on_first_listener_path, in_async, info);
            }
            Statement::BlockStatement(b) => {
                walk_attach_stmts(&b.body, listener_field, refresh_methods, amod, modules, on_first_listener_path, in_async, info);
            }
            Statement::IfStatement(ifs) => {
                let is_first_guard = is_first_listener_guard(&ifs.test, listener_field);
                let inner_uncond = on_first_listener_path && is_first_guard;
                walk_attach_stmts(
                    std::slice::from_ref(&ifs.consequent),
                    listener_field,
                    refresh_methods,
                    amod,
                    modules,
                    inner_uncond,
                    in_async,
                    info,
                );
                if let Some(alt) = &ifs.alternate {
                    walk_attach_stmts(std::slice::from_ref(alt), listener_field, refresh_methods, amod, modules, false, in_async, info);
                }
            }
            Statement::ReturnStatement(_) | Statement::ThrowStatement(_) => break,
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn inspect_attach_expr<'a>(
    expr: &'a Expression<'a>,
    listener_field: &str,
    refresh_methods: &BTreeSet<String>,
    amod: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    on_first_listener_path: bool,
    in_async: bool,
    info: &mut AttachMethodInfo,
) {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return };
    if let Some(mname) = this_method_call_name(call)
        && refresh_methods.contains(&mname)
    {
        if in_async {
            info.async_refresh = true;
        } else if on_first_listener_path {
            info.unconditional_refresh.get_or_insert((mname, call.span));
        }
        return;
    }
    if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
        && !matches!(m.property.name.as_str(), "bind" | "call" | "apply")
        && let Some(sfield) = this_field_name(&m.object)
        && sfield != listener_field
        && call.arguments.iter().filter_map(Argument::as_expression).any(|a| matches!(unwrap_expr(a), Expression::ThisExpression(_)))
    {
        info.store_attach.get_or_insert((sfield, m.property.name.to_string(), call.span));
        return;
    }
    let is_deferred = is_async_scheduler_call(call, amod, modules);
    for arg in &call.arguments {
        if let Some(a) = arg.as_expression()
            && let Some(FnBodyRef::Block(b)) = fn_expr_body(unwrap_expr(a))
        {
            walk_attach_stmts(
                &b.statements,
                listener_field,
                refresh_methods,
                amod,
                modules,
                on_first_listener_path && !is_deferred,
                in_async || is_deferred,
                info,
            );
        }
    }
}

fn is_first_listener_guard(test: &Expression<'_>, listener_field: &str) -> bool {
    let Expression::BinaryExpression(bin) = unwrap_expr(test) else {
        return false;
    };
    if !matches!(bin.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) {
        return false;
    }
    let is_size_of_listeners = |e: &Expression<'_>| -> bool {
        if let Expression::StaticMemberExpression(m) = unwrap_expr(e)
            && matches!(m.property.name.as_str(), "size" | "length")
            && this_field_name(&m.object).as_deref() == Some(listener_field)
        {
            return true;
        }
        false
    };
    let is_one = |e: &Expression<'_>| matches!(unwrap_expr(e), Expression::NumericLiteral(n) if (n.value - 1.0).abs() < f64::EPSILON);
    (is_size_of_listeners(&bin.left) && is_one(&bin.right)) || (is_size_of_listeners(&bin.right) && is_one(&bin.left))
}

fn find_store_attach_in_chain<'a>(
    obs_chain: &[ClassView<'a>],
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> Option<(String, String, Span)> {
    let lfields = find_listener_fields(obs_chain);
    let lfield = lfields.first().map(String::as_str).unwrap_or("");
    let empty_set = BTreeSet::new();
    for cls in obs_chain {
        let Some(cmod) = modules.get(&cls.file_id) else { continue };
        for m in cls.methods.values() {
            let info = inspect_attach_method(m, lfield, &empty_set, cmod, modules);
            if info.store_attach.is_some() {
                return info.store_attach;
            }
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Store Class Resolution & Authoritative Write Path Analysis
// ---------------------------------------------------------------------------

struct StorePathAnalysis {
    store_path: Option<String>,
    store_name: Option<String>,
    store_write_method: Option<String>,
    store_state_field: Option<String>,
    updates_on_delivery: bool,
    store_write_before_attach: bool,
    eager_ctor_attach: Option<SubscribeGapSite>,
    attach_refresh: Option<SubscribeRefreshIr>,
}

impl StorePathAnalysis {
    fn empty() -> Self {
        Self {
            store_path: None,
            store_name: None,
            store_write_method: None,
            store_state_field: None,
            updates_on_delivery: false,
            store_write_before_attach: false,
            eager_ctor_attach: None,
            attach_refresh: None,
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_store_path<'a>(
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    scope: &FunctionScope<'a>,
    inst: &LocalInstance<'a>,
    obs_chain: &[ClassView<'a>],
    sub_analysis: &SubscribePathAnalysis,
    refresh_methods: &BTreeSet<String>,
    is_direct_store: bool,
    sites: &mut Vec<SubscribeGapSite>,
    digests: &mut Vec<(String, String)>,
    blocking_reasons: &mut Vec<String>,
) -> StorePathAnalysis {
    let mut out = StorePathAnalysis::empty();
    if is_direct_store {
        return out;
    }

    // 1. Check whether `Observer.constructor` eagerly attaches `this` to a store field.
    let class_methods = collect_class_method_names(obs_chain);
    for cls in obs_chain {
        if let Some(ctor) = &cls.ctor
            && let Some(cmod) = modules.get(&cls.file_id)
            && let Some((_, _, sspan)) =
                find_store_attach_in_body(ctor.body, sub_analysis.listener_field.as_deref().unwrap_or(""), &class_methods)
        {
            let site = cmod.site(sspan, "eager store attach in constructor");
            push_unique_site(sites, site.clone());
            out.eager_ctor_attach = Some(site);
            break;
        }
    }

    // 2. Resolve the Store class across files.
    let store_cls = resolve_store_class(modules, scope, inst, obs_chain, sub_analysis);
    let Some(scls) = store_cls else {
        push_unique_reason(blocking_reasons, "unproved store write path: could not resolve backing store class".to_string());
        return out;
    };

    let store_chain = class_hierarchy(modules, scls.clone());
    for sc in &store_chain {
        if let Some(smod) = modules.get(&sc.file_id) {
            push_unique_digest(digests, &smod.path, &smod.digest);
        }
    }
    out.store_path = modules.get(&scls.file_id).map(|m| m.path.clone());
    out.store_name = Some(scls.name.clone());

    // 3. Locate the store's observer collection field via `<addObserver>(obs)`.
    let attach_method_name = sub_analysis.store_attach_method.as_deref();
    let mut observer_col_field: Option<String> = None;
    for sc in &store_chain {
        let Some(smod) = modules.get(&sc.file_id) else { continue };
        for (mname, mview) in &sc.methods {
            let matches_name = attach_method_name.is_none_or(|n| n == mname);
            if matches_name && let Some(col_field) = find_listener_add_field(mview.body) {
                observer_col_field = Some(col_field);
                push_unique_site(sites, smod.site(mview.span, format!("store observer attach `{}.{mname}`", sc.name)));
                if let Some(param0) = mview.params.items.first().and_then(|p| binding_ident(&p.pattern))
                    && let Some((called, cspan)) = find_unconditional_param_method_call(mview.body, &param0, refresh_methods)
                {
                    let site = smod.site(cspan, format!("synchronous replay `{param0}.{called}()` on store attach"));
                    push_unique_site(sites, site.clone());
                    out.attach_refresh = Some(SubscribeRefreshIr::SynchronousAttachRefresh {
                        mechanism: format!("`{}.{mname}()` synchronously calls `{called}()` on attach", sc.name),
                        site,
                    });
                }
                break;
            }
        }
        if observer_col_field.is_some() {
            break;
        }
    }

    let Some(obs_col) = observer_col_field else {
        push_unique_reason(
            blocking_reasons,
            format!("unproved registration boundary: store `{}` has no observer collection attach method", scls.name),
        );
        return out;
    };

    // 4. Find the store write path: mutates authoritative state BEFORE notifying registered observers.
    if let Some(wi) = find_store_write_path(&store_chain, &obs_col, refresh_methods, modules, sites, digests, blocking_reasons) {
        out.store_write_method = Some(wi.write_method);
        out.store_state_field = Some(wi.state_field);
        out.updates_on_delivery = wi.updates_on_delivery;
        out.store_write_before_attach = wi.mutates_before_notify;
    }

    out
}

fn find_store_attach_in_body(
    body: &FunctionBody<'_>,
    listener_field: &str,
    class_methods: &BTreeSet<String>,
) -> Option<(String, String, Span)> {
    let mut calls = Vec::new();
    collect_calls_in_stmts(&body.statements, &mut calls);
    for call in calls {
        if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
            && !matches!(m.property.name.as_str(), "bind" | "call" | "apply")
            && let Some(sfield) = this_field_name(&m.object)
            && sfield != listener_field
            && !class_methods.contains(&sfield)
            && call.arguments.iter().filter_map(Argument::as_expression).any(|a| matches!(unwrap_expr(a), Expression::ThisExpression(_)))
        {
            return Some((sfield, m.property.name.to_string(), call.span));
        }
    }
    None
}

fn resolve_store_class<'a>(
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    scope: &FunctionScope<'a>,
    inst: &LocalInstance<'a>,
    obs_chain: &[ClassView<'a>],
    sub_analysis: &SubscribePathAnalysis,
) -> Option<ClassView<'a>> {
    // Strategy 1: Type annotation on `store_attach_field` (e.g., `#currentQuery: Query`).
    if let Some(ref sf) = sub_analysis.store_attach_field {
        for cls in obs_chain {
            if let Some(prop) = cls.props.get(sf)
                && let Some(ref tname) = prop.type_name
                && let Some((_, scls)) = resolve_class(modules, cls.file_id, None, tname, 0)
            {
                return Some(scls);
            }
        }
    }

    // Strategy 2: Type annotation on constructor or helper parameters.
    for cls in obs_chain {
        if let Some(ctor) = &cls.ctor {
            for p in &ctor.params.items {
                if let Some(ann) = &p.type_annotation
                    && let Some(tname) = extract_type_ref_name(&ann.type_annotation)
                    && let Some((_, scls)) = resolve_class(modules, cls.file_id, None, &tname, 0)
                    && class_has_store_attach(&scls, sub_analysis.store_attach_method.as_deref())
                {
                    return Some(scls);
                }
            }
        }
        for m in cls.methods.values() {
            for p in &m.params.items {
                if let Some(ann) = &p.type_annotation
                    && let Some(tname) = extract_type_ref_name(&ann.type_annotation)
                    && let Some((_, scls)) = resolve_class(modules, cls.file_id, None, &tname, 0)
                    && class_has_store_attach(&scls, sub_analysis.store_attach_method.as_deref())
                {
                    return Some(scls);
                }
            }
        }
    }

    // Strategy 3: Direct store instance passed to `new Observer(store)`.
    for arg in &inst.ctor_args {
        if let Some(name) = expr_receiver_name(arg) {
            if let Some(arg_inst) = scope.instances.get(&name)
                && let ResolvedClassRef::Resolved(ref scls) = arg_inst.class_ref
                && class_has_store_attach(scls, sub_analysis.store_attach_method.as_deref())
            {
                return Some(scls.clone());
            }
            if let Some((_, scls)) = scope.param_type_classes.get(&name)
                && class_has_store_attach(scls, sub_analysis.store_attach_method.as_deref())
            {
                return Some(scls.clone());
            }
        }
    }

    // Strategy 4: Unique structural match across parsed modules for a class defining `<store_attach_method>`.
    if let Some(ref attach_method) = sub_analysis.store_attach_method {
        let mut candidates = Vec::new();
        for m in modules.values() {
            for cls in m.classes.values() {
                if cls.name == obs_chain[0].name && cls.file_id == obs_chain[0].file_id {
                    continue;
                }
                if let Some(mv) = cls.methods.get(attach_method)
                    && find_listener_add_field(mv.body).is_some()
                {
                    candidates.push(cls.clone());
                }
            }
        }
        if candidates.len() == 1 {
            return Some(candidates.remove(0));
        }
    }

    None
}

fn class_has_store_attach(cls: &ClassView<'_>, attach_method: Option<&str>) -> bool {
    for (mname, mv) in &cls.methods {
        if attach_method.is_none_or(|n| n == mname) && find_listener_add_field(mv.body).is_some() {
            return true;
        }
    }
    false
}

struct StoreWriteInfo {
    write_method: String,
    state_field: String,
    mutates_before_notify: bool,
    updates_on_delivery: bool,
}

fn find_store_write_path<'a>(
    store_chain: &[ClassView<'a>],
    obs_col: &str,
    refresh_methods: &BTreeSet<String>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    sites: &mut Vec<SubscribeGapSite>,
    digests: &mut Vec<(String, String)>,
    blocking_reasons: &mut Vec<String>,
) -> Option<StoreWriteInfo> {
    let mut notify_helpers: BTreeMap<String, (bool, bool)> = BTreeMap::new();
    for sc in store_chain {
        let Some(smod) = modules.get(&sc.file_id) else { continue };
        for (mname, mview) in &sc.methods {
            let mut dummy_state = None;
            let mut notify_info = None;
            scan_store_write_stmts(
                &mview.body.statements,
                obs_col,
                refresh_methods,
                &BTreeMap::new(),
                smod,
                modules,
                false,
                digests,
                &mut dummy_state,
                &mut notify_info,
            );
            if let Some((_, updates_obs, deferred_async)) = notify_info {
                notify_helpers.insert(mname.clone(), (updates_obs, deferred_async));
            }
        }
    }

    for sc in store_chain {
        let Some(smod) = modules.get(&sc.file_id) else { continue };
        for (mname, mview) in &sc.methods {
            let mut state_write: Option<(String, u32)> = None;
            let mut notify_info: Option<(u32, bool, bool)> = None;
            scan_store_write_stmts(
                &mview.body.statements,
                obs_col,
                refresh_methods,
                &notify_helpers,
                smod,
                modules,
                false,
                digests,
                &mut state_write,
                &mut notify_info,
            );
            if let (Some((state_field, write_pos)), Some((notify_pos, updates_obs, deferred_async))) = (state_write, notify_info) {
                push_unique_site(sites, smod.site(mview.span, format!("store write `{}.{mname}` -> `this.{state_field}`", sc.name)));
                if deferred_async {
                    push_unique_reason(
                        blocking_reasons,
                        format!("batched/async delivery in `{}.{mname}` defers observer notification affecting cached projection", sc.name),
                    );
                }
                return Some(StoreWriteInfo {
                    write_method: mname.clone(),
                    state_field,
                    mutates_before_notify: write_pos <= notify_pos,
                    updates_on_delivery: updates_obs && !deferred_async,
                });
            }
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn scan_store_write_stmts<'a>(
    stmts: &'a [Statement<'a>],
    obs_col: &str,
    refresh_methods: &BTreeSet<String>,
    notify_helpers: &BTreeMap<String, (bool, bool)>,
    smod: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    in_async: bool,
    digests: &mut Vec<(String, String)>,
    state_write: &mut Option<(String, u32)>,
    notify_info: &mut Option<(u32, bool, bool)>,
) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                scan_store_write_expr(
                    &es.expression,
                    obs_col,
                    refresh_methods,
                    notify_helpers,
                    smod,
                    modules,
                    in_async,
                    digests,
                    state_write,
                    notify_info,
                );
            }
            Statement::VariableDeclaration(var) => {
                for d in &var.declarations {
                    if let Some(init) = &d.init {
                        scan_store_write_expr(
                            init,
                            obs_col,
                            refresh_methods,
                            notify_helpers,
                            smod,
                            modules,
                            in_async,
                            digests,
                            state_write,
                            notify_info,
                        );
                    }
                }
            }
            Statement::ForOfStatement(fo) => {
                if expr_is_this_field(&fo.right, obs_col)
                    && let Some(item_var) = for_of_item_ident(fo)
                {
                    let updates = stmt_calls_var_method(&fo.body, &item_var, refresh_methods);
                    notify_info.get_or_insert((fo.span.start, updates, in_async));
                }
            }
            Statement::BlockStatement(b) => {
                scan_store_write_stmts(
                    &b.body,
                    obs_col,
                    refresh_methods,
                    notify_helpers,
                    smod,
                    modules,
                    in_async,
                    digests,
                    state_write,
                    notify_info,
                );
            }
            Statement::IfStatement(ifs) => {
                scan_store_write_stmts(
                    std::slice::from_ref(&ifs.consequent),
                    obs_col,
                    refresh_methods,
                    notify_helpers,
                    smod,
                    modules,
                    in_async,
                    digests,
                    state_write,
                    notify_info,
                );
                if let Some(alt) = &ifs.alternate {
                    scan_store_write_stmts(
                        std::slice::from_ref(alt),
                        obs_col,
                        refresh_methods,
                        notify_helpers,
                        smod,
                        modules,
                        in_async,
                        digests,
                        state_write,
                        notify_info,
                    );
                }
            }
            Statement::TryStatement(ts) => {
                scan_store_write_stmts(
                    &ts.block.body,
                    obs_col,
                    refresh_methods,
                    notify_helpers,
                    smod,
                    modules,
                    in_async,
                    digests,
                    state_write,
                    notify_info,
                );
                if let Some(f) = &ts.finalizer {
                    scan_store_write_stmts(
                        &f.body,
                        obs_col,
                        refresh_methods,
                        notify_helpers,
                        smod,
                        modules,
                        in_async,
                        digests,
                        state_write,
                        notify_info,
                    );
                }
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn scan_store_write_expr<'a>(
    expr: &'a Expression<'a>,
    obs_col: &str,
    refresh_methods: &BTreeSet<String>,
    notify_helpers: &BTreeMap<String, (bool, bool)>,
    smod: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    in_async: bool,
    digests: &mut Vec<(String, String)>,
    state_write: &mut Option<(String, u32)>,
    notify_info: &mut Option<(u32, bool, bool)>,
) {
    match unwrap_expr(expr) {
        Expression::AssignmentExpression(assign) => {
            if let Some(field) = assignment_target_root_this_field(&assign.left)
                && field != obs_col
            {
                state_write.get_or_insert((field, assign.span.start));
            }
            scan_store_write_expr(
                &assign.right,
                obs_col,
                refresh_methods,
                notify_helpers,
                smod,
                modules,
                in_async,
                digests,
                state_write,
                notify_info,
            );
        }
        Expression::CallExpression(call) => {
            if let Some(this_m) = this_method_call_name(call)
                && let Some(&(updates_obs, helper_async)) = notify_helpers.get(&this_m)
            {
                notify_info.get_or_insert((call.span.start, updates_obs, in_async || helper_async));
                return;
            }
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && m.property.name == "forEach"
                && this_field_name(&m.object).as_deref() == Some(obs_col)
                && let Some(cb_arg) = call.arguments.first().and_then(Argument::as_expression)
                && let Some((param0, body)) = fn_expr_param0_and_body(unwrap_expr(cb_arg))
            {
                let updates = body_calls_var_method(body, &param0, refresh_methods);
                notify_info.get_or_insert((call.span.start, updates, in_async));
                return;
            }
            let wrapper_deferred = is_wrapper_call_deferred(call, smod, modules, digests);
            for arg in &call.arguments {
                if let Some(a) = arg.as_expression()
                    && let Some(cb_body) = fn_expr_body(unwrap_expr(a))
                {
                    match cb_body {
                        FnBodyRef::Block(b) => {
                            scan_store_write_stmts(
                                &b.statements,
                                obs_col,
                                refresh_methods,
                                notify_helpers,
                                smod,
                                modules,
                                in_async || wrapper_deferred,
                                digests,
                                state_write,
                                notify_info,
                            );
                        }
                        FnBodyRef::Expr(e) => {
                            scan_store_write_expr(
                                e,
                                obs_col,
                                refresh_methods,
                                notify_helpers,
                                smod,
                                modules,
                                in_async || wrapper_deferred,
                                digests,
                                state_write,
                                notify_info,
                            );
                        }
                    }
                }
            }
        }
        _ => {}
    }
}

fn is_wrapper_call_deferred<'a>(
    call: &'a CallExpression<'a>,
    smod: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    digests: &mut Vec<(String, String)>,
) -> bool {
    if is_async_scheduler_call(call, smod, modules) {
        return true;
    }
    if let Some((ns, fname)) = callee_ident_or_member(&call.callee) {
        if let Some(fn_view) = resolve_fn(modules, smod.file_id, ns.as_deref(), &fname, 0)
            && let Some(fmod) = modules.get(&fn_view.file_id)
        {
            push_unique_digest(digests, &fmod.path, &fmod.digest);
            return !fn_invokes_param0_synchronously(&fn_view, fmod, modules);
        }
        if let Some(obj_name) = ns
            && let Some((omod, expr)) = resolve_const_expr(modules, smod.file_id, &obj_name, 0)
            && let Some(fview) = find_object_method(omod.file_id, expr, &fname)
        {
            push_unique_digest(digests, &omod.path, &omod.digest);
            return !fn_invokes_param0_synchronously(&fview, omod, modules);
        }
    }
    true
}

fn fn_invokes_param0_synchronously<'a>(
    fn_view: &FnView<'a>,
    fmod: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> bool {
    if fn_view.is_async {
        return false;
    }
    let Some(param0) = fn_view.params.items.first().and_then(|p| binding_ident(&p.pattern)) else {
        return false;
    };
    match fn_view.body {
        FnBodyRef::Expr(e) => expr_calls_ident_sync(e, &param0, fmod, modules),
        FnBodyRef::Block(b) => stmts_call_ident_sync(&b.statements, &param0, fmod, modules),
    }
}

fn stmts_call_ident_sync<'a>(
    stmts: &'a [Statement<'a>],
    ident: &str,
    fmod: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> bool {
    for s in stmts {
        match s {
            Statement::ExpressionStatement(es) if expr_calls_ident_sync(&es.expression, ident, fmod, modules) => return true,
            Statement::ReturnStatement(r) => {
                if let Some(a) = &r.argument
                    && expr_calls_ident_sync(a, ident, fmod, modules)
                {
                    return true;
                }
            }
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(init) = &d.init
                        && expr_calls_ident_sync(init, ident, fmod, modules)
                    {
                        return true;
                    }
                }
            }
            Statement::TryStatement(ts) if stmts_call_ident_sync(&ts.block.body, ident, fmod, modules) => return true,
            Statement::BlockStatement(b) if stmts_call_ident_sync(&b.body, ident, fmod, modules) => return true,
            _ => {}
        }
    }
    false
}

fn expr_calls_ident_sync<'a>(
    expr: &'a Expression<'a>,
    ident: &str,
    fmod: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> bool {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            if is_async_scheduler_call(call, fmod, modules) {
                return false;
            }
            matches!(unwrap_expr(&call.callee), Expression::Identifier(id) if id.name == ident)
        }
        Expression::AssignmentExpression(a) => expr_calls_ident_sync(&a.right, ident, fmod, modules),
        _ => false,
    }
}

fn resolve_const_expr<'a>(
    modules: &'a BTreeMap<FileId, ParsedModule<'a>>,
    file_id: FileId,
    name: &str,
    depth: usize,
) -> Option<(&'a ParsedModule<'a>, &'a Expression<'a>)> {
    if depth > MAX_RESOLVE_DEPTH {
        return None;
    }
    let m = modules.get(&file_id)?;
    if let Some(&e) = m.top_consts.get(name) {
        return Some((m, e));
    }
    if let Some(ImportTarget::Resolved { file_id: tid, exported_name }) = m.imports.get(name) {
        let tm = modules.get(tid)?;
        if let Some(&e) = tm.exported_consts.get(exported_name) {
            return Some((tm, e));
        }
    }
    None
}

fn find_object_method<'a>(file_id: FileId, expr: &'a Expression<'a>, method: &str) -> Option<FnView<'a>> {
    let Expression::ObjectExpression(obj) = unwrap_expr(expr) else { return None };
    for prop in &obj.properties {
        match prop {
            oxc_ast::ast::ObjectPropertyKind::ObjectProperty(p) if property_key_name(&p.key).as_deref() == Some(method) => {
                match unwrap_expr(&p.value) {
                    Expression::FunctionExpression(f) => {
                        if let Some(body) = &f.body {
                            return Some(FnView {
                                file_id,
                                name: method.to_string(),
                                params: &f.params,
                                body: FnBodyRef::Block(body),
                                is_async: f.r#async,
                                span: f.span,
                            });
                        }
                    }
                    Expression::ArrowFunctionExpression(a) => {
                        if let Some(body) = arrow_body_ref(&a.body) {
                            return Some(FnView {
                                file_id,
                                name: method.to_string(),
                                params: &a.params,
                                body,
                                is_async: a.r#async,
                                span: a.span,
                            });
                        }
                    }
                    _ => {}
                }
            }
            oxc_ast::ast::ObjectPropertyKind::MethodProperty(mp) if property_key_name(&mp.key).as_deref() == Some(method) => {
                if let Some(body) = &mp.value.body {
                    return Some(FnView {
                        file_id,
                        name: method.to_string(),
                        params: &mp.value.params,
                        body: FnBodyRef::Block(body),
                        is_async: mp.value.r#async,
                        span: mp.span,
                    });
                }
            }
            _ => {}
        }
    }
    None
}

// ---------------------------------------------------------------------------
// External / Unmodeled State & Async Scheduler Detection
// ---------------------------------------------------------------------------

fn is_async_scheduler_call<'a>(
    call: &'a CallExpression<'a>,
    cur_mod: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> bool {
    if let Some(leaf) = callee_leaf_name(&call.callee) {
        if matches!(
            leaf.as_str(),
            "setTimeout" | "setInterval" | "queueMicrotask" | "requestAnimationFrame" | "setImmediate" | "nextTick" | "then"
        ) {
            return true;
        }
        if let Some((ns, name)) = callee_ident_or_member(&call.callee)
            && let Some(f) = resolve_fn(modules, cur_mod.file_id, ns.as_deref(), &name, 0)
            && fn_body_has_async_scheduler(f.body)
        {
            return true;
        }
    }
    false
}

fn fn_body_has_async_scheduler(body: FnBodyRef<'_>) -> bool {
    let mut calls = Vec::new();
    match body {
        FnBodyRef::Block(b) => collect_calls_in_stmts(&b.statements, &mut calls),
        FnBodyRef::Expr(e) => collect_calls_in_expr(e, &mut calls),
    }
    calls.iter().any(|c| {
        matches!(
            callee_leaf_name(&c.callee).as_deref(),
            Some("setTimeout" | "setInterval" | "queueMicrotask" | "requestAnimationFrame" | "setImmediate" | "nextTick" | "then")
        )
    })
}

fn check_body_external_state<'a>(
    body: &'a FunctionBody<'a>,
    cur_mod: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    class_methods: &BTreeSet<String>,
    depth: usize,
) -> Option<String> {
    if depth > MAX_METHOD_DEPTH {
        return None;
    }
    for stmt in &body.statements {
        match stmt {
            Statement::VariableDeclaration(var) => {
                for d in &var.declarations {
                    if let Some(init) = &d.init
                        && let Some(r) = check_expr_external_state(init, cur_mod, modules, class_methods, depth)
                    {
                        return Some(r);
                    }
                }
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument
                    && let Some(r) = check_expr_external_state(arg, cur_mod, modules, class_methods, depth)
                {
                    return Some(r);
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Some(r) = check_expr_external_state(&es.expression, cur_mod, modules, class_methods, depth) {
                    return Some(r);
                }
            }
            Statement::IfStatement(ifs) => {
                if let Some(r) = check_expr_external_state(&ifs.test, cur_mod, modules, class_methods, depth) {
                    return Some(r);
                }
                if let Statement::BlockStatement(b) = &ifs.consequent {
                    for s in &b.body {
                        if let Statement::ReturnStatement(r) = s
                            && let Some(a) = &r.argument
                            && let Some(reason) = check_expr_external_state(a, cur_mod, modules, class_methods, depth)
                        {
                            return Some(reason);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    None
}

fn check_expr_external_state<'a>(
    expr: &'a Expression<'a>,
    cur_mod: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    class_methods: &BTreeSet<String>,
    depth: usize,
) -> Option<String> {
    if depth > MAX_METHOD_DEPTH {
        return None;
    }
    match unwrap_expr(expr) {
        Expression::Identifier(id) => {
            if cur_mod.mutable_module_vars.contains(id.name.as_str()) {
                return Some(format!("projection reads mutable module state `{}`", id.name));
            }
            None
        }
        Expression::CallExpression(call) => {
            if let Some((Some(obj), prop)) = callee_ident_or_member(&call.callee)
                && ((obj == "Date" && prop == "now") || (obj == "Math" && prop == "random") || (obj == "performance" && prop == "now"))
            {
                return Some(format!("projection depends on non-deterministic external state `{obj}.{prop}()`"));
            }
            if let Some(mname) = this_method_call_name(call) {
                if !class_methods.contains(&mname) {
                    return Some(format!("projection calls unresolved method `this.{mname}()`"));
                }
            } else if let Expression::Identifier(id) = unwrap_expr(&call.callee) {
                let name = id.name.as_str();
                if !is_known_pure_builtin(name) {
                    if let Some(fv) = resolve_fn(modules, cur_mod.file_id, None, name, 0) {
                        if let Some(fmod) = modules.get(&fv.file_id) {
                            match fv.body {
                                FnBodyRef::Block(b) => {
                                    if let Some(r) = check_body_external_state(b, fmod, modules, class_methods, depth + 1) {
                                        return Some(r);
                                    }
                                }
                                FnBodyRef::Expr(e) => {
                                    if let Some(r) = check_expr_external_state(e, fmod, modules, class_methods, depth + 1) {
                                        return Some(r);
                                    }
                                }
                            }
                        }
                    } else if cur_mod.imports.contains_key(name) {
                        return Some(format!("projection depends on unresolved external function `{name}()`"));
                    }
                }
            } else if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && matches!(m.property.name.as_str(), "select" | "selector")
            {
                return Some(format!("projection applies unmodeled external selector `{}`", cur_mod.snippet(call.span)));
            }
            for arg in &call.arguments {
                if let Some(a) = arg.as_expression()
                    && let Some(r) = check_expr_external_state(a, cur_mod, modules, class_methods, depth + 1)
                {
                    return Some(r);
                }
            }
            None
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                match prop {
                    oxc_ast::ast::ObjectPropertyKind::ObjectProperty(p) => {
                        if let Some(r) = check_expr_external_state(&p.value, cur_mod, modules, class_methods, depth + 1) {
                            return Some(r);
                        }
                    }
                    oxc_ast::ast::ObjectPropertyKind::MethodProperty(mp) => {
                        if let Some(b) = &mp.value.body
                            && let Some(r) = check_body_external_state(b, cur_mod, modules, class_methods, depth + 1)
                        {
                            return Some(r);
                        }
                    }
                    oxc_ast::ast::ObjectPropertyKind::SpreadProperty(sp) => {
                        if let Some(r) = check_expr_external_state(&sp.argument, cur_mod, modules, class_methods, depth + 1) {
                            return Some(r);
                        }
                    }
                }
            }
            None
        }
        Expression::BinaryExpression(b) => check_expr_external_state(&b.left, cur_mod, modules, class_methods, depth + 1)
            .or_else(|| check_expr_external_state(&b.right, cur_mod, modules, class_methods, depth + 1)),
        Expression::LogicalExpression(l) => check_expr_external_state(&l.left, cur_mod, modules, class_methods, depth + 1)
            .or_else(|| check_expr_external_state(&l.right, cur_mod, modules, class_methods, depth + 1)),
        Expression::ConditionalExpression(c) => check_expr_external_state(&c.test, cur_mod, modules, class_methods, depth + 1)
            .or_else(|| check_expr_external_state(&c.consequent, cur_mod, modules, class_methods, depth + 1))
            .or_else(|| check_expr_external_state(&c.alternate, cur_mod, modules, class_methods, depth + 1)),
        Expression::StaticMemberExpression(m) => check_expr_external_state(&m.object, cur_mod, modules, class_methods, depth + 1),
        _ => None,
    }
}

fn is_known_pure_builtin(name: &str) -> bool {
    matches!(
        name,
        "Object" | "Array" | "Number" | "String" | "Boolean" | "Math" | "isNaN" | "isFinite" | "shallowEqualObjects" | "replaceEqualDeep"
    )
}

// ---------------------------------------------------------------------------
// Guard Extraction & AST Utility Helpers
// ---------------------------------------------------------------------------

fn extract_guard_atoms(expr: &Expression<'_>, cur_mod: &ParsedModule<'_>) -> Vec<GuardAtom> {
    match unwrap_expr(expr) {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            negate_guard_atoms(&extract_guard_atoms(&u.argument, cur_mod))
        }
        Expression::LogicalExpression(l) if l.operator == LogicalOperator::And => {
            let mut out = extract_guard_atoms(&l.left, cur_mod);
            out.extend(extract_guard_atoms(&l.right, cur_mod));
            out
        }
        Expression::BinaryExpression(b) => {
            let op_eq = matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality);
            let op_neq = matches!(b.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality);
            if op_eq || op_neq {
                if let Expression::BooleanLiteral(bl) = unwrap_expr(&b.right) {
                    let norm = normalize_expr_text(cur_mod, &b.left);
                    let negated = if op_eq { !bl.value } else { bl.value };
                    return vec![GuardAtom { negated, expr: norm }];
                }
                if let Expression::BooleanLiteral(bl) = unwrap_expr(&b.left) {
                    let norm = normalize_expr_text(cur_mod, &b.right);
                    let negated = if op_eq { !bl.value } else { bl.value };
                    return vec![GuardAtom { negated, expr: norm }];
                }
            }
            vec![GuardAtom { negated: false, expr: normalize_expr_text(cur_mod, expr) }]
        }
        _ => vec![GuardAtom { negated: false, expr: normalize_expr_text(cur_mod, expr) }],
    }
}

fn negate_guard_atoms(atoms: &[GuardAtom]) -> Vec<GuardAtom> {
    if atoms.len() == 1 { vec![atoms[0].negated()] } else { Vec::new() }
}

fn normalize_expr_text(cur_mod: &ParsedModule<'_>, expr: &Expression<'_>) -> String {
    let inner = unwrap_expr(expr);
    let span = inner.span();
    let raw = cur_mod.text.get(span.start as usize..span.end as usize).unwrap_or("");
    raw.chars().filter(|c| !c.is_whitespace()).collect()
}

fn unwrap_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(t) => expr = &t.expression,
            Expression::TSTypeAssertion(t) => expr = &t.expression,
            Expression::TSNonNullExpression(t) => expr = &t.expression,
            Expression::TSSatisfiesExpression(t) => expr = &t.expression,
            Expression::ChainExpression(c) => match &c.expression {
                ChainElement::TSNonNullExpression(t) => expr = &t.expression,
                _ => return expr,
            },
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

fn arrow_body_ref<'a>(body: &'a ArrowFunctionBody<'a>) -> Option<FnBodyRef<'a>> {
    match body {
        ArrowFunctionBody::FunctionBody(b) => Some(FnBodyRef::Block(b)),
        other => other.as_expression().map(FnBodyRef::Expr),
    }
}

fn binding_ident(pat: &BindingPattern<'_>) -> Option<String> {
    match pat {
        BindingPattern::BindingIdentifier(id) => Some(id.name.to_string()),
        BindingPattern::AssignmentPattern(ap) => binding_ident(&ap.left),
        _ => None,
    }
}

fn extract_type_ref_name(ty: &TSType<'_>) -> Option<String> {
    match ty {
        TSType::TSTypeReference(tr) => match &tr.type_name {
            TSTypeName::IdentifierReference(id) => Some(id.name.to_string()),
            TSTypeName::QualifiedName(qn) => Some(qn.right.name.to_string()),
            TSTypeName::ThisExpression(_) => None,
        },
        TSType::TSUnionType(u) => u.types.iter().find_map(extract_type_ref_name),
        TSType::TSParenthesizedType(p) => extract_type_ref_name(&p.type_annotation),
        _ => None,
    }
}

fn extract_typeof_name(ty: &TSType<'_>) -> Option<(Option<String>, String)> {
    match ty {
        TSType::TSTypeQuery(tq) => match &tq.expr_name {
            TSTypeQueryExprName::IdentifierReference(id) => Some((None, id.name.to_string())),
            TSTypeQueryExprName::QualifiedName(qn) => {
                if let TSTypeName::IdentifierReference(left) = &qn.left {
                    Some((Some(left.name.to_string()), qn.right.name.to_string()))
                } else {
                    None
                }
            }
            _ => None,
        },
        TSType::TSParenthesizedType(p) => extract_typeof_name(&p.type_annotation),
        _ => None,
    }
}

fn callee_ident_or_member(callee: &Expression<'_>) -> Option<(Option<String>, String)> {
    match unwrap_expr(callee) {
        Expression::Identifier(id) => Some((None, id.name.to_string())),
        Expression::StaticMemberExpression(m) => {
            if let Expression::Identifier(obj) = unwrap_expr(&m.object) {
                Some((Some(obj.name.to_string()), m.property.name.to_string()))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn callee_leaf_name(callee: &Expression<'_>) -> Option<String> {
    match unwrap_expr(callee) {
        Expression::Identifier(id) => Some(id.name.to_string()),
        Expression::StaticMemberExpression(m) => Some(m.property.name.to_string()),
        _ => None,
    }
}

fn member_call_parts(callee: &Expression<'_>) -> Option<(String, String)> {
    let Expression::StaticMemberExpression(m) = unwrap_expr(callee) else { return None };
    let recv = expr_receiver_name(&m.object)?;
    Some((recv, m.property.name.to_string()))
}

fn static_member_parts<'a>(expr: &'a Expression<'a>) -> Option<(&'a Expression<'a>, String)> {
    let Expression::StaticMemberExpression(m) = unwrap_expr(expr) else { return None };
    Some((&m.object, m.property.name.to_string()))
}

fn member_expr_ident_parts(expr: &Expression<'_>) -> Option<(String, String)> {
    let Expression::StaticMemberExpression(m) = unwrap_expr(expr) else { return None };
    let recv = expr_receiver_name(&m.object)?;
    Some((recv, m.property.name.to_string()))
}

fn expr_receiver_name(expr: &Expression<'_>) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => Some(id.name.to_string()),
        Expression::StaticMemberExpression(m) => {
            if m.property.name == "current"
                && let Expression::Identifier(id) = unwrap_expr(&m.object)
            {
                return Some(format!("{}.current", id.name));
            }
            None
        }
        _ => None,
    }
}

fn member_chain_root(expr: &Expression<'_>) -> Option<(String, Vec<String>)> {
    let mut parts = Vec::new();
    let mut cur = unwrap_expr(expr);
    while let Expression::StaticMemberExpression(m) = cur {
        parts.push(m.property.name.to_string());
        cur = unwrap_expr(&m.object);
    }
    let Expression::Identifier(id) = cur else { return None };
    parts.reverse();
    Some((id.name.to_string(), parts))
}

fn root_method_call_of_member(expr: &Expression<'_>) -> Option<(String, String)> {
    let mut cur = unwrap_expr(expr);
    while let Expression::StaticMemberExpression(m) = cur {
        cur = unwrap_expr(&m.object);
    }
    if let Expression::CallExpression(call) = cur { member_call_parts(&call.callee) } else { None }
}

fn this_field_name(expr: &Expression<'_>) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some(m.property.name.to_string())
        }
        Expression::PrivateFieldExpression(pf) if matches!(unwrap_expr(&pf.object), Expression::ThisExpression(_)) => {
            Some(format!("#{}", pf.field.name))
        }
        _ => None,
    }
}

fn this_field_chain(expr: &Expression<'_>) -> Option<(String, usize)> {
    let mut depth = 0usize;
    let mut cur = unwrap_expr(expr);
    loop {
        if let Some(f) = this_field_name(cur) {
            return Some((f, depth));
        }
        match cur {
            Expression::StaticMemberExpression(m) => {
                depth += 1;
                cur = unwrap_expr(&m.object);
            }
            Expression::PrivateFieldExpression(pf) => {
                depth += 1;
                cur = unwrap_expr(&pf.object);
            }
            _ => return None,
        }
    }
}

fn this_method_call_name(call: &CallExpression<'_>) -> Option<String> {
    this_field_name(&call.callee)
}

fn assignment_target_this_field(target: &AssignmentTarget<'_>) -> Option<String> {
    match target {
        AssignmentTarget::StaticMemberExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some(m.property.name.to_string())
        }
        AssignmentTarget::PrivateFieldExpression(pf) if matches!(unwrap_expr(&pf.object), Expression::ThisExpression(_)) => {
            Some(format!("#{}", pf.field.name))
        }
        _ => None,
    }
}

fn assignment_target_root_this_field(target: &AssignmentTarget<'_>) -> Option<String> {
    if let Some(f) = assignment_target_this_field(target) {
        return Some(f);
    }
    match target {
        AssignmentTarget::StaticMemberExpression(m) => this_field_chain(&m.object).map(|(f, _)| f),
        AssignmentTarget::PrivateFieldExpression(pf) => this_field_chain(&pf.object).map(|(f, _)| f),
        _ => None,
    }
}

fn expr_is_this_field(expr: &Expression<'_>, field: &str) -> bool {
    this_field_name(expr).as_deref() == Some(field)
}

fn is_plausible_callback_arg(expr: &Expression<'_>) -> bool {
    matches!(
        expr,
        Expression::ArrowFunctionExpression(_)
            | Expression::FunctionExpression(_)
            | Expression::Identifier(_)
            | Expression::StaticMemberExpression(_)
            | Expression::CallExpression(_)
    )
}

fn is_function_expr(expr: &Expression<'_>) -> bool {
    matches!(unwrap_expr(expr), Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_))
}

fn fn_expr_body<'a>(expr: &'a Expression<'a>) -> Option<FnBodyRef<'a>> {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(a) => arrow_body_ref(&a.body),
        Expression::FunctionExpression(f) => f.body.as_ref().map(|b| FnBodyRef::Block(b)),
        _ => None,
    }
}

fn fn_expr_param0_and_body<'a>(expr: &'a Expression<'a>) -> Option<(String, FnBodyRef<'a>)> {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(a) => {
            let p0 = a.params.items.first().and_then(|p| binding_ident(&p.pattern))?;
            Some((p0, fn_expr_body(expr)?))
        }
        Expression::FunctionExpression(f) => {
            let p0 = f.params.items.first().and_then(|p| binding_ident(&p.pattern))?;
            Some((p0, fn_expr_body(expr)?))
        }
        _ => None,
    }
}

fn single_return_expr_of_fn_expr<'a>(expr: &'a Expression<'a>) -> Option<&'a Expression<'a>> {
    single_return_expr_of_body(fn_expr_body(expr)?)
}

fn single_return_expr_of_body<'a>(body: FnBodyRef<'a>) -> Option<&'a Expression<'a>> {
    match body {
        FnBodyRef::Expr(e) => Some(e),
        FnBodyRef::Block(b) => {
            let mut ret = None;
            for stmt in &b.statements {
                if let Statement::ReturnStatement(r) = stmt {
                    if ret.is_some() {
                        return None;
                    }
                    ret = r.argument.as_ref();
                }
            }
            ret
        }
    }
}

fn find_instance_receiver_in_cb<'a>(cb: &LocalCallback<'a>, scope: &FunctionScope<'a>) -> Option<String> {
    match cb {
        LocalCallback::BoundMethod { receiver, .. } => scope.instances.contains_key(receiver).then(|| receiver.clone()),
        LocalCallback::Inline { body, .. } => find_instance_receiver_in_body(*body, scope),
        LocalCallback::FnRef(fv) => find_instance_receiver_in_body(fv.body, scope),
    }
}

fn find_instance_receiver_in_body(body: FnBodyRef<'_>, scope: &FunctionScope<'_>) -> Option<String> {
    let mut calls = Vec::new();
    match body {
        FnBodyRef::Block(b) => collect_calls_in_stmts(&b.statements, &mut calls),
        FnBodyRef::Expr(e) => collect_calls_in_expr(e, &mut calls),
    }
    for call in calls {
        if let Some((recv, _)) = member_call_parts(&call.callee)
            && scope.instances.contains_key(&recv)
        {
            return Some(recv);
        }
        if let Some((recv, _)) = root_method_call_of_member(&call.callee)
            && scope.instances.contains_key(&recv)
        {
            return Some(recv);
        }
    }
    if let Some(ret) = single_return_expr_of_body(body)
        && let Some((root, _)) = member_chain_root(ret)
        && scope.instances.contains_key(&root)
    {
        return Some(root);
    }
    None
}

fn is_store_arg_expr(name: &str, inst: &LocalInstance<'_>, scope: &FunctionScope<'_>) -> bool {
    if scope.instances.contains_key(name) || scope.param_type_classes.contains_key(name) {
        return true;
    }
    inst.ctor_args.iter().any(|a| expr_receiver_name(a).as_deref() == Some(name))
}

fn is_store_like_field<'a>(field: &str, obs_chain: &[ClassView<'a>], modules: &BTreeMap<FileId, ParsedModule<'a>>) -> bool {
    if let Some((sf, _, _)) = find_store_attach_in_chain(obs_chain, modules)
        && sf == field
    {
        return true;
    }
    for cls in obs_chain {
        if let Some(prop) = cls.props.get(field)
            && let Some(ref tname) = prop.type_name
            && let Some((_, tcls)) = resolve_class(modules, cls.file_id, None, tname, 0)
            && class_has_store_attach(&tcls, None)
        {
            return true;
        }
    }
    false
}

fn method_returns_store_field<'a>(mview: &MethodView<'a>, obs_chain: &[ClassView<'a>]) -> bool {
    let Some(ret) = single_return_expr_of_body(FnBodyRef::Block(mview.body)) else { return false };
    let Some(field) = this_field_name(ret) else { return false };
    for cls in obs_chain {
        for m in cls.methods.values() {
            let mut calls = Vec::new();
            collect_calls_in_stmts(&m.body.statements, &mut calls);
            for c in calls {
                if let Expression::StaticMemberExpression(sm) = unwrap_expr(&c.callee)
                    && this_field_name(&sm.object).as_deref() == Some(field.as_str())
                {
                    return true;
                }
            }
        }
    }
    false
}

fn method_reads_any_store_field<'a>(
    body: &FunctionBody<'a>,
    obs_chain: &[ClassView<'a>],
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> bool {
    for s in &body.statements {
        if let Statement::ReturnStatement(r) = s
            && let Some(a) = &r.argument
            && expr_reads_any_store_field(a, obs_chain, modules)
        {
            return true;
        }
    }
    false
}

fn expr_reads_any_store_field<'a>(
    expr: &Expression<'a>,
    obs_chain: &[ClassView<'a>],
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
) -> bool {
    if let Some((f, _)) = this_field_chain(expr) {
        return is_store_like_field(&f, obs_chain, modules);
    }
    match unwrap_expr(expr) {
        Expression::CallExpression(c) => expr_reads_any_store_field(&c.callee, obs_chain, modules),
        Expression::StaticMemberExpression(m) => expr_reads_any_store_field(&m.object, obs_chain, modules),
        _ => false,
    }
}

fn collect_class_method_names(obs_chain: &[ClassView<'_>]) -> BTreeSet<String> {
    let mut set = BTreeSet::new();
    for cls in obs_chain {
        set.extend(cls.methods.keys().cloned());
        set.extend(cls.getters.keys().cloned());
    }
    set
}

fn body_writes_this_field(body: &FunctionBody<'_>, field: &str) -> bool {
    find_first_sync_field_write(body, field).is_some()
}

fn find_first_sync_field_write(body: &FunctionBody<'_>, field: &str) -> Option<Span> {
    for stmt in &body.statements {
        match stmt {
            Statement::ExpressionStatement(es) => {
                if let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
                    && assignment_target_this_field(&a.left).as_deref() == Some(field)
                {
                    return Some(a.span);
                }
            }
            Statement::BlockStatement(b) => {
                for s in &b.body {
                    if let Statement::ExpressionStatement(es) = s
                        && let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
                        && assignment_target_this_field(&a.left).as_deref() == Some(field)
                    {
                        return Some(a.span);
                    }
                }
            }
            _ => {}
        }
    }
    None
}

fn body_iterates_this_field(body: &FunctionBody<'_>, field: &str) -> bool {
    let mut calls = Vec::new();
    collect_calls_in_stmts(&body.statements, &mut calls);
    for c in calls {
        if let Expression::StaticMemberExpression(m) = unwrap_expr(&c.callee)
            && m.property.name == "forEach"
            && this_field_name(&m.object).as_deref() == Some(field)
        {
            return true;
        }
    }
    for s in &body.statements {
        if let Statement::ForOfStatement(fo) = s
            && expr_is_this_field(&fo.right, field)
        {
            return true;
        }
    }
    false
}

struct TransitiveCallCheck {
    unconditional_sync_call: bool,
    async_call: bool,
}

fn method_calls_any_unconditionally(body: &FunctionBody<'_>, targets: &BTreeSet<String>) -> TransitiveCallCheck {
    let mut out = TransitiveCallCheck { unconditional_sync_call: false, async_call: false };
    for stmt in &body.statements {
        match stmt {
            Statement::ExpressionStatement(es) => {
                if let Expression::CallExpression(call) = unwrap_expr(&es.expression) {
                    if let Some(m) = this_method_call_name(call)
                        && targets.contains(&m)
                    {
                        out.unconditional_sync_call = true;
                    }
                    if matches!(
                        callee_leaf_name(&call.callee).as_deref(),
                        Some(
                            "setTimeout"
                                | "setInterval"
                                | "queueMicrotask"
                                | "requestAnimationFrame"
                                | "setImmediate"
                                | "nextTick"
                                | "then"
                        )
                    ) {
                        for arg in &call.arguments {
                            if let Some(a) = arg.as_expression() {
                                let mut nested = BTreeSet::new();
                                collect_this_method_calls_in_expr(a, &mut nested);
                                if nested.iter().any(|m| targets.contains(m)) {
                                    out.async_call = true;
                                }
                            }
                        }
                    }
                }
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument
                    && let Expression::CallExpression(call) = unwrap_expr(arg)
                    && let Some(m) = this_method_call_name(call)
                    && targets.contains(&m)
                {
                    out.unconditional_sync_call = true;
                }
            }
            _ => {}
        }
    }
    out
}

fn collect_unconditional_this_calls(body: &FunctionBody<'_>) -> Vec<(String, Span)> {
    let mut out = Vec::new();
    for stmt in &body.statements {
        if let Statement::ExpressionStatement(es) = stmt
            && let Expression::CallExpression(call) = unwrap_expr(&es.expression)
            && let Some(m) = this_method_call_name(call)
        {
            out.push((m, call.span));
        }
    }
    out
}

fn find_unconditional_param_method_call(body: &FunctionBody<'_>, param: &str, targets: &BTreeSet<String>) -> Option<(String, Span)> {
    for stmt in &body.statements {
        match stmt {
            Statement::ExpressionStatement(es) => {
                if let Expression::CallExpression(call) = unwrap_expr(&es.expression)
                    && let Some((recv, m)) = member_call_parts(&call.callee)
                    && recv == param
                    && targets.contains(&m)
                {
                    return Some((m, call.span));
                }
            }
            Statement::IfStatement(ifs) => {
                if let Statement::BlockStatement(b) = &ifs.consequent {
                    for s in &b.body {
                        if let Statement::ExpressionStatement(es) = s
                            && let Expression::CallExpression(call) = unwrap_expr(&es.expression)
                            && let Some((recv, m)) = member_call_parts(&call.callee)
                            && recv == param
                            && targets.contains(&m)
                        {
                            return Some((m, call.span));
                        }
                    }
                }
            }
            _ => {}
        }
    }
    None
}

fn for_of_item_ident(fo: &ForOfStatement<'_>) -> Option<String> {
    match &fo.left {
        ForStatementLeft::VariableDeclaration(v) => v.declarations.first().and_then(|d| binding_ident(&d.id)),
        ForStatementLeft::AssignmentTargetIdentifier(id) => Some(id.name.to_string()),
        _ => None,
    }
}

fn stmt_calls_var_method(stmt: &Statement<'_>, var: &str, targets: &BTreeSet<String>) -> bool {
    let mut calls = Vec::new();
    collect_calls_in_stmts(std::slice::from_ref(stmt), &mut calls);
    calls.iter().any(|c| member_call_parts(&c.callee).is_some_and(|(r, m)| r == var && targets.contains(&m)))
}

fn body_calls_var_method(body: FnBodyRef<'_>, var: &str, targets: &BTreeSet<String>) -> bool {
    let mut calls = Vec::new();
    match body {
        FnBodyRef::Block(b) => collect_calls_in_stmts(&b.statements, &mut calls),
        FnBodyRef::Expr(e) => collect_calls_in_expr(e, &mut calls),
    }
    calls.iter().any(|c| member_call_parts(&c.callee).is_some_and(|(r, m)| r == var && targets.contains(&m)))
}

fn collect_this_method_calls_in_expr(expr: &Expression<'_>, out: &mut BTreeSet<String>) {
    let mut calls = Vec::new();
    collect_calls_in_expr(expr, &mut calls);
    for c in calls {
        if let Some(m) = this_method_call_name(c) {
            out.insert(m);
        }
    }
}

fn collect_calls_in_stmts<'a>(stmts: &'a [Statement<'a>], out: &mut Vec<&'a CallExpression<'a>>) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => collect_calls_in_expr(&es.expression, out),
            Statement::VariableDeclaration(var) => {
                for d in &var.declarations {
                    if let Some(init) = &d.init {
                        collect_calls_in_expr(init, out);
                    }
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(a) = &r.argument {
                    collect_calls_in_expr(a, out);
                }
            }
            Statement::BlockStatement(b) => collect_calls_in_stmts(&b.body, out),
            Statement::IfStatement(ifs) => {
                collect_calls_in_expr(&ifs.test, out);
                collect_calls_in_stmts(std::slice::from_ref(&ifs.consequent), out);
                if let Some(alt) = &ifs.alternate {
                    collect_calls_in_stmts(std::slice::from_ref(alt), out);
                }
            }
            Statement::TryStatement(ts) => {
                collect_calls_in_stmts(&ts.block.body, out);
                if let Some(h) = &ts.handler {
                    collect_calls_in_stmts(&h.body.body, out);
                }
                if let Some(f) = &ts.finalizer {
                    collect_calls_in_stmts(&f.body, out);
                }
            }
            Statement::ForOfStatement(fo) => {
                collect_calls_in_expr(&fo.right, out);
                collect_calls_in_stmts(std::slice::from_ref(&fo.body), out);
            }
            Statement::ForStatement(f) => {
                collect_calls_in_stmts(std::slice::from_ref(&f.body), out);
            }
            Statement::WhileStatement(w) => {
                collect_calls_in_expr(&w.test, out);
                collect_calls_in_stmts(std::slice::from_ref(&w.body), out);
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(b) = &f.body {
                    collect_calls_in_stmts(&b.statements, out);
                }
            }
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(b) = &f.body {
                        collect_calls_in_stmts(&b.statements, out);
                    }
                }
                Declaration::VariableDeclaration(v) => {
                    for d in &v.declarations {
                        if let Some(init) = &d.init {
                            collect_calls_in_expr(init, out);
                        }
                    }
                }
                _ => {}
            },
            Statement::ExportDefaultDeclaration(e) => {
                if let ExportDefaultDeclarationKind::FunctionDeclaration(f) = &e.declaration
                    && let Some(b) = &f.body
                {
                    collect_calls_in_stmts(&b.statements, out);
                }
            }
            _ => {}
        }
    }
}

fn collect_calls_in_expr<'a>(expr: &'a Expression<'a>, out: &mut Vec<&'a CallExpression<'a>>) {
    match expr {
        Expression::CallExpression(call) => {
            out.push(call);
            collect_calls_in_expr(&call.callee, out);
            for arg in &call.arguments {
                if let Some(a) = arg.as_expression() {
                    collect_calls_in_expr(a, out);
                }
            }
        }
        Expression::ChainExpression(c) => match &c.expression {
            ChainElement::CallExpression(call) => {
                out.push(call);
                collect_calls_in_expr(&call.callee, out);
                for arg in &call.arguments {
                    if let Some(a) = arg.as_expression() {
                        collect_calls_in_expr(a, out);
                    }
                }
            }
            ChainElement::StaticMemberExpression(m) => collect_calls_in_expr(&m.object, out),
            ChainElement::ComputedMemberExpression(m) => {
                collect_calls_in_expr(&m.object, out);
                collect_calls_in_expr(&m.expression, out);
            }
            ChainElement::PrivateFieldExpression(p) => collect_calls_in_expr(&p.object, out),
            ChainElement::TSNonNullExpression(t) => collect_calls_in_expr(&t.expression, out),
        },
        Expression::ParenthesizedExpression(p) => collect_calls_in_expr(&p.expression, out),
        Expression::TSAsExpression(t) => collect_calls_in_expr(&t.expression, out),
        Expression::TSTypeAssertion(t) => collect_calls_in_expr(&t.expression, out),
        Expression::TSNonNullExpression(t) => collect_calls_in_expr(&t.expression, out),
        Expression::TSSatisfiesExpression(t) => collect_calls_in_expr(&t.expression, out),
        Expression::AssignmentExpression(a) => collect_calls_in_expr(&a.right, out),
        Expression::ConditionalExpression(c) => {
            collect_calls_in_expr(&c.test, out);
            collect_calls_in_expr(&c.consequent, out);
            collect_calls_in_expr(&c.alternate, out);
        }
        Expression::LogicalExpression(l) => {
            collect_calls_in_expr(&l.left, out);
            collect_calls_in_expr(&l.right, out);
        }
        Expression::BinaryExpression(b) => {
            collect_calls_in_expr(&b.left, out);
            collect_calls_in_expr(&b.right, out);
        }
        Expression::UnaryExpression(u) => collect_calls_in_expr(&u.argument, out),
        Expression::AwaitExpression(a) => collect_calls_in_expr(&a.argument, out),
        Expression::StaticMemberExpression(m) => collect_calls_in_expr(&m.object, out),
        Expression::ComputedMemberExpression(m) => {
            collect_calls_in_expr(&m.object, out);
            collect_calls_in_expr(&m.expression, out);
        }
        Expression::SequenceExpression(s) => {
            for e in &s.expressions {
                collect_calls_in_expr(e, out);
            }
        }
        Expression::ArrowFunctionExpression(a) => match arrow_body_ref(&a.body) {
            Some(FnBodyRef::Block(b)) => collect_calls_in_stmts(&b.statements, out),
            Some(FnBodyRef::Expr(e)) => collect_calls_in_expr(e, out),
            None => {}
        },
        Expression::FunctionExpression(f) => {
            if let Some(b) = &f.body {
                collect_calls_in_stmts(&b.statements, out);
            }
        }
        Expression::NewExpression(ne) => {
            for arg in &ne.arguments {
                if let Some(a) = arg.as_expression() {
                    collect_calls_in_expr(a, out);
                }
            }
        }
        Expression::ArrayExpression(arr) => {
            for el in &arr.elements {
                if let Some(e) = el.as_expression() {
                    collect_calls_in_expr(e, out);
                }
            }
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                match prop {
                    oxc_ast::ast::ObjectPropertyKind::ObjectProperty(p) => collect_calls_in_expr(&p.value, out),
                    oxc_ast::ast::ObjectPropertyKind::MethodProperty(mp) => {
                        if let Some(b) = &mp.value.body {
                            collect_calls_in_stmts(&b.statements, out);
                        }
                    }
                    oxc_ast::ast::ObjectPropertyKind::SpreadProperty(sp) => collect_calls_in_expr(&sp.argument, out),
                }
            }
        }
        _ => {}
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

fn push_unique_site(list: &mut Vec<SubscribeGapSite>, site: SubscribeGapSite) {
    if !list.iter().any(|s| s.path == site.path && s.line == site.line && s.column == site.column && s.label == site.label) {
        list.push(site);
    }
}

fn push_unique_reason(reasons: &mut Vec<String>, reason: String) {
    if !reasons.contains(&reason) {
        reasons.push(reason);
    }
}
