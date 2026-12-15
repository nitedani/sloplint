//! Front-end Oxc AST & cross-file extractor for `orphaned-response-completion`.
//!
//! Structurally locates HTTP/streaming request handlers wrapping an inner async
//! response-writer job inside `new Promise((resolve, reject?) => ...)` where
//! `resolve` is registered on a response `'finish'` listener, builds the resolver
//! table across local aliases, event listeners, and promise chains, pairs the
//! response with its `AbortController` and inner streaming writer across files,
//! and lowers each handler into a parser-free IR (`ResponseCompletionProgramIr`)
//! for `src/study/response_completion.rs`.
//!
//! Zero repository, file-path, or identifier names are hardcoded. All Oxc AST
//! inspection stays inside `src/front/`; `src/study/response_completion.rs`
//! consumes only the parser-free IR below.

use crate::front::local::LineIndex;
use crate::model::{FileKind, Program};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentTarget, BinaryOperator, BindingPattern, ChainElement, Class, ClassElement, Declaration,
    ExportDefaultDeclarationKind, Expression, FormalParameters, FunctionBody, ImportDeclarationSpecifier, LogicalOperator,
    ObjectPropertyKind, PropertyKey, Statement, TSType, UnaryOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_CHUNKS: usize = 5;
pub const MAX_LISTENERS: usize = 8;
pub const MAX_PRODUCT_STATES: usize = 512;
pub const MAX_HELPER_DEPTH: usize = 8;

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];

const CUSTOM_RESPONSE_TYPE_HINTS: &[&str] = &["Http2ServerResponse", "ServerHttp2Stream", "Http2Stream"];

// ---------------------------------------------------------------------------
// Public Parser-Free IR (consumed by `src/study/response_completion.rs`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompletionSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SettlementAction {
    None,
    /// Returns the resolver function reference without calling it (e.g. `.finally(() => resolve)`).
    UninvokedResolverRef,
    Resolve,
    Reject,
}

impl SettlementAction {
    pub fn settles(self) -> bool {
        matches!(self, Self::Resolve | Self::Reject)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EventGuard {
    /// Fires unconditionally when the event occurs.
    Always,
    /// Fires only when `res.writableEnded` is false (premature close).
    OnlyWhenNotEnded,
    /// Fires only when `res.writableEnded` is true (close after end).
    OnlyWhenEnded,
    /// Guard depends on an unresolved condition.
    Unknown,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ListenerSettlementIr {
    pub event_name: String,
    pub once: bool,
    pub guard: EventGuard,
    pub action: SettlementAction,
    pub site: CompletionSite,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ChainStepIr {
    Then { on_fulfilled: SettlementAction, on_rejected: SettlementAction, handles_rejection: bool, site: CompletionSite },
    Catch { on_rejected: SettlementAction, rethrows: bool, site: CompletionSite },
    Finally { on_finally: SettlementAction, site: CompletionSite },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AbortHandling {
    /// Catches AbortError (or all errors) and returns normally -> inner job fulfills on disconnect.
    SwallowsAbortAndFulfills,
    /// Rethrows AbortError (or does not catch it) -> inner job rejects on disconnect.
    RethrowsAbort,
    /// Catch block has an opaque predicate or unprovable abort cleanup.
    Uncertain,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AbortLinkIr {
    pub controller_var: String,
    pub close_guard: EventGuard,
    pub aborts_on_premature_close: bool,
    pub site: CompletionSite,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StreamingWriterIr {
    pub has_pipe_to: bool,
    pub pipe_receives_signal: bool,
    pub has_res_write: bool,
    pub has_drain_wait: bool,
    pub drain_wakes_on_close_or_abort: bool,
    pub has_finally_end: bool,
    pub abort_handling: AbortHandling,
    pub may_never_exit_reason: Option<String>,
    pub sites: Vec<CompletionSite>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResponseCompletionCandidateIr {
    pub path: String,
    pub fn_name: String,
    pub response_expr: String,
    pub resolve_name: String,
    pub reject_name: Option<String>,
    pub listener_count: usize,
    pub listener_settlements: Vec<ListenerSettlementIr>,
    pub chain_steps: Vec<ChainStepIr>,
    pub inner_job_direct_settle: SettlementAction,
    pub abort_link: Option<AbortLinkIr>,
    pub writer: Option<StreamingWriterIr>,
    pub blocking_reasons: Vec<String>,
    pub sites: Vec<CompletionSite>,
    pub source_digests: Vec<(String, String)>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ResponseCompletionProgramIr {
    pub candidates: Vec<ResponseCompletionCandidateIr>,
}

// ---------------------------------------------------------------------------
// Entry Point
// ---------------------------------------------------------------------------

/// Extracts all response-completion promise handlers from `program` deterministically.
pub fn extract_program(program: &Program) -> ResponseCompletionProgramIr {
    let mut all_sources: BTreeMap<String, (String, String)> = BTreeMap::new();
    let mut entry_paths: Vec<String> = Vec::new();

    for file in &program.files {
        if file.kind != FileKind::Source || !file.parsed || is_non_prod_path(file.path.as_str()) {
            continue;
        }
        let path_str = file.path.as_str();
        if path_str.ends_with(".d.ts") || path_str.ends_with(".d.mts") || path_str.ends_with(".d.cts") {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        let path_owned = path_str.to_string();
        if looks_like_completion_entry(text) {
            entry_paths.push(path_owned.clone());
        }
        all_sources.insert(path_owned, (text.to_string(), digest_text(text)));
    }

    if entry_paths.is_empty() {
        return ResponseCompletionProgramIr::default();
    }

    // Parse only files reachable from entry files via imports/re-exports.
    let mut reachable_files: BTreeSet<String> = BTreeSet::new();
    let mut frontier: Vec<String> = entry_paths.clone();
    while let Some(path) = frontier.pop() {
        if !reachable_files.insert(path.clone()) {
            continue;
        }
        let Some((text, _)) = all_sources.get(&path) else { continue };
        for spec in collect_import_specifiers(path.as_str(), text) {
            if let Some(resolved) = resolve_module_path(&path, &spec, &all_sources)
                && !reachable_files.contains(&resolved)
            {
                frontier.push(resolved);
            }
        }
    }

    // Build cross-file metadata index (imports, re-exports, defined names, custom emitter classes).
    let mut module_index: BTreeMap<String, ModuleMeta> = BTreeMap::new();
    for path in &reachable_files {
        if let Some((text, digest)) = all_sources.get(path) {
            let meta = index_module(path, text, digest, &all_sources);
            module_index.insert(path.clone(), meta);
        }
    }

    let mut candidates = Vec::new();
    for path in &entry_paths {
        if let Some((text, digest)) = all_sources.get(path) {
            candidates.extend(extract_file_candidates(path, text, digest, &all_sources, &module_index));
        }
    }

    candidates.sort_by(|a, b| {
        a.path
            .cmp(&b.path)
            .then_with(|| {
                let al = a.sites.first().map_or(0, |s| s.line);
                let bl = b.sites.first().map_or(0, |s| s.line);
                al.cmp(&bl)
            })
            .then_with(|| a.fn_name.cmp(&b.fn_name))
    });

    ResponseCompletionProgramIr { candidates }
}

fn is_non_prod_path(path: &str) -> bool {
    path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn looks_like_completion_entry(text: &str) -> bool {
    text.contains("Promise") && (text.contains("'finish'") || text.contains("\"finish\"") || text.contains("`finish`"))
}

fn digest_text(text: &str) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in text.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    format!("fnv1a:{hash:016x}")
}

// ---------------------------------------------------------------------------
// Module Import / Export Indexing
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Default)]
struct ModuleMeta {
    imports: BTreeMap<String, (String, String)>,
    namespace_imports: BTreeMap<String, String>,
    re_exports: BTreeMap<String, (String, String)>,
    star_exports: Vec<String>,
    defined_names: BTreeSet<String>,
    exported_names: BTreeSet<String>,
    custom_response_classes: BTreeSet<String>,
}

fn collect_import_specifiers(path: &str, text: &str) -> Vec<String> {
    let alloc = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&alloc, text, source_type).parse();
    let mut specs = Vec::new();
    for stmt in &parsed.program.body {
        match stmt {
            Statement::ImportDeclaration(imp) => {
                if let Some(s) = imp.source.value.as_str() {
                    specs.push(s.to_string());
                }
            }
            Statement::ExportFromDeclaration(exp) => {
                if let Some(s) = exp.source.value.as_str() {
                    specs.push(s.to_string());
                }
            }
            Statement::ExportAllDeclaration(exp) => {
                if let Some(s) = exp.source.value.as_str() {
                    specs.push(s.to_string());
                }
            }
            _ => {}
        }
    }
    specs
}

fn resolve_module_path(from_path: &str, spec: &str, all_sources: &BTreeMap<String, (String, String)>) -> Option<String> {
    if !spec.starts_with('.') {
        return None;
    }
    let dir = match from_path.rsplit_once('/') {
        Some((d, _)) => d,
        None => "",
    };
    let joined = normalize_rel_path(dir, spec);
    if all_sources.contains_key(&joined) {
        return Some(joined);
    }
    let stem = joined
        .strip_suffix(".js")
        .or_else(|| joined.strip_suffix(".mjs"))
        .or_else(|| joined.strip_suffix(".cjs"))
        .or_else(|| joined.strip_suffix(".jsx"))
        .unwrap_or(&joined);
    for ext in [".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs"] {
        let cand = format!("{stem}{ext}");
        if all_sources.contains_key(&cand) {
            return Some(cand);
        }
    }
    for idx in ["index.ts", "index.tsx", "index.mts", "index.js", "index.mjs"] {
        let cand = format!("{joined}/{idx}");
        if all_sources.contains_key(&cand) {
            return Some(cand);
        }
    }
    None
}

fn normalize_rel_path(dir: &str, rel: &str) -> String {
    let mut parts: Vec<&str> = if dir.is_empty() { Vec::new() } else { dir.split('/').filter(|p| !p.is_empty()).collect() };
    for seg in rel.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                parts.pop();
            }
            other => parts.push(other),
        }
    }
    parts.join("/")
}

fn index_module(path: &str, text: &str, _digest: &str, all_sources: &BTreeMap<String, (String, String)>) -> ModuleMeta {
    let alloc = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&alloc, text, source_type).parse();
    let mut meta = ModuleMeta::default();

    for stmt in &parsed.program.body {
        match stmt {
            Statement::ImportDeclaration(imp) => {
                let Some(src_str) = imp.source.value.as_str() else { continue };
                let Some(target) = resolve_module_path(path, src_str, all_sources) else { continue };
                if let Some(specifiers) = &imp.specifiers {
                    for s in specifiers {
                        match s {
                            ImportDeclarationSpecifier::ImportSpecifier(named) => {
                                meta.imports.insert(
                                    named.local.name.as_str().to_string(),
                                    (target.clone(), named.imported.name().as_str().to_string()),
                                );
                            }
                            ImportDeclarationSpecifier::ImportDefaultSpecifier(def) => {
                                meta.imports.insert(def.local.name.as_str().to_string(), (target.clone(), "default".to_string()));
                            }
                            ImportDeclarationSpecifier::ImportNamespaceSpecifier(ns) => {
                                meta.namespace_imports.insert(ns.local.name.as_str().to_string(), target.clone());
                            }
                        }
                    }
                }
            }
            Statement::ExportDeclaration(exp) => {
                record_decl_names(
                    &exp.declaration,
                    &mut meta.defined_names,
                    Some(&mut meta.exported_names),
                    &mut meta.custom_response_classes,
                );
            }
            Statement::ExportFromDeclaration(exp) => {
                if let Some(src_str) = exp.source.value.as_str()
                    && let Some(target) = resolve_module_path(path, src_str, all_sources)
                {
                    for spec in &exp.specifiers {
                        meta.re_exports
                            .insert(spec.exported.name().as_str().to_string(), (target.clone(), spec.local.name().as_str().to_string()));
                    }
                }
            }
            Statement::ExportNamedDeclaration(exp) => {
                for spec in &exp.specifiers {
                    meta.exported_names.insert(spec.exported.name().as_str().to_string());
                }
            }
            Statement::ExportDefaultDeclaration(exp) => {
                meta.exported_names.insert("default".to_string());
                match &exp.declaration {
                    ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                        if let Some(id) = &f.id {
                            meta.defined_names.insert(id.name.as_str().to_string());
                        }
                    }
                    ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                        if let Some(id) = &c.id {
                            let name = id.name.as_str().to_string();
                            meta.defined_names.insert(name.clone());
                            if class_overrides_response_semantics(c) {
                                meta.custom_response_classes.insert(name);
                            }
                        }
                    }
                    _ => {}
                }
            }
            Statement::ExportAllDeclaration(exp) => {
                if let Some(src_str) = exp.source.value.as_str()
                    && let Some(target) = resolve_module_path(path, src_str, all_sources)
                {
                    meta.star_exports.push(target);
                }
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id {
                    meta.defined_names.insert(id.name.as_str().to_string());
                }
            }
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let BindingPattern::BindingIdentifier(id) = &d.id {
                        meta.defined_names.insert(id.name.as_str().to_string());
                    }
                }
            }
            Statement::ClassDeclaration(c) => {
                if let Some(id) = &c.id {
                    let name = id.name.as_str().to_string();
                    meta.defined_names.insert(name.clone());
                    if class_overrides_response_semantics(c) {
                        meta.custom_response_classes.insert(name);
                    }
                }
            }
            _ => {}
        }
    }
    meta
}

fn record_decl_names(
    decl: &Declaration<'_>,
    defined: &mut BTreeSet<String>,
    mut exported: Option<&mut BTreeSet<String>>,
    custom_classes: &mut BTreeSet<String>,
) {
    match decl {
        Declaration::FunctionDeclaration(f) => {
            if let Some(id) = &f.id {
                defined.insert(id.name.as_str().to_string());
                if let Some(exp) = exported.as_mut() {
                    exp.insert(id.name.as_str().to_string());
                }
            }
        }
        Declaration::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let BindingPattern::BindingIdentifier(id) = &d.id {
                    defined.insert(id.name.as_str().to_string());
                    if let Some(exp) = exported.as_mut() {
                        exp.insert(id.name.as_str().to_string());
                    }
                }
            }
        }
        Declaration::ClassDeclaration(c) => {
            if let Some(id) = &c.id {
                let name = id.name.as_str().to_string();
                defined.insert(name.clone());
                if let Some(exp) = exported.as_mut() {
                    exp.insert(name.clone());
                }
                if class_overrides_response_semantics(c) {
                    custom_classes.insert(name);
                }
            }
        }
        _ => {}
    }
}

fn class_overrides_response_semantics(class: &Class<'_>) -> bool {
    let mut has_custom_emit_or_end = false;
    let mut has_listener_api = false;
    for el in &class.body.body {
        if let ClassElement::MethodDefinition(m) = el
            && let Some(name) = property_key_name(&m.key)
        {
            if matches!(name.as_str(), "emit" | "end") {
                has_custom_emit_or_end = true;
            }
            if matches!(name.as_str(), "once" | "on" | "write") {
                has_listener_api = true;
            }
        }
    }
    has_custom_emit_or_end && has_listener_api
}

fn resolve_symbol(from_path: &str, local_name: &str, module_index: &BTreeMap<String, ModuleMeta>) -> Option<(String, String)> {
    let meta = module_index.get(from_path)?;
    if meta.defined_names.contains(local_name) {
        return Some((from_path.to_string(), local_name.to_string()));
    }
    if let Some((target_path, exported_name)) = meta.imports.get(local_name) {
        return resolve_export(target_path, exported_name, module_index, 0);
    }
    None
}

fn resolve_member_symbol(
    from_path: &str,
    ns_name: &str,
    prop_name: &str,
    module_index: &BTreeMap<String, ModuleMeta>,
) -> Option<(String, String)> {
    let meta = module_index.get(from_path)?;
    let target_path = meta.namespace_imports.get(ns_name)?;
    resolve_export(target_path, prop_name, module_index, 0)
}

fn resolve_export(path: &str, export_name: &str, module_index: &BTreeMap<String, ModuleMeta>, depth: usize) -> Option<(String, String)> {
    if depth >= MAX_HELPER_DEPTH {
        return None;
    }
    let meta = module_index.get(path)?;
    if meta.exported_names.contains(export_name) && (export_name == "default" || meta.defined_names.contains(export_name)) {
        return Some((path.to_string(), export_name.to_string()));
    }
    if let Some((target_path, orig_name)) = meta.re_exports.get(export_name) {
        return resolve_export(target_path, orig_name, module_index, depth + 1);
    }
    for star in &meta.star_exports {
        if let Some(found) = resolve_export(star, export_name, module_index, depth + 1) {
            return Some(found);
        }
    }
    None
}

// ---------------------------------------------------------------------------
// AST Helpers
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum CallableBody<'a> {
    Block(&'a FunctionBody<'a>),
    Expr(&'a Expression<'a>),
}

#[derive(Debug, Clone)]
enum ParamSpec {
    Ident(String),
    ObjectDestructured(Vec<(String, String)>),
    Other,
}

#[derive(Debug, Clone)]
struct FunctionDef<'a> {
    params: Vec<ParamSpec>,
    param_type_hints: Vec<Option<String>>,
    body: CallableBody<'a>,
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

fn property_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str().to_string()),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(str::to_string),
        _ => None,
    }
}

fn string_literal_value(expr: &Expression<'_>) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::StringLiteral(s) => s.value.as_str().map(str::to_string),
        Expression::TemplateLiteral(t) if t.expressions.is_empty() => t.quasis.first().map(|q| q.value.raw.as_str().to_string()),
        _ => None,
    }
}

fn expr_path(expr: &Expression<'_>) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => Some(id.name.as_str().to_string()),
        Expression::ThisExpression(_) => Some("this".to_string()),
        Expression::StaticMemberExpression(m) => {
            let base = expr_path(&m.object)?;
            Some(format!("{base}.{}", m.property.name.as_str()))
        }
        Expression::ComputedMemberExpression(m) => {
            let base = expr_path(&m.object)?;
            let prop = string_literal_value(&m.expression)?;
            Some(format!("{base}.{prop}"))
        }
        Expression::ChainExpression(c) => match &c.expression {
            ChainElement::StaticMemberExpression(m) => {
                let base = expr_path(&m.object)?;
                Some(format!("{base}.{}", m.property.name.as_str()))
            }
            ChainElement::ComputedMemberExpression(m) => {
                let base = expr_path(&m.object)?;
                let prop = string_literal_value(&m.expression)?;
                Some(format!("{base}.{prop}"))
            }
            _ => None,
        },
        _ => None,
    }
}

fn extract_params(params: &FormalParameters<'_>) -> (Vec<ParamSpec>, Vec<Option<String>>) {
    let mut specs = Vec::new();
    let mut type_hints = Vec::new();
    for item in &params.items {
        let hint = item.type_annotation.as_ref().and_then(|t| ts_type_name(&t.type_annotation));
        type_hints.push(hint);
        match &item.pattern {
            BindingPattern::BindingIdentifier(id) => specs.push(ParamSpec::Ident(id.name.as_str().to_string())),
            BindingPattern::ObjectPattern(obj) => {
                let mut pairs = Vec::new();
                for prop in &obj.properties {
                    if let Some(key) = property_key_name(&prop.key)
                        && let BindingPattern::BindingIdentifier(id) = &prop.value
                    {
                        pairs.push((key, id.name.as_str().to_string()));
                    }
                }
                specs.push(ParamSpec::ObjectDestructured(pairs));
            }
            BindingPattern::AssignmentPattern(assign) => match &assign.left {
                BindingPattern::BindingIdentifier(id) => specs.push(ParamSpec::Ident(id.name.as_str().to_string())),
                BindingPattern::ObjectPattern(obj) => {
                    let mut pairs = Vec::new();
                    for prop in &obj.properties {
                        if let Some(key) = property_key_name(&prop.key)
                            && let BindingPattern::BindingIdentifier(id) = &prop.value
                        {
                            pairs.push((key, id.name.as_str().to_string()));
                        }
                    }
                    specs.push(ParamSpec::ObjectDestructured(pairs));
                }
                _ => specs.push(ParamSpec::Other),
            },
            _ => specs.push(ParamSpec::Other),
        }
    }
    (specs, type_hints)
}

fn ts_type_name(ty: &TSType<'_>) -> Option<String> {
    match ty {
        TSType::TSTypeReference(r) => match &r.type_name {
            oxc_ast::ast::TSTypeName::IdentifierReference(id) => Some(id.name.as_str().to_string()),
            oxc_ast::ast::TSTypeName::QualifiedName(q) => Some(q.right.name.as_str().to_string()),
            oxc_ast::ast::TSTypeName::ThisExpression(_) => None,
        },
        _ => None,
    }
}

fn make_site(path: &str, text: &str, lines: &LineIndex<'_>, span: Span, label: impl Into<String>) -> CompletionSite {
    let loc = lines.span(span.start, span.end);
    let start = (span.start as usize).min(text.len());
    let end = (span.end as usize).min(text.len()).max(start);
    let raw = &text[start..end];
    let single_line = raw.lines().next().unwrap_or("").trim();
    let excerpt = if single_line.chars().count() > 110 {
        let mut s: String = single_line.chars().take(109).collect();
        s.push('…');
        s
    } else {
        single_line.to_string()
    };
    CompletionSite { path: path.to_string(), line: loc.line, column: loc.column, label: label.into(), excerpt }
}

fn arrow_body_stmts<'a>(body: &'a ArrowFunctionBody<'a>) -> Option<&'a [Statement<'a>]> {
    match body {
        ArrowFunctionBody::FunctionBody(fb) => Some(fb.statements.as_slice()),
        _ => None,
    }
}

fn arrow_to_callable_body<'a>(arrow: &'a oxc_ast::ast::ArrowFunctionExpression<'a>) -> CallableBody<'a> {
    match &arrow.body {
        ArrowFunctionBody::FunctionBody(fb) => CallableBody::Block(fb),
        other => {
            if let Some(expr) = other.as_expression() {
                CallableBody::Expr(expr)
            } else {
                unreachable!("ArrowFunctionBody is either FunctionBody or Expression")
            }
        }
    }
}

fn collect_module_functions<'a>(program: &'a oxc_ast::ast::Program<'a>) -> BTreeMap<String, FunctionDef<'a>> {
    let mut out = BTreeMap::new();
    for stmt in &program.body {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id
                    && let Some(body) = &f.body
                {
                    let (params, param_type_hints) = extract_params(&f.params);
                    out.insert(id.name.as_str().to_string(), FunctionDef { params, param_type_hints, body: CallableBody::Block(body) });
                }
            }
            Statement::VariableDeclaration(v) => {
                collect_var_functions(v, &mut out);
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id
                        && let Some(body) = &f.body
                    {
                        let (params, param_type_hints) = extract_params(&f.params);
                        out.insert(id.name.as_str().to_string(), FunctionDef { params, param_type_hints, body: CallableBody::Block(body) });
                    }
                }
                Declaration::VariableDeclaration(v) => collect_var_functions(v, &mut out),
                _ => {}
            },
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    if let Some(body) = &f.body {
                        let (params, param_type_hints) = extract_params(&f.params);
                        let name = f.id.as_ref().map_or_else(|| "default".to_string(), |i| i.name.as_str().to_string());
                        let def = FunctionDef { params, param_type_hints, body: CallableBody::Block(body) };
                        out.insert("default".to_string(), def.clone());
                        if name != "default" {
                            out.insert(name, def);
                        }
                    }
                }
                ExportDefaultDeclarationKind::ArrowFunctionExpression(a) => {
                    let (params, param_type_hints) = extract_params(&a.params);
                    let body = arrow_to_callable_body(a);
                    out.insert("default".to_string(), FunctionDef { params, param_type_hints, body });
                }
                _ => {}
            },
            _ => {}
        }
    }
    out
}

fn collect_var_functions<'a>(v: &'a VariableDeclaration<'a>, out: &mut BTreeMap<String, FunctionDef<'a>>) {
    for d in &v.declarations {
        let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
        let Some(init) = &d.init else { continue };
        let name = id.name.as_str().to_string();
        match unwrap_expr(init) {
            Expression::ArrowFunctionExpression(a) => {
                let (params, param_type_hints) = extract_params(&a.params);
                out.insert(name, FunctionDef { params, param_type_hints, body: arrow_to_callable_body(a) });
            }
            Expression::FunctionExpression(f) => {
                if let Some(body) = &f.body {
                    let (params, param_type_hints) = extract_params(&f.params);
                    out.insert(name, FunctionDef { params, param_type_hints, body: CallableBody::Block(body) });
                }
            }
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// File Candidate Extraction
// ---------------------------------------------------------------------------

struct EnclosingContext<'a> {
    fn_name: String,
    fn_param_type_hints: Vec<Option<String>>,
    enclosing_inits: BTreeMap<String, &'a Expression<'a>>,
    enclosing_fns: BTreeMap<String, FunctionDef<'a>>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PromiseContract {
    HandlerCompletes,
    AuxiliaryFinishField,
}

fn extract_file_candidates(
    path: &str,
    text: &str,
    digest: &str,
    all_sources: &BTreeMap<String, (String, String)>,
    module_index: &BTreeMap<String, ModuleMeta>,
) -> Vec<ResponseCompletionCandidateIr> {
    let alloc = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&alloc, text, source_type).parse();
    let lines = LineIndex::new(text);
    let module_fns = collect_module_functions(&parsed.program);

    let mut out = Vec::new();
    for (fn_name, def) in &module_fns {
        match def.body {
            CallableBody::Block(body) => {
                let ctx = EnclosingContext {
                    fn_name: fn_name.clone(),
                    fn_param_type_hints: def.param_type_hints.clone(),
                    enclosing_inits: collect_block_var_inits(&body.statements),
                    enclosing_fns: collect_block_local_fns(&body.statements),
                };
                scan_statements_for_promise(
                    &body.statements,
                    &ctx,
                    path,
                    text,
                    digest,
                    &lines,
                    &module_fns,
                    all_sources,
                    module_index,
                    &mut out,
                );
            }
            CallableBody::Expr(expr) => {
                if let Expression::NewExpression(ne) = unwrap_expr(expr)
                    && is_new_promise(ne)
                {
                    let ctx = EnclosingContext {
                        fn_name: fn_name.clone(),
                        fn_param_type_hints: def.param_type_hints.clone(),
                        enclosing_inits: BTreeMap::new(),
                        enclosing_fns: BTreeMap::new(),
                    };
                    if let Some(cand) = analyze_promise_executor(
                        ne,
                        PromiseContract::HandlerCompletes,
                        &ctx,
                        path,
                        text,
                        digest,
                        &lines,
                        &module_fns,
                        all_sources,
                        module_index,
                    ) {
                        out.push(cand);
                    }
                }
            }
        }
    }

    // Also scan class methods in the file.
    for stmt in &parsed.program.body {
        let class_opt = match stmt {
            Statement::ClassDeclaration(c) => Some(c.as_ref()),
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::ClassDeclaration(c) => Some(c.as_ref()),
                _ => None,
            },
            Statement::ExportDefaultDeclaration(e) => match &e.declaration {
                ExportDefaultDeclarationKind::ClassDeclaration(c) => Some(c.as_ref()),
                _ => None,
            },
            _ => None,
        };
        if let Some(cls) = class_opt {
            let cls_name = cls.id.as_ref().map_or("AnonymousClass", |i| i.name.as_str());
            for el in &cls.body.body {
                if let ClassElement::MethodDefinition(m) = el
                    && let Some(body) = &m.value.body
                {
                    let m_name = property_key_name(&m.key).unwrap_or_else(|| "method".to_string());
                    let (_, hints) = extract_params(&m.value.params);
                    let ctx = EnclosingContext {
                        fn_name: format!("{cls_name}.{m_name}"),
                        fn_param_type_hints: hints,
                        enclosing_inits: collect_block_var_inits(&body.statements),
                        enclosing_fns: collect_block_local_fns(&body.statements),
                    };
                    scan_statements_for_promise(
                        &body.statements,
                        &ctx,
                        path,
                        text,
                        digest,
                        &lines,
                        &module_fns,
                        all_sources,
                        module_index,
                        &mut out,
                    );
                }
            }
        }
    }

    out
}

fn collect_block_var_inits<'a>(stmts: &'a [Statement<'a>]) -> BTreeMap<String, &'a Expression<'a>> {
    let mut map = BTreeMap::new();
    for s in stmts {
        if let Statement::VariableDeclaration(v) = s {
            for d in &v.declarations {
                if let BindingPattern::BindingIdentifier(id) = &d.id
                    && let Some(init) = &d.init
                {
                    map.insert(id.name.as_str().to_string(), init);
                }
            }
        }
    }
    map
}

fn collect_block_local_fns<'a>(stmts: &'a [Statement<'a>]) -> BTreeMap<String, FunctionDef<'a>> {
    let mut map = BTreeMap::new();
    for s in stmts {
        match s {
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id
                    && let Some(body) = &f.body
                {
                    let (params, hints) = extract_params(&f.params);
                    map.insert(
                        id.name.as_str().to_string(),
                        FunctionDef { params, param_type_hints: hints, body: CallableBody::Block(body) },
                    );
                }
            }
            Statement::VariableDeclaration(v) => collect_var_functions(v, &mut map),
            _ => {}
        }
    }
    map
}

#[allow(clippy::too_many_arguments)]
fn scan_statements_for_promise<'a>(
    stmts: &'a [Statement<'a>],
    ctx: &EnclosingContext<'a>,
    path: &str,
    text: &str,
    digest: &str,
    lines: &LineIndex<'_>,
    module_fns: &BTreeMap<String, FunctionDef<'a>>,
    all_sources: &BTreeMap<String, (String, String)>,
    module_index: &BTreeMap<String, ModuleMeta>,
    out: &mut Vec<ResponseCompletionCandidateIr>,
) {
    let mut returned_vars: BTreeSet<String> = BTreeSet::new();
    let mut auxiliary_vars: BTreeSet<String> = BTreeSet::new();
    for s in stmts {
        if let Statement::ReturnStatement(ret) = s
            && let Some(arg) = &ret.argument
        {
            match unwrap_expr(arg) {
                Expression::Identifier(id) => {
                    returned_vars.insert(id.name.as_str().to_string());
                }
                Expression::ObjectExpression(obj) => {
                    for p in &obj.properties {
                        if let ObjectPropertyKind::ObjectProperty(prop) = p
                            && let Expression::Identifier(id) = unwrap_expr(&prop.value)
                        {
                            auxiliary_vars.insert(id.name.as_str().to_string());
                        }
                    }
                }
                _ => {}
            }
        }
    }

    for s in stmts {
        match s {
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    match unwrap_expr(arg) {
                        Expression::NewExpression(ne) if is_new_promise(ne) => {
                            if let Some(cand) = analyze_promise_executor(
                                ne,
                                PromiseContract::HandlerCompletes,
                                ctx,
                                path,
                                text,
                                digest,
                                lines,
                                module_fns,
                                all_sources,
                                module_index,
                            ) {
                                out.push(cand);
                            }
                        }
                        Expression::ObjectExpression(obj) => {
                            for p in &obj.properties {
                                if let ObjectPropertyKind::ObjectProperty(prop) = p
                                    && let Expression::NewExpression(ne) = unwrap_expr(&prop.value)
                                    && is_new_promise(ne)
                                    && let Some(cand) = analyze_promise_executor(
                                        ne,
                                        PromiseContract::AuxiliaryFinishField,
                                        ctx,
                                        path,
                                        text,
                                        digest,
                                        lines,
                                        module_fns,
                                        all_sources,
                                        module_index,
                                    )
                                {
                                    out.push(cand);
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::AwaitExpression(aw) = unwrap_expr(&es.expression)
                    && let Expression::NewExpression(ne) = unwrap_expr(&aw.argument)
                    && is_new_promise(ne)
                    && let Some(cand) = analyze_promise_executor(
                        ne,
                        PromiseContract::HandlerCompletes,
                        ctx,
                        path,
                        text,
                        digest,
                        lines,
                        module_fns,
                        all_sources,
                        module_index,
                    )
                {
                    out.push(cand);
                }
            }
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    let Some(init) = &d.init else { continue };
                    let (ne_opt, contract) = match unwrap_expr(init) {
                        Expression::NewExpression(ne) if is_new_promise(ne) => {
                            let c = if let BindingPattern::BindingIdentifier(id) = &d.id {
                                if auxiliary_vars.contains(id.name.as_str()) && !returned_vars.contains(id.name.as_str()) {
                                    PromiseContract::AuxiliaryFinishField
                                } else {
                                    PromiseContract::HandlerCompletes
                                }
                            } else {
                                PromiseContract::HandlerCompletes
                            };
                            (Some(ne), c)
                        }
                        Expression::AwaitExpression(aw) => {
                            if let Expression::NewExpression(ne) = unwrap_expr(&aw.argument)
                                && is_new_promise(ne)
                            {
                                (Some(ne), PromiseContract::HandlerCompletes)
                            } else {
                                (None, PromiseContract::HandlerCompletes)
                            }
                        }
                        _ => (None, PromiseContract::HandlerCompletes),
                    };
                    if let Some(ne) = ne_opt
                        && let Some(cand) =
                            analyze_promise_executor(ne, contract, ctx, path, text, digest, lines, module_fns, all_sources, module_index)
                    {
                        out.push(cand);
                    }
                }
            }
            Statement::BlockStatement(b) => {
                scan_statements_for_promise(&b.body, ctx, path, text, digest, lines, module_fns, all_sources, module_index, out);
            }
            Statement::TryStatement(t) => {
                scan_statements_for_promise(&t.block.body, ctx, path, text, digest, lines, module_fns, all_sources, module_index, out);
                if let Some(h) = &t.handler {
                    scan_statements_for_promise(&h.body.body, ctx, path, text, digest, lines, module_fns, all_sources, module_index, out);
                }
            }
            Statement::IfStatement(ifs) => {
                if let Statement::BlockStatement(b) = &ifs.consequent {
                    scan_statements_for_promise(&b.body, ctx, path, text, digest, lines, module_fns, all_sources, module_index, out);
                }
                if let Some(Statement::BlockStatement(b)) = &ifs.alternate {
                    scan_statements_for_promise(&b.body, ctx, path, text, digest, lines, module_fns, all_sources, module_index, out);
                }
            }
            _ => {}
        }
    }
}

fn is_new_promise(ne: &oxc_ast::ast::NewExpression<'_>) -> bool {
    match unwrap_expr(&ne.callee) {
        Expression::Identifier(id) => id.name.as_str() == "Promise",
        Expression::StaticMemberExpression(m) => {
            m.property.name.as_str() == "Promise"
                && matches!(unwrap_expr(&m.object), Expression::Identifier(o) if o.name.as_str() == "globalThis")
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Core Executor Analysis
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ResolverBinding {
    Resolve,
    Reject,
    ThunkResolve,
    ThunkReject,
    UninvokedThunk,
}

impl ResolverBinding {
    fn direct_action(self) -> SettlementAction {
        match self {
            Self::Resolve | Self::ThunkResolve => SettlementAction::Resolve,
            Self::Reject | Self::ThunkReject => SettlementAction::Reject,
            Self::UninvokedThunk => SettlementAction::UninvokedResolverRef,
        }
    }
}

struct ResolverTable {
    bindings: BTreeMap<String, ResolverBinding>,
    accounted_spans: BTreeSet<(u32, u32)>,
}

impl ResolverTable {
    fn new(resolve_name: &str, reject_name: Option<&str>) -> Self {
        let mut bindings = BTreeMap::new();
        bindings.insert(resolve_name.to_string(), ResolverBinding::Resolve);
        if let Some(rej) = reject_name {
            bindings.insert(rej.to_string(), ResolverBinding::Reject);
        }
        Self { bindings, accounted_spans: BTreeSet::new() }
    }

    fn mark_accounted(&mut self, span: Span) {
        self.accounted_spans.insert((span.start, span.end));
    }

    fn is_tracked(&self, name: &str) -> bool {
        self.bindings.contains_key(name)
    }

    fn get(&self, name: &str) -> Option<ResolverBinding> {
        self.bindings.get(name).copied()
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_promise_executor<'a>(
    new_promise: &'a oxc_ast::ast::NewExpression<'a>,
    contract: PromiseContract,
    ctx: &EnclosingContext<'a>,
    path: &str,
    text: &str,
    digest: &str,
    lines: &LineIndex<'_>,
    module_fns: &BTreeMap<String, FunctionDef<'a>>,
    all_sources: &BTreeMap<String, (String, String)>,
    module_index: &BTreeMap<String, ModuleMeta>,
) -> Option<ResponseCompletionCandidateIr> {
    let first_arg = new_promise.arguments.first()?;
    let exec_expr = first_arg.as_expression()?;
    let (exec_params, exec_stmts) = match unwrap_expr(exec_expr) {
        Expression::ArrowFunctionExpression(a) => (&a.params, arrow_body_stmts(&a.body)?),
        Expression::FunctionExpression(f) => (&f.params, f.body.as_ref()?.statements.as_slice()),
        _ => return None,
    };

    let (param_specs, _) = extract_params(exec_params);
    let resolve_name = match param_specs.first() {
        Some(ParamSpec::Ident(name)) => name.clone(),
        _ => return None,
    };
    let reject_name = match param_specs.get(1) {
        Some(ParamSpec::Ident(name)) => Some(name.clone()),
        _ => None,
    };

    let mut table = ResolverTable::new(&resolve_name, reject_name.as_deref());
    let mut exec_inits = ctx.enclosing_inits.clone();
    for (k, v) in collect_block_var_inits(exec_stmts) {
        exec_inits.insert(k, v);
    }
    let mut exec_fns = ctx.enclosing_fns.clone();
    for (k, v) in collect_block_local_fns(exec_stmts) {
        exec_fns.insert(k, v);
    }

    collect_resolver_aliases(exec_stmts, &mut table);

    let mut listener_settlements: Vec<ListenerSettlementIr> = Vec::new();
    let mut response_expr: Option<String> = None;
    let mut listener_count: usize = 0;
    let mut sites: Vec<CompletionSite> = Vec::new();
    let mut blocking_reasons: Vec<String> = Vec::new();

    sites.push(make_site(path, text, lines, new_promise.span, "outer completion promise"));

    scan_executor_listeners(exec_stmts, &mut table, path, text, lines, &mut response_expr, &mut listener_count, &mut listener_settlements);

    let finish_site = listener_settlements.iter().find(|ls| ls.event_name == "finish")?.site.clone();
    let response_expr = response_expr?;
    sites.push(finish_site);
    for ls in &listener_settlements {
        if ls.event_name != "finish" {
            sites.push(ls.site.clone());
        }
    }

    for hint in &ctx.fn_param_type_hints {
        if let Some(t) = hint
            && CUSTOM_RESPONSE_TYPE_HINTS.contains(&t.as_str())
        {
            blocking_reasons.push(format!("custom response semantics: parameter has `{t}` type (not HTTP/1 ServerResponse)"));
        }
    }
    if has_custom_response_patching(exec_stmts, &response_expr, module_index.get(path)) {
        blocking_reasons.push("custom response semantics: response emitter or `end`/`writableEnded` is patched or overridden".to_string());
    }

    if contract == PromiseContract::AuxiliaryFinishField {
        blocking_reasons.push(
            "intentional wait-for-successful-transmission-only contract: promise is exposed as an auxiliary field rather than handler completion"
                .to_string(),
        );
    }

    let mut source_digests: BTreeMap<String, String> = BTreeMap::new();
    source_digests.insert(path.to_string(), digest.to_string());

    let inner_job_loc = find_inner_async_job(
        exec_stmts,
        &exec_inits,
        &exec_fns,
        path,
        text,
        lines,
        module_fns,
        all_sources,
        module_index,
        &mut blocking_reasons,
        &mut sites,
    );

    let mut chain_steps: Vec<ChainStepIr> = Vec::new();
    let mut inner_job_direct_settle = SettlementAction::None;
    let mut abort_link: Option<AbortLinkIr> = None;
    let mut writer: Option<StreamingWriterIr> = None;

    let mut exec_res_aliases = BTreeSet::new();
    exec_res_aliases.insert(response_expr.clone());
    if let Some((al, extra_listeners)) = find_inline_abort_link(exec_stmts, &exec_res_aliases, path, text, lines) {
        listener_count += extra_listeners;
        sites.push(al.site.clone());
        abort_link = Some(al);
    }

    if let Some(job) = inner_job_loc {
        for raw_step in &job.chain_calls {
            let step = classify_chain_step(raw_step, &mut table, path, text, lines, &mut blocking_reasons);
            match &step {
                ChainStepIr::Finally { site, .. } | ChainStepIr::Catch { site, .. } | ChainStepIr::Then { site, .. } => {
                    if step_touches_resolver(&step) {
                        sites.push(site.clone());
                    }
                }
            }
            chain_steps.push(step);
        }

        inner_job_direct_settle = scan_body_for_direct_resolver_calls(job.body_stmts, &mut table);

        let trace = trace_inner_job(
            job.body_stmts,
            &response_expr,
            abort_link.clone(),
            path,
            text,
            lines,
            module_fns,
            all_sources,
            module_index,
            &mut source_digests,
        );
        listener_count += trace.extra_listeners;
        if abort_link.is_none()
            && let Some(al) = trace.abort_link
        {
            sites.push(al.site.clone());
            abort_link = Some(al);
        }
        if let Some(w) = trace.writer {
            for s in &w.sites {
                sites.push(s.clone());
            }
            if let Some(reason) = &w.may_never_exit_reason {
                blocking_reasons.push(reason.clone());
            }
            if w.abort_handling == AbortHandling::Uncertain {
                blocking_reasons.push("uncertain abort cleanup: catch predicate for AbortError cannot be proved".to_string());
            }
            writer = Some(w);
        }
        blocking_reasons.extend(trace.blocking_reasons);
    } else if blocking_reasons.is_empty() {
        if has_detached_work_spawn(exec_stmts) {
            blocking_reasons
                .push("detached background work: response writing is scheduled outside the paired request-abort lifecycle".to_string());
        } else {
            blocking_reasons.push(
                "intentional wait-for-successful-transmission-only contract: no paired inner streaming response writer job found"
                    .to_string(),
            );
        }
    }

    let escaped = find_escaped_resolver_refs(exec_stmts, &table);
    if !escaped.is_empty() {
        blocking_reasons
            .push(format!("hidden or escaped resolver holder: `{}` escapes to an unmodeled sink or closure", escaped.join(", ")));
    }

    if listener_count > MAX_LISTENERS {
        blocking_reasons.push(format!("exceeds {MAX_LISTENERS}-listener bound ({listener_count} listeners registered on response)"));
    }

    if blocking_reasons.is_empty() {
        match &abort_link {
            None => blocking_reasons.push("uncertain abort cleanup: no paired AbortController close-abort linkage found".to_string()),
            Some(al) if !al.aborts_on_premature_close => {
                blocking_reasons.push("uncertain abort cleanup: close listener does not provably abort on premature close".to_string());
            }
            Some(al) if al.close_guard == EventGuard::Unknown => {
                blocking_reasons.push("uncertain abort cleanup: close-abort guard depends on an unresolved condition".to_string());
            }
            _ => {}
        }
        match &writer {
            None => blocking_reasons.push("no paired streaming response writer (`pipeTo` or chunk write loop) found".to_string()),
            Some(w) if !w.has_pipe_to && !w.has_res_write => {
                blocking_reasons.push("no streaming response write or pipeTo found in inner writer".to_string());
            }
            Some(w) if w.has_pipe_to && !w.pipe_receives_signal => {
                blocking_reasons.push("inner job may never exit: `pipeTo` does not receive the paired AbortSignal".to_string());
            }
            Some(w) if w.has_drain_wait && !w.drain_wakes_on_close_or_abort => {
                blocking_reasons.push("inner job may never exit: blocked drain waiter does not wake on `close` or `abort`".to_string());
            }
            Some(w) if !w.has_finally_end => {
                blocking_reasons
                    .push("uncertain response finalization: streaming writer does not guarantee `res.end()` in `finally`".to_string());
            }
            _ => {}
        }
    }

    for ls in &listener_settlements {
        if ls.guard == EventGuard::Unknown && ls.action.settles() {
            blocking_reasons.push(format!("uncertain settlement condition on `{}` listener", ls.event_name));
        }
    }

    let mut seen_reasons = BTreeSet::new();
    blocking_reasons.retain(|r| seen_reasons.insert(r.clone()));

    Some(ResponseCompletionCandidateIr {
        path: path.to_string(),
        fn_name: ctx.fn_name.clone(),
        response_expr,
        resolve_name,
        reject_name,
        listener_count,
        listener_settlements,
        chain_steps,
        inner_job_direct_settle,
        abort_link,
        writer,
        blocking_reasons,
        sites,
        source_digests: source_digests.into_iter().collect(),
    })
}

fn step_touches_resolver(step: &ChainStepIr) -> bool {
    match step {
        ChainStepIr::Then { on_fulfilled, on_rejected, .. } => {
            *on_fulfilled != SettlementAction::None || *on_rejected != SettlementAction::None
        }
        ChainStepIr::Catch { on_rejected, .. } => *on_rejected != SettlementAction::None,
        ChainStepIr::Finally { on_finally, .. } => *on_finally != SettlementAction::None,
    }
}

fn collect_resolver_aliases(stmts: &[Statement<'_>], table: &mut ResolverTable) {
    for stmt in stmts {
        if let Statement::VariableDeclaration(v) = stmt {
            for d in &v.declarations {
                let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
                let Some(init) = &d.init else { continue };
                let local_name = id.name.as_str().to_string();
                match unwrap_expr(init) {
                    Expression::Identifier(src) => {
                        if let Some(b) = table.get(src.name.as_str()) {
                            table.mark_accounted(src.span);
                            table.bindings.insert(local_name, b);
                        }
                    }
                    Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_) => {
                        let (action, _) = classify_callback_expr(init, None, table);
                        match action {
                            SettlementAction::Resolve => {
                                table.bindings.insert(local_name, ResolverBinding::ThunkResolve);
                                mark_all_tracked_in_expr(init, table);
                            }
                            SettlementAction::Reject => {
                                table.bindings.insert(local_name, ResolverBinding::ThunkReject);
                                mark_all_tracked_in_expr(init, table);
                            }
                            SettlementAction::UninvokedResolverRef => {
                                table.bindings.insert(local_name, ResolverBinding::UninvokedThunk);
                                mark_all_tracked_in_expr(init, table);
                            }
                            SettlementAction::None => {}
                        }
                    }
                    _ => {}
                }
            }
        }
    }
}

fn mark_all_tracked_in_expr(expr: &Expression<'_>, table: &mut ResolverTable) {
    walk_expr(expr, &mut |e| {
        if let Expression::Identifier(id) = e
            && table.is_tracked(id.name.as_str())
        {
            table.mark_accounted(id.span);
        }
    });
}

#[allow(clippy::too_many_arguments)]
fn scan_executor_listeners(
    stmts: &[Statement<'_>],
    table: &mut ResolverTable,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    response_expr: &mut Option<String>,
    listener_count: &mut usize,
    out: &mut Vec<ListenerSettlementIr>,
) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                inspect_listener_call(&es.expression, table, path, text, lines, response_expr, listener_count, out);
            }
            Statement::BlockStatement(b) => {
                scan_executor_listeners(&b.body, table, path, text, lines, response_expr, listener_count, out);
            }
            Statement::IfStatement(ifs) => {
                if let Statement::BlockStatement(b) = &ifs.consequent {
                    scan_executor_listeners(&b.body, table, path, text, lines, response_expr, listener_count, out);
                }
                if let Some(Statement::BlockStatement(b)) = &ifs.alternate {
                    scan_executor_listeners(&b.body, table, path, text, lines, response_expr, listener_count, out);
                }
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn inspect_listener_call(
    expr: &Expression<'_>,
    table: &mut ResolverTable,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    response_expr: &mut Option<String>,
    listener_count: &mut usize,
    out: &mut Vec<ListenerSettlementIr>,
) {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return };
    let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else { return };
    let method = mem.property.name.as_str();
    let once = match method {
        "once" => true,
        "on" | "addListener" => false,
        _ => return,
    };
    let Some(recv) = expr_path(&mem.object) else { return };
    let Some(ev_arg) = call.arguments.first().and_then(Argument::as_expression) else { return };
    let Some(ev_name) = string_literal_value(ev_arg) else { return };
    let Some(cb_arg) = call.arguments.get(1).and_then(Argument::as_expression) else { return };

    if ev_name == "finish" && response_expr.is_none() {
        *response_expr = Some(recv.clone());
    }
    if response_expr.as_deref() != Some(recv.as_str()) {
        return;
    }

    *listener_count += 1;
    let (action, guard) = classify_callback_expr(cb_arg, Some(&recv), table);
    if action != SettlementAction::None {
        mark_all_tracked_in_expr(cb_arg, table);
    }
    let label = format!("response `{ev_name}` listener");
    out.push(ListenerSettlementIr { event_name: ev_name, once, guard, action, site: make_site(path, text, lines, call.span, label) });
}

fn classify_callback_expr(cb: &Expression<'_>, res_expr: Option<&str>, table: &ResolverTable) -> (SettlementAction, EventGuard) {
    match unwrap_expr(cb) {
        Expression::Identifier(id) => match table.get(id.name.as_str()) {
            Some(b) => (b.direct_action(), EventGuard::Always),
            None => (SettlementAction::None, EventGuard::Always),
        },
        Expression::ArrowFunctionExpression(arrow) => {
            let shadowed = collect_param_names(&arrow.params);
            match &arrow.body {
                ArrowFunctionBody::FunctionBody(fb) => classify_callback_stmts(&fb.statements, res_expr, &shadowed, table),
                other => other.as_expression().map_or((SettlementAction::None, EventGuard::Always), |expr| {
                    (classify_callback_return_expr(expr, &shadowed, table), EventGuard::Always)
                }),
            }
        }
        Expression::FunctionExpression(f) => {
            let shadowed = collect_param_names(&f.params);
            if let Some(body) = &f.body {
                classify_callback_stmts(&body.statements, res_expr, &shadowed, table)
            } else {
                (SettlementAction::None, EventGuard::Always)
            }
        }
        _ => (SettlementAction::None, EventGuard::Always),
    }
}

fn collect_param_names(params: &FormalParameters<'_>) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    for item in &params.items {
        collect_binding_names(&item.pattern, &mut names);
    }
    names
}

fn collect_binding_names(pat: &BindingPattern<'_>, out: &mut BTreeSet<String>) {
    match pat {
        BindingPattern::BindingIdentifier(id) => {
            out.insert(id.name.as_str().to_string());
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
        BindingPattern::AssignmentPattern(a) => collect_binding_names(&a.left, out),
    }
}

fn classify_callback_return_expr(expr: &Expression<'_>, shadowed: &BTreeSet<String>, table: &ResolverTable) -> SettlementAction {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            if let Expression::Identifier(id) = unwrap_expr(&call.callee)
                && !shadowed.contains(id.name.as_str())
                && let Some(b) = table.get(id.name.as_str())
            {
                return b.direct_action();
            }
            SettlementAction::None
        }
        Expression::Identifier(id) if !shadowed.contains(id.name.as_str()) => {
            if table.is_tracked(id.name.as_str()) {
                SettlementAction::UninvokedResolverRef
            } else {
                SettlementAction::None
            }
        }
        _ => SettlementAction::None,
    }
}

fn classify_callback_stmts(
    stmts: &[Statement<'_>],
    res_expr: Option<&str>,
    shadowed: &BTreeSet<String>,
    table: &ResolverTable,
) -> (SettlementAction, EventGuard) {
    let mut pending_guard = EventGuard::Always;
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                let act = classify_callback_return_expr(&es.expression, shadowed, table);
                if act != SettlementAction::None {
                    return (act, pending_guard);
                }
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    let act = classify_callback_return_expr(arg, shadowed, table);
                    if act != SettlementAction::None {
                        return (act, pending_guard);
                    }
                }
            }
            Statement::IfStatement(ifs) => {
                let cond_guard = classify_writable_ended_guard(&ifs.test, res_expr);
                let cons_stmts = stmt_as_slice(&ifs.consequent);
                let (cons_act, _) = classify_callback_stmts(cons_stmts, res_expr, shadowed, table);
                if cons_act != SettlementAction::None {
                    return (cons_act, cond_guard);
                }
                if block_always_returns(cons_stmts) {
                    pending_guard = invert_guard(cond_guard);
                }
            }
            Statement::BlockStatement(b) => {
                let (act, g) = classify_callback_stmts(&b.body, res_expr, shadowed, table);
                if act != SettlementAction::None {
                    return (act, combine_guards(pending_guard, g));
                }
            }
            _ => {}
        }
    }
    (SettlementAction::None, EventGuard::Always)
}

fn stmt_as_slice<'a>(stmt: &'a Statement<'a>) -> &'a [Statement<'a>] {
    match stmt {
        Statement::BlockStatement(b) => b.body.as_slice(),
        other => std::slice::from_ref(other),
    }
}

fn block_always_returns(stmts: &[Statement<'_>]) -> bool {
    stmts.iter().any(|s| matches!(s, Statement::ReturnStatement(_)))
}

fn classify_writable_ended_guard(test: &Expression<'_>, res_expr: Option<&str>) -> EventGuard {
    let is_ended_read = |e: &Expression<'_>| -> bool {
        if let Some(p) = expr_path(e) {
            if let Some(r) = res_expr {
                return p == format!("{r}.writableEnded") || p.ends_with(".writableEnded");
            }
            return p.ends_with(".writableEnded");
        }
        false
    };
    match unwrap_expr(test) {
        e if is_ended_read(e) => EventGuard::OnlyWhenEnded,
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot && is_ended_read(&u.argument) => {
            EventGuard::OnlyWhenNotEnded
        }
        Expression::BinaryExpression(b) => {
            let matches_eq = matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality);
            let matches_neq = matches!(b.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality);
            if matches_eq || matches_neq {
                let bool_val = if is_ended_read(&b.left) {
                    bool_literal(&b.right)
                } else if is_ended_read(&b.right) {
                    bool_literal(&b.left)
                } else {
                    None
                };
                if let Some(v) = bool_val {
                    let wants_ended = if matches_eq { v } else { !v };
                    return if wants_ended { EventGuard::OnlyWhenEnded } else { EventGuard::OnlyWhenNotEnded };
                }
            }
            EventGuard::Unknown
        }
        _ => EventGuard::Unknown,
    }
}

fn bool_literal(expr: &Expression<'_>) -> Option<bool> {
    match unwrap_expr(expr) {
        Expression::BooleanLiteral(b) => Some(b.value),
        _ => None,
    }
}

fn invert_guard(g: EventGuard) -> EventGuard {
    match g {
        EventGuard::OnlyWhenEnded => EventGuard::OnlyWhenNotEnded,
        EventGuard::OnlyWhenNotEnded => EventGuard::OnlyWhenEnded,
        EventGuard::Always => EventGuard::Always,
        EventGuard::Unknown => EventGuard::Unknown,
    }
}

fn combine_guards(a: EventGuard, b: EventGuard) -> EventGuard {
    match (a, b) {
        (EventGuard::Always, x) | (x, EventGuard::Always) => x,
        (x, y) if x == y => x,
        _ => EventGuard::Unknown,
    }
}

// ---------------------------------------------------------------------------
// Inner Async Job & Middleware Discovery
// ---------------------------------------------------------------------------

struct RawChainCall<'a> {
    method: &'static str,
    args: &'a [Argument<'a>],
    span: Span,
}

struct InnerJobLocation<'a> {
    body_stmts: &'a [Statement<'a>],
    chain_calls: Vec<RawChainCall<'a>>,
}

#[allow(clippy::too_many_arguments)]
fn find_inner_async_job<'a>(
    exec_stmts: &'a [Statement<'a>],
    exec_inits: &BTreeMap<String, &'a Expression<'a>>,
    exec_fns: &BTreeMap<String, FunctionDef<'a>>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    module_fns: &BTreeMap<String, FunctionDef<'a>>,
    all_sources: &BTreeMap<String, (String, String)>,
    module_index: &BTreeMap<String, ModuleMeta>,
    blocking_reasons: &mut Vec<String>,
    sites: &mut Vec<CompletionSite>,
) -> Option<InnerJobLocation<'a>> {
    for stmt in exec_stmts {
        let expr = match stmt {
            Statement::ReturnStatement(r) => r.argument.as_ref(),
            Statement::ExpressionStatement(es) => Some(&es.expression),
            _ => None,
        };
        let Some(expr) = expr else { continue };
        let expr = match unwrap_expr(expr) {
            Expression::UnaryExpression(u) if u.operator == UnaryOperator::Void => &u.argument,
            other => other,
        };

        if let Some(job) = extract_chained_async_job(expr, path, module_fns, exec_fns, all_sources, module_index) {
            return Some(job);
        }

        if let Expression::CallExpression(call) = unwrap_expr(expr) {
            for (arg_idx, arg) in call.arguments.iter().enumerate() {
                let Some(arg_expr) = arg.as_expression() else { continue };
                let cb_stmts = match unwrap_expr(arg_expr) {
                    Expression::ArrowFunctionExpression(a) => arrow_body_stmts(&a.body),
                    Expression::FunctionExpression(f) => f.body.as_ref().map(|b| b.statements.as_slice()),
                    _ => None,
                };
                let Some(cb_stmts) = cb_stmts else { continue };

                let mut found_in_cb = None;
                for s in cb_stmts {
                    let e_opt = match s {
                        Statement::ExpressionStatement(es) => Some(&es.expression),
                        Statement::ReturnStatement(r) => r.argument.as_ref(),
                        _ => None,
                    };
                    if let Some(e) = e_opt {
                        let inner_e = match unwrap_expr(e) {
                            Expression::UnaryExpression(u) if u.operator == UnaryOperator::Void => &u.argument,
                            other => other,
                        };
                        if let Some(job) = extract_chained_async_job(inner_e, path, module_fns, exec_fns, all_sources, module_index) {
                            found_in_cb = Some(job);
                            break;
                        }
                    }
                }
                if let Some(job) = found_in_cb {
                    let passes_through = is_proven_default_middleware(&call.callee, arg_idx, exec_inits, exec_fns, module_fns);
                    if !passes_through {
                        if let Some(callee_name) = expr_path(&call.callee)
                            && matches!(callee_name.as_str(), "setTimeout" | "setImmediate" | "queueMicrotask")
                        {
                            blocking_reasons.push(format!(
                                "detached background work: inner job is scheduled via `{callee_name}` outside direct middleware flow"
                            ));
                        } else {
                            blocking_reasons.push(
                                "unproven middleware path: middleware callee has no proven default passthrough invoking `next()`"
                                    .to_string(),
                            );
                        }
                    } else {
                        sites.push(make_site(path, text, lines, call.span, "default middleware invocation"));
                    }
                    return Some(job);
                }
            }
        }
    }
    None
}

fn is_proven_default_middleware<'a>(
    callee: &'a Expression<'a>,
    next_arg_idx: usize,
    exec_inits: &BTreeMap<String, &'a Expression<'a>>,
    exec_fns: &BTreeMap<String, FunctionDef<'a>>,
    module_fns: &BTreeMap<String, FunctionDef<'a>>,
) -> bool {
    match unwrap_expr(callee) {
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            if let Some(init) = exec_inits.get(name) {
                return expr_has_passthrough_default(init, next_arg_idx);
            }
            if let Some(f) = exec_fns.get(name).or_else(|| module_fns.get(name)) {
                return fn_def_calls_param_directly(f, next_arg_idx);
            }
            false
        }
        Expression::LogicalExpression(log) if matches!(log.operator, LogicalOperator::Coalesce | LogicalOperator::Or) => {
            expr_is_passthrough_fn(&log.right, next_arg_idx)
        }
        other => expr_is_passthrough_fn(other, next_arg_idx),
    }
}

fn expr_has_passthrough_default(expr: &Expression<'_>, next_arg_idx: usize) -> bool {
    match unwrap_expr(expr) {
        Expression::LogicalExpression(log) if matches!(log.operator, LogicalOperator::Coalesce | LogicalOperator::Or) => {
            expr_is_passthrough_fn(&log.right, next_arg_idx)
        }
        Expression::ConditionalExpression(c) => {
            expr_is_passthrough_fn(&c.consequent, next_arg_idx) || expr_is_passthrough_fn(&c.alternate, next_arg_idx)
        }
        other => expr_is_passthrough_fn(other, next_arg_idx),
    }
}

fn expr_is_passthrough_fn(expr: &Expression<'_>, next_arg_idx: usize) -> bool {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(a) => {
            let (params, _) = extract_params(&a.params);
            let Some(ParamSpec::Ident(next_name)) = params.get(next_arg_idx) else { return false };
            match &a.body {
                ArrowFunctionBody::FunctionBody(fb) => stmts_call_directly(&fb.statements, next_name),
                other => other.as_expression().is_some_and(|body_expr| is_direct_call_to(body_expr, next_name)),
            }
        }
        Expression::FunctionExpression(f) => {
            let (params, _) = extract_params(&f.params);
            let Some(ParamSpec::Ident(next_name)) = params.get(next_arg_idx) else { return false };
            f.body.as_ref().is_some_and(|b| stmts_call_directly(&b.statements, next_name))
        }
        _ => false,
    }
}

fn fn_def_calls_param_directly(def: &FunctionDef<'_>, param_idx: usize) -> bool {
    let Some(ParamSpec::Ident(param_name)) = def.params.get(param_idx) else { return false };
    match def.body {
        CallableBody::Block(b) => stmts_call_directly(&b.statements, param_name),
        CallableBody::Expr(e) => is_direct_call_to(e, param_name),
    }
}

fn is_direct_call_to(expr: &Expression<'_>, name: &str) -> bool {
    if let Expression::CallExpression(c) = unwrap_expr(expr)
        && let Expression::Identifier(id) = unwrap_expr(&c.callee)
    {
        return id.name.as_str() == name;
    }
    false
}

fn stmts_call_directly(stmts: &[Statement<'_>], name: &str) -> bool {
    stmts.iter().any(|s| match s {
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(|a| is_direct_call_to(a, name)),
        Statement::ExpressionStatement(es) => is_direct_call_to(&es.expression, name),
        _ => false,
    })
}

fn extract_chained_async_job<'a>(
    expr: &'a Expression<'a>,
    path: &str,
    module_fns: &BTreeMap<String, FunctionDef<'a>>,
    exec_fns: &BTreeMap<String, FunctionDef<'a>>,
    all_sources: &BTreeMap<String, (String, String)>,
    module_index: &BTreeMap<String, ModuleMeta>,
) -> Option<InnerJobLocation<'a>> {
    let mut chain_rev: Vec<RawChainCall<'a>> = Vec::new();
    let mut cur = unwrap_expr(expr);

    while let Expression::CallExpression(call) = cur {
        if let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) {
            let m = mem.property.name.as_str();
            if matches!(m, "then" | "catch" | "finally") {
                let static_m = match m {
                    "then" => "then",
                    "catch" => "catch",
                    _ => "finally",
                };
                chain_rev.push(RawChainCall { method: static_m, args: call.arguments.as_slice(), span: call.span });
                cur = unwrap_expr(&mem.object);
                continue;
            }
        }
        break;
    }

    let Expression::CallExpression(root_call) = cur else { return None };
    let body_stmts = match unwrap_expr(&root_call.callee) {
        Expression::ArrowFunctionExpression(a) if a.r#async => arrow_body_stmts(&a.body),
        Expression::FunctionExpression(f) if f.r#async => f.body.as_ref().map(|b| b.statements.as_slice()),
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            if let Some(first_arg) = root_call.arguments.first().and_then(Argument::as_expression) {
                let is_async_cb = match unwrap_expr(first_arg) {
                    Expression::ArrowFunctionExpression(a) if a.r#async => arrow_body_stmts(&a.body),
                    Expression::FunctionExpression(f) if f.r#async => f.body.as_ref().map(|b| b.statements.as_slice()),
                    _ => None,
                };
                if let Some(stmts) = is_async_cb
                    && is_passthrough_runner(name, path, module_fns, exec_fns, all_sources, module_index)
                {
                    Some(stmts)
                } else {
                    None
                }
            } else {
                None
            }
        }
        _ => None,
    }?;

    chain_rev.reverse();
    Some(InnerJobLocation { body_stmts, chain_calls: chain_rev })
}

fn is_passthrough_runner(
    name: &str,
    path: &str,
    module_fns: &BTreeMap<String, FunctionDef<'_>>,
    exec_fns: &BTreeMap<String, FunctionDef<'_>>,
    all_sources: &BTreeMap<String, (String, String)>,
    module_index: &BTreeMap<String, ModuleMeta>,
) -> bool {
    if let Some(f) = exec_fns.get(name).or_else(|| module_fns.get(name)) {
        return fn_def_calls_param_directly(f, 0);
    }
    let Some((target_path, export_name)) = resolve_symbol(path, name, module_index) else { return false };
    let Some((src_text, _)) = all_sources.get(&target_path) else { return false };
    let alloc = Allocator::default();
    let st = SourceType::from_path(&target_path).unwrap_or_default();
    let parsed = Parser::new(&alloc, src_text, st).parse();
    let fns = collect_module_functions(&parsed.program);
    fns.get(&export_name).is_some_and(|f| fn_def_calls_param_directly(f, 0))
}

fn classify_chain_step(
    raw: &RawChainCall<'_>,
    table: &mut ResolverTable,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    blocking_reasons: &mut Vec<String>,
) -> ChainStepIr {
    let site = make_site(path, text, lines, raw.span, format!("promise `.{}` handler", raw.method));
    match raw.method {
        "finally" => {
            let (action, guard) =
                raw.args.first().and_then(Argument::as_expression).map_or((SettlementAction::None, EventGuard::Always), |e| {
                    let res = classify_callback_expr(e, None, table);
                    if res.0 != SettlementAction::None {
                        mark_all_tracked_in_expr(e, table);
                    }
                    res
                });
            if guard == EventGuard::Unknown && action.settles() {
                blocking_reasons.push("uncertain settlement condition in `.finally(...)` handler".to_string());
            }
            ChainStepIr::Finally { on_finally: action, site }
        }
        "catch" => {
            let arg = raw.args.first().and_then(Argument::as_expression);
            let (action, guard) = arg.map_or((SettlementAction::None, EventGuard::Always), |e| {
                let res = classify_callback_expr(e, None, table);
                if res.0 != SettlementAction::None {
                    mark_all_tracked_in_expr(e, table);
                }
                res
            });
            if guard == EventGuard::Unknown && action.settles() {
                blocking_reasons.push("uncertain settlement condition in `.catch(...)` handler".to_string());
            }
            let rethrows = arg.is_some_and(callback_unconditionally_rethrows);
            ChainStepIr::Catch { on_rejected: action, rethrows, site }
        }
        _ => {
            let arg0 = raw.args.first().and_then(Argument::as_expression);
            let arg1 = raw.args.get(1).and_then(Argument::as_expression);
            let (on_fulfilled, g0) = arg0.map_or((SettlementAction::None, EventGuard::Always), |e| {
                let res = classify_callback_expr(e, None, table);
                if res.0 != SettlementAction::None {
                    mark_all_tracked_in_expr(e, table);
                }
                res
            });
            let (on_rejected, g1) = arg1.map_or((SettlementAction::None, EventGuard::Always), |e| {
                let res = classify_callback_expr(e, None, table);
                if res.0 != SettlementAction::None {
                    mark_all_tracked_in_expr(e, table);
                }
                res
            });
            if (g0 == EventGuard::Unknown && on_fulfilled.settles()) || (g1 == EventGuard::Unknown && on_rejected.settles()) {
                blocking_reasons.push("uncertain settlement condition in `.then(...)` handler".to_string());
            }
            ChainStepIr::Then { on_fulfilled, on_rejected, handles_rejection: arg1.is_some(), site }
        }
    }
}

fn callback_unconditionally_rethrows(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(fb) => {
                fb.statements.iter().any(|s| matches!(s, Statement::ThrowStatement(_)))
                    && !fb.statements.iter().any(|s| matches!(s, Statement::ReturnStatement(_)))
            }
            _ => false,
        },
        Expression::FunctionExpression(f) => f.body.as_ref().is_some_and(|b| {
            b.statements.iter().any(|s| matches!(s, Statement::ThrowStatement(_)))
                && !b.statements.iter().any(|s| matches!(s, Statement::ReturnStatement(_)))
        }),
        _ => false,
    }
}

fn scan_body_for_direct_resolver_calls(stmts: &[Statement<'_>], table: &mut ResolverTable) -> SettlementAction {
    let mut found = SettlementAction::None;
    for s in stmts {
        match s {
            Statement::ExpressionStatement(es) => {
                let act = classify_callback_return_expr(&es.expression, &BTreeSet::new(), table);
                if act.settles() {
                    mark_all_tracked_in_expr(&es.expression, table);
                    found = act;
                }
            }
            Statement::TryStatement(t) => {
                if let Some(fin) = &t.finalizer {
                    let act = scan_body_for_direct_resolver_calls(&fin.body, table);
                    if act.settles() {
                        found = act;
                    }
                }
            }
            _ => {}
        }
    }
    found
}

// ---------------------------------------------------------------------------
// Cross-File Inner Job Tracing: AbortController Pairing & Streaming Writer
// ---------------------------------------------------------------------------

struct InnerJobTrace {
    abort_link: Option<AbortLinkIr>,
    writer: Option<StreamingWriterIr>,
    extra_listeners: usize,
    blocking_reasons: Vec<String>,
}

#[allow(clippy::too_many_arguments)]
fn trace_inner_job<'a>(
    stmts: &'a [Statement<'a>],
    response_expr: &str,
    existing_abort_link: Option<AbortLinkIr>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    module_fns: &BTreeMap<String, FunctionDef<'a>>,
    all_sources: &BTreeMap<String, (String, String)>,
    module_index: &BTreeMap<String, ModuleMeta>,
    source_digests: &mut BTreeMap<String, String>,
) -> InnerJobTrace {
    let mut trace = InnerJobTrace { abort_link: existing_abort_link, writer: None, extra_listeners: 0, blocking_reasons: Vec::new() };

    let mut res_aliases: BTreeSet<String> = BTreeSet::new();
    res_aliases.insert(response_expr.to_string());

    let mut signal_exprs: BTreeSet<String> = BTreeSet::new();
    if let Some(al) = &trace.abort_link {
        signal_exprs.insert(format!("{}.signal", al.controller_var));
    }

    collect_local_res_aliases(stmts, &mut res_aliases);
    if trace.abort_link.is_none()
        && let Some((al, extra)) = find_inline_abort_link(stmts, &res_aliases, path, text, lines)
    {
        trace.extra_listeners += extra;
        signal_exprs.insert(format!("{}.signal", al.controller_var));
        trace.abort_link = Some(al);
    }

    if let Some(reason) = find_non_terminating_construct(stmts) {
        trace.blocking_reasons.push(reason);
    }

    if trace.abort_link.is_none() {
        find_abort_link_via_calls(
            stmts,
            &res_aliases,
            &mut signal_exprs,
            path,
            module_fns,
            all_sources,
            module_index,
            source_digests,
            &mut trace,
            0,
        );
    }

    let mut visited = BTreeSet::new();
    let inline_writer = inspect_block_for_writer(
        stmts,
        &res_aliases,
        &signal_exprs,
        path,
        text,
        lines,
        module_fns,
        all_sources,
        module_index,
        source_digests,
        &mut trace.extra_listeners,
        &mut trace.blocking_reasons,
        &mut visited,
        0,
    );
    trace.writer = inline_writer;

    trace
}

fn collect_local_res_aliases(stmts: &[Statement<'_>], res_aliases: &mut BTreeSet<String>) {
    for stmt in stmts {
        if let Statement::VariableDeclaration(v) = stmt {
            for d in &v.declarations {
                let Some(init) = &d.init else { continue };
                match &d.id {
                    BindingPattern::BindingIdentifier(id) => {
                        if let Some(p) = expr_path(init)
                            && res_aliases.contains(&p)
                        {
                            res_aliases.insert(id.name.as_str().to_string());
                        }
                    }
                    BindingPattern::ObjectPattern(obj) => {
                        if let Some(base) = expr_path(init) {
                            for prop in &obj.properties {
                                if let Some(key) = property_key_name(&prop.key)
                                    && let BindingPattern::BindingIdentifier(id) = &prop.value
                                {
                                    let full = format!("{base}.{key}");
                                    if res_aliases.contains(&full) {
                                        res_aliases.insert(id.name.as_str().to_string());
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
}

fn find_inline_abort_link(
    stmts: &[Statement<'_>],
    res_aliases: &BTreeSet<String>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
) -> Option<(AbortLinkIr, usize)> {
    let mut controllers: BTreeMap<String, Span> = BTreeMap::new();
    let mut local_fns: BTreeMap<String, &[Statement<'_>]> = BTreeMap::new();

    collect_controllers_and_locals(stmts, &mut controllers, &mut local_fns);
    if controllers.is_empty() {
        return None;
    }

    let mut extra_listeners = 0usize;
    let mut found: Option<AbortLinkIr> = None;

    scan_stmts_for_close_abort(stmts, res_aliases, &controllers, &local_fns, path, text, lines, &mut extra_listeners, &mut found);

    found.map(|al| (al, extra_listeners))
}

fn collect_controllers_and_locals<'a>(
    stmts: &'a [Statement<'a>],
    controllers: &mut BTreeMap<String, Span>,
    local_fns: &mut BTreeMap<String, &'a [Statement<'a>]>,
) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
                    let Some(init) = &d.init else { continue };
                    match unwrap_expr(init) {
                        Expression::NewExpression(ne) if is_new_abort_controller(ne) => {
                            controllers.insert(id.name.as_str().to_string(), ne.span);
                        }
                        Expression::ArrowFunctionExpression(a) => {
                            if let Some(stmts) = arrow_body_stmts(&a.body) {
                                local_fns.insert(id.name.as_str().to_string(), stmts);
                            }
                        }
                        Expression::FunctionExpression(f) => {
                            if let Some(b) = &f.body {
                                local_fns.insert(id.name.as_str().to_string(), b.statements.as_slice());
                            }
                        }
                        _ => {}
                    }
                }
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id
                    && let Some(b) = &f.body
                {
                    local_fns.insert(id.name.as_str().to_string(), b.statements.as_slice());
                }
            }
            Statement::BlockStatement(b) => collect_controllers_and_locals(&b.body, controllers, local_fns),
            Statement::TryStatement(t) => collect_controllers_and_locals(&t.block.body, controllers, local_fns),
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn scan_stmts_for_close_abort(
    stmts: &[Statement<'_>],
    res_aliases: &BTreeSet<String>,
    controllers: &BTreeMap<String, Span>,
    local_fns: &BTreeMap<String, &[Statement<'_>]>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    extra_listeners: &mut usize,
    found: &mut Option<AbortLinkIr>,
) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                let Expression::CallExpression(call) = unwrap_expr(&es.expression) else { continue };
                let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else { continue };
                if !matches!(mem.property.name.as_str(), "once" | "on" | "addListener") {
                    continue;
                }
                let Some(recv) = expr_path(&mem.object) else { continue };
                if !res_aliases.contains(&recv) {
                    continue;
                }
                *extra_listeners += 1;
                let Some(ev_name) = call.arguments.first().and_then(Argument::as_expression).and_then(string_literal_value) else {
                    continue;
                };
                if ev_name != "close" {
                    continue;
                }
                let Some(cb) = call.arguments.get(1).and_then(Argument::as_expression) else { continue };
                for ac_name in controllers.keys() {
                    if let Some(guard) = callback_aborts_controller(cb, ac_name, &recv, local_fns, 0) {
                        let aborts_on_premature_close = matches!(guard, EventGuard::Always | EventGuard::OnlyWhenNotEnded);
                        *found = Some(AbortLinkIr {
                            controller_var: ac_name.clone(),
                            close_guard: guard,
                            aborts_on_premature_close,
                            site: make_site(path, text, lines, call.span, "response close -> AbortController.abort()"),
                        });
                        break;
                    }
                }
            }
            Statement::BlockStatement(b) => {
                scan_stmts_for_close_abort(&b.body, res_aliases, controllers, local_fns, path, text, lines, extra_listeners, found);
            }
            Statement::TryStatement(t) => {
                scan_stmts_for_close_abort(&t.block.body, res_aliases, controllers, local_fns, path, text, lines, extra_listeners, found);
            }
            Statement::IfStatement(ifs) => {
                scan_stmts_for_close_abort(
                    stmt_as_slice(&ifs.consequent),
                    res_aliases,
                    controllers,
                    local_fns,
                    path,
                    text,
                    lines,
                    extra_listeners,
                    found,
                );
                if let Some(alt) = &ifs.alternate {
                    scan_stmts_for_close_abort(
                        stmt_as_slice(alt),
                        res_aliases,
                        controllers,
                        local_fns,
                        path,
                        text,
                        lines,
                        extra_listeners,
                        found,
                    );
                }
            }
            _ => {}
        }
    }
}

fn is_new_abort_controller(ne: &oxc_ast::ast::NewExpression<'_>) -> bool {
    match unwrap_expr(&ne.callee) {
        Expression::Identifier(id) => id.name.as_str() == "AbortController",
        Expression::StaticMemberExpression(m) => {
            m.property.name.as_str() == "AbortController"
                && matches!(unwrap_expr(&m.object), Expression::Identifier(o) if o.name.as_str() == "globalThis")
        }
        _ => false,
    }
}

fn callback_aborts_controller(
    cb: &Expression<'_>,
    ac_name: &str,
    res_expr: &str,
    local_fns: &BTreeMap<String, &[Statement<'_>]>,
    depth: usize,
) -> Option<EventGuard> {
    if depth >= 4 {
        return None;
    }
    match unwrap_expr(cb) {
        Expression::Identifier(id) => {
            let stmts = local_fns.get(id.name.as_str())?;
            stmts_abort_controller(stmts, ac_name, res_expr, local_fns, depth + 1)
        }
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(fb) => stmts_abort_controller(&fb.statements, ac_name, res_expr, local_fns, depth + 1),
            other => {
                if other.as_expression().is_some_and(|e| expr_calls_abort(e, ac_name, local_fns, depth + 1)) {
                    Some(EventGuard::Always)
                } else {
                    None
                }
            }
        },
        Expression::FunctionExpression(f) => {
            let b = f.body.as_ref()?;
            stmts_abort_controller(&b.statements, ac_name, res_expr, local_fns, depth + 1)
        }
        _ => None,
    }
}

fn stmts_abort_controller(
    stmts: &[Statement<'_>],
    ac_name: &str,
    res_expr: &str,
    local_fns: &BTreeMap<String, &[Statement<'_>]>,
    depth: usize,
) -> Option<EventGuard> {
    if depth >= 5 {
        return None;
    }
    let mut pending_guard = EventGuard::Always;
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                if expr_calls_abort(&es.expression, ac_name, local_fns, depth + 1) {
                    return Some(pending_guard);
                }
            }
            Statement::IfStatement(ifs) => {
                let cond_guard = classify_writable_ended_guard(&ifs.test, Some(res_expr));
                let cons = stmt_as_slice(&ifs.consequent);
                if let Some(inner_g) = stmts_abort_controller(cons, ac_name, res_expr, local_fns, depth + 1) {
                    return Some(combine_guards(cond_guard, inner_g));
                }
                if block_always_returns(cons) {
                    pending_guard = invert_guard(cond_guard);
                }
                if let Some(alt) = &ifs.alternate {
                    let alt_stmts = stmt_as_slice(alt);
                    if let Some(inner_g) = stmts_abort_controller(alt_stmts, ac_name, res_expr, local_fns, depth + 1) {
                        return Some(combine_guards(invert_guard(cond_guard), inner_g));
                    }
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(g) = stmts_abort_controller(&b.body, ac_name, res_expr, local_fns, depth + 1) {
                    return Some(combine_guards(pending_guard, g));
                }
            }
            _ => {}
        }
    }
    None
}

fn expr_calls_abort(expr: &Expression<'_>, ac_name: &str, local_fns: &BTreeMap<String, &[Statement<'_>]>, depth: usize) -> bool {
    if depth >= 5 {
        return false;
    }
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return false };
    match unwrap_expr(&call.callee) {
        Expression::StaticMemberExpression(m) => m.property.name.as_str() == "abort" && expr_path(&m.object).as_deref() == Some(ac_name),
        Expression::Identifier(id) => {
            if let Some(stmts) = local_fns.get(id.name.as_str()) {
                return stmts_abort_controller(stmts, ac_name, "", local_fns, depth + 1).is_some();
            }
            false
        }
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn find_abort_link_via_calls<'a>(
    stmts: &'a [Statement<'a>],
    res_aliases: &BTreeSet<String>,
    signal_exprs: &mut BTreeSet<String>,
    path: &str,
    module_fns: &BTreeMap<String, FunctionDef<'a>>,
    all_sources: &BTreeMap<String, (String, String)>,
    module_index: &BTreeMap<String, ModuleMeta>,
    source_digests: &mut BTreeMap<String, String>,
    trace: &mut InnerJobTrace,
    depth: usize,
) {
    if depth >= MAX_HELPER_DEPTH {
        return;
    }
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    let Some(init) = &d.init else { continue };
                    let call_expr = match unwrap_expr(init) {
                        Expression::AwaitExpression(aw) => unwrap_expr(&aw.argument),
                        other => other,
                    };
                    if let Expression::CallExpression(call) = call_expr
                        && let Some((al, extra, returns_signal_container)) =
                            inspect_call_for_abort_link(call, res_aliases, path, module_fns, all_sources, module_index, source_digests)
                    {
                        trace.extra_listeners += extra;
                        trace.abort_link = Some(al);
                        if let BindingPattern::BindingIdentifier(id) = &d.id {
                            let var = id.name.as_str();
                            if returns_signal_container {
                                signal_exprs.insert(format!("{var}.signal"));
                            }
                            signal_exprs.insert(var.to_string());
                        }
                        return;
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                let call_expr = match unwrap_expr(&es.expression) {
                    Expression::AwaitExpression(aw) => unwrap_expr(&aw.argument),
                    other => other,
                };
                if let Expression::CallExpression(call) = call_expr
                    && let Some((al, extra, _)) =
                        inspect_call_for_abort_link(call, res_aliases, path, module_fns, all_sources, module_index, source_digests)
                {
                    trace.extra_listeners += extra;
                    trace.abort_link = Some(al);
                    return;
                }
            }
            Statement::TryStatement(t) => {
                find_abort_link_via_calls(
                    &t.block.body,
                    res_aliases,
                    signal_exprs,
                    path,
                    module_fns,
                    all_sources,
                    module_index,
                    source_digests,
                    trace,
                    depth + 1,
                );
                if trace.abort_link.is_some() {
                    return;
                }
            }
            Statement::BlockStatement(b) => {
                find_abort_link_via_calls(
                    &b.body,
                    res_aliases,
                    signal_exprs,
                    path,
                    module_fns,
                    all_sources,
                    module_index,
                    source_digests,
                    trace,
                    depth + 1,
                );
                if trace.abort_link.is_some() {
                    return;
                }
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn inspect_call_for_abort_link<'a>(
    call: &'a oxc_ast::ast::CallExpression<'a>,
    res_aliases: &BTreeSet<String>,
    caller_path: &str,
    caller_module_fns: &BTreeMap<String, FunctionDef<'a>>,
    all_sources: &BTreeMap<String, (String, String)>,
    module_index: &BTreeMap<String, ModuleMeta>,
    source_digests: &mut BTreeMap<String, String>,
) -> Option<(AbortLinkIr, usize, bool)> {
    let res_arg_bindings = find_arg_matching_set(call, res_aliases);
    if res_arg_bindings.is_empty() {
        return None;
    }

    let (target_path, fn_name) = resolve_call_target(&call.callee, caller_path, caller_module_fns, module_index)?;
    let (target_text, target_digest) = all_sources.get(&target_path)?;
    let alloc = Allocator::default();
    let st = SourceType::from_path(&target_path).unwrap_or_default();
    let parsed = Parser::new(&alloc, target_text, st).parse();
    let lines = LineIndex::new(target_text);
    let target_fns = collect_module_functions(&parsed.program);
    let def = target_fns.get(&fn_name)?;
    let CallableBody::Block(body) = def.body else { return None };

    let mut inner_res_aliases = bind_callee_aliases(&def.params, &res_arg_bindings, &body.statements);
    collect_local_res_aliases(&body.statements, &mut inner_res_aliases);
    if inner_res_aliases.is_empty() {
        return None;
    }

    let (al, extra) = find_inline_abort_link(&body.statements, &inner_res_aliases, &target_path, target_text, &lines)?;
    source_digests.insert(target_path.clone(), target_digest.clone());
    let returns_signal_container = body_returns_signal(&body.statements, &al.controller_var);
    Some((al, extra, returns_signal_container))
}

fn body_returns_signal(stmts: &[Statement<'_>], ac_name: &str) -> bool {
    let sig_path = format!("{ac_name}.signal");
    let mut found = false;
    for stmt in stmts {
        walk_stmt(stmt, &mut |e| {
            if expr_path(e).as_deref() == Some(sig_path.as_str()) {
                found = true;
            }
        });
    }
    found
}

#[derive(Debug, Clone)]
enum ArgBinding {
    Positional(usize),
    ObjectProp { arg_idx: usize, prop_name: String },
}

fn find_arg_matching_set(call: &oxc_ast::ast::CallExpression<'_>, set: &BTreeSet<String>) -> Vec<ArgBinding> {
    let mut matches = Vec::new();
    for (idx, arg) in call.arguments.iter().enumerate() {
        let Some(expr) = arg.as_expression() else { continue };
        if let Some(p) = expr_path(expr)
            && set.contains(&p)
        {
            matches.push(ArgBinding::Positional(idx));
            continue;
        }
        if let Expression::ObjectExpression(obj) = unwrap_expr(expr) {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(op) = prop
                    && let Some(key) = property_key_name(&op.key)
                    && let Some(val_path) = expr_path(&op.value)
                    && set.contains(&val_path)
                {
                    matches.push(ArgBinding::ObjectProp { arg_idx: idx, prop_name: key });
                }
            }
        }
    }
    matches
}

fn bind_callee_aliases(params: &[ParamSpec], bindings: &[ArgBinding], body_stmts: &[Statement<'_>]) -> BTreeSet<String> {
    let mut aliases = BTreeSet::new();
    for b in bindings {
        match b {
            ArgBinding::Positional(idx) => {
                if let Some(ParamSpec::Ident(name)) = params.get(*idx) {
                    aliases.insert(name.clone());
                }
            }
            ArgBinding::ObjectProp { arg_idx, prop_name } => match params.get(*arg_idx) {
                Some(ParamSpec::Ident(obj_param)) => {
                    aliases.insert(format!("{obj_param}.{prop_name}"));
                }
                Some(ParamSpec::ObjectDestructured(pairs)) => {
                    for (k, local) in pairs {
                        if k == prop_name {
                            aliases.insert(local.clone());
                        }
                    }
                }
                _ => {}
            },
        }
    }
    collect_local_res_aliases(body_stmts, &mut aliases);
    aliases
}

fn resolve_call_target<'a>(
    callee: &'a Expression<'a>,
    caller_path: &str,
    caller_module_fns: &BTreeMap<String, FunctionDef<'a>>,
    module_index: &BTreeMap<String, ModuleMeta>,
) -> Option<(String, String)> {
    match unwrap_expr(callee) {
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            if caller_module_fns.contains_key(name) {
                return Some((caller_path.to_string(), name.to_string()));
            }
            resolve_symbol(caller_path, name, module_index)
        }
        Expression::StaticMemberExpression(mem) => {
            if let Expression::Identifier(ns) = unwrap_expr(&mem.object) {
                return resolve_member_symbol(caller_path, ns.name.as_str(), mem.property.name.as_str(), module_index);
            }
            None
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Streaming Writer Inspection (Recursive across helper calls up to depth 8)
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn inspect_block_for_writer<'a>(
    stmts: &'a [Statement<'a>],
    res_aliases: &BTreeSet<String>,
    signal_exprs: &BTreeSet<String>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    module_fns: &BTreeMap<String, FunctionDef<'a>>,
    all_sources: &BTreeMap<String, (String, String)>,
    module_index: &BTreeMap<String, ModuleMeta>,
    source_digests: &mut BTreeMap<String, String>,
    extra_listeners: &mut usize,
    blocking_reasons: &mut Vec<String>,
    visited: &mut BTreeSet<(String, String)>,
    depth: usize,
) -> Option<StreamingWriterIr> {
    if depth >= MAX_HELPER_DEPTH {
        return None;
    }

    let mut local_res = res_aliases.clone();
    let mut local_sig = signal_exprs.clone();
    collect_local_res_aliases(stmts, &mut local_res);
    collect_local_signal_aliases(stmts, &mut local_sig);

    let local_inits = collect_block_var_inits(stmts);
    let mut acc = StreamingWriterIr {
        has_pipe_to: false,
        pipe_receives_signal: false,
        has_res_write: false,
        has_drain_wait: false,
        drain_wakes_on_close_or_abort: false,
        has_finally_end: false,
        abort_handling: AbortHandling::RethrowsAbort,
        may_never_exit_reason: None,
        sites: Vec::new(),
    };

    scan_writer_stmts(
        stmts,
        &local_inits,
        &local_res,
        &local_sig,
        path,
        text,
        lines,
        module_fns,
        all_sources,
        module_index,
        source_digests,
        extra_listeners,
        blocking_reasons,
        visited,
        depth,
        &mut acc,
    );

    if acc.has_pipe_to || acc.has_res_write || acc.has_finally_end { Some(acc) } else { None }
}

fn collect_local_signal_aliases(stmts: &[Statement<'_>], signal_exprs: &mut BTreeSet<String>) {
    for stmt in stmts {
        if let Statement::VariableDeclaration(v) = stmt {
            for d in &v.declarations {
                let Some(init) = &d.init else { continue };
                match &d.id {
                    BindingPattern::BindingIdentifier(id) => {
                        if let Some(p) = expr_path(init)
                            && signal_exprs.contains(&p)
                        {
                            signal_exprs.insert(id.name.as_str().to_string());
                        }
                    }
                    BindingPattern::ObjectPattern(obj) => {
                        if let Some(base) = expr_path(init) {
                            for prop in &obj.properties {
                                if let Some(key) = property_key_name(&prop.key)
                                    && let BindingPattern::BindingIdentifier(id) = &prop.value
                                {
                                    let full = format!("{base}.{key}");
                                    if signal_exprs.contains(&full) {
                                        signal_exprs.insert(id.name.as_str().to_string());
                                    }
                                    let full_sig = format!("{full}.signal");
                                    if signal_exprs.contains(&full_sig) {
                                        signal_exprs.insert(format!("{}.signal", id.name.as_str()));
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn scan_writer_stmts<'a>(
    stmts: &'a [Statement<'a>],
    local_inits: &BTreeMap<String, &'a Expression<'a>>,
    res_aliases: &BTreeSet<String>,
    signal_exprs: &BTreeSet<String>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    module_fns: &BTreeMap<String, FunctionDef<'a>>,
    all_sources: &BTreeMap<String, (String, String)>,
    module_index: &BTreeMap<String, ModuleMeta>,
    source_digests: &mut BTreeMap<String, String>,
    extra_listeners: &mut usize,
    blocking_reasons: &mut Vec<String>,
    visited: &mut BTreeSet<(String, String)>,
    depth: usize,
    acc: &mut StreamingWriterIr,
) {
    for stmt in stmts {
        match stmt {
            Statement::TryStatement(t) => {
                if let Some(fin) = &t.finalizer
                    && let Some(end_span) = find_res_end_call(&fin.body, res_aliases)
                {
                    acc.has_finally_end = true;
                    acc.sites.push(make_site(path, text, lines, end_span, "response finalizer `res.end()`"));
                }

                let before_pipe = acc.has_pipe_to;
                let before_write = acc.has_res_write;
                scan_writer_stmts(
                    &t.block.body,
                    local_inits,
                    res_aliases,
                    signal_exprs,
                    path,
                    text,
                    lines,
                    module_fns,
                    all_sources,
                    module_index,
                    source_digests,
                    extra_listeners,
                    blocking_reasons,
                    visited,
                    depth,
                    acc,
                );
                if ((acc.has_pipe_to && !before_pipe) || (acc.has_res_write && !before_write))
                    && let Some(handler) = &t.handler
                {
                    let catch_param = handler.param.as_ref().and_then(|p| match &p.pattern {
                        BindingPattern::BindingIdentifier(id) => Some(id.name.as_str()),
                        _ => None,
                    });
                    let handling = classify_catch_abort_handling(
                        &handler.body.body,
                        catch_param,
                        path,
                        module_fns,
                        all_sources,
                        module_index,
                        source_digests,
                    );
                    acc.abort_handling = handling;
                    if handling == AbortHandling::SwallowsAbortAndFulfills {
                        acc.sites.push(make_site(path, text, lines, handler.span, "catch swallows AbortError and returns normally"));
                    }
                }
            }
            Statement::IfStatement(ifs) => {
                scan_writer_stmts(
                    stmt_as_slice(&ifs.consequent),
                    local_inits,
                    res_aliases,
                    signal_exprs,
                    path,
                    text,
                    lines,
                    module_fns,
                    all_sources,
                    module_index,
                    source_digests,
                    extra_listeners,
                    blocking_reasons,
                    visited,
                    depth,
                    acc,
                );
                if let Some(alt) = &ifs.alternate {
                    scan_writer_stmts(
                        stmt_as_slice(alt),
                        local_inits,
                        res_aliases,
                        signal_exprs,
                        path,
                        text,
                        lines,
                        module_fns,
                        all_sources,
                        module_index,
                        source_digests,
                        extra_listeners,
                        blocking_reasons,
                        visited,
                        depth,
                        acc,
                    );
                }
            }
            Statement::BlockStatement(b) => {
                scan_writer_stmts(
                    &b.body,
                    local_inits,
                    res_aliases,
                    signal_exprs,
                    path,
                    text,
                    lines,
                    module_fns,
                    all_sources,
                    module_index,
                    source_digests,
                    extra_listeners,
                    blocking_reasons,
                    visited,
                    depth,
                    acc,
                );
            }
            Statement::ForOfStatement(fo) => {
                scan_writer_stmts(
                    stmt_as_slice(&fo.body),
                    local_inits,
                    res_aliases,
                    signal_exprs,
                    path,
                    text,
                    lines,
                    module_fns,
                    all_sources,
                    module_index,
                    source_digests,
                    extra_listeners,
                    blocking_reasons,
                    visited,
                    depth,
                    acc,
                );
            }
            Statement::WhileStatement(w) => {
                scan_writer_stmts(
                    stmt_as_slice(&w.body),
                    local_inits,
                    res_aliases,
                    signal_exprs,
                    path,
                    text,
                    lines,
                    module_fns,
                    all_sources,
                    module_index,
                    source_digests,
                    extra_listeners,
                    blocking_reasons,
                    visited,
                    depth,
                    acc,
                );
            }
            Statement::ExpressionStatement(es) => {
                inspect_writer_expr(
                    &es.expression,
                    local_inits,
                    res_aliases,
                    signal_exprs,
                    path,
                    text,
                    lines,
                    module_fns,
                    all_sources,
                    module_index,
                    source_digests,
                    extra_listeners,
                    blocking_reasons,
                    visited,
                    depth,
                    acc,
                );
            }
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(init) = &d.init {
                        inspect_writer_expr(
                            init,
                            local_inits,
                            res_aliases,
                            signal_exprs,
                            path,
                            text,
                            lines,
                            module_fns,
                            all_sources,
                            module_index,
                            source_digests,
                            extra_listeners,
                            blocking_reasons,
                            visited,
                            depth,
                            acc,
                        );
                    }
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    inspect_writer_expr(
                        arg,
                        local_inits,
                        res_aliases,
                        signal_exprs,
                        path,
                        text,
                        lines,
                        module_fns,
                        all_sources,
                        module_index,
                        source_digests,
                        extra_listeners,
                        blocking_reasons,
                        visited,
                        depth,
                        acc,
                    );
                }
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn inspect_writer_expr<'a>(
    expr: &'a Expression<'a>,
    local_inits: &BTreeMap<String, &'a Expression<'a>>,
    res_aliases: &BTreeSet<String>,
    signal_exprs: &BTreeSet<String>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    module_fns: &BTreeMap<String, FunctionDef<'a>>,
    all_sources: &BTreeMap<String, (String, String)>,
    module_index: &BTreeMap<String, ModuleMeta>,
    source_digests: &mut BTreeMap<String, String>,
    extra_listeners: &mut usize,
    blocking_reasons: &mut Vec<String>,
    visited: &mut BTreeSet<(String, String)>,
    depth: usize,
    acc: &mut StreamingWriterIr,
) {
    let expr = match unwrap_expr(expr) {
        Expression::AwaitExpression(aw) => unwrap_expr(&aw.argument),
        other => other,
    };
    let Expression::CallExpression(call) = expr else { return };

    if let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee)
        && mem.property.name.as_str() == "pipeTo"
    {
        acc.has_pipe_to = true;
        acc.sites.push(make_site(path, text, lines, call.span, "streaming body `pipeTo`"));

        if let Some(opts_expr) = call.arguments.get(1).and_then(Argument::as_expression)
            && let Expression::ObjectExpression(obj) = unwrap_expr(opts_expr)
        {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(op) = prop
                    && let Some(key) = property_key_name(&op.key)
                {
                    if key == "signal" {
                        if let Some(val_path) = expr_path(&op.value)
                            && (signal_exprs.contains(&val_path) || val_path.ends_with(".signal"))
                        {
                            acc.pipe_receives_signal = true;
                        }
                    } else if matches!(key.as_str(), "preventAbort" | "preventCancel") && bool_literal(&op.value) == Some(true) {
                        blocking_reasons
                            .push(format!("uncertain abort cleanup: `pipeTo` sets `{key}: true`, preventing standard abort shutdown"));
                    }
                }
            }
        }

        if let Some(writable_arg) = call.arguments.first().and_then(Argument::as_expression) {
            let resolved_writable = match unwrap_expr(writable_arg) {
                Expression::Identifier(id) => local_inits.get(id.name.as_str()).copied().unwrap_or(writable_arg),
                other => other,
            };
            inspect_writable_stream_expr(resolved_writable, res_aliases, signal_exprs, path, text, lines, extra_listeners, acc);
        }
        return;
    }

    if let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee)
        && mem.property.name.as_str() == "write"
        && expr_path(&mem.object).is_some_and(|p| res_aliases.contains(&p))
    {
        acc.has_res_write = true;
        acc.sites.push(make_site(path, text, lines, call.span, "response chunk write"));
        return;
    }

    let res_bindings = find_arg_matching_set(call, res_aliases);
    if res_bindings.is_empty() {
        return;
    }
    let sig_bindings = find_arg_matching_set(call, signal_exprs);
    let sig_container_bindings = find_signal_container_bindings(call, signal_exprs);

    let Some((target_path, fn_name)) = resolve_call_target(&call.callee, path, module_fns, module_index) else { return };
    if !visited.insert((target_path.clone(), fn_name.clone())) {
        return;
    }
    let Some((target_text, target_digest)) = all_sources.get(&target_path) else { return };
    let alloc = Allocator::default();
    let st = SourceType::from_path(&target_path).unwrap_or_default();
    let parsed = Parser::new(&alloc, target_text, st).parse();
    let target_lines = LineIndex::new(target_text);
    let target_fns = collect_module_functions(&parsed.program);
    let Some(def) = target_fns.get(&fn_name) else { return };
    let CallableBody::Block(body) = def.body else { return };

    source_digests.insert(target_path.clone(), target_digest.clone());

    let callee_res = bind_callee_aliases(&def.params, &res_bindings, &body.statements);
    let mut callee_sig = bind_callee_aliases(&def.params, &sig_bindings, &body.statements);
    for container_alias in bind_callee_aliases(&def.params, &sig_container_bindings, &body.statements) {
        callee_sig.insert(format!("{container_alias}.signal"));
    }

    if let Some(reason) = find_non_terminating_construct(&body.statements) {
        blocking_reasons.push(reason);
    }

    if let Some(sub) = inspect_block_for_writer(
        &body.statements,
        &callee_res,
        &callee_sig,
        &target_path,
        target_text,
        &target_lines,
        &target_fns,
        all_sources,
        module_index,
        source_digests,
        extra_listeners,
        blocking_reasons,
        visited,
        depth + 1,
    ) {
        merge_writer(acc, sub);
    }
}

fn find_signal_container_bindings(call: &oxc_ast::ast::CallExpression<'_>, signal_exprs: &BTreeSet<String>) -> Vec<ArgBinding> {
    let containers: BTreeSet<String> = signal_exprs.iter().filter_map(|s| s.strip_suffix(".signal").map(str::to_string)).collect();
    if containers.is_empty() {
        return Vec::new();
    }
    find_arg_matching_set(call, &containers)
}

fn merge_writer(dst: &mut StreamingWriterIr, src: StreamingWriterIr) {
    dst.has_pipe_to |= src.has_pipe_to;
    dst.pipe_receives_signal |= src.pipe_receives_signal;
    dst.has_res_write |= src.has_res_write;
    dst.has_drain_wait |= src.has_drain_wait;
    dst.drain_wakes_on_close_or_abort |= src.drain_wakes_on_close_or_abort;
    dst.has_finally_end |= src.has_finally_end;
    if src.abort_handling == AbortHandling::Uncertain {
        dst.abort_handling = AbortHandling::Uncertain;
    } else if src.abort_handling == AbortHandling::SwallowsAbortAndFulfills && dst.abort_handling != AbortHandling::Uncertain {
        dst.abort_handling = AbortHandling::SwallowsAbortAndFulfills;
    }
    if dst.may_never_exit_reason.is_none() {
        dst.may_never_exit_reason = src.may_never_exit_reason;
    }
    dst.sites.extend(src.sites);
}

#[allow(clippy::too_many_arguments)]
fn inspect_writable_stream_expr(
    expr: &Expression<'_>,
    res_aliases: &BTreeSet<String>,
    signal_exprs: &BTreeSet<String>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    extra_listeners: &mut usize,
    acc: &mut StreamingWriterIr,
) {
    let Expression::NewExpression(ne) = unwrap_expr(expr) else { return };
    let Some(sink_arg) = ne.arguments.first().and_then(Argument::as_expression) else { return };
    let Expression::ObjectExpression(obj) = unwrap_expr(sink_arg) else { return };

    for prop in &obj.properties {
        let write_stmts = match prop {
            ObjectPropertyKind::MethodProperty(m) if property_key_name(&m.key).as_deref() == Some("write") => {
                m.value.body.as_ref().map(|b| b.statements.as_slice())
            }
            ObjectPropertyKind::ObjectProperty(op) if property_key_name(&op.key).as_deref() == Some("write") => {
                match unwrap_expr(&op.value) {
                    Expression::FunctionExpression(f) => f.body.as_ref().map(|b| b.statements.as_slice()),
                    Expression::ArrowFunctionExpression(a) => arrow_body_stmts(&a.body),
                    _ => None,
                }
            }
            _ => None,
        };
        let Some(stmts) = write_stmts else { continue };

        let mut saw_write = false;
        let mut saw_drain = false;
        let mut saw_close_or_abort_wake = false;
        let mut drain_span: Option<Span> = None;

        for stmt in stmts {
            walk_stmt(stmt, &mut |e| {
                let Expression::CallExpression(call) = unwrap_expr(e) else { return };
                let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else { return };
                let method = mem.property.name.as_str();
                let recv = expr_path(&mem.object);

                if method == "write" && recv.as_deref().is_some_and(|p| res_aliases.contains(p)) {
                    saw_write = true;
                } else if matches!(method, "once" | "on" | "addListener")
                    && recv.as_deref().is_some_and(|p| res_aliases.contains(p))
                    && let Some(ev) = call.arguments.first().and_then(Argument::as_expression).and_then(string_literal_value)
                {
                    *extra_listeners += 1;
                    if ev == "drain" {
                        saw_drain = true;
                        drain_span = Some(call.span);
                    } else if ev == "close" {
                        saw_close_or_abort_wake = true;
                    }
                } else if method == "addEventListener"
                    && recv.as_deref().is_some_and(|p| signal_exprs.contains(p) || p.ends_with(".signal"))
                    && call.arguments.first().and_then(Argument::as_expression).and_then(string_literal_value).as_deref() == Some("abort")
                {
                    saw_close_or_abort_wake = true;
                }
            });
        }

        if saw_write {
            acc.has_res_write = true;
        }
        if saw_drain {
            acc.has_drain_wait = true;
            acc.drain_wakes_on_close_or_abort = saw_close_or_abort_wake;
            if let Some(sp) = drain_span {
                acc.sites.push(make_site(path, text, lines, sp, "drain backpressure waiter"));
            }
        }
    }
}

fn find_res_end_call(stmts: &[Statement<'_>], res_aliases: &BTreeSet<String>) -> Option<Span> {
    let mut found = None;
    for stmt in stmts {
        walk_stmt(stmt, &mut |e| {
            if found.is_some() {
                return;
            }
            if let Expression::CallExpression(call) = unwrap_expr(e)
                && let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee)
                && mem.property.name.as_str() == "end"
                && expr_path(&mem.object).is_some_and(|p| res_aliases.contains(&p))
            {
                found = Some(call.span);
            }
        });
    }
    found
}

fn classify_catch_abort_handling<'a>(
    catch_stmts: &'a [Statement<'a>],
    catch_param: Option<&str>,
    path: &str,
    module_fns: &BTreeMap<String, FunctionDef<'a>>,
    all_sources: &BTreeMap<String, (String, String)>,
    module_index: &BTreeMap<String, ModuleMeta>,
    source_digests: &mut BTreeMap<String, String>,
) -> AbortHandling {
    let has_throw = catch_stmts.iter().any(stmt_contains_throw);
    if !has_throw {
        return AbortHandling::SwallowsAbortAndFulfills;
    }
    for stmt in catch_stmts {
        if let Statement::IfStatement(ifs) = stmt {
            let cons = stmt_as_slice(&ifs.consequent);
            let cons_returns_without_throw = block_always_returns(cons) && !cons.iter().any(stmt_contains_throw);
            let cons_throws = cons.iter().any(stmt_contains_throw);

            if cons_returns_without_throw {
                return if test_is_abort_error_check(&ifs.test, catch_param, path, module_fns, all_sources, module_index, source_digests) {
                    AbortHandling::SwallowsAbortAndFulfills
                } else {
                    AbortHandling::Uncertain
                };
            }
            if cons_throws
                && let Expression::UnaryExpression(u) = unwrap_expr(&ifs.test)
                && u.operator == UnaryOperator::LogicalNot
            {
                return if test_is_abort_error_check(&u.argument, catch_param, path, module_fns, all_sources, module_index, source_digests) {
                    AbortHandling::SwallowsAbortAndFulfills
                } else {
                    AbortHandling::Uncertain
                };
            }
        }
    }
    AbortHandling::RethrowsAbort
}

fn stmt_contains_throw(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ThrowStatement(_) => true,
        Statement::BlockStatement(b) => b.body.iter().any(stmt_contains_throw),
        Statement::IfStatement(ifs) => {
            stmt_contains_throw(&ifs.consequent) || ifs.alternate.as_ref().is_some_and(|a| stmt_contains_throw(a))
        }
        Statement::TryStatement(t) => t.block.body.iter().any(stmt_contains_throw),
        _ => false,
    }
}

fn test_is_abort_error_check<'a>(
    test: &'a Expression<'a>,
    err_param: Option<&str>,
    path: &str,
    module_fns: &BTreeMap<String, FunctionDef<'a>>,
    all_sources: &BTreeMap<String, (String, String)>,
    module_index: &BTreeMap<String, ModuleMeta>,
    source_digests: &mut BTreeMap<String, String>,
) -> bool {
    if expr_checks_abort_error_inline(test, err_param) {
        return true;
    }
    if let Expression::CallExpression(call) = unwrap_expr(test)
        && let Some((target_path, fn_name)) = resolve_call_target(&call.callee, path, module_fns, module_index)
        && let Some((target_text, target_digest)) = all_sources.get(&target_path)
    {
        let alloc = Allocator::default();
        let st = SourceType::from_path(&target_path).unwrap_or_default();
        let parsed = Parser::new(&alloc, target_text, st).parse();
        let target_fns = collect_module_functions(&parsed.program);
        if let Some(def) = target_fns.get(&fn_name) {
            let param_name = match def.params.first() {
                Some(ParamSpec::Ident(n)) => Some(n.as_str()),
                _ => None,
            };
            let matches = match def.body {
                CallableBody::Expr(e) => expr_checks_abort_error_inline(e, param_name),
                CallableBody::Block(b) => b.statements.iter().any(|s| match s {
                    Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(|a| expr_checks_abort_error_inline(a, param_name)),
                    Statement::ExpressionStatement(es) => expr_checks_abort_error_inline(&es.expression, param_name),
                    _ => false,
                }),
            };
            if matches {
                source_digests.insert(target_path, target_digest.clone());
                return true;
            }
        }
    }
    false
}

fn expr_checks_abort_error_inline(expr: &Expression<'_>, err_param: Option<&str>) -> bool {
    let mut found = false;
    walk_expr(expr, &mut |e| {
        if found {
            return;
        }
        if let Expression::BinaryExpression(b) = unwrap_expr(e)
            && matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality)
        {
            let check_pair = |lhs: &Expression<'_>, rhs: &Expression<'_>| -> bool {
                let Some(val) = string_literal_value(rhs) else { return false };
                if !matches!(val.as_str(), "AbortError" | "ABORT_ERR") {
                    return false;
                }
                if let Some(p) = expr_path(lhs) {
                    let is_prop = p.ends_with(".name") || p.ends_with(".code");
                    if !is_prop {
                        return false;
                    }
                    if let Some(ep) = err_param {
                        return p.starts_with(ep);
                    }
                    return true;
                }
                false
            };
            if check_pair(&b.left, &b.right) || check_pair(&b.right, &b.left) {
                found = true;
            }
        }
    });
    found
}

// ---------------------------------------------------------------------------
// Soundness Blockers: Escaped Resolvers, Custom Response, Detached & Non-Terminating Work
// ---------------------------------------------------------------------------

fn find_escaped_resolver_refs(exec_stmts: &[Statement<'_>], table: &ResolverTable) -> Vec<String> {
    let mut escaped = BTreeSet::new();
    for stmt in exec_stmts {
        walk_stmt_with_shadowing(stmt, &BTreeSet::new(), &mut |id_name, span| {
            if table.is_tracked(id_name) && !table.accounted_spans.contains(&(span.start, span.end)) {
                escaped.insert(id_name.to_string());
            }
        });
    }
    escaped.into_iter().collect()
}

fn has_custom_response_patching(exec_stmts: &[Statement<'_>], res_expr: &str, meta: Option<&ModuleMeta>) -> bool {
    let mut patched = false;
    for stmt in exec_stmts {
        walk_stmt(stmt, &mut |e| {
            if patched {
                return;
            }
            match unwrap_expr(e) {
                Expression::AssignmentExpression(a) => {
                    if let AssignmentTarget::StaticMemberExpression(m) = &a.left
                        && matches!(m.property.name.as_str(), "emit" | "end" | "once" | "on" | "writableEnded")
                        && expr_path(&m.object).as_deref() == Some(res_expr)
                    {
                        patched = true;
                    }
                }
                Expression::CallExpression(c) => {
                    if let Some(p) = expr_path(&c.callee)
                        && p == "Object.defineProperty"
                        && c.arguments.first().and_then(Argument::as_expression).and_then(expr_path).as_deref() == Some(res_expr)
                    {
                        patched = true;
                    }
                }
                Expression::NewExpression(ne) => {
                    if let Some(m) = meta
                        && let Expression::Identifier(id) = unwrap_expr(&ne.callee)
                        && m.custom_response_classes.contains(id.name.as_str())
                    {
                        patched = true;
                    }
                }
                _ => {}
            }
        });
    }
    patched
}

fn has_detached_work_spawn(exec_stmts: &[Statement<'_>]) -> bool {
    let mut detached = false;
    for stmt in exec_stmts {
        walk_stmt(stmt, &mut |e| {
            if detached {
                return;
            }
            if let Expression::CallExpression(c) = unwrap_expr(e)
                && let Some(name) = expr_path(&c.callee)
                && matches!(name.as_str(), "setTimeout" | "setImmediate" | "queueMicrotask")
            {
                detached = true;
            }
        });
    }
    detached
}

fn find_non_terminating_construct(stmts: &[Statement<'_>]) -> Option<String> {
    let mut reason: Option<String> = None;
    for stmt in stmts {
        if let Statement::WhileStatement(w) = stmt
            && bool_literal(&w.test) == Some(true)
            && !stmt_contains_exit(&w.body)
        {
            return Some("inner job may never exit: unbounded `while (true)` loop has no break/return exit".to_string());
        }
        walk_stmt(stmt, &mut |e| {
            if reason.is_some() {
                return;
            }
            if let Expression::AwaitExpression(aw) = unwrap_expr(e)
                && let Expression::NewExpression(ne) = unwrap_expr(&aw.argument)
                && is_new_promise(ne)
                && let Some(cb) = ne.arguments.first().and_then(Argument::as_expression)
            {
                let empty = match unwrap_expr(cb) {
                    Expression::ArrowFunctionExpression(a) => match &a.body {
                        ArrowFunctionBody::FunctionBody(fb) => fb.statements.is_empty(),
                        _ => false,
                    },
                    Expression::FunctionExpression(f) => f.body.as_ref().is_some_and(|b| b.statements.is_empty()),
                    _ => false,
                };
                if empty {
                    reason = Some("inner job may never exit: awaits a permanently pending `new Promise(() => {})`".to_string());
                }
            }
        });
    }
    reason
}

fn stmt_contains_exit(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::BreakStatement(_) | Statement::ReturnStatement(_) | Statement::ThrowStatement(_) => true,
        Statement::BlockStatement(b) => b.body.iter().any(stmt_contains_exit),
        Statement::IfStatement(ifs) => stmt_contains_exit(&ifs.consequent) || ifs.alternate.as_ref().is_some_and(|a| stmt_contains_exit(a)),
        Statement::TryStatement(t) => t.block.body.iter().any(stmt_contains_exit),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Generic AST Walkers
// ---------------------------------------------------------------------------

fn walk_stmt<'a, F: FnMut(&'a Expression<'a>)>(stmt: &'a Statement<'a>, f: &mut F) {
    match stmt {
        Statement::ExpressionStatement(es) => walk_expr(&es.expression, f),
        Statement::ReturnStatement(r) => {
            if let Some(a) = &r.argument {
                walk_expr(a, f);
            }
        }
        Statement::ThrowStatement(t) => walk_expr(&t.argument, f),
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(init) = &d.init {
                    walk_expr(init, f);
                }
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                walk_stmt(s, f);
            }
        }
        Statement::IfStatement(ifs) => {
            walk_expr(&ifs.test, f);
            walk_stmt(&ifs.consequent, f);
            if let Some(alt) = &ifs.alternate {
                walk_stmt(alt, f);
            }
        }
        Statement::TryStatement(t) => {
            for s in &t.block.body {
                walk_stmt(s, f);
            }
            if let Some(h) = &t.handler {
                for s in &h.body.body {
                    walk_stmt(s, f);
                }
            }
            if let Some(fin) = &t.finalizer {
                for s in &fin.body {
                    walk_stmt(s, f);
                }
            }
        }
        Statement::WhileStatement(w) => {
            walk_expr(&w.test, f);
            walk_stmt(&w.body, f);
        }
        Statement::ForOfStatement(fo) => {
            walk_expr(&fo.right, f);
            walk_stmt(&fo.body, f);
        }
        Statement::ForStatement(fo) => {
            if let Some(t) = &fo.test {
                walk_expr(t, f);
            }
            walk_stmt(&fo.body, f);
        }
        Statement::SwitchStatement(sw) => {
            walk_expr(&sw.discriminant, f);
            for c in &sw.cases {
                for s in &c.consequent {
                    walk_stmt(s, f);
                }
            }
        }
        Statement::FunctionDeclaration(fd) => {
            if let Some(b) = &fd.body {
                for s in &b.statements {
                    walk_stmt(s, f);
                }
            }
        }
        _ => {}
    }
}

fn walk_expr<'a, F: FnMut(&'a Expression<'a>)>(expr: &'a Expression<'a>, f: &mut F) {
    f(expr);
    match expr {
        Expression::ParenthesizedExpression(p) => walk_expr(&p.expression, f),
        Expression::TSAsExpression(a) => walk_expr(&a.expression, f),
        Expression::TSSatisfiesExpression(s) => walk_expr(&s.expression, f),
        Expression::TSNonNullExpression(n) => walk_expr(&n.expression, f),
        Expression::TSTypeAssertion(t) => walk_expr(&t.expression, f),
        Expression::AwaitExpression(a) => walk_expr(&a.argument, f),
        Expression::UnaryExpression(u) => walk_expr(&u.argument, f),
        Expression::BinaryExpression(b) => {
            walk_expr(&b.left, f);
            walk_expr(&b.right, f);
        }
        Expression::LogicalExpression(l) => {
            walk_expr(&l.left, f);
            walk_expr(&l.right, f);
        }
        Expression::ConditionalExpression(c) => {
            walk_expr(&c.test, f);
            walk_expr(&c.consequent, f);
            walk_expr(&c.alternate, f);
        }
        Expression::CallExpression(c) => {
            walk_expr(&c.callee, f);
            for arg in &c.arguments {
                if let Some(e) = arg.as_expression() {
                    walk_expr(e, f);
                }
            }
        }
        Expression::NewExpression(n) => {
            walk_expr(&n.callee, f);
            for arg in &n.arguments {
                if let Some(e) = arg.as_expression() {
                    walk_expr(e, f);
                }
            }
        }
        Expression::StaticMemberExpression(m) => walk_expr(&m.object, f),
        Expression::ComputedMemberExpression(m) => {
            walk_expr(&m.object, f);
            walk_expr(&m.expression, f);
        }
        Expression::ChainExpression(c) => match &c.expression {
            ChainElement::CallExpression(ce) => {
                walk_expr(&ce.callee, f);
                for arg in &ce.arguments {
                    if let Some(e) = arg.as_expression() {
                        walk_expr(e, f);
                    }
                }
            }
            ChainElement::StaticMemberExpression(m) => walk_expr(&m.object, f),
            ChainElement::ComputedMemberExpression(m) => {
                walk_expr(&m.object, f);
                walk_expr(&m.expression, f);
            }
            _ => {}
        },
        Expression::AssignmentExpression(a) => walk_expr(&a.right, f),
        Expression::ArrayExpression(arr) => {
            for el in &arr.elements {
                if let Some(e) = el.as_expression() {
                    walk_expr(e, f);
                }
            }
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                match prop {
                    ObjectPropertyKind::ObjectProperty(op) => walk_expr(&op.value, f),
                    ObjectPropertyKind::MethodProperty(m) => {
                        if let Some(b) = &m.value.body {
                            for s in &b.statements {
                                walk_stmt(s, f);
                            }
                        }
                    }
                    ObjectPropertyKind::SpreadProperty(sp) => walk_expr(&sp.argument, f),
                }
            }
        }
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(fb) => {
                for s in &fb.statements {
                    walk_stmt(s, f);
                }
            }
            other => {
                if let Some(expr) = other.as_expression() {
                    walk_expr(expr, f);
                }
            }
        },
        Expression::FunctionExpression(fe) => {
            if let Some(b) = &fe.body {
                for s in &b.statements {
                    walk_stmt(s, f);
                }
            }
        }
        Expression::SequenceExpression(seq) => {
            for e in &seq.expressions {
                walk_expr(e, f);
            }
        }
        _ => {}
    }
}

fn walk_stmt_with_shadowing<'a, F: FnMut(&'a str, Span)>(stmt: &'a Statement<'a>, shadowed: &BTreeSet<String>, f: &mut F) {
    match stmt {
        Statement::ExpressionStatement(es) => walk_expr_with_shadowing(&es.expression, shadowed, f),
        Statement::ReturnStatement(r) => {
            if let Some(a) = &r.argument {
                walk_expr_with_shadowing(a, shadowed, f);
            }
        }
        Statement::ThrowStatement(t) => walk_expr_with_shadowing(&t.argument, shadowed, f),
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(init) = &d.init {
                    walk_expr_with_shadowing(init, shadowed, f);
                }
            }
        }
        Statement::BlockStatement(b) => {
            let mut inner_shadow = shadowed.clone();
            for s in &b.body {
                if let Statement::VariableDeclaration(v) = s {
                    for d in &v.declarations {
                        collect_binding_names(&d.id, &mut inner_shadow);
                    }
                }
            }
            for s in &b.body {
                walk_stmt_with_shadowing(s, &inner_shadow, f);
            }
        }
        Statement::IfStatement(ifs) => {
            walk_expr_with_shadowing(&ifs.test, shadowed, f);
            walk_stmt_with_shadowing(&ifs.consequent, shadowed, f);
            if let Some(alt) = &ifs.alternate {
                walk_stmt_with_shadowing(alt, shadowed, f);
            }
        }
        Statement::TryStatement(t) => {
            for s in &t.block.body {
                walk_stmt_with_shadowing(s, shadowed, f);
            }
            if let Some(h) = &t.handler {
                let mut catch_shadow = shadowed.clone();
                if let Some(p) = &h.param {
                    collect_binding_names(&p.pattern, &mut catch_shadow);
                }
                for s in &h.body.body {
                    walk_stmt_with_shadowing(s, &catch_shadow, f);
                }
            }
            if let Some(fin) = &t.finalizer {
                for s in &fin.body {
                    walk_stmt_with_shadowing(s, shadowed, f);
                }
            }
        }
        Statement::FunctionDeclaration(fd) => {
            let mut fn_shadow = shadowed.clone();
            for p in collect_param_names(&fd.params) {
                fn_shadow.insert(p);
            }
            if let Some(b) = &fd.body {
                for s in &b.statements {
                    walk_stmt_with_shadowing(s, &fn_shadow, f);
                }
            }
        }
        Statement::WhileStatement(w) => {
            walk_expr_with_shadowing(&w.test, shadowed, f);
            walk_stmt_with_shadowing(&w.body, shadowed, f);
        }
        Statement::ForOfStatement(fo) => {
            walk_expr_with_shadowing(&fo.right, shadowed, f);
            walk_stmt_with_shadowing(&fo.body, shadowed, f);
        }
        _ => {}
    }
}

fn walk_expr_with_shadowing<'a, F: FnMut(&'a str, Span)>(expr: &'a Expression<'a>, shadowed: &BTreeSet<String>, f: &mut F) {
    match expr {
        Expression::Identifier(id) => {
            if !shadowed.contains(id.name.as_str()) {
                f(id.name.as_str(), id.span);
            }
        }
        Expression::ParenthesizedExpression(p) => walk_expr_with_shadowing(&p.expression, shadowed, f),
        Expression::TSAsExpression(a) => walk_expr_with_shadowing(&a.expression, shadowed, f),
        Expression::TSSatisfiesExpression(s) => walk_expr_with_shadowing(&s.expression, shadowed, f),
        Expression::TSNonNullExpression(n) => walk_expr_with_shadowing(&n.expression, shadowed, f),
        Expression::TSTypeAssertion(t) => walk_expr_with_shadowing(&t.expression, shadowed, f),
        Expression::AwaitExpression(a) => walk_expr_with_shadowing(&a.argument, shadowed, f),
        Expression::UnaryExpression(u) => walk_expr_with_shadowing(&u.argument, shadowed, f),
        Expression::BinaryExpression(b) => {
            walk_expr_with_shadowing(&b.left, shadowed, f);
            walk_expr_with_shadowing(&b.right, shadowed, f);
        }
        Expression::LogicalExpression(l) => {
            walk_expr_with_shadowing(&l.left, shadowed, f);
            walk_expr_with_shadowing(&l.right, shadowed, f);
        }
        Expression::ConditionalExpression(c) => {
            walk_expr_with_shadowing(&c.test, shadowed, f);
            walk_expr_with_shadowing(&c.consequent, shadowed, f);
            walk_expr_with_shadowing(&c.alternate, shadowed, f);
        }
        Expression::CallExpression(c) => {
            walk_expr_with_shadowing(&c.callee, shadowed, f);
            for arg in &c.arguments {
                if let Some(e) = arg.as_expression() {
                    walk_expr_with_shadowing(e, shadowed, f);
                }
            }
        }
        Expression::NewExpression(n) => {
            walk_expr_with_shadowing(&n.callee, shadowed, f);
            for arg in &n.arguments {
                if let Some(e) = arg.as_expression() {
                    walk_expr_with_shadowing(e, shadowed, f);
                }
            }
        }
        Expression::StaticMemberExpression(m) => walk_expr_with_shadowing(&m.object, shadowed, f),
        Expression::ComputedMemberExpression(m) => {
            walk_expr_with_shadowing(&m.object, shadowed, f);
            walk_expr_with_shadowing(&m.expression, shadowed, f);
        }
        Expression::ChainExpression(c) => match &c.expression {
            ChainElement::CallExpression(ce) => {
                walk_expr_with_shadowing(&ce.callee, shadowed, f);
                for arg in &ce.arguments {
                    if let Some(e) = arg.as_expression() {
                        walk_expr_with_shadowing(e, shadowed, f);
                    }
                }
            }
            ChainElement::StaticMemberExpression(m) => walk_expr_with_shadowing(&m.object, shadowed, f),
            ChainElement::ComputedMemberExpression(m) => {
                walk_expr_with_shadowing(&m.object, shadowed, f);
                walk_expr_with_shadowing(&m.expression, shadowed, f);
            }
            _ => {}
        },
        Expression::AssignmentExpression(a) => walk_expr_with_shadowing(&a.right, shadowed, f),
        Expression::ArrayExpression(arr) => {
            for el in &arr.elements {
                if let Some(e) = el.as_expression() {
                    walk_expr_with_shadowing(e, shadowed, f);
                }
            }
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                match prop {
                    ObjectPropertyKind::ObjectProperty(op) => walk_expr_with_shadowing(&op.value, shadowed, f),
                    ObjectPropertyKind::MethodProperty(m) => {
                        let mut fn_shadow = shadowed.clone();
                        for p in collect_param_names(&m.value.params) {
                            fn_shadow.insert(p);
                        }
                        if let Some(b) = &m.value.body {
                            for s in &b.statements {
                                walk_stmt_with_shadowing(s, &fn_shadow, f);
                            }
                        }
                    }
                    ObjectPropertyKind::SpreadProperty(sp) => walk_expr_with_shadowing(&sp.argument, shadowed, f),
                }
            }
        }
        Expression::ArrowFunctionExpression(a) => {
            let mut fn_shadow = shadowed.clone();
            for p in collect_param_names(&a.params) {
                fn_shadow.insert(p);
            }
            match &a.body {
                ArrowFunctionBody::FunctionBody(fb) => {
                    for s in &fb.statements {
                        walk_stmt_with_shadowing(s, &fn_shadow, f);
                    }
                }
                other => {
                    if let Some(expr) = other.as_expression() {
                        walk_expr_with_shadowing(expr, &fn_shadow, f);
                    }
                }
            }
        }
        Expression::FunctionExpression(fe) => {
            let mut fn_shadow = shadowed.clone();
            for p in collect_param_names(&fe.params) {
                fn_shadow.insert(p);
            }
            if let Some(b) = &fe.body {
                for s in &b.statements {
                    walk_stmt_with_shadowing(s, &fn_shadow, f);
                }
            }
        }
        Expression::SequenceExpression(seq) => {
            for e in &seq.expressions {
                walk_expr_with_shadowing(e, shadowed, f);
            }
        }
        _ => {}
    }
}
