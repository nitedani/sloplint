//! Front-end AST extractor for `--study memo`: discovers read-through memoized/cached functions
//! (`Map`, `WeakMap`, LRU, or plain object caches), extracts input parameters and destructured
//! option fields, traces which inputs enter the cache key expression `K(...)` (including local
//! key helpers and lossy numeric coercion like `Number(source + ...) -> NaN`), and identifies
//! cold-path output-affecting reads versus logging-only reads and cache-bypass guards.

use crate::front::local::{LineIndex, callee_name, key_name};
use crate::model::{FileKind, Program};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentTarget, BindingPattern, CallExpression, ClassElement, Declaration, ExportDefaultDeclarationKind,
    Expression, FormalParameters, Function, ObjectPropertyKind, SimpleAssignmentTarget, Statement, TSLiteral, TSSignature, TSType,
    UnaryOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use oxc_syntax::operator::{AssignmentOperator, BinaryOperator, LogicalOperator};
use std::collections::{BTreeMap, BTreeSet};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];

const LOGGING_RECEIVERS: &[&str] = &["console", "logger", "log", "tracer", "trace", "metrics", "telemetry", "perf", "profiler", "stats"];

const LOGGING_CALLEES: &[&str] = &[
    "debug",
    "log",
    "trace",
    "warn",
    "info",
    "recordMetric",
    "trackMetric",
    "emitMetric",
    "reportMetric",
    "onLog",
    "onDebug",
    "onTrace",
    "onCacheMiss",
    "onCacheHit",
];

const COMPARATOR_KEYS: &[&str] = &["equals", "keyEquals", "compare", "comparator", "keyComparator", "isEqual", "areEqual"];

const KNOWN_KEY_BUILTINS: &[&str] = &["String", "Number", "Boolean", "BigInt", "parseInt", "parseFloat", "encodeURIComponent", "encodeURI"];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MemoSpan {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum CacheKind {
    Map,
    WeakMap,
    Object,
}

impl CacheKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::Map => "Map / LRU cache",
            Self::WeakMap => "WeakMap cache",
            Self::Object => "plain object cache",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum InputKind {
    Boolean,
    String,
    Number,
    Enum,
    Object,
    Function,
    Unknown,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MemoInputIr {
    pub name: String,
    pub local_name: String,
    pub parent_param: Option<String>,
    pub default_value: Option<String>,
    pub kind: InputKind,
    pub observed_literals: Vec<String>,
    pub is_cache_bypass: bool,
    pub in_cache_key: bool,
    pub covered_by_parent_key: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum EffectKind {
    EarlyReturnGate,
    ConditionalAppendOrWrite,
    ConditionalReturn,
    OutputField,
    ComputationArg,
    DirectValue,
}

impl EffectKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::EarlyReturnGate => "early-return gate",
            Self::ConditionalAppendOrWrite => "conditional append/mutation",
            Self::ConditionalReturn => "conditional branch",
            Self::OutputField => "output field",
            Self::ComputationArg => "computation input",
            Self::DirectValue => "direct value",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OutputEffectIr {
    pub input_name: String,
    pub kind: EffectKind,
    pub target: String,
    pub negated: bool,
    pub compared_literal: Option<String>,
    pub site: MemoSpan,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum LossyCoercionKind {
    NumberToNaN,
    UnaryPlusToNaN,
    ParseIntToNaN,
}

impl LossyCoercionKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::NumberToNaN => "Number(...) coercion to NaN",
            Self::UnaryPlusToNaN => "unary + coercion to NaN",
            Self::ParseIntToNaN => "parseInt(...) coercion to NaN",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LossyKeyIr {
    pub kind: LossyCoercionKind,
    pub collapses_whole_key: bool,
    pub collapsed_inputs: Vec<String>,
    pub expr_text: String,
    pub site: MemoSpan,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MemoSiteIr {
    pub key: String,
    pub file_path: String,
    pub source_digest: String,
    pub function_name: String,
    pub cache_name: String,
    pub cache_kind: CacheKind,
    pub cache_decl_site: Option<MemoSpan>,
    pub fn_site: MemoSpan,
    pub key_var_name: Option<String>,
    pub key_expr_text: String,
    pub key_site: MemoSpan,
    pub lookup_site: MemoSpan,
    pub store_site: MemoSpan,
    pub key_uses_json_stringify: bool,
    pub key_helper_name: Option<String>,
    pub inputs: Vec<MemoInputIr>,
    pub bypass_guards: Vec<String>,
    pub effects: Vec<OutputEffectIr>,
    pub logging_only_inputs: Vec<String>,
    pub lossy_key: Option<LossyKeyIr>,
    pub unknown_reason: Option<String>,
}

#[derive(Debug, Clone)]
struct CacheDeclInfo {
    kind: CacheKind,
    site: MemoSpan,
    has_custom_comparator: bool,
}

#[derive(Debug, Clone, Default)]
struct HelperKeySummary {
    params: Vec<String>,
    /// Param indices that enter `JSON.stringify(...)` (whole param or `{ ...param }`).
    stringified_params: BTreeSet<usize>,
    /// Param indices directly read (concat, template, etc.).
    read_params: BTreeSet<usize>,
    /// `(param_idx, prop_name)` explicitly read.
    read_props: BTreeSet<(usize, String)>,
    uses_json_stringify: bool,
    lossy: Option<(LossyCoercionKind, bool, Vec<usize>, String)>,
    opaque_external_call_on_param: Option<usize>,
}

#[derive(Debug, Default)]
struct FileContext {
    caches: BTreeMap<String, CacheDeclInfo>,
    /// Cache variable name -> set of enclosing function spans (or `0` for top-level) that clear/delete/mutate it.
    clear_or_delete_sites: BTreeMap<String, Vec<(u32, MemoSpan)>>,
    set_owner_spans: BTreeMap<String, BTreeSet<u32>>,
    /// Interface / type-literal field types in this file: `TypeName -> (field -> (InputKind, Vec<literal>))`.
    type_fields: BTreeMap<String, BTreeMap<String, (InputKind, Vec<String>)>>,
    /// Local helper functions in this file for key computation.
    helpers: BTreeMap<String, HelperKeySummary>,
}

/// Extracts all read-through memoization sites across source files in `program`.
pub fn extract_program(program: &Program) -> Vec<MemoSiteIr> {
    let mut candidate_files: Vec<(&str, &str)> = Vec::new();
    let mut external_clear_names: BTreeMap<String, String> = BTreeMap::new();

    for file in &program.files {
        if file.kind != FileKind::Source || !file.parsed || is_non_prod_path(file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        // Track cross-file `.clear()` / `.delete(` calls on imported cache names.
        if text.contains(".clear(") || text.contains(".delete(") {
            collect_cross_file_clears(file.path.as_str(), text, &mut external_clear_names);
        }
        if looks_like_memo_candidate(text) {
            candidate_files.push((file.path.as_str(), text));
        }
    }

    let mut sites = Vec::new();
    for &(path, text) in &candidate_files {
        extract_file(path, text, &external_clear_names, &mut sites);
    }

    sites.sort_by(|a, b| {
        a.file_path.cmp(&b.file_path).then_with(|| a.lookup_site.line.cmp(&b.lookup_site.line)).then_with(|| a.key.cmp(&b.key))
    });
    sites
}

fn is_non_prod_path(path: &str) -> bool {
    path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn looks_like_memo_candidate(text: &str) -> bool {
    if text.contains(".get(") && text.contains(".set(") {
        return true;
    }
    text.contains('[')
        && text.contains(']')
        && text.contains("return")
        && (text.contains(" in ")
            || text.contains("hasOwn")
            || text.contains("!== undefined")
            || text.contains("!= null")
            || text.contains("cache")
            || text.contains("Cache")
            || text.contains("memo")
            || text.contains("Memo"))
}

fn collect_cross_file_clears(path: &str, text: &str, out: &mut BTreeMap<String, String>) {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return;
    }
    let mut imported_names: BTreeSet<String> = BTreeSet::new();
    for stmt in &parsed.program.body {
        if let Statement::ImportDeclaration(imp) = stmt
            && let Some(specs) = &imp.specifiers
        {
            for spec in specs {
                imported_names.insert(spec.local().name.as_str().to_owned());
            }
        }
    }
    if imported_names.is_empty() {
        return;
    }
    let mut cleared = BTreeSet::new();
    for stmt in &parsed.program.body {
        scan_stmt_for_cache_clears(stmt, &imported_names, &mut cleared);
    }
    for name in cleared {
        out.entry(name).or_insert_with(|| path.to_owned());
    }
}

fn scan_stmt_for_cache_clears(stmt: &Statement<'_>, targets: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    match stmt {
        Statement::ExpressionStatement(e) => scan_expr_for_cache_clears(&e.expression, targets, out),
        Statement::BlockStatement(b) => {
            for s in &b.body {
                scan_stmt_for_cache_clears(s, targets, out);
            }
        }
        Statement::IfStatement(i) => {
            scan_expr_for_cache_clears(&i.test, targets, out);
            scan_stmt_for_cache_clears(&i.consequent, targets, out);
            if let Some(alt) = &i.alternate {
                scan_stmt_for_cache_clears(alt, targets, out);
            }
        }
        Statement::FunctionDeclaration(f) => {
            if let Some(b) = &f.body {
                for s in &b.statements {
                    scan_stmt_for_cache_clears(s, targets, out);
                }
            }
        }
        Statement::ExportDeclaration(e) => match &e.declaration {
            Declaration::FunctionDeclaration(f) => {
                if let Some(b) = &f.body {
                    for s in &b.statements {
                        scan_stmt_for_cache_clears(s, targets, out);
                    }
                }
            }
            Declaration::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let Some(init) = &d.init {
                        scan_expr_for_cache_clears(init, targets, out);
                    }
                }
            }
            _ => {}
        },
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(init) = &d.init {
                    scan_expr_for_cache_clears(init, targets, out);
                }
            }
        }
        Statement::ReturnStatement(r) => {
            if let Some(a) = &r.argument {
                scan_expr_for_cache_clears(a, targets, out);
            }
        }
        Statement::TryStatement(t) => {
            for s in &t.block.body {
                scan_stmt_for_cache_clears(s, targets, out);
            }
            if let Some(h) = &t.handler {
                for s in &h.body.body {
                    scan_stmt_for_cache_clears(s, targets, out);
                }
            }
            if let Some(f) = &t.finalizer {
                for s in &f.body {
                    scan_stmt_for_cache_clears(s, targets, out);
                }
            }
        }
        _ => {}
    }
}

fn scan_expr_for_cache_clears(expr: &Expression<'_>, targets: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    match expr.get_inner_expression() {
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
                && let Some(recv) = receiver_name(&m.object)
                && matches!(m.property.name.as_str(), "clear" | "delete" | "set")
                && targets.contains(recv.as_str())
            {
                out.insert(recv);
            }
            for arg in &call.arguments {
                if let Some(ae) = arg.as_expression() {
                    scan_expr_for_cache_clears(ae, targets, out);
                }
            }
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::Delete => {
            if let Expression::ComputedMemberExpression(m) = u.argument.get_inner_expression()
                && let Some(recv) = receiver_name(&m.object)
                && targets.contains(recv.as_str())
            {
                out.insert(recv);
            }
        }
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(b) => {
                for s in &b.statements {
                    scan_stmt_for_cache_clears(s, targets, out);
                }
            }
            other => {
                if let Some(e) = other.as_expression() {
                    scan_expr_for_cache_clears(e, targets, out);
                }
            }
        },
        Expression::FunctionExpression(f) => {
            if let Some(b) = &f.body {
                for s in &b.statements {
                    scan_stmt_for_cache_clears(s, targets, out);
                }
            }
        }
        _ => {}
    }
}

fn make_span(path: &str, text: &str, lines: &LineIndex<'_>, span: Span) -> MemoSpan {
    let loc = lines.span(span.start, span.end);
    let raw = text.get(span.start as usize..span.end as usize).unwrap_or("");
    MemoSpan { path: path.to_owned(), line: loc.line, column: loc.column, excerpt: compact_excerpt(raw, 120) }
}

fn compact_excerpt(raw: &str, max_chars: usize) -> String {
    let mut out = String::new();
    let mut prev_ws = false;
    for ch in raw.chars() {
        if ch.is_whitespace() {
            if !prev_ws {
                out.push(' ');
                prev_ws = true;
            }
        } else {
            out.push(ch);
            prev_ws = false;
        }
        if out.chars().count() >= max_chars {
            out.push('…');
            break;
        }
    }
    out.trim().to_owned()
}

fn slice_text(text: &str, span: Span) -> &str {
    text.get(span.start as usize..span.end as usize).unwrap_or("")
}

fn receiver_name(expr: &Expression<'_>) -> Option<String> {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => Some(id.name.as_str().to_owned()),
        Expression::StaticMemberExpression(m) => {
            if matches!(m.object.get_inner_expression(), Expression::ThisExpression(_)) {
                Some(format!("this.{}", m.property.name.as_str()))
            } else {
                let base = receiver_name(&m.object)?;
                Some(format!("{base}.{}", m.property.name.as_str()))
            }
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// File extraction
// ---------------------------------------------------------------------------

struct CandidateFn<'a> {
    name: String,
    span: Span,
    params: &'a FormalParameters<'a>,
    stmts: &'a [Statement<'a>],
    local_caches: BTreeMap<String, CacheDeclInfo>,
}

fn extract_file(path: &str, text: &str, external_clears: &BTreeMap<String, String>, out: &mut Vec<MemoSiteIr>) {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return;
    }
    let lines = LineIndex::new(text);
    let source_digest = format!("xxh3:{:016x}", xxhash_rust::xxh3::xxh3_64(text.as_bytes()));

    let mut ctx = FileContext::default();
    for stmt in &parsed.program.body {
        collect_file_context(stmt, path, text, &lines, &mut ctx);
    }

    // Collect local cache clear/delete/set sites across all statements in this file.
    for stmt in &parsed.program.body {
        collect_cache_mutations_stmt(stmt, 0, path, text, &lines, &mut ctx);
    }

    let mut fns: Vec<CandidateFn<'_>> = Vec::new();
    for stmt in &parsed.program.body {
        collect_candidate_fns(stmt, path, text, &lines, &mut fns);
    }

    for func in &fns {
        if let Some(site) = analyze_candidate_fn(func, path, text, &lines, &source_digest, &ctx, external_clears) {
            out.push(site);
        }
    }
}

fn collect_file_context(stmt: &Statement<'_>, path: &str, text: &str, lines: &LineIndex<'_>, ctx: &mut FileContext) {
    match stmt {
        Statement::VariableDeclaration(vd) => collect_var_caches_and_helpers(vd, path, text, lines, ctx),
        Statement::FunctionDeclaration(f) => {
            if let Some(id) = &f.id
                && let Some(body) = &f.body
            {
                let summary = summarize_helper_fn(&f.params, &body.statements, text);
                ctx.helpers.insert(id.name.as_str().to_owned(), summary);
            }
        }
        Statement::TSInterfaceDeclaration(iface) => {
            let mut fields = BTreeMap::new();
            for sig in &iface.body.body {
                if let TSSignature::TSPropertySignature(prop) = sig
                    && let Some(name) = key_name(&prop.key)
                    && let Some(ann) = &prop.type_annotation
                {
                    fields.insert(name.to_owned(), classify_ts_type(&ann.type_annotation));
                }
            }
            ctx.type_fields.insert(iface.id.name.as_str().to_owned(), fields);
        }
        Statement::TSTypeAliasDeclaration(ta) => {
            if let TSType::TSTypeLiteral(lit) = &ta.type_annotation {
                let mut fields = BTreeMap::new();
                for sig in &lit.members {
                    if let TSSignature::TSPropertySignature(prop) = sig
                        && let Some(name) = key_name(&prop.key)
                        && let Some(ann) = &prop.type_annotation
                    {
                        fields.insert(name.to_owned(), classify_ts_type(&ann.type_annotation));
                    }
                }
                ctx.type_fields.insert(ta.id.name.as_str().to_owned(), fields);
            }
        }
        Statement::ExportDeclaration(e) => match &e.declaration {
            Declaration::VariableDeclaration(vd) => collect_var_caches_and_helpers(vd, path, text, lines, ctx),
            Declaration::FunctionDeclaration(f) => {
                if let Some(id) = &f.id
                    && let Some(body) = &f.body
                {
                    let summary = summarize_helper_fn(&f.params, &body.statements, text);
                    ctx.helpers.insert(id.name.as_str().to_owned(), summary);
                }
            }
            Declaration::TSInterfaceDeclaration(iface) => {
                let mut fields = BTreeMap::new();
                for sig in &iface.body.body {
                    if let TSSignature::TSPropertySignature(prop) = sig
                        && let Some(name) = key_name(&prop.key)
                        && let Some(ann) = &prop.type_annotation
                    {
                        fields.insert(name.to_owned(), classify_ts_type(&ann.type_annotation));
                    }
                }
                ctx.type_fields.insert(iface.id.name.as_str().to_owned(), fields);
            }
            Declaration::TSTypeAliasDeclaration(ta) => {
                if let TSType::TSTypeLiteral(lit) = &ta.type_annotation {
                    let mut fields = BTreeMap::new();
                    for sig in &lit.members {
                        if let TSSignature::TSPropertySignature(prop) = sig
                            && let Some(name) = key_name(&prop.key)
                            && let Some(ann) = &prop.type_annotation
                        {
                            fields.insert(name.to_owned(), classify_ts_type(&ann.type_annotation));
                        }
                    }
                    ctx.type_fields.insert(ta.id.name.as_str().to_owned(), fields);
                }
            }
            _ => {}
        },
        _ => {}
    }
}

fn collect_var_caches_and_helpers(vd: &VariableDeclaration<'_>, path: &str, text: &str, lines: &LineIndex<'_>, ctx: &mut FileContext) {
    for decl in &vd.declarations {
        let BindingPattern::BindingIdentifier(id) = &decl.id else { continue };
        let Some(init) = &decl.init else { continue };
        if let Some(info) = detect_cache_decl(init, path, text, lines) {
            ctx.caches.insert(id.name.as_str().to_owned(), info);
        }
        match init.get_inner_expression() {
            Expression::ArrowFunctionExpression(a) => {
                let summary = match &a.body {
                    ArrowFunctionBody::FunctionBody(b) => summarize_helper_fn(&a.params, &b.statements, text),
                    other => summarize_helper_expr(&a.params, other.as_expression(), text),
                };
                ctx.helpers.insert(id.name.as_str().to_owned(), summary);
            }
            Expression::FunctionExpression(f) => {
                if let Some(body) = &f.body {
                    let summary = summarize_helper_fn(&f.params, &body.statements, text);
                    ctx.helpers.insert(id.name.as_str().to_owned(), summary);
                }
            }
            _ => {}
        }
    }
}

fn detect_cache_decl(init: &Expression<'_>, path: &str, text: &str, lines: &LineIndex<'_>) -> Option<CacheDeclInfo> {
    let inner = init.get_inner_expression();
    match inner {
        Expression::NewExpression(ne) => {
            let name = callee_name(&ne.callee).unwrap_or("");
            let kind = if name == "WeakMap" {
                CacheKind::WeakMap
            } else if name == "Map" || name.contains("Cache") || name.contains("LRU") || name.contains("Lru") {
                CacheKind::Map
            } else {
                return None;
            };
            let has_custom_comparator = args_have_comparator(&ne.arguments);
            Some(CacheDeclInfo { kind, site: make_span(path, text, lines, ne.span), has_custom_comparator })
        }
        Expression::CallExpression(call) => {
            let name = callee_name(&call.callee).unwrap_or("");
            if name == "create"
                && matches!(call.callee.get_inner_expression(), Expression::StaticMemberExpression(m) if matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name == "Object"))
            {
                return Some(CacheDeclInfo {
                    kind: CacheKind::Object,
                    site: make_span(path, text, lines, call.span),
                    has_custom_comparator: false,
                });
            }
            let lower = name.to_ascii_lowercase();
            if lower.contains("cache") || lower.contains("lru") || lower.contains("memo") {
                let has_custom_comparator = args_have_comparator(&call.arguments);
                return Some(CacheDeclInfo { kind: CacheKind::Map, site: make_span(path, text, lines, call.span), has_custom_comparator });
            }
            None
        }
        Expression::ObjectExpression(obj) if obj.properties.is_empty() => {
            Some(CacheDeclInfo { kind: CacheKind::Object, site: make_span(path, text, lines, obj.span), has_custom_comparator: false })
        }
        _ => None,
    }
}

fn args_have_comparator(args: &[Argument<'_>]) -> bool {
    for arg in args {
        let Some(expr) = arg.as_expression() else { continue };
        if let Expression::ObjectExpression(obj) = expr.get_inner_expression() {
            for prop in &obj.properties {
                let key = match prop {
                    ObjectPropertyKind::ObjectProperty(p) => key_name(&p.key),
                    ObjectPropertyKind::MethodProperty(m) => key_name(&m.key),
                    ObjectPropertyKind::SpreadProperty(_) => None,
                };
                if key.is_some_and(|k| COMPARATOR_KEYS.contains(&k)) {
                    return true;
                }
            }
        }
    }
    false
}

fn collect_cache_mutations_stmt(
    stmt: &Statement<'_>,
    owner_start: u32,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    ctx: &mut FileContext,
) {
    match stmt {
        Statement::FunctionDeclaration(f) => {
            if let Some(b) = &f.body {
                for s in &b.statements {
                    collect_cache_mutations_stmt(s, f.span.start, path, text, lines, ctx);
                }
            }
        }
        Statement::ExportDeclaration(e) => match &e.declaration {
            Declaration::FunctionDeclaration(f) => {
                if let Some(b) = &f.body {
                    for s in &b.statements {
                        collect_cache_mutations_stmt(s, f.span.start, path, text, lines, ctx);
                    }
                }
            }
            Declaration::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let Some(init) = &d.init {
                        collect_cache_mutations_expr(init, owner_start, path, text, lines, ctx);
                    }
                }
            }
            Declaration::ClassDeclaration(c) => {
                for elem in &c.body.body {
                    if let ClassElement::MethodDefinition(m) = elem
                        && let Some(b) = &m.value.body
                    {
                        for s in &b.statements {
                            collect_cache_mutations_stmt(s, m.span.start, path, text, lines, ctx);
                        }
                    }
                }
            }
            _ => {}
        },
        Statement::ExportDefaultDeclaration(e) => {
            if let ExportDefaultDeclarationKind::FunctionDeclaration(f) = &e.declaration
                && let Some(b) = &f.body
            {
                for s in &b.statements {
                    collect_cache_mutations_stmt(s, f.span.start, path, text, lines, ctx);
                }
            }
        }
        Statement::ClassDeclaration(c) => {
            for elem in &c.body.body {
                if let ClassElement::MethodDefinition(m) = elem
                    && let Some(b) = &m.value.body
                {
                    for s in &b.statements {
                        collect_cache_mutations_stmt(s, m.span.start, path, text, lines, ctx);
                    }
                }
            }
        }
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(init) = &d.init {
                    collect_cache_mutations_expr(init, owner_start, path, text, lines, ctx);
                }
            }
        }
        Statement::ExpressionStatement(e) => collect_cache_mutations_expr(&e.expression, owner_start, path, text, lines, ctx),
        Statement::ReturnStatement(r) => {
            if let Some(a) = &r.argument {
                collect_cache_mutations_expr(a, owner_start, path, text, lines, ctx);
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                collect_cache_mutations_stmt(s, owner_start, path, text, lines, ctx);
            }
        }
        Statement::IfStatement(i) => {
            collect_cache_mutations_expr(&i.test, owner_start, path, text, lines, ctx);
            collect_cache_mutations_stmt(&i.consequent, owner_start, path, text, lines, ctx);
            if let Some(alt) = &i.alternate {
                collect_cache_mutations_stmt(alt, owner_start, path, text, lines, ctx);
            }
        }
        Statement::ForStatement(f) => collect_cache_mutations_stmt(&f.body, owner_start, path, text, lines, ctx),
        Statement::ForOfStatement(f) => collect_cache_mutations_stmt(&f.body, owner_start, path, text, lines, ctx),
        Statement::ForInStatement(f) => collect_cache_mutations_stmt(&f.body, owner_start, path, text, lines, ctx),
        Statement::WhileStatement(w) => collect_cache_mutations_stmt(&w.body, owner_start, path, text, lines, ctx),
        Statement::TryStatement(t) => {
            for s in &t.block.body {
                collect_cache_mutations_stmt(s, owner_start, path, text, lines, ctx);
            }
            if let Some(h) = &t.handler {
                for s in &h.body.body {
                    collect_cache_mutations_stmt(s, owner_start, path, text, lines, ctx);
                }
            }
            if let Some(f) = &t.finalizer {
                for s in &f.body {
                    collect_cache_mutations_stmt(s, owner_start, path, text, lines, ctx);
                }
            }
        }
        _ => {}
    }
}

fn collect_cache_mutations_expr(
    expr: &Expression<'_>,
    owner_start: u32,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    ctx: &mut FileContext,
) {
    match expr.get_inner_expression() {
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
                && let Some(recv) = receiver_name(&m.object)
            {
                let method = m.property.name.as_str();
                if method == "clear" || method == "delete" {
                    ctx.clear_or_delete_sites.entry(recv).or_default().push((owner_start, make_span(path, text, lines, call.span)));
                } else if method == "set" {
                    ctx.set_owner_spans.entry(recv).or_default().insert(owner_start);
                }
            }
            for arg in &call.arguments {
                if let Some(ae) = arg.as_expression() {
                    collect_cache_mutations_expr(ae, owner_start, path, text, lines, ctx);
                }
            }
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::Delete => {
            if let Expression::ComputedMemberExpression(m) = u.argument.get_inner_expression()
                && let Some(recv) = receiver_name(&m.object)
            {
                ctx.clear_or_delete_sites.entry(recv).or_default().push((owner_start, make_span(path, text, lines, u.span)));
            }
        }
        Expression::AssignmentExpression(a) => {
            if let AssignmentTarget::ComputedMemberExpression(m) = &a.left
                && let Some(recv) = receiver_name(&m.object)
            {
                ctx.set_owner_spans.entry(recv).or_default().insert(owner_start);
            }
            collect_cache_mutations_expr(&a.right, owner_start, path, text, lines, ctx);
        }
        Expression::ArrowFunctionExpression(a) => {
            let next_owner = a.span.start;
            match &a.body {
                ArrowFunctionBody::FunctionBody(b) => {
                    for s in &b.statements {
                        collect_cache_mutations_stmt(s, next_owner, path, text, lines, ctx);
                    }
                }
                other => {
                    if let Some(e) = other.as_expression() {
                        collect_cache_mutations_expr(e, next_owner, path, text, lines, ctx);
                    }
                }
            }
        }
        Expression::FunctionExpression(f) => {
            let next_owner = f.span.start;
            if let Some(b) = &f.body {
                for s in &b.statements {
                    collect_cache_mutations_stmt(s, next_owner, path, text, lines, ctx);
                }
            }
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Local key helper summarization (e.g. Vue `genCacheKey(source, options)`)
// ---------------------------------------------------------------------------

fn summarize_helper_fn(params: &FormalParameters<'_>, stmts: &[Statement<'_>], text: &str) -> HelperKeySummary {
    let mut summary = HelperKeySummary::default();
    let mut param_map: BTreeMap<String, usize> = BTreeMap::new();
    for (idx, p) in params.items.iter().enumerate() {
        let name = match &p.pattern {
            BindingPattern::BindingIdentifier(id) => id.name.as_str().to_owned(),
            _ => format!("arg{idx}"),
        };
        param_map.insert(name.clone(), idx);
        summary.params.push(name);
    }
    for stmt in stmts {
        summarize_helper_stmt(stmt, &param_map, text, &mut summary);
    }
    summary
}

fn summarize_helper_expr(params: &FormalParameters<'_>, expr: Option<&Expression<'_>>, text: &str) -> HelperKeySummary {
    let mut summary = HelperKeySummary::default();
    let mut param_map: BTreeMap<String, usize> = BTreeMap::new();
    for (idx, p) in params.items.iter().enumerate() {
        let name = match &p.pattern {
            BindingPattern::BindingIdentifier(id) => id.name.as_str().to_owned(),
            _ => format!("arg{idx}"),
        };
        param_map.insert(name.clone(), idx);
        summary.params.push(name);
    }
    if let Some(e) = expr {
        summarize_helper_expr_inner(e, &param_map, false, text, &mut summary);
    }
    summary
}

fn summarize_helper_stmt(stmt: &Statement<'_>, param_map: &BTreeMap<String, usize>, text: &str, out: &mut HelperKeySummary) {
    match stmt {
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                summarize_helper_expr_inner(arg, param_map, false, text, out);
            }
        }
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(init) = &d.init {
                    summarize_helper_expr_inner(init, param_map, false, text, out);
                }
            }
        }
        Statement::ExpressionStatement(e) => summarize_helper_expr_inner(&e.expression, param_map, false, text, out),
        Statement::BlockStatement(b) => {
            for s in &b.body {
                summarize_helper_stmt(s, param_map, text, out);
            }
        }
        Statement::IfStatement(i) => {
            summarize_helper_expr_inner(&i.test, param_map, false, text, out);
            summarize_helper_stmt(&i.consequent, param_map, text, out);
            if let Some(alt) = &i.alternate {
                summarize_helper_stmt(alt, param_map, text, out);
            }
        }
        _ => {}
    }
}

fn summarize_helper_expr_inner(
    expr: &Expression<'_>,
    param_map: &BTreeMap<String, usize>,
    in_json_stringify: bool,
    text: &str,
    out: &mut HelperKeySummary,
) {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => {
            if let Some(&idx) = param_map.get(id.name.as_str()) {
                out.read_params.insert(idx);
                if in_json_stringify {
                    out.stringified_params.insert(idx);
                }
            }
        }
        Expression::StaticMemberExpression(m) => {
            if let Expression::Identifier(id) = m.object.get_inner_expression()
                && let Some(&idx) = param_map.get(id.name.as_str())
            {
                out.read_props.insert((idx, m.property.name.as_str().to_owned()));
                return;
            }
            summarize_helper_expr_inner(&m.object, param_map, in_json_stringify, text, out);
        }
        Expression::ChainExpression(c) => {
            if let Some(me) = c.expression.as_member_expression() {
                if let Expression::Identifier(id) = me.object().get_inner_expression()
                    && let Some(&idx) = param_map.get(id.name.as_str())
                    && let Some(prop) = me.static_property_name().and_then(|p| p.as_str())
                {
                    out.read_props.insert((idx, prop.to_owned()));
                    return;
                }
                summarize_helper_expr_inner(me.object(), param_map, in_json_stringify, text, out);
            }
        }
        Expression::BinaryExpression(b) => {
            if b.operator == BinaryOperator::Addition
                && is_number_call_expr(&b.left)
                && is_number_call_expr(&b.right)
                && out.lossy.is_none()
            {
                let mut indices = BTreeSet::new();
                collect_param_indices(&b.left, param_map, &mut indices);
                collect_param_indices(&b.right, param_map, &mut indices);
                if !indices.is_empty() {
                    out.lossy =
                        Some((LossyCoercionKind::NumberToNaN, true, indices.into_iter().collect(), slice_text(text, b.span).to_owned()));
                }
            }
            summarize_helper_expr_inner(&b.left, param_map, in_json_stringify, text, out);
            summarize_helper_expr_inner(&b.right, param_map, in_json_stringify, text, out);
        }
        Expression::TemplateLiteral(t) => {
            for e in &t.expressions {
                summarize_helper_expr_inner(e, param_map, in_json_stringify, text, out);
            }
        }
        Expression::CallExpression(call) => {
            let is_json_str = is_json_stringify_call(call);
            if is_json_str {
                out.uses_json_stringify = true;
                if let Some(first) = call.arguments.first().and_then(Argument::as_expression) {
                    summarize_helper_expr_inner(first, param_map, true, text, out);
                }
                return;
            }
            if is_number_call_expr(expr) && out.lossy.is_none() {
                let mut indices = BTreeSet::new();
                for arg in &call.arguments {
                    if let Some(ae) = arg.as_expression() {
                        collect_param_indices(ae, param_map, &mut indices);
                    }
                }
                if !indices.is_empty() && call.arguments.first().and_then(Argument::as_expression).is_some_and(expr_looks_string_concat) {
                    out.lossy = Some((
                        LossyCoercionKind::NumberToNaN,
                        false,
                        indices.into_iter().collect(),
                        slice_text(text, call.span).to_owned(),
                    ));
                }
            }
            let callee = callee_name(&call.callee).unwrap_or("");
            let is_known = KNOWN_KEY_BUILTINS.contains(&callee);
            for arg in &call.arguments {
                if let Some(ae) = arg.as_expression() {
                    if !is_known
                        && let Expression::Identifier(id) = ae.get_inner_expression()
                        && let Some(&idx) = param_map.get(id.name.as_str())
                    {
                        out.opaque_external_call_on_param.get_or_insert(idx);
                    }
                    summarize_helper_expr_inner(ae, param_map, in_json_stringify, text, out);
                }
            }
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                match prop {
                    ObjectPropertyKind::ObjectProperty(p) => {
                        summarize_helper_expr_inner(&p.value, param_map, in_json_stringify, text, out);
                    }
                    ObjectPropertyKind::SpreadProperty(sp) => {
                        summarize_helper_expr_inner(&sp.argument, param_map, in_json_stringify, text, out);
                    }
                    ObjectPropertyKind::MethodProperty(_) => {}
                }
            }
        }
        Expression::ArrayExpression(arr) => {
            for elem in &arr.elements {
                if let Some(ae) = elem.as_expression() {
                    summarize_helper_expr_inner(ae, param_map, in_json_stringify, text, out);
                }
            }
        }
        Expression::ConditionalExpression(c) => {
            summarize_helper_expr_inner(&c.test, param_map, in_json_stringify, text, out);
            summarize_helper_expr_inner(&c.consequent, param_map, in_json_stringify, text, out);
            summarize_helper_expr_inner(&c.alternate, param_map, in_json_stringify, text, out);
        }
        Expression::LogicalExpression(l) => {
            summarize_helper_expr_inner(&l.left, param_map, in_json_stringify, text, out);
            summarize_helper_expr_inner(&l.right, param_map, in_json_stringify, text, out);
        }
        Expression::UnaryExpression(u) => summarize_helper_expr_inner(&u.argument, param_map, in_json_stringify, text, out),
        _ => {}
    }
}

fn collect_param_indices(expr: &Expression<'_>, param_map: &BTreeMap<String, usize>, out: &mut BTreeSet<usize>) {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => {
            if let Some(&idx) = param_map.get(id.name.as_str()) {
                out.insert(idx);
            }
        }
        Expression::BinaryExpression(b) => {
            collect_param_indices(&b.left, param_map, out);
            collect_param_indices(&b.right, param_map, out);
        }
        Expression::StaticMemberExpression(m) => collect_param_indices(&m.object, param_map, out),
        Expression::CallExpression(c) => {
            for a in &c.arguments {
                if let Some(ae) = a.as_expression() {
                    collect_param_indices(ae, param_map, out);
                }
            }
        }
        Expression::TemplateLiteral(t) => {
            for e in &t.expressions {
                collect_param_indices(e, param_map, out);
            }
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Candidate function discovery
// ---------------------------------------------------------------------------

fn collect_candidate_fns<'a>(stmt: &'a Statement<'a>, path: &str, text: &str, lines: &LineIndex<'_>, out: &mut Vec<CandidateFn<'a>>) {
    match stmt {
        Statement::FunctionDeclaration(f) => push_candidate_fn(f, None, path, text, lines, out),
        Statement::ExportDeclaration(e) => match &e.declaration {
            Declaration::FunctionDeclaration(f) => push_candidate_fn(f, None, path, text, lines, out),
            Declaration::VariableDeclaration(vd) => collect_var_candidate_fns(vd, path, text, lines, out),
            Declaration::ClassDeclaration(c) => collect_class_candidate_fns(c, path, text, lines, out),
            _ => {}
        },
        Statement::ExportDefaultDeclaration(e) => {
            if let ExportDefaultDeclarationKind::FunctionDeclaration(f) = &e.declaration {
                push_candidate_fn(f, Some("default"), path, text, lines, out);
            }
        }
        Statement::VariableDeclaration(vd) => collect_var_candidate_fns(vd, path, text, lines, out),
        Statement::ClassDeclaration(c) => collect_class_candidate_fns(c, path, text, lines, out),
        _ => {}
    }
}

fn push_candidate_fn<'a>(
    f: &'a Function<'a>,
    fallback: Option<&str>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    out: &mut Vec<CandidateFn<'a>>,
) {
    let Some(body) = &f.body else { return };
    let name = f.id.as_ref().map(|id| id.name.as_str()).or(fallback).unwrap_or("anonymous").to_owned();
    let local_caches = collect_local_caches(&body.statements, path, text, lines);
    // Check if this is a factory returning a memoized closure over its local cache.
    if !local_caches.is_empty()
        && let Some(inner) = find_returned_closure(&body.statements, &name, &local_caches)
    {
        out.push(inner);
    }
    out.push(CandidateFn { name, span: f.span, params: &f.params, stmts: &body.statements, local_caches });
}

fn collect_var_candidate_fns<'a>(
    vd: &'a VariableDeclaration<'a>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    out: &mut Vec<CandidateFn<'a>>,
) {
    for decl in &vd.declarations {
        let BindingPattern::BindingIdentifier(id) = &decl.id else { continue };
        let Some(init) = &decl.init else { continue };
        let name = id.name.as_str().to_owned();
        match init.get_inner_expression() {
            Expression::ArrowFunctionExpression(a) => {
                if let ArrowFunctionBody::FunctionBody(b) = &a.body {
                    let local_caches = collect_local_caches(&b.statements, path, text, lines);
                    if !local_caches.is_empty()
                        && let Some(inner) = find_returned_closure(&b.statements, &name, &local_caches)
                    {
                        out.push(inner);
                    }
                    out.push(CandidateFn { name, span: a.span, params: &a.params, stmts: &b.statements, local_caches });
                }
            }
            Expression::FunctionExpression(f) => {
                if let Some(body) = &f.body {
                    let local_caches = collect_local_caches(&body.statements, path, text, lines);
                    if !local_caches.is_empty()
                        && let Some(inner) = find_returned_closure(&body.statements, &name, &local_caches)
                    {
                        out.push(inner);
                    }
                    out.push(CandidateFn { name, span: f.span, params: &f.params, stmts: &body.statements, local_caches });
                }
            }
            _ => {}
        }
    }
}

fn collect_class_candidate_fns<'a>(
    c: &'a oxc_ast::ast::Class<'a>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    out: &mut Vec<CandidateFn<'a>>,
) {
    let class_name = c.id.as_ref().map_or("Class", |id| id.name.as_str());
    let mut class_caches = BTreeMap::new();
    for elem in &c.body.body {
        if let ClassElement::PropertyDefinition(p) = elem
            && let Some(k) = key_name(&p.key)
            && let Some(val) = &p.value
            && let Some(info) = detect_cache_decl(val, path, text, lines)
        {
            class_caches.insert(format!("this.{k}"), info);
        }
    }
    for elem in &c.body.body {
        if let ClassElement::MethodDefinition(m) = elem
            && let Some(body) = &m.value.body
        {
            let method = key_name(&m.key).unwrap_or("method");
            let mut local_caches = class_caches.clone();
            local_caches.extend(collect_local_caches(&body.statements, path, text, lines));
            out.push(CandidateFn {
                name: format!("{class_name}.{method}"),
                span: m.span,
                params: &m.value.params,
                stmts: &body.statements,
                local_caches,
            });
        }
    }
}

fn collect_local_caches(stmts: &[Statement<'_>], path: &str, text: &str, lines: &LineIndex<'_>) -> BTreeMap<String, CacheDeclInfo> {
    let mut out = BTreeMap::new();
    for stmt in stmts {
        if let Statement::VariableDeclaration(vd) = stmt {
            for decl in &vd.declarations {
                if let BindingPattern::BindingIdentifier(id) = &decl.id
                    && let Some(init) = &decl.init
                    && let Some(info) = detect_cache_decl(init, path, text, lines)
                {
                    out.insert(id.name.as_str().to_owned(), info);
                }
            }
        }
    }
    out
}

fn find_returned_closure<'a>(
    stmts: &'a [Statement<'a>],
    outer_name: &str,
    local_caches: &BTreeMap<String, CacheDeclInfo>,
) -> Option<CandidateFn<'a>> {
    for stmt in stmts {
        if let Statement::ReturnStatement(r) = stmt
            && let Some(arg) = &r.argument
        {
            match arg.get_inner_expression() {
                Expression::ArrowFunctionExpression(a) => {
                    if let ArrowFunctionBody::FunctionBody(b) = &a.body {
                        return Some(CandidateFn {
                            name: format!("{outer_name}.closure"),
                            span: a.span,
                            params: &a.params,
                            stmts: &b.statements,
                            local_caches: local_caches.clone(),
                        });
                    }
                }
                Expression::FunctionExpression(f) => {
                    if let Some(b) = &f.body {
                        let inner_name = f.id.as_ref().map_or_else(|| format!("{outer_name}.closure"), |id| id.name.as_str().to_owned());
                        return Some(CandidateFn {
                            name: inner_name,
                            span: f.span,
                            params: &f.params,
                            stmts: &b.statements,
                            local_caches: local_caches.clone(),
                        });
                    }
                }
                _ => {}
            }
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Per-function memoization analysis
// ---------------------------------------------------------------------------

struct FoundMemoPattern<'a> {
    cache_name: String,
    cache_kind: CacheKind,
    key_expr: &'a Expression<'a>,
    key_var_name: Option<String>,
    lookup_stmt_idx: usize,
    lookup_span: Span,
    store_span: Span,
    bypass_guards: Vec<String>,
}

fn analyze_candidate_fn(
    func: &CandidateFn<'_>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    source_digest: &str,
    ctx: &FileContext,
    external_clears: &BTreeMap<String, String>,
) -> Option<MemoSiteIr> {
    let pattern = find_memo_pattern(func.stmts)?;

    let cache_decl = func.local_caches.get(&pattern.cache_name).or_else(|| ctx.caches.get(&pattern.cache_name));
    let cache_kind = cache_decl.map_or(pattern.cache_kind, |d| d.kind);

    // 1. Extract parameters, destructured options, defaults, types, and local aliases.
    let mut inputs = extract_inputs(func.params, func.stmts, ctx);
    let mut aliases: BTreeMap<String, String> = BTreeMap::new();
    collect_input_aliases(func.stmts, &inputs, &mut aliases);

    // Mark cache-bypass guard variables.
    for guard in &pattern.bypass_guards {
        let canonical = resolve_alias(guard, &aliases);
        if let Some(inp) = inputs.iter_mut().find(|i| i.local_name == canonical || i.name == canonical) {
            inp.is_cache_bypass = true;
        }
    }

    // 2. Analyze cache key expression K(...) (following local key variable definitions & mutations before lookup).
    let mut key_info = KeyAnalysis::default();
    let (key_expr_text, key_site_span) = analyze_cache_key(&pattern, func.stmts, &inputs, &aliases, ctx, text, &mut key_info);

    for name in &key_info.read_inputs {
        if let Some(inp) = inputs.iter_mut().find(|i| i.name == *name || i.local_name == *name) {
            inp.in_cache_key = true;
        }
    }
    for parent in &key_info.stringified_parent_objects {
        if let Some(inp) = inputs.iter_mut().find(|i| i.name == *parent || i.local_name == *parent) {
            inp.in_cache_key = true;
        }
        for inp in &mut inputs {
            if inp.parent_param.as_deref() == Some(parent.as_str()) {
                inp.covered_by_parent_key = true;
            }
        }
    }

    // 3. Analyze cold-path statements AFTER the cache lookup/early-return for output-affecting reads.
    let mut cold = ColdAnalysis::default();
    let cold_stmts = func.stmts.get(pattern.lookup_stmt_idx + 1..).unwrap_or(&[]);
    analyze_cold_stmts(cold_stmts, &pattern.cache_name, &pattern.bypass_guards, &inputs, &aliases, path, text, lines, ctx, &mut cold);

    // Refine input kinds from observed literal comparisons on the cold path.
    for (input_name, lits) in &cold.observed_literals {
        if let Some(inp) = inputs.iter_mut().find(|i| i.name == *input_name) {
            for lit in lits {
                if !inp.observed_literals.contains(lit) {
                    inp.observed_literals.push(lit.clone());
                }
            }
            if matches!(inp.kind, InputKind::Unknown | InputKind::String) && !inp.observed_literals.is_empty() {
                inp.kind = InputKind::Enum;
            }
        }
    }

    // Logging-only inputs: inputs read in logging/metrics statements and NEVER in any output-affecting read.
    let effect_inputs: BTreeSet<&str> = cold.effects.iter().map(|e| e.input_name.as_str()).collect();
    let logging_only_inputs: Vec<String> = cold.logging_reads.into_iter().filter(|name| !effect_inputs.contains(name.as_str())).collect();

    // 4. Determine Unknown reasons (external mutation/clear, custom comparator, opaque key/options helper).
    let mut unknown_reason = None;

    if let Some(decl) = cache_decl
        && decl.has_custom_comparator
    {
        unknown_reason = Some(format!("cache `{}` uses a custom key comparator outside static equivalence scope", pattern.cache_name));
    }

    if unknown_reason.is_none()
        && let Some(ext_path) = external_clears.get(&pattern.cache_name)
    {
        unknown_reason = Some(format!("cache `{}` is mutated or cleared externally in `{ext_path}`", pattern.cache_name));
    }

    if unknown_reason.is_none()
        && let Some(clears) = ctx.clear_or_delete_sites.get(&pattern.cache_name)
        && !clears.is_empty()
    {
        let first = &clears[0].1;
        unknown_reason = Some(format!(
            "cache `{}` is cleared or deleted at {}:{} (invalidates warm-hit persistence assumption)",
            pattern.cache_name, first.path, first.line
        ));
    }

    if unknown_reason.is_none()
        && let Some(owners) = ctx.set_owner_spans.get(&pattern.cache_name)
        && owners.iter().any(|&o| o != func.span.start)
    {
        unknown_reason = Some(format!("cache `{}` is mutated by another function in `{path}`", pattern.cache_name));
    }

    if unknown_reason.is_none()
        && let Some(opaque_key) = &key_info.opaque_key_helper
    {
        unknown_reason = Some(format!("cache key delegates to opaque helper `{opaque_key}` without static visibility"));
    }

    let has_concrete_omitted_effect = cold.effects.iter().any(|eff| {
        inputs.iter().find(|i| i.name == eff.input_name).is_some_and(|i| !i.in_cache_key && !i.covered_by_parent_key && !i.is_cache_bypass)
    });

    if unknown_reason.is_none()
        && key_info.lossy_key.is_none()
        && !has_concrete_omitted_effect
        && let Some((callee, opt_param)) = &cold.opaque_whole_options_call
    {
        let opt_covered = inputs.iter().find(|i| i.name == *opt_param).is_some_and(|i| i.in_cache_key || i.covered_by_parent_key);
        if !opt_covered {
            unknown_reason =
                Some(format!("opaque helper `{callee}` reads entire `{opt_param}` object on cold path without static visibility"));
        }
    }

    let lookup_site = make_span(path, text, lines, pattern.lookup_span);
    let store_site = make_span(path, text, lines, pattern.store_span);
    let key_site = make_span(path, text, lines, key_site_span);
    let fn_site = make_span(path, text, lines, func.span);
    let key_id = format!("{}:{}:{}", path, func.name, lookup_site.line);

    let lossy_key = key_info.lossy_key.map(|lk| LossyKeyIr {
        kind: lk.kind,
        collapses_whole_key: lk.collapses_whole_key,
        collapsed_inputs: lk.collapsed_inputs,
        expr_text: lk.expr_text,
        site: make_span(path, text, lines, lk.span),
    });

    Some(MemoSiteIr {
        key: key_id,
        file_path: path.to_owned(),
        source_digest: source_digest.to_owned(),
        function_name: func.name.clone(),
        cache_name: pattern.cache_name,
        cache_kind,
        cache_decl_site: cache_decl.map(|d| d.site.clone()),
        fn_site,
        key_var_name: pattern.key_var_name,
        key_expr_text,
        key_site,
        lookup_site,
        store_site,
        key_uses_json_stringify: key_info.uses_json_stringify,
        key_helper_name: key_info.key_helper_name,
        inputs,
        bypass_guards: pattern.bypass_guards,
        effects: cold.effects,
        logging_only_inputs,
        lossy_key,
        unknown_reason,
    })
}

// ---------------------------------------------------------------------------
// Step A: Find read-through memoization pattern (lookup + early return + store)
// ---------------------------------------------------------------------------

struct RawLookup<'a> {
    cache_name: String,
    cache_kind: CacheKind,
    key_expr: &'a Expression<'a>,
    hit_var: Option<String>,
    stmt_idx: usize,
    span: Span,
    bypass_guards: Vec<String>,
    already_returns: bool,
}

fn find_memo_pattern<'a>(stmts: &'a [Statement<'a>]) -> Option<FoundMemoPattern<'a>> {
    let mut lookups: Vec<RawLookup<'a>> = Vec::new();
    for (idx, stmt) in stmts.iter().enumerate() {
        extract_lookup_in_stmt(stmt, idx, &[], &mut lookups);
    }

    for lookup in lookups {
        // Confirm early return on cache hit (either inside the lookup statement or the immediately following statement).
        let (has_early_return, effective_lookup_idx) = if lookup.already_returns {
            (true, lookup.stmt_idx)
        } else if let Some(hit_var) = &lookup.hit_var {
            if let Some(next) = stmts.get(lookup.stmt_idx + 1)
                && is_early_return_of_var(next, hit_var)
            {
                (true, lookup.stmt_idx + 1)
            } else {
                (false, lookup.stmt_idx)
            }
        } else {
            (false, lookup.stmt_idx)
        };

        if !has_early_return {
            continue;
        }

        // Confirm a matching cache store on the cold path after the lookup.
        let cold_slice = stmts.get(effective_lookup_idx + 1..).unwrap_or(&[]);
        let key_var_name = match lookup.key_expr.get_inner_expression() {
            Expression::Identifier(id) => Some(id.name.as_str().to_owned()),
            _ => None,
        };
        if let Some((store_span, store_guards)) =
            find_matching_store(cold_slice, &lookup.cache_name, lookup.cache_kind, key_var_name.as_deref())
        {
            let mut bypass_guards = lookup.bypass_guards;
            for g in store_guards {
                if !bypass_guards.contains(&g) {
                    bypass_guards.push(g);
                }
            }
            return Some(FoundMemoPattern {
                cache_name: lookup.cache_name,
                cache_kind: lookup.cache_kind,
                key_expr: lookup.key_expr,
                key_var_name,
                lookup_stmt_idx: effective_lookup_idx,
                lookup_span: lookup.span,
                store_span,
                bypass_guards,
            });
        }
    }
    None
}

fn extract_lookup_in_stmt<'a>(stmt: &'a Statement<'a>, stmt_idx: usize, guards: &[String], out: &mut Vec<RawLookup<'a>>) {
    match stmt {
        // `const cached = cache.get(key)` or `const cached = cache[key]`
        Statement::VariableDeclaration(vd) => {
            for decl in &vd.declarations {
                let BindingPattern::BindingIdentifier(id) = &decl.id else { continue };
                let Some(init) = &decl.init else { continue };
                if let Some((cache_name, cache_kind, key_expr)) = match_cache_get(init) {
                    out.push(RawLookup {
                        cache_name,
                        cache_kind,
                        key_expr,
                        hit_var: Some(id.name.as_str().to_owned()),
                        stmt_idx,
                        span: decl.span,
                        bypass_guards: guards.to_vec(),
                        already_returns: false,
                    });
                }
            }
        }
        // `if (cache.has(key)) return cache.get(key)`
        // `if (key in cache) return cache[key]`
        // `if (Object.hasOwn(cache, key)) return cache[key]`
        // `if (!noCache) { const hit = cache.get(key); if (hit) return hit }`
        Statement::IfStatement(if_stmt) => {
            if let Some((cache_name, cache_kind, key_expr)) = match_direct_cache_guard_return(if_stmt) {
                let mut g = guards.to_vec();
                collect_bypass_guard_idents(&if_stmt.test, &cache_name, &mut g);
                out.push(RawLookup {
                    cache_name,
                    cache_kind,
                    key_expr,
                    hit_var: None,
                    stmt_idx,
                    span: if_stmt.span,
                    bypass_guards: g,
                    already_returns: true,
                });
                return;
            }
            // Check bypass guard block: `if (!noCache) { const c = cache.get(k); if (c) return c }`
            let mut next_guards = guards.to_vec();
            collect_guard_idents(&if_stmt.test, &mut next_guards);
            if let Statement::BlockStatement(block) = &if_stmt.consequent {
                let mut inner = Vec::new();
                for (bi, bs) in block.body.iter().enumerate() {
                    extract_lookup_in_stmt(bs, bi, &next_guards, &mut inner);
                }
                for mut lk in inner {
                    let returns = lk.already_returns
                        || lk
                            .hit_var
                            .as_deref()
                            .is_some_and(|hv| block.body.get(lk.stmt_idx + 1).is_some_and(|s| is_early_return_of_var(s, hv)));
                    if returns {
                        lk.stmt_idx = stmt_idx;
                        lk.already_returns = true;
                        out.push(lk);
                    }
                }
            } else if let Statement::IfStatement(inner_if) = &if_stmt.consequent
                && let Some((cache_name, cache_kind, key_expr)) = match_direct_cache_guard_return(inner_if)
            {
                out.push(RawLookup {
                    cache_name,
                    cache_kind,
                    key_expr,
                    hit_var: None,
                    stmt_idx,
                    span: inner_if.span,
                    bypass_guards: next_guards,
                    already_returns: true,
                });
            }
        }
        _ => {}
    }
}

fn match_cache_get<'a>(expr: &'a Expression<'a>) -> Option<(String, CacheKind, &'a Expression<'a>)> {
    match expr.get_inner_expression() {
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
                && m.property.name == "get"
                && call.arguments.len() == 1
                && let Some(recv) = receiver_name(&m.object)
                && let Some(key) = call.arguments[0].as_expression()
            {
                return Some((recv, CacheKind::Map, key));
            }
            None
        }
        Expression::ComputedMemberExpression(m) => {
            let recv = receiver_name(&m.object)?;
            Some((recv, CacheKind::Object, &m.expression))
        }
        _ => None,
    }
}

fn match_direct_cache_guard_return<'a>(if_stmt: &'a oxc_ast::ast::IfStatement<'a>) -> Option<(String, CacheKind, &'a Expression<'a>)> {
    let ret_expr = single_return_expr(&if_stmt.consequent)?;
    let (ret_cache, ret_kind, ret_key) = match_cache_get(ret_expr)?;
    // Confirm the test checks `cache.has(key)` or `key in cache` or `Object.hasOwn(cache, key)` or `cache[key] !== undefined`
    if test_checks_cache_presence(&if_stmt.test, &ret_cache) {
        return Some((ret_cache, ret_kind, ret_key));
    }
    None
}

fn test_checks_cache_presence(expr: &Expression<'_>, cache_name: &str) -> bool {
    match expr.get_inner_expression() {
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() {
                if m.property.name == "has" && receiver_name(&m.object).as_deref() == Some(cache_name) {
                    return true;
                }
                if matches!(m.property.name.as_str(), "hasOwn" | "hasOwnProperty")
                    && call.arguments.first().and_then(Argument::as_expression).and_then(receiver_name).as_deref() == Some(cache_name)
                {
                    return true;
                }
            }
            false
        }
        Expression::BinaryExpression(b) => {
            if b.operator == BinaryOperator::In && receiver_name(&b.right).as_deref() == Some(cache_name) {
                return true;
            }
            if matches!(b.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality) {
                return match_cache_get(&b.left).is_some_and(|(c, _, _)| c == cache_name)
                    || match_cache_get(&b.right).is_some_and(|(c, _, _)| c == cache_name);
            }
            false
        }
        Expression::LogicalExpression(l) => {
            test_checks_cache_presence(&l.left, cache_name) || test_checks_cache_presence(&l.right, cache_name)
        }
        Expression::ComputedMemberExpression(m) => receiver_name(&m.object).as_deref() == Some(cache_name),
        _ => false,
    }
}

fn single_return_expr<'a>(stmt: &'a Statement<'a>) -> Option<&'a Expression<'a>> {
    match stmt {
        Statement::ReturnStatement(r) => r.argument.as_ref(),
        Statement::BlockStatement(b) if b.body.len() == 1 => single_return_expr(&b.body[0]),
        _ => None,
    }
}

fn is_early_return_of_var(stmt: &Statement<'_>, var_name: &str) -> bool {
    let Statement::IfStatement(if_stmt) = stmt else { return false };
    let Some(ret_expr) = single_return_expr(&if_stmt.consequent) else { return false };
    let ret_ok = matches!(ret_expr.get_inner_expression(), Expression::Identifier(id) if id.name == var_name);
    if !ret_ok {
        return false;
    }
    test_checks_var_hit(&if_stmt.test, var_name)
}

fn test_checks_var_hit(expr: &Expression<'_>, var_name: &str) -> bool {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => id.name == var_name,
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::Typeof => {
            matches!(u.argument.get_inner_expression(), Expression::Identifier(id) if id.name == var_name)
        }
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality) => {
            test_checks_var_hit(&b.left, var_name) || test_checks_var_hit(&b.right, var_name)
        }
        Expression::LogicalExpression(l) if l.operator == LogicalOperator::And => {
            test_checks_var_hit(&l.left, var_name) || test_checks_var_hit(&l.right, var_name)
        }
        _ => false,
    }
}

fn collect_guard_idents(expr: &Expression<'_>, out: &mut Vec<String>) {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => {
            let s = id.name.as_str().to_owned();
            if !out.contains(&s) {
                out.push(s);
            }
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => collect_guard_idents(&u.argument, out),
        Expression::StaticMemberExpression(m) => {
            let s = m.property.name.as_str().to_owned();
            if !out.contains(&s) {
                out.push(s);
            }
        }
        Expression::LogicalExpression(l) => {
            collect_guard_idents(&l.left, out);
            collect_guard_idents(&l.right, out);
        }
        Expression::BinaryExpression(b) => {
            collect_guard_idents(&b.left, out);
            collect_guard_idents(&b.right, out);
        }
        _ => {}
    }
}

fn collect_bypass_guard_idents(expr: &Expression<'_>, cache_name: &str, out: &mut Vec<String>) {
    if let Expression::LogicalExpression(l) = expr.get_inner_expression() {
        if !test_checks_cache_presence(&l.left, cache_name) {
            collect_guard_idents(&l.left, out);
        }
        if !test_checks_cache_presence(&l.right, cache_name) {
            collect_guard_idents(&l.right, out);
        }
    }
}

fn find_matching_store(
    stmts: &[Statement<'_>],
    cache_name: &str,
    cache_kind: CacheKind,
    key_var: Option<&str>,
) -> Option<(Span, Vec<String>)> {
    for stmt in stmts {
        if let Some(found) = find_store_in_stmt(stmt, cache_name, cache_kind, key_var, &[]) {
            return Some(found);
        }
    }
    None
}

fn find_store_in_stmt(
    stmt: &Statement<'_>,
    cache_name: &str,
    cache_kind: CacheKind,
    key_var: Option<&str>,
    guards: &[String],
) -> Option<(Span, Vec<String>)> {
    match stmt {
        Statement::ExpressionStatement(e) => {
            if let Some(span) = match_cache_store(&e.expression, cache_name, cache_kind, key_var) {
                return Some((span, guards.to_vec()));
            }
            None
        }
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument
                && let Some(span) = match_cache_store(arg, cache_name, cache_kind, key_var)
            {
                return Some((span, guards.to_vec()));
            }
            None
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                if let Some(f) = find_store_in_stmt(s, cache_name, cache_kind, key_var, guards) {
                    return Some(f);
                }
            }
            None
        }
        Statement::IfStatement(i) => {
            let mut next_guards = guards.to_vec();
            collect_guard_idents(&i.test, &mut next_guards);
            if let Some(f) = find_store_in_stmt(&i.consequent, cache_name, cache_kind, key_var, &next_guards) {
                return Some(f);
            }
            if let Some(alt) = &i.alternate {
                return find_store_in_stmt(alt, cache_name, cache_kind, key_var, &next_guards);
            }
            None
        }
        Statement::TryStatement(t) => {
            for s in &t.block.body {
                if let Some(f) = find_store_in_stmt(s, cache_name, cache_kind, key_var, guards) {
                    return Some(f);
                }
            }
            None
        }
        _ => None,
    }
}

fn match_cache_store(expr: &Expression<'_>, cache_name: &str, cache_kind: CacheKind, key_var: Option<&str>) -> Option<Span> {
    match expr.get_inner_expression() {
        Expression::CallExpression(call) if cache_kind != CacheKind::Object => {
            if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
                && m.property.name == "set"
                && receiver_name(&m.object).as_deref() == Some(cache_name)
                && call.arguments.len() >= 2
            {
                if let Some(kv) = key_var
                    && let Some(Expression::Identifier(id)) = call.arguments[0].as_expression().map(Expression::get_inner_expression)
                    && id.name != kv
                {
                    return None;
                }
                return Some(call.span);
            }
            None
        }
        Expression::AssignmentExpression(a) if a.operator == AssignmentOperator::Assign => {
            if let AssignmentTarget::ComputedMemberExpression(m) = &a.left
                && receiver_name(&m.object).as_deref() == Some(cache_name)
            {
                if let Some(kv) = key_var
                    && let Expression::Identifier(id) = m.expression.get_inner_expression()
                    && id.name != kv
                {
                    return None;
                }
                return Some(a.span);
            }
            None
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Step B: Extract parameters, destructured options, defaults & TS types
// ---------------------------------------------------------------------------

fn extract_inputs(params: &FormalParameters<'_>, stmts: &[Statement<'_>], ctx: &FileContext) -> Vec<MemoInputIr> {
    let mut inputs: Vec<MemoInputIr> = Vec::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut object_params: BTreeMap<String, Option<String>> = BTreeMap::new();

    for (idx, param) in params.items.iter().enumerate() {
        let type_fields = param.type_annotation.as_ref().and_then(|ann| resolve_type_fields(&ann.type_annotation, ctx));
        let param_kind_and_lits = param.type_annotation.as_ref().map(|ann| classify_ts_type(&ann.type_annotation));
        let default_expr = param.initializer.as_deref();

        match &param.pattern {
            BindingPattern::BindingIdentifier(id) => {
                let name = id.name.as_str().to_owned();
                let default_value = default_expr.and_then(literal_summary);
                let (mut kind, observed_literals) = param_kind_and_lits.unwrap_or((InputKind::Unknown, Vec::new()));
                if kind == InputKind::Unknown
                    && let Some(def) = default_expr
                {
                    kind = classify_expr_kind(def);
                }
                if kind == InputKind::Unknown && type_fields.is_some() {
                    kind = InputKind::Object;
                }
                if kind == InputKind::Object || type_fields.is_some() || looks_like_options_name(&name) {
                    let type_name = param.type_annotation.as_ref().and_then(|a| ts_type_ref_name(&a.type_annotation));
                    object_params.insert(name.clone(), type_name);
                }
                if seen.insert(name.clone()) {
                    inputs.push(MemoInputIr {
                        name: name.clone(),
                        local_name: name,
                        parent_param: None,
                        default_value,
                        kind,
                        observed_literals,
                        is_cache_bypass: false,
                        in_cache_key: false,
                        covered_by_parent_key: false,
                    });
                }
            }
            BindingPattern::ObjectPattern(obj) => {
                let parent_name = format!("options{idx}");
                extract_object_pattern_inputs(obj, Some(parent_name), type_fields.as_ref(), &mut seen, &mut inputs);
            }
            _ => {}
        }
    }

    // Also capture destructuring of object params inside the function body (`const { ignoreEmpty = true } = options`)
    // AND direct member reads (`options.ignoreEmpty`).
    for stmt in stmts {
        collect_body_destructuring(stmt, &object_params, ctx, &mut seen, &mut inputs);
    }
    let mut member_reads: BTreeSet<(String, String)> = BTreeSet::new();
    for stmt in stmts {
        collect_param_member_reads_stmt(stmt, &object_params, &mut member_reads);
    }
    for (parent, prop) in member_reads {
        if seen.contains(&prop) {
            continue;
        }
        let type_fields = object_params.get(&parent).and_then(|tn| tn.as_ref()).and_then(|tn| ctx.type_fields.get(tn));
        let (kind, observed_literals) = type_fields.and_then(|f| f.get(&prop)).cloned().unwrap_or((InputKind::Unknown, Vec::new()));
        if seen.insert(prop.clone()) {
            inputs.push(MemoInputIr {
                name: prop.clone(),
                local_name: format!("{parent}.{prop}"),
                parent_param: Some(parent),
                default_value: None,
                kind,
                observed_literals,
                is_cache_bypass: false,
                in_cache_key: false,
                covered_by_parent_key: false,
            });
        }
    }

    inputs
}

fn extract_object_pattern_inputs(
    obj: &oxc_ast::ast::ObjectPattern<'_>,
    parent_param: Option<String>,
    type_fields: Option<&BTreeMap<String, (InputKind, Vec<String>)>>,
    seen: &mut BTreeSet<String>,
    inputs: &mut Vec<MemoInputIr>,
) {
    for prop in &obj.properties {
        let Some(prop_name) = key_name(&prop.key) else { continue };
        let (local_name, default_expr) = match &prop.value {
            BindingPattern::BindingIdentifier(id) => (id.name.as_str().to_owned(), None),
            BindingPattern::AssignmentPattern(ap) => {
                let lname = match &ap.left {
                    BindingPattern::BindingIdentifier(id) => id.name.as_str().to_owned(),
                    _ => prop_name.to_owned(),
                };
                (lname, Some(&ap.right))
            }
            _ => continue,
        };
        let default_value = default_expr.and_then(literal_summary);
        let (mut kind, observed_literals) = type_fields.and_then(|m| m.get(prop_name)).cloned().unwrap_or((InputKind::Unknown, Vec::new()));
        if kind == InputKind::Unknown
            && let Some(def) = default_expr
        {
            kind = classify_expr_kind(def);
        }
        if seen.insert(prop_name.to_owned()) {
            inputs.push(MemoInputIr {
                name: prop_name.to_owned(),
                local_name,
                parent_param: parent_param.clone(),
                default_value,
                kind,
                observed_literals,
                is_cache_bypass: false,
                in_cache_key: false,
                covered_by_parent_key: false,
            });
        }
    }
}

fn collect_body_destructuring(
    stmt: &Statement<'_>,
    object_params: &BTreeMap<String, Option<String>>,
    ctx: &FileContext,
    seen: &mut BTreeSet<String>,
    inputs: &mut Vec<MemoInputIr>,
) {
    if let Statement::VariableDeclaration(vd) = stmt {
        for decl in &vd.declarations {
            if let BindingPattern::ObjectPattern(obj) = &decl.id
                && let Some(init) = &decl.init
                && let Some(parent) = root_param_from_expr(init, object_params)
            {
                let type_fields = object_params.get(&parent).and_then(|t| t.as_ref()).and_then(|t| ctx.type_fields.get(t));
                extract_object_pattern_inputs(obj, Some(parent), type_fields, seen, inputs);
            }
        }
    }
}

fn root_param_from_expr(expr: &Expression<'_>, object_params: &BTreeMap<String, Option<String>>) -> Option<String> {
    match expr.get_inner_expression() {
        Expression::Identifier(id) if object_params.contains_key(id.name.as_str()) => Some(id.name.as_str().to_owned()),
        Expression::LogicalExpression(l) => root_param_from_expr(&l.left, object_params),
        _ => None,
    }
}

fn collect_param_member_reads_stmt(
    stmt: &Statement<'_>,
    object_params: &BTreeMap<String, Option<String>>,
    out: &mut BTreeSet<(String, String)>,
) {
    match stmt {
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(init) = &d.init {
                    collect_param_member_reads_expr(init, object_params, out);
                }
            }
        }
        Statement::ExpressionStatement(e) => collect_param_member_reads_expr(&e.expression, object_params, out),
        Statement::ReturnStatement(r) => {
            if let Some(a) = &r.argument {
                collect_param_member_reads_expr(a, object_params, out);
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                collect_param_member_reads_stmt(s, object_params, out);
            }
        }
        Statement::IfStatement(i) => {
            collect_param_member_reads_expr(&i.test, object_params, out);
            collect_param_member_reads_stmt(&i.consequent, object_params, out);
            if let Some(alt) = &i.alternate {
                collect_param_member_reads_stmt(alt, object_params, out);
            }
        }
        Statement::SwitchStatement(sw) => {
            collect_param_member_reads_expr(&sw.discriminant, object_params, out);
            for c in &sw.cases {
                for s in &c.consequent {
                    collect_param_member_reads_stmt(s, object_params, out);
                }
            }
        }
        Statement::ForStatement(f) => collect_param_member_reads_stmt(&f.body, object_params, out),
        Statement::ForOfStatement(f) => collect_param_member_reads_stmt(&f.body, object_params, out),
        _ => {}
    }
}

fn collect_param_member_reads_expr(
    expr: &Expression<'_>,
    object_params: &BTreeMap<String, Option<String>>,
    out: &mut BTreeSet<(String, String)>,
) {
    match expr.get_inner_expression() {
        Expression::StaticMemberExpression(m) => {
            if let Expression::Identifier(id) = m.object.get_inner_expression()
                && object_params.contains_key(id.name.as_str())
            {
                out.insert((id.name.as_str().to_owned(), m.property.name.as_str().to_owned()));
                return;
            }
            collect_param_member_reads_expr(&m.object, object_params, out);
        }
        Expression::ChainExpression(c) => {
            if let Some(me) = c.expression.as_member_expression()
                && let Expression::Identifier(id) = me.object().get_inner_expression()
                && object_params.contains_key(id.name.as_str())
                && let Some(prop) = me.static_property_name().and_then(|p| p.as_str())
            {
                out.insert((id.name.as_str().to_owned(), prop.to_owned()));
            }
        }
        Expression::BinaryExpression(b) => {
            collect_param_member_reads_expr(&b.left, object_params, out);
            collect_param_member_reads_expr(&b.right, object_params, out);
        }
        Expression::LogicalExpression(l) => {
            collect_param_member_reads_expr(&l.left, object_params, out);
            collect_param_member_reads_expr(&l.right, object_params, out);
        }
        Expression::ConditionalExpression(c) => {
            collect_param_member_reads_expr(&c.test, object_params, out);
            collect_param_member_reads_expr(&c.consequent, object_params, out);
            collect_param_member_reads_expr(&c.alternate, object_params, out);
        }
        Expression::UnaryExpression(u) => collect_param_member_reads_expr(&u.argument, object_params, out),
        Expression::CallExpression(c) => {
            collect_param_member_reads_expr(&c.callee, object_params, out);
            for a in &c.arguments {
                if let Some(ae) = a.as_expression() {
                    collect_param_member_reads_expr(ae, object_params, out);
                }
            }
        }
        Expression::ObjectExpression(o) => {
            for p in &o.properties {
                match p {
                    ObjectPropertyKind::ObjectProperty(op) => collect_param_member_reads_expr(&op.value, object_params, out),
                    ObjectPropertyKind::SpreadProperty(sp) => collect_param_member_reads_expr(&sp.argument, object_params, out),
                    ObjectPropertyKind::MethodProperty(_) => {}
                }
            }
        }
        Expression::ArrayExpression(a) => {
            for e in &a.elements {
                if let Some(ae) = e.as_expression() {
                    collect_param_member_reads_expr(ae, object_params, out);
                }
            }
        }
        Expression::TemplateLiteral(t) => {
            for e in &t.expressions {
                collect_param_member_reads_expr(e, object_params, out);
            }
        }
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(b) => {
                for s in &b.statements {
                    collect_param_member_reads_stmt(s, object_params, out);
                }
            }
            other => {
                if let Some(e) = other.as_expression() {
                    collect_param_member_reads_expr(e, object_params, out);
                }
            }
        },
        _ => {}
    }
}

fn collect_input_aliases(stmts: &[Statement<'_>], inputs: &[MemoInputIr], aliases: &mut BTreeMap<String, String>) {
    let input_locals: BTreeMap<&str, &str> = inputs.iter().map(|i| (i.local_name.as_str(), i.name.as_str())).collect();
    for stmt in stmts {
        if let Statement::VariableDeclaration(vd) = stmt {
            for d in &vd.declarations {
                let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
                let Some(init) = &d.init else { continue };
                match init.get_inner_expression() {
                    Expression::Identifier(src) => {
                        if let Some(&canon) = input_locals.get(src.name.as_str()) {
                            aliases.insert(id.name.as_str().to_owned(), canon.to_owned());
                        }
                    }
                    Expression::StaticMemberExpression(m) => {
                        if let Expression::Identifier(obj) = m.object.get_inner_expression() {
                            let dotted = format!("{}.{}", obj.name.as_str(), m.property.name.as_str());
                            if let Some(&canon) = input_locals.get(dotted.as_str()) {
                                aliases.insert(id.name.as_str().to_owned(), canon.to_owned());
                            }
                        }
                    }
                    Expression::LogicalExpression(l) => {
                        if let Expression::Identifier(src) = l.left.get_inner_expression()
                            && let Some(&canon) = input_locals.get(src.name.as_str())
                        {
                            aliases.insert(id.name.as_str().to_owned(), canon.to_owned());
                        }
                    }
                    _ => {}
                }
            }
        }
    }
}

fn resolve_alias<'a>(name: &'a str, aliases: &'a BTreeMap<String, String>) -> &'a str {
    aliases.get(name).map_or(name, String::as_str)
}

fn resolve_type_fields(ty: &TSType<'_>, ctx: &FileContext) -> Option<BTreeMap<String, (InputKind, Vec<String>)>> {
    match ty {
        TSType::TSTypeLiteral(lit) => {
            let mut fields = BTreeMap::new();
            for sig in &lit.members {
                if let TSSignature::TSPropertySignature(prop) = sig
                    && let Some(name) = key_name(&prop.key)
                    && let Some(ann) = &prop.type_annotation
                {
                    fields.insert(name.to_owned(), classify_ts_type(&ann.type_annotation));
                }
            }
            Some(fields)
        }
        TSType::TSTypeReference(r) => {
            let name = ts_type_ref_name(ty)?;
            let _ = r;
            ctx.type_fields.get(&name).cloned()
        }
        TSType::TSParenthesizedType(p) => resolve_type_fields(&p.type_annotation, ctx),
        _ => None,
    }
}

fn ts_type_ref_name(ty: &TSType<'_>) -> Option<String> {
    match ty {
        TSType::TSTypeReference(r) => match &r.type_name {
            oxc_ast::ast::TSTypeName::IdentifierReference(id) => Some(id.name.as_str().to_owned()),
            _ => None,
        },
        TSType::TSParenthesizedType(p) => ts_type_ref_name(&p.type_annotation),
        _ => None,
    }
}

fn classify_ts_type(ty: &TSType<'_>) -> (InputKind, Vec<String>) {
    match ty {
        TSType::TSBooleanKeyword(_) => (InputKind::Boolean, Vec::new()),
        TSType::TSStringKeyword(_) => (InputKind::String, Vec::new()),
        TSType::TSNumberKeyword(_) | TSType::TSBigIntKeyword(_) => (InputKind::Number, Vec::new()),
        TSType::TSFunctionType(_) => (InputKind::Function, Vec::new()),
        TSType::TSTypeLiteral(_) => (InputKind::Object, Vec::new()),
        TSType::TSLiteralType(l) => match &l.literal {
            TSLiteral::StringLiteral(s) => {
                s.value.as_str().map_or((InputKind::Unknown, Vec::new()), |v| (InputKind::Enum, vec![v.to_owned()]))
            }
            TSLiteral::BooleanLiteral(_) => (InputKind::Boolean, Vec::new()),
            TSLiteral::NumericLiteral(_) => (InputKind::Number, Vec::new()),
            _ => (InputKind::Unknown, Vec::new()),
        },
        TSType::TSUnionType(u) => {
            let mut lits = Vec::new();
            let mut saw_bool = false;
            let mut saw_str = false;
            let mut saw_num = false;
            for t in &u.types {
                match t {
                    TSType::TSUndefinedKeyword(_) | TSType::TSNullKeyword(_) => {}
                    TSType::TSBooleanKeyword(_) => saw_bool = true,
                    TSType::TSStringKeyword(_) => saw_str = true,
                    TSType::TSNumberKeyword(_) => saw_num = true,
                    TSType::TSLiteralType(l) => match &l.literal {
                        TSLiteral::StringLiteral(s) => {
                            if let Some(v) = s.value.as_str() {
                                lits.push(v.to_owned());
                            }
                        }
                        TSLiteral::BooleanLiteral(_) => saw_bool = true,
                        TSLiteral::NumericLiteral(_) => saw_num = true,
                        _ => {}
                    },
                    _ => {}
                }
            }
            if !lits.is_empty() {
                (InputKind::Enum, lits)
            } else if saw_bool && !saw_str && !saw_num {
                (InputKind::Boolean, Vec::new())
            } else if saw_str && !saw_bool && !saw_num {
                (InputKind::String, Vec::new())
            } else if saw_num && !saw_bool && !saw_str {
                (InputKind::Number, Vec::new())
            } else {
                (InputKind::Unknown, Vec::new())
            }
        }
        TSType::TSParenthesizedType(p) => classify_ts_type(&p.type_annotation),
        _ => (InputKind::Unknown, Vec::new()),
    }
}

fn classify_expr_kind(expr: &Expression<'_>) -> InputKind {
    match expr.get_inner_expression() {
        Expression::BooleanLiteral(_) => InputKind::Boolean,
        Expression::StringLiteral(_) | Expression::TemplateLiteral(_) => InputKind::String,
        Expression::NumericLiteral(_) => InputKind::Number,
        Expression::ObjectExpression(_) => InputKind::Object,
        Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_) => InputKind::Function,
        _ => InputKind::Unknown,
    }
}

fn literal_summary(expr: &Expression<'_>) -> Option<String> {
    match expr.get_inner_expression() {
        Expression::BooleanLiteral(b) => Some(b.value.to_string()),
        Expression::StringLiteral(s) => s.value.as_str().map(|v| format!("'{v}'")),
        Expression::NumericLiteral(n) => Some(n.raw.as_ref().map_or_else(|| n.value.to_string(), |r| r.as_str().to_owned())),
        Expression::ObjectExpression(o) if o.properties.is_empty() => Some("{}".to_owned()),
        Expression::Identifier(id) => Some(id.name.as_str().to_owned()),
        _ => None,
    }
}

fn looks_like_options_name(name: &str) -> bool {
    matches!(name, "options" | "opts" | "config" | "cfg" | "settings" | "params")
}

// ---------------------------------------------------------------------------
// Step C: Analyze Cache Key Expression K(...)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct RawLossyKey {
    kind: LossyCoercionKind,
    collapses_whole_key: bool,
    collapsed_inputs: Vec<String>,
    expr_text: String,
    span: Span,
}

#[derive(Default)]
struct KeyAnalysis {
    read_inputs: BTreeSet<String>,
    stringified_parent_objects: BTreeSet<String>,
    uses_json_stringify: bool,
    key_helper_name: Option<String>,
    lossy_key: Option<RawLossyKey>,
    opaque_key_helper: Option<String>,
}

fn analyze_cache_key<'a>(
    pattern: &FoundMemoPattern<'a>,
    stmts: &'a [Statement<'a>],
    inputs: &[MemoInputIr],
    aliases: &BTreeMap<String, String>,
    ctx: &FileContext,
    text: &str,
    out: &mut KeyAnalysis,
) -> (String, Span) {
    let pre_stmts = stmts.get(..=pattern.lookup_stmt_idx).unwrap_or(stmts);
    let mut local_inits: BTreeMap<String, &'a Expression<'a>> = BTreeMap::new();
    let mut local_appends: BTreeMap<String, Vec<&'a Expression<'a>>> = BTreeMap::new();

    for stmt in pre_stmts {
        collect_key_locals(stmt, &mut local_inits, &mut local_appends);
    }

    let (root_expr, span) = if let Some(kv) = &pattern.key_var_name
        && let Some(&init) = local_inits.get(kv)
    {
        (init, init.span())
    } else {
        (pattern.key_expr, pattern.key_expr.span())
    };

    let mut visited_locals = BTreeSet::new();
    if let Some(kv) = &pattern.key_var_name {
        visited_locals.insert(kv.clone());
    }
    walk_key_expr(root_expr, inputs, aliases, &local_inits, &mut visited_locals, false, ctx, text, out);

    if let Some(kv) = &pattern.key_var_name
        && let Some(appends) = local_appends.get(kv)
    {
        for app in appends {
            walk_key_expr(app, inputs, aliases, &local_inits, &mut visited_locals, false, ctx, text, out);
        }
    }

    (compact_excerpt(slice_text(text, span), 120), span)
}

fn collect_key_locals<'a>(
    stmt: &'a Statement<'a>,
    inits: &mut BTreeMap<String, &'a Expression<'a>>,
    appends: &mut BTreeMap<String, Vec<&'a Expression<'a>>>,
) {
    match stmt {
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let BindingPattern::BindingIdentifier(id) = &d.id
                    && let Some(init) = &d.init
                {
                    inits.insert(id.name.as_str().to_owned(), init);
                }
            }
        }
        Statement::ExpressionStatement(e) => {
            if let Expression::AssignmentExpression(a) = e.expression.get_inner_expression()
                && let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left
            {
                appends.entry(id.name.as_str().to_owned()).or_default().push(&a.right);
            }
        }
        Statement::IfStatement(i) => {
            // `if (pad) key += '|pad'` -> both test and consequent affect key!
            if let Some((target, rhs)) = extract_conditional_key_append(i) {
                appends.entry(target.clone()).or_default().push(&i.test);
                appends.entry(target).or_default().push(rhs);
            }
        }
        _ => {}
    }
}

fn extract_conditional_key_append<'a>(i: &'a oxc_ast::ast::IfStatement<'a>) -> Option<(String, &'a Expression<'a>)> {
    let single = match &i.consequent {
        Statement::ExpressionStatement(e) => &e.expression,
        Statement::BlockStatement(b) if b.body.len() == 1 => match &b.body[0] {
            Statement::ExpressionStatement(e) => &e.expression,
            _ => return None,
        },
        _ => return None,
    };
    if let Expression::AssignmentExpression(a) = single.get_inner_expression()
        && let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left
    {
        return Some((id.name.as_str().to_owned(), &a.right));
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn walk_key_expr<'a>(
    expr: &'a Expression<'a>,
    inputs: &[MemoInputIr],
    aliases: &BTreeMap<String, String>,
    local_inits: &BTreeMap<String, &'a Expression<'a>>,
    visited_locals: &mut BTreeSet<String>,
    in_json_stringify: bool,
    ctx: &FileContext,
    text: &str,
    out: &mut KeyAnalysis,
) {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => {
            let raw = id.name.as_str();
            let resolved = resolve_alias(raw, aliases);
            if let Some(inp) = inputs.iter().find(|i| i.local_name == resolved || i.name == resolved) {
                out.read_inputs.insert(inp.name.clone());
                if in_json_stringify
                    && (inp.kind == InputKind::Object || inputs.iter().any(|c| c.parent_param.as_deref() == Some(inp.name.as_str())))
                {
                    out.stringified_parent_objects.insert(inp.name.clone());
                }
                return;
            }
            if let Some(&init) = local_inits.get(raw)
                && visited_locals.insert(raw.to_owned())
            {
                walk_key_expr(init, inputs, aliases, local_inits, visited_locals, in_json_stringify, ctx, text, out);
            }
        }
        Expression::StaticMemberExpression(m) => {
            if let Expression::Identifier(obj) = m.object.get_inner_expression() {
                let dotted = format!("{}.{}", obj.name.as_str(), m.property.name.as_str());
                if let Some(inp) = inputs.iter().find(|i| {
                    i.local_name == dotted || i.name == m.property.name.as_str() && i.parent_param.as_deref() == Some(obj.name.as_str())
                }) {
                    out.read_inputs.insert(inp.name.clone());
                    return;
                }
            }
            walk_key_expr(&m.object, inputs, aliases, local_inits, visited_locals, in_json_stringify, ctx, text, out);
        }
        Expression::ChainExpression(c) => {
            if let Some(me) = c.expression.as_member_expression() {
                if let Expression::Identifier(obj) = me.object().get_inner_expression()
                    && let Some(prop) = me.static_property_name().and_then(|p| p.as_str())
                {
                    let dotted = format!("{}.{}", obj.name.as_str(), prop);
                    if let Some(inp) = inputs
                        .iter()
                        .find(|i| i.local_name == dotted || (i.name == prop && i.parent_param.as_deref() == Some(obj.name.as_str())))
                    {
                        out.read_inputs.insert(inp.name.clone());
                        return;
                    }
                }
                walk_key_expr(me.object(), inputs, aliases, local_inits, visited_locals, in_json_stringify, ctx, text, out);
            }
        }
        Expression::BinaryExpression(b) => {
            // Check for numeric addition where Number(...) yields NaN: `Number(source + ...) + Number(compiler.parse)`
            if b.operator == BinaryOperator::Addition && out.lossy_key.is_none() {
                let left_nan = expr_yields_nan(&b.left, inputs, aliases);
                let right_nan = expr_yields_nan(&b.right, inputs, aliases);
                if (left_nan && is_numeric_coercion(&b.right)) || (right_nan && is_numeric_coercion(&b.left)) {
                    let mut collapsed = BTreeSet::new();
                    collect_referenced_inputs(&b.left, inputs, aliases, &mut collapsed);
                    collect_referenced_inputs(&b.right, inputs, aliases, &mut collapsed);
                    if !collapsed.is_empty() {
                        out.lossy_key = Some(RawLossyKey {
                            kind: LossyCoercionKind::NumberToNaN,
                            collapses_whole_key: true,
                            collapsed_inputs: collapsed.into_iter().collect(),
                            expr_text: compact_excerpt(slice_text(text, b.span), 120),
                            span: b.span,
                        });
                    }
                }
            }
            walk_key_expr(&b.left, inputs, aliases, local_inits, visited_locals, in_json_stringify, ctx, text, out);
            walk_key_expr(&b.right, inputs, aliases, local_inits, visited_locals, in_json_stringify, ctx, text, out);
        }
        Expression::UnaryExpression(u) => {
            if u.operator == UnaryOperator::UnaryPlus
                && out.lossy_key.is_none()
                && expr_non_numeric_for_coercion(&u.argument, inputs, aliases)
            {
                let mut collapsed = BTreeSet::new();
                collect_referenced_inputs(&u.argument, inputs, aliases, &mut collapsed);
                if !collapsed.is_empty() {
                    out.lossy_key = Some(RawLossyKey {
                        kind: LossyCoercionKind::UnaryPlusToNaN,
                        collapses_whole_key: true,
                        collapsed_inputs: collapsed.into_iter().collect(),
                        expr_text: compact_excerpt(slice_text(text, u.span), 120),
                        span: u.span,
                    });
                }
            }
            walk_key_expr(&u.argument, inputs, aliases, local_inits, visited_locals, in_json_stringify, ctx, text, out);
        }
        Expression::CallExpression(call) => {
            if is_json_stringify_call(call) {
                out.uses_json_stringify = true;
                if let Some(first) = call.arguments.first().and_then(Argument::as_expression) {
                    walk_key_expr(first, inputs, aliases, local_inits, visited_locals, true, ctx, text, out);
                }
                return;
            }
            // Check lossy Number(...) or parseInt(...) coercion
            if let Some(kind) = detect_call_lossy_kind(call, inputs, aliases)
                && out.lossy_key.is_none()
            {
                let mut collapsed = BTreeSet::new();
                for a in &call.arguments {
                    if let Some(ae) = a.as_expression() {
                        collect_referenced_inputs(ae, inputs, aliases, &mut collapsed);
                    }
                }
                if !collapsed.is_empty() {
                    out.lossy_key = Some(RawLossyKey {
                        kind,
                        collapses_whole_key: false,
                        collapsed_inputs: collapsed.into_iter().collect(),
                        expr_text: compact_excerpt(slice_text(text, call.span), 120),
                        span: call.span,
                    });
                }
            }
            // Check local helper function (e.g. `genCacheKey(source, options)`)
            if let Expression::Identifier(fn_id) = call.callee.get_inner_expression() {
                let fn_name = fn_id.name.as_str();
                if let Some(helper) = ctx.helpers.get(fn_name) {
                    out.key_helper_name = Some(fn_name.to_owned());
                    if helper.uses_json_stringify {
                        out.uses_json_stringify = true;
                    }
                    if let Some((kind, whole, ref idxs, ref expr_txt)) = helper.lossy
                        && out.lossy_key.is_none()
                    {
                        let mut collapsed = BTreeSet::new();
                        for &i in idxs {
                            if let Some(ae) = call.arguments.get(i).and_then(Argument::as_expression) {
                                collect_referenced_inputs(ae, inputs, aliases, &mut collapsed);
                            }
                        }
                        if !collapsed.is_empty() {
                            out.lossy_key = Some(RawLossyKey {
                                kind,
                                collapses_whole_key: whole,
                                collapsed_inputs: collapsed.into_iter().collect(),
                                expr_text: expr_txt.clone(),
                                span: call.span,
                            });
                        }
                    }
                    for &idx in &helper.stringified_params {
                        if let Some(ae) = call.arguments.get(idx).and_then(Argument::as_expression) {
                            walk_key_expr(ae, inputs, aliases, local_inits, visited_locals, true, ctx, text, out);
                        }
                    }
                    for &idx in &helper.read_params {
                        if !helper.stringified_params.contains(&idx)
                            && let Some(ae) = call.arguments.get(idx).and_then(Argument::as_expression)
                        {
                            walk_key_expr(ae, inputs, aliases, local_inits, visited_locals, in_json_stringify, ctx, text, out);
                        }
                    }
                    for (idx, prop) in &helper.read_props {
                        if let Some(ae) = call.arguments.get(*idx).and_then(Argument::as_expression)
                            && let Expression::Identifier(arg_id) = ae.get_inner_expression()
                            && let Some(inp) =
                                inputs.iter().find(|i| i.name == *prop && i.parent_param.as_deref() == Some(arg_id.name.as_str()))
                        {
                            out.read_inputs.insert(inp.name.clone());
                        }
                    }
                    if let Some(opaque_idx) = helper.opaque_external_call_on_param
                        && !helper.stringified_params.contains(&opaque_idx)
                        && let Some(ae) = call.arguments.get(opaque_idx).and_then(Argument::as_expression)
                        && is_whole_options_arg(ae, inputs)
                    {
                        out.opaque_key_helper = Some(fn_name.to_owned());
                    }
                    return;
                } else if !KNOWN_KEY_BUILTINS.contains(&fn_name) {
                    // External/imported key helper: if it receives an entire options object whose fields exist, we cannot inspect it.
                    if call.arguments.iter().filter_map(Argument::as_expression).any(|ae| is_whole_options_arg(ae, inputs)) {
                        out.opaque_key_helper = Some(fn_name.to_owned());
                    }
                }
            }
            for a in &call.arguments {
                if let Some(ae) = a.as_expression() {
                    walk_key_expr(ae, inputs, aliases, local_inits, visited_locals, in_json_stringify, ctx, text, out);
                }
            }
        }
        Expression::TemplateLiteral(t) => {
            for e in &t.expressions {
                walk_key_expr(e, inputs, aliases, local_inits, visited_locals, in_json_stringify, ctx, text, out);
            }
        }
        Expression::ObjectExpression(obj) => {
            for p in &obj.properties {
                match p {
                    ObjectPropertyKind::ObjectProperty(op) => {
                        walk_key_expr(&op.value, inputs, aliases, local_inits, visited_locals, in_json_stringify, ctx, text, out);
                    }
                    ObjectPropertyKind::SpreadProperty(sp) => {
                        walk_key_expr(&sp.argument, inputs, aliases, local_inits, visited_locals, in_json_stringify, ctx, text, out);
                    }
                    ObjectPropertyKind::MethodProperty(_) => {}
                }
            }
        }
        Expression::ArrayExpression(arr) => {
            for elem in &arr.elements {
                if let Some(ae) = elem.as_expression() {
                    walk_key_expr(ae, inputs, aliases, local_inits, visited_locals, in_json_stringify, ctx, text, out);
                }
            }
        }
        Expression::ConditionalExpression(c) => {
            walk_key_expr(&c.test, inputs, aliases, local_inits, visited_locals, in_json_stringify, ctx, text, out);
            walk_key_expr(&c.consequent, inputs, aliases, local_inits, visited_locals, in_json_stringify, ctx, text, out);
            walk_key_expr(&c.alternate, inputs, aliases, local_inits, visited_locals, in_json_stringify, ctx, text, out);
        }
        Expression::LogicalExpression(l) => {
            walk_key_expr(&l.left, inputs, aliases, local_inits, visited_locals, in_json_stringify, ctx, text, out);
            walk_key_expr(&l.right, inputs, aliases, local_inits, visited_locals, in_json_stringify, ctx, text, out);
        }
        _ => {}
    }
}

fn is_whole_options_arg(expr: &Expression<'_>, inputs: &[MemoInputIr]) -> bool {
    if let Expression::Identifier(id) = expr.get_inner_expression() {
        let name = id.name.as_str();
        inputs.iter().any(|i| i.name == name && i.kind == InputKind::Object)
            || inputs.iter().any(|i| i.parent_param.as_deref() == Some(name))
    } else {
        false
    }
}

fn is_json_stringify_call(call: &CallExpression<'_>) -> bool {
    if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
        && let Expression::Identifier(obj) = m.object.get_inner_expression()
    {
        return obj.name == "JSON" && m.property.name == "stringify";
    }
    false
}

fn is_number_call_expr(expr: &Expression<'_>) -> bool {
    matches!(
        expr.get_inner_expression(),
        Expression::CallExpression(c) if matches!(c.callee.get_inner_expression(), Expression::Identifier(id) if id.name == "Number")
    )
}

fn is_numeric_coercion(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::CallExpression(c) => {
            matches!(c.callee.get_inner_expression(), Expression::Identifier(id) if matches!(id.name.as_str(), "Number" | "parseInt" | "parseFloat"))
        }
        Expression::UnaryExpression(u) => u.operator == UnaryOperator::UnaryPlus,
        Expression::NumericLiteral(_) => true,
        _ => false,
    }
}

fn expr_yields_nan(expr: &Expression<'_>, inputs: &[MemoInputIr], aliases: &BTreeMap<String, String>) -> bool {
    match expr.get_inner_expression() {
        Expression::CallExpression(call) => detect_call_lossy_kind(call, inputs, aliases).is_some(),
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryPlus => {
            expr_non_numeric_for_coercion(&u.argument, inputs, aliases)
        }
        _ => false,
    }
}

fn detect_call_lossy_kind(
    call: &CallExpression<'_>,
    inputs: &[MemoInputIr],
    aliases: &BTreeMap<String, String>,
) -> Option<LossyCoercionKind> {
    let Expression::Identifier(id) = call.callee.get_inner_expression() else { return None };
    let first = call.arguments.first().and_then(Argument::as_expression)?;
    match id.name.as_str() {
        "Number" if expr_non_numeric_for_coercion(first, inputs, aliases) => Some(LossyCoercionKind::NumberToNaN),
        "parseInt" if expr_non_numeric_for_coercion(first, inputs, aliases) => Some(LossyCoercionKind::ParseIntToNaN),
        _ => None,
    }
}

fn expr_non_numeric_for_coercion(expr: &Expression<'_>, inputs: &[MemoInputIr], aliases: &BTreeMap<String, String>) -> bool {
    match expr.get_inner_expression() {
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
            expr_looks_string_concat(expr)
                || expr_non_numeric_for_coercion(&b.left, inputs, aliases)
                || expr_non_numeric_for_coercion(&b.right, inputs, aliases)
        }
        Expression::Identifier(id) => {
            let resolved = resolve_alias(id.name.as_str(), aliases);
            inputs.iter().find(|i| i.local_name == resolved || i.name == resolved).is_some_and(|i| {
                matches!(i.kind, InputKind::String | InputKind::Enum | InputKind::Function | InputKind::Object)
                    || matches!(i.name.as_str(), "source" | "code" | "filename" | "text" | "html" | "template" | "input" | "compiler")
            })
        }
        Expression::StaticMemberExpression(m) => {
            // e.g. `compiler.parse` (a function/method reference coerced via `Number(fn)` -> NaN)
            if matches!(m.property.name.as_str(), "parse" | "compile" | "render" | "transform" | "format") {
                return true;
            }
            expr_non_numeric_for_coercion(&m.object, inputs, aliases)
        }
        Expression::StringLiteral(s) => s.value.as_str().is_none_or(|v| v.trim().parse::<f64>().is_err()),
        Expression::TemplateLiteral(_) => true,
        _ => false,
    }
}

fn expr_looks_string_concat(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
            // 3+ chained `+` operands or any string/template literal inside `+`
            matches!(b.left.get_inner_expression(), Expression::BinaryExpression(lb) if lb.operator == BinaryOperator::Addition)
                || matches!(b.left.get_inner_expression(), Expression::StringLiteral(_) | Expression::TemplateLiteral(_))
                || matches!(b.right.get_inner_expression(), Expression::StringLiteral(_) | Expression::TemplateLiteral(_))
        }
        Expression::TemplateLiteral(_) => true,
        _ => false,
    }
}

fn collect_referenced_inputs(
    expr: &Expression<'_>,
    inputs: &[MemoInputIr],
    aliases: &BTreeMap<String, String>,
    out: &mut BTreeSet<String>,
) {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => {
            let resolved = resolve_alias(id.name.as_str(), aliases);
            if let Some(inp) = inputs.iter().find(|i| i.local_name == resolved || i.name == resolved) {
                out.insert(inp.name.clone());
            }
        }
        Expression::StaticMemberExpression(m) => {
            if let Expression::Identifier(obj) = m.object.get_inner_expression() {
                let dotted = format!("{}.{}", obj.name.as_str(), m.property.name.as_str());
                if let Some(inp) = inputs.iter().find(|i| {
                    i.local_name == dotted || (i.name == m.property.name.as_str() && i.parent_param.as_deref() == Some(obj.name.as_str()))
                }) {
                    out.insert(inp.name.clone());
                    return;
                }
            }
            collect_referenced_inputs(&m.object, inputs, aliases, out);
        }
        Expression::BinaryExpression(b) => {
            collect_referenced_inputs(&b.left, inputs, aliases, out);
            collect_referenced_inputs(&b.right, inputs, aliases, out);
        }
        Expression::LogicalExpression(l) => {
            collect_referenced_inputs(&l.left, inputs, aliases, out);
            collect_referenced_inputs(&l.right, inputs, aliases, out);
        }
        Expression::UnaryExpression(u) => collect_referenced_inputs(&u.argument, inputs, aliases, out),
        Expression::ConditionalExpression(c) => {
            collect_referenced_inputs(&c.test, inputs, aliases, out);
            collect_referenced_inputs(&c.consequent, inputs, aliases, out);
            collect_referenced_inputs(&c.alternate, inputs, aliases, out);
        }
        Expression::CallExpression(c) => {
            collect_referenced_inputs(&c.callee, inputs, aliases, out);
            for a in &c.arguments {
                if let Some(ae) = a.as_expression() {
                    collect_referenced_inputs(ae, inputs, aliases, out);
                }
            }
        }
        Expression::TemplateLiteral(t) => {
            for e in &t.expressions {
                collect_referenced_inputs(e, inputs, aliases, out);
            }
        }
        Expression::ObjectExpression(o) => {
            for p in &o.properties {
                match p {
                    ObjectPropertyKind::ObjectProperty(op) => collect_referenced_inputs(&op.value, inputs, aliases, out),
                    ObjectPropertyKind::SpreadProperty(sp) => collect_referenced_inputs(&sp.argument, inputs, aliases, out),
                    ObjectPropertyKind::MethodProperty(_) => {}
                }
            }
        }
        Expression::ArrayExpression(a) => {
            for e in &a.elements {
                if let Some(ae) = e.as_expression() {
                    collect_referenced_inputs(ae, inputs, aliases, out);
                }
            }
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Step D: Analyze Cold-Path Output-Affecting Reads (AFTER cache miss)
// ---------------------------------------------------------------------------

#[derive(Default)]
struct ColdAnalysis {
    effects: Vec<OutputEffectIr>,
    logging_reads: BTreeSet<String>,
    observed_literals: BTreeMap<String, Vec<String>>,
    opaque_whole_options_call: Option<(String, String)>,
}

#[allow(clippy::too_many_arguments)]
fn analyze_cold_stmts(
    stmts: &[Statement<'_>],
    cache_name: &str,
    bypass_guards: &[String],
    inputs: &[MemoInputIr],
    aliases: &BTreeMap<String, String>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    ctx: &FileContext,
    out: &mut ColdAnalysis,
) {
    for (idx, stmt) in stmts.iter().enumerate() {
        let remaining = stmts.get(idx + 1..).unwrap_or(&[]);
        analyze_cold_stmt(stmt, remaining, false, cache_name, bypass_guards, inputs, aliases, path, text, lines, ctx, out);
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_cold_stmt(
    stmt: &Statement<'_>,
    remaining_in_block: &[Statement<'_>],
    inside_loop_or_callback: bool,
    cache_name: &str,
    bypass_guards: &[String],
    inputs: &[MemoInputIr],
    aliases: &BTreeMap<String, String>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    ctx: &FileContext,
    out: &mut ColdAnalysis,
) {
    match stmt {
        Statement::IfStatement(if_stmt) => {
            // Skip cache-bypass guard wrapping ONLY a cache store (`if (!noCache) cache.set(...)`)
            if is_cache_store_only_stmt(&if_stmt.consequent, cache_name)
                && if_stmt.alternate.as_ref().is_none_or(|a| is_cache_store_only_stmt(a, cache_name))
            {
                return;
            }
            // Skip logging/debug/tracing/metrics-only branches!
            if is_logging_only_stmt(&if_stmt.consequent) && if_stmt.alternate.as_ref().is_none_or(|a| is_logging_only_stmt(a)) {
                let mut refs = BTreeSet::new();
                collect_referenced_inputs(&if_stmt.test, inputs, aliases, &mut refs);
                collect_logging_reads_stmt(&if_stmt.consequent, inputs, aliases, &mut refs);
                if let Some(alt) = &if_stmt.alternate {
                    collect_logging_reads_stmt(alt, inputs, aliases, &mut refs);
                }
                out.logging_reads.extend(refs);
                return;
            }

            let cond_reads = extract_condition_reads(&if_stmt.test, inputs, aliases);
            let is_early_exit = stmt_is_early_exit(&if_stmt.consequent);

            for cr in &cond_reads {
                if let Some(lit) = &cr.compared_literal {
                    out.observed_literals.entry(cr.input_name.clone()).or_default().push(lit.clone());
                }
                if bypass_guards.iter().any(|g| g == &cr.input_name) {
                    continue;
                }
                let (kind, target) = if is_early_exit && inside_loop_or_callback {
                    let target = find_mutation_target_in_stmts(remaining_in_block).unwrap_or_else(|| "loop output".to_owned());
                    (EffectKind::EarlyReturnGate, target)
                } else if is_early_exit {
                    let target = find_mutation_target_in_stmts(remaining_in_block).unwrap_or_else(|| "return value".to_owned());
                    (EffectKind::ConditionalReturn, target)
                } else {
                    let target = find_mutation_target_in_stmt(&if_stmt.consequent)
                        .or_else(|| if_stmt.alternate.as_ref().and_then(find_mutation_target_in_stmt))
                        .unwrap_or_else(|| "computed output".to_owned());
                    (EffectKind::ConditionalAppendOrWrite, target)
                };
                out.effects.push(OutputEffectIr {
                    input_name: cr.input_name.clone(),
                    kind,
                    target,
                    negated: cr.negated,
                    compared_literal: cr.compared_literal.clone(),
                    site: make_span(path, text, lines, if_stmt.span),
                });
            }

            analyze_cold_stmt(
                &if_stmt.consequent,
                &[],
                inside_loop_or_callback,
                cache_name,
                bypass_guards,
                inputs,
                aliases,
                path,
                text,
                lines,
                ctx,
                out,
            );
            if let Some(alt) = &if_stmt.alternate {
                analyze_cold_stmt(
                    alt,
                    &[],
                    inside_loop_or_callback,
                    cache_name,
                    bypass_guards,
                    inputs,
                    aliases,
                    path,
                    text,
                    lines,
                    ctx,
                    out,
                );
            }
        }
        Statement::SwitchStatement(sw) => {
            let mut refs = BTreeSet::new();
            collect_referenced_inputs(&sw.discriminant, inputs, aliases, &mut refs);
            let mut case_lits = Vec::new();
            for c in &sw.cases {
                if let Some(Expression::StringLiteral(s)) = c.test.as_ref().map(Expression::get_inner_expression)
                    && let Some(v) = s.value.as_str()
                {
                    case_lits.push(v.to_owned());
                }
            }
            for name in refs {
                if !case_lits.is_empty() {
                    out.observed_literals.entry(name.clone()).or_default().extend(case_lits.clone());
                }
                if !bypass_guards.iter().any(|g| g == &name) {
                    out.effects.push(OutputEffectIr {
                        input_name: name,
                        kind: EffectKind::ConditionalReturn,
                        target: "switch branch".to_owned(),
                        negated: false,
                        compared_literal: case_lits.first().cloned(),
                        site: make_span(path, text, lines, sw.span),
                    });
                }
            }
            for c in &sw.cases {
                for (ci, s) in c.consequent.iter().enumerate() {
                    analyze_cold_stmt(
                        s,
                        &c.consequent[ci + 1..],
                        inside_loop_or_callback,
                        cache_name,
                        bypass_guards,
                        inputs,
                        aliases,
                        path,
                        text,
                        lines,
                        ctx,
                        out,
                    );
                }
            }
        }
        Statement::BlockStatement(b) => {
            for (bi, s) in b.body.iter().enumerate() {
                analyze_cold_stmt(
                    s,
                    &b.body[bi + 1..],
                    inside_loop_or_callback,
                    cache_name,
                    bypass_guards,
                    inputs,
                    aliases,
                    path,
                    text,
                    lines,
                    ctx,
                    out,
                );
            }
        }
        Statement::ForStatement(f) => {
            analyze_cold_stmt(&f.body, &[], true, cache_name, bypass_guards, inputs, aliases, path, text, lines, ctx, out);
        }
        Statement::ForOfStatement(f) => {
            analyze_cold_stmt(&f.body, &[], true, cache_name, bypass_guards, inputs, aliases, path, text, lines, ctx, out);
        }
        Statement::ForInStatement(f) => {
            analyze_cold_stmt(&f.body, &[], true, cache_name, bypass_guards, inputs, aliases, path, text, lines, ctx, out);
        }
        Statement::WhileStatement(w) => {
            analyze_cold_stmt(&w.body, &[], true, cache_name, bypass_guards, inputs, aliases, path, text, lines, ctx, out);
        }
        Statement::TryStatement(t) => {
            for (ti, s) in t.block.body.iter().enumerate() {
                analyze_cold_stmt(
                    s,
                    &t.block.body[ti + 1..],
                    inside_loop_or_callback,
                    cache_name,
                    bypass_guards,
                    inputs,
                    aliases,
                    path,
                    text,
                    lines,
                    ctx,
                    out,
                );
            }
            if let Some(h) = &t.handler {
                for (hi, s) in h.body.body.iter().enumerate() {
                    analyze_cold_stmt(
                        s,
                        &h.body.body[hi + 1..],
                        inside_loop_or_callback,
                        cache_name,
                        bypass_guards,
                        inputs,
                        aliases,
                        path,
                        text,
                        lines,
                        ctx,
                        out,
                    );
                }
            }
        }
        Statement::VariableDeclaration(vd) => {
            for decl in &vd.declarations {
                let Some(init) = &decl.init else { continue };
                // Skip destructuring of `options` itself (`const { ignoreEmpty } = options`) — reading a property into a local binding is not itself an output effect.
                if matches!(decl.id, BindingPattern::ObjectPattern(_)) {
                    continue;
                }
                let target = match &decl.id {
                    BindingPattern::BindingIdentifier(id) => id.name.as_str().to_owned(),
                    _ => "result".to_owned(),
                };
                analyze_cold_expr(init, &target, cache_name, bypass_guards, inputs, aliases, path, text, lines, ctx, out);
            }
        }
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                analyze_cold_expr(arg, "return value", cache_name, bypass_guards, inputs, aliases, path, text, lines, ctx, out);
            }
        }
        Statement::ExpressionStatement(e) => {
            if is_cache_store_only_expr(&e.expression, cache_name) {
                return;
            }
            if is_logging_only_expr(&e.expression) {
                let mut refs = BTreeSet::new();
                collect_referenced_inputs(&e.expression, inputs, aliases, &mut refs);
                out.logging_reads.extend(refs);
                return;
            }
            analyze_cold_expr(&e.expression, "output", cache_name, bypass_guards, inputs, aliases, path, text, lines, ctx, out);
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_cold_expr(
    expr: &Expression<'_>,
    target: &str,
    cache_name: &str,
    bypass_guards: &[String],
    inputs: &[MemoInputIr],
    aliases: &BTreeMap<String, String>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    ctx: &FileContext,
    out: &mut ColdAnalysis,
) {
    match expr.get_inner_expression() {
        Expression::ConditionalExpression(c) => {
            let cond_reads = extract_condition_reads(&c.test, inputs, aliases);
            for cr in &cond_reads {
                if let Some(lit) = &cr.compared_literal {
                    out.observed_literals.entry(cr.input_name.clone()).or_default().push(lit.clone());
                }
                if !bypass_guards.iter().any(|g| g == &cr.input_name) {
                    out.effects.push(OutputEffectIr {
                        input_name: cr.input_name.clone(),
                        kind: EffectKind::ConditionalReturn,
                        target: target.to_owned(),
                        negated: cr.negated,
                        compared_literal: cr.compared_literal.clone(),
                        site: make_span(path, text, lines, c.span),
                    });
                }
            }
            analyze_cold_expr(&c.consequent, target, cache_name, bypass_guards, inputs, aliases, path, text, lines, ctx, out);
            analyze_cold_expr(&c.alternate, target, cache_name, bypass_guards, inputs, aliases, path, text, lines, ctx, out);
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                match prop {
                    ObjectPropertyKind::ObjectProperty(p) => {
                        let prop_target = key_name(&p.key).map_or_else(|| target.to_owned(), |k| format!("{target}.{k}"));
                        match p.value.get_inner_expression() {
                            Expression::Identifier(id) => {
                                let resolved = resolve_alias(id.name.as_str(), aliases);
                                if let Some(inp) = inputs.iter().find(|i| i.local_name == resolved || i.name == resolved)
                                    && !bypass_guards.iter().any(|g| g == &inp.name)
                                {
                                    out.effects.push(OutputEffectIr {
                                        input_name: inp.name.clone(),
                                        kind: EffectKind::OutputField,
                                        target: prop_target,
                                        negated: false,
                                        compared_literal: None,
                                        site: make_span(path, text, lines, p.span),
                                    });
                                }
                            }
                            _ => analyze_cold_expr(
                                &p.value,
                                &prop_target,
                                cache_name,
                                bypass_guards,
                                inputs,
                                aliases,
                                path,
                                text,
                                lines,
                                ctx,
                                out,
                            ),
                        }
                    }
                    ObjectPropertyKind::SpreadProperty(sp) => {
                        let mut refs = BTreeSet::new();
                        collect_referenced_inputs(&sp.argument, inputs, aliases, &mut refs);
                        for name in refs {
                            if !bypass_guards.iter().any(|g| g == &name) {
                                out.effects.push(OutputEffectIr {
                                    input_name: name,
                                    kind: EffectKind::OutputField,
                                    target: target.to_owned(),
                                    negated: false,
                                    compared_literal: None,
                                    site: make_span(path, text, lines, sp.span),
                                });
                            }
                        }
                    }
                    ObjectPropertyKind::MethodProperty(_) => {}
                }
            }
        }
        Expression::CallExpression(call) => {
            if is_logging_call(call) {
                let mut refs = BTreeSet::new();
                for a in &call.arguments {
                    if let Some(ae) = a.as_expression() {
                        collect_referenced_inputs(ae, inputs, aliases, &mut refs);
                    }
                }
                out.logging_reads.extend(refs);
                return;
            }
            // Walk array iteration callbacks (`ast.children.forEach(node => { ... })`, `.map(...)`, `.filter(...)`)
            if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
                && matches!(m.property.name.as_str(), "forEach" | "map" | "filter" | "flatMap" | "reduce" | "some" | "every")
            {
                for arg in &call.arguments {
                    if let Some(ae) = arg.as_expression() {
                        match ae.get_inner_expression() {
                            Expression::ArrowFunctionExpression(a) => match &a.body {
                                ArrowFunctionBody::FunctionBody(b) => {
                                    for (bi, s) in b.statements.iter().enumerate() {
                                        analyze_cold_stmt(
                                            s,
                                            &b.statements[bi + 1..],
                                            true,
                                            cache_name,
                                            bypass_guards,
                                            inputs,
                                            aliases,
                                            path,
                                            text,
                                            lines,
                                            ctx,
                                            out,
                                        );
                                    }
                                }
                                other => {
                                    if let Some(e) = other.as_expression() {
                                        analyze_cold_expr(
                                            e,
                                            target,
                                            cache_name,
                                            bypass_guards,
                                            inputs,
                                            aliases,
                                            path,
                                            text,
                                            lines,
                                            ctx,
                                            out,
                                        );
                                    }
                                }
                            },
                            Expression::FunctionExpression(f) => {
                                if let Some(b) = &f.body {
                                    for (bi, s) in b.statements.iter().enumerate() {
                                        analyze_cold_stmt(
                                            s,
                                            &b.statements[bi + 1..],
                                            true,
                                            cache_name,
                                            bypass_guards,
                                            inputs,
                                            aliases,
                                            path,
                                            text,
                                            lines,
                                            ctx,
                                            out,
                                        );
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
                return;
            }

            // Detect opaque external helper called with an entire `options` object (`externalCompile(source, options)`).
            let callee = callee_name(&call.callee).unwrap_or("");
            let is_local_helper = ctx.helpers.contains_key(callee);
            for arg in &call.arguments {
                let Some(ae) = arg.as_expression() else { continue };
                if !is_local_helper && !callee.is_empty() && is_whole_options_arg(ae, inputs) {
                    if let Expression::Identifier(id) = ae.get_inner_expression() {
                        out.opaque_whole_options_call.get_or_insert((callee.to_owned(), id.name.as_str().to_owned()));
                    }
                    continue;
                }
                match ae.get_inner_expression() {
                    Expression::ObjectExpression(_) | Expression::ConditionalExpression(_) | Expression::CallExpression(_) => {
                        analyze_cold_expr(ae, target, cache_name, bypass_guards, inputs, aliases, path, text, lines, ctx, out);
                    }
                    _ => {
                        let mut refs = BTreeSet::new();
                        collect_referenced_inputs(ae, inputs, aliases, &mut refs);
                        for name in refs {
                            if !bypass_guards.iter().any(|g| g == &name) {
                                out.effects.push(OutputEffectIr {
                                    input_name: name,
                                    kind: EffectKind::ComputationArg,
                                    target: target.to_owned(),
                                    negated: false,
                                    compared_literal: None,
                                    site: make_span(path, text, lines, call.span),
                                });
                            }
                        }
                    }
                }
            }
        }
        Expression::AssignmentExpression(a) => {
            let assign_target = assignment_target_name(&a.left).unwrap_or_else(|| target.to_owned());
            analyze_cold_expr(&a.right, &assign_target, cache_name, bypass_guards, inputs, aliases, path, text, lines, ctx, out);
        }
        Expression::LogicalExpression(l) => {
            // `debug && console.debug(...)` -> logging-only!
            if l.operator == LogicalOperator::And && is_logging_only_expr(&l.right) {
                let mut refs = BTreeSet::new();
                collect_referenced_inputs(&l.left, inputs, aliases, &mut refs);
                collect_referenced_inputs(&l.right, inputs, aliases, &mut refs);
                out.logging_reads.extend(refs);
                return;
            }
            analyze_cold_expr(&l.left, target, cache_name, bypass_guards, inputs, aliases, path, text, lines, ctx, out);
            analyze_cold_expr(&l.right, target, cache_name, bypass_guards, inputs, aliases, path, text, lines, ctx, out);
        }
        Expression::BinaryExpression(b) => {
            let mut refs = BTreeSet::new();
            collect_referenced_inputs(expr, inputs, aliases, &mut refs);
            for name in refs {
                if !bypass_guards.iter().any(|g| g == &name) {
                    out.effects.push(OutputEffectIr {
                        input_name: name,
                        kind: EffectKind::DirectValue,
                        target: target.to_owned(),
                        negated: false,
                        compared_literal: None,
                        site: make_span(path, text, lines, b.span),
                    });
                }
            }
        }
        Expression::TemplateLiteral(t) => {
            let mut refs = BTreeSet::new();
            collect_referenced_inputs(expr, inputs, aliases, &mut refs);
            for name in refs {
                if !bypass_guards.iter().any(|g| g == &name) {
                    out.effects.push(OutputEffectIr {
                        input_name: name,
                        kind: EffectKind::DirectValue,
                        target: target.to_owned(),
                        negated: false,
                        compared_literal: None,
                        site: make_span(path, text, lines, t.span),
                    });
                }
            }
        }
        Expression::Identifier(id) => {
            let resolved = resolve_alias(id.name.as_str(), aliases);
            if let Some(inp) = inputs.iter().find(|i| i.local_name == resolved || i.name == resolved)
                && !bypass_guards.iter().any(|g| g == &inp.name)
            {
                out.effects.push(OutputEffectIr {
                    input_name: inp.name.clone(),
                    kind: EffectKind::DirectValue,
                    target: target.to_owned(),
                    negated: false,
                    compared_literal: None,
                    site: make_span(path, text, lines, id.span),
                });
            }
        }
        Expression::ArrayExpression(arr) => {
            for elem in &arr.elements {
                if let Some(ae) = elem.as_expression() {
                    analyze_cold_expr(ae, target, cache_name, bypass_guards, inputs, aliases, path, text, lines, ctx, out);
                }
            }
        }
        _ => {}
    }
}

struct ConditionRead {
    input_name: String,
    negated: bool,
    compared_literal: Option<String>,
}

fn extract_condition_reads(expr: &Expression<'_>, inputs: &[MemoInputIr], aliases: &BTreeMap<String, String>) -> Vec<ConditionRead> {
    let mut out = Vec::new();
    collect_condition_reads(expr, false, inputs, aliases, &mut out);
    out
}

fn collect_condition_reads(
    expr: &Expression<'_>,
    negated: bool,
    inputs: &[MemoInputIr],
    aliases: &BTreeMap<String, String>,
    out: &mut Vec<ConditionRead>,
) {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => {
            let resolved = resolve_alias(id.name.as_str(), aliases);
            if let Some(inp) = inputs.iter().find(|i| i.local_name == resolved || i.name == resolved) {
                out.push(ConditionRead { input_name: inp.name.clone(), negated, compared_literal: None });
            }
        }
        Expression::StaticMemberExpression(m) => {
            if let Expression::Identifier(obj) = m.object.get_inner_expression() {
                let dotted = format!("{}.{}", obj.name.as_str(), m.property.name.as_str());
                if let Some(inp) = inputs.iter().find(|i| {
                    i.local_name == dotted || (i.name == m.property.name.as_str() && i.parent_param.as_deref() == Some(obj.name.as_str()))
                }) {
                    out.push(ConditionRead { input_name: inp.name.clone(), negated, compared_literal: None });
                }
            }
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            collect_condition_reads(&u.argument, !negated, inputs, aliases, out);
        }
        Expression::LogicalExpression(l) => {
            collect_condition_reads(&l.left, negated, inputs, aliases, out);
            collect_condition_reads(&l.right, negated, inputs, aliases, out);
        }
        Expression::BinaryExpression(b) => {
            if matches!(
                b.operator,
                BinaryOperator::StrictEquality | BinaryOperator::Equality | BinaryOperator::StrictInequality | BinaryOperator::Inequality
            ) {
                let is_neq = matches!(b.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality);
                let eff_neg = negated ^ is_neq;
                if let Some((input_name, lit)) = match_input_literal_cmp(&b.left, &b.right, inputs, aliases)
                    .or_else(|| match_input_literal_cmp(&b.right, &b.left, inputs, aliases))
                {
                    out.push(ConditionRead { input_name, negated: eff_neg, compared_literal: Some(lit) });
                    return;
                }
            }
            collect_condition_reads(&b.left, negated, inputs, aliases, out);
            collect_condition_reads(&b.right, negated, inputs, aliases, out);
        }
        _ => {}
    }
}

fn match_input_literal_cmp(
    lhs: &Expression<'_>,
    rhs: &Expression<'_>,
    inputs: &[MemoInputIr],
    aliases: &BTreeMap<String, String>,
) -> Option<(String, String)> {
    let input_name = match lhs.get_inner_expression() {
        Expression::Identifier(id) => {
            let resolved = resolve_alias(id.name.as_str(), aliases);
            inputs.iter().find(|i| i.local_name == resolved || i.name == resolved)?.name.clone()
        }
        Expression::StaticMemberExpression(m) => {
            let Expression::Identifier(obj) = m.object.get_inner_expression() else { return None };
            let dotted = format!("{}.{}", obj.name.as_str(), m.property.name.as_str());
            inputs
                .iter()
                .find(|i| {
                    i.local_name == dotted || (i.name == m.property.name.as_str() && i.parent_param.as_deref() == Some(obj.name.as_str()))
                })?
                .name
                .clone()
        }
        _ => return None,
    };
    let lit = match rhs.get_inner_expression() {
        Expression::StringLiteral(s) => s.value.as_str()?.to_owned(),
        Expression::BooleanLiteral(b) => b.value.to_string(),
        Expression::NumericLiteral(n) => n.raw.as_ref().map_or_else(|| n.value.to_string(), |r| r.as_str().to_owned()),
        _ => return None,
    };
    Some((input_name, lit))
}

fn is_cache_store_only_stmt(stmt: &Statement<'_>, cache_name: &str) -> bool {
    match stmt {
        Statement::ExpressionStatement(e) => is_cache_store_only_expr(&e.expression, cache_name),
        Statement::BlockStatement(b) => !b.body.is_empty() && b.body.iter().all(|s| is_cache_store_only_stmt(s, cache_name)),
        _ => false,
    }
}

fn is_cache_store_only_expr(expr: &Expression<'_>, cache_name: &str) -> bool {
    match expr.get_inner_expression() {
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() {
                return m.property.name == "set" && receiver_name(&m.object).as_deref() == Some(cache_name);
            }
            false
        }
        Expression::AssignmentExpression(a) => {
            matches!(&a.left, AssignmentTarget::ComputedMemberExpression(m) if receiver_name(&m.object).as_deref() == Some(cache_name))
        }
        _ => false,
    }
}

fn is_logging_only_stmt(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ExpressionStatement(e) => is_logging_only_expr(&e.expression),
        Statement::BlockStatement(b) => !b.body.is_empty() && b.body.iter().all(is_logging_only_stmt),
        Statement::IfStatement(i) => is_logging_only_stmt(&i.consequent) && i.alternate.as_ref().is_none_or(|a| is_logging_only_stmt(a)),
        _ => false,
    }
}

fn is_logging_only_expr(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::CallExpression(c) => is_logging_call(c),
        Expression::ChainExpression(c) => {
            if let oxc_ast::ast::ChainElement::CallExpression(call) = &c.expression {
                return is_logging_call(call);
            }
            false
        }
        Expression::LogicalExpression(l) if l.operator == LogicalOperator::And => is_logging_only_expr(&l.right),
        _ => false,
    }
}

fn is_logging_call(call: &CallExpression<'_>) -> bool {
    match call.callee.get_inner_expression() {
        Expression::Identifier(id) => LOGGING_CALLEES.contains(&id.name.as_str()),
        Expression::StaticMemberExpression(m) => {
            let recv = receiver_name(&m.object).unwrap_or_default();
            let base = recv.rsplit('.').next().unwrap_or(recv.as_str());
            LOGGING_RECEIVERS.contains(&base) || LOGGING_CALLEES.contains(&m.property.name.as_str())
        }
        _ => false,
    }
}

fn collect_logging_reads_stmt(
    stmt: &Statement<'_>,
    inputs: &[MemoInputIr],
    aliases: &BTreeMap<String, String>,
    out: &mut BTreeSet<String>,
) {
    match stmt {
        Statement::ExpressionStatement(e) => collect_referenced_inputs(&e.expression, inputs, aliases, out),
        Statement::BlockStatement(b) => {
            for s in &b.body {
                collect_logging_reads_stmt(s, inputs, aliases, out);
            }
        }
        Statement::IfStatement(i) => {
            collect_referenced_inputs(&i.test, inputs, aliases, out);
            collect_logging_reads_stmt(&i.consequent, inputs, aliases, out);
            if let Some(alt) = &i.alternate {
                collect_logging_reads_stmt(alt, inputs, aliases, out);
            }
        }
        _ => {}
    }
}

fn stmt_is_early_exit(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ReturnStatement(_) | Statement::ContinueStatement(_) | Statement::BreakStatement(_) => true,
        Statement::BlockStatement(b) => b.body.last().is_some_and(stmt_is_early_exit),
        _ => false,
    }
}

fn find_mutation_target_in_stmts(stmts: &[Statement<'_>]) -> Option<String> {
    for stmt in stmts {
        if let Some(t) = find_mutation_target_in_stmt(stmt) {
            return Some(t);
        }
    }
    None
}

fn find_mutation_target_in_stmt(stmt: &Statement<'_>) -> Option<String> {
    match stmt {
        Statement::ExpressionStatement(e) => find_mutation_target_in_expr(&e.expression),
        Statement::BlockStatement(b) => find_mutation_target_in_stmts(&b.body),
        Statement::IfStatement(i) => {
            find_mutation_target_in_stmt(&i.consequent).or_else(|| i.alternate.as_ref().and_then(find_mutation_target_in_stmt))
        }
        Statement::SwitchStatement(sw) => {
            for c in &sw.cases {
                if let Some(t) = find_mutation_target_in_stmts(&c.consequent) {
                    return Some(t);
                }
            }
            None
        }
        Statement::ReturnStatement(_) => Some("return value".to_owned()),
        _ => None,
    }
}

fn find_mutation_target_in_expr(expr: &Expression<'_>) -> Option<String> {
    match expr.get_inner_expression() {
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
                && matches!(m.property.name.as_str(), "push" | "unshift" | "add" | "set" | "splice" | "concat")
                && let Some(recv) = receiver_name(&m.object)
            {
                return Some(recv);
            }
            None
        }
        Expression::AssignmentExpression(a) => assignment_target_name(&a.left),
        _ => None,
    }
}

fn assignment_target_name(target: &AssignmentTarget<'_>) -> Option<String> {
    match target {
        AssignmentTarget::AssignmentTargetIdentifier(id) => Some(id.name.as_str().to_owned()),
        AssignmentTarget::StaticMemberExpression(m) => {
            let base = receiver_name(&m.object)?;
            Some(format!("{base}.{}", m.property.name.as_str()))
        }
        AssignmentTarget::ComputedMemberExpression(m) => receiver_name(&m.object),
        _ => match target.as_simple_assignment_target() {
            Some(SimpleAssignmentTarget::AssignmentTargetIdentifier(id)) => Some(id.name.as_str().to_owned()),
            _ => None,
        },
    }
}
