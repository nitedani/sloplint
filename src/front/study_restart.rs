//! Front-end AST extractor for `--study restart`: discovers JSON persistence reader/writer/mutator
//! pairs and classifies their recovery and write strategies using Oxc, returning parser-free data.

use crate::front::local::{LineIndex, callee_chain, callee_name, key_name};
use crate::model::{FileKind, Program, Resolution};
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentTarget, BinaryOperator, CallExpression, ChainElement, Expression, IdentifierReference,
    ObjectPropertyKind, Statement, UnaryOperator,
};
use oxc_parser::Parser;
use oxc_semantic::{NodeId, Semantic, SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, SourceType};
use std::collections::{BTreeMap, BTreeSet};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];

const READ_METHODS: &[&str] = &[
    "readFile",
    "readFileSync",
    "readText",
    "readTextSync",
    "readTextFile",
    "readTextFileSync",
    "readJson",
    "readJsonSync",
    "readJSON",
    "readJSONSync",
];
const DIRECT_JSON_READ_METHODS: &[&str] = &["readJson", "readJsonSync", "readJSON", "readJSONSync"];
const WRITE_METHODS: &[&str] = &[
    "writeFile",
    "writeFileSync",
    "writeText",
    "writeTextSync",
    "writeTextFile",
    "writeTextFileSync",
    "writeJson",
    "writeJsonSync",
    "writeJSON",
    "writeJSONSync",
    "outputJson",
    "outputJsonSync",
    "outputFile",
    "outputFileSync",
    "write",
];
const DIRECT_JSON_WRITE_METHODS: &[&str] = &["writeJson", "writeJsonSync", "writeJSON", "writeJSONSync", "outputJson", "outputJsonSync"];
const RENAME_METHODS: &[&str] = &["rename", "renameSync", "move", "moveSync"];
const MUTATOR_PREFIXES: &[&str] =
    &["add", "save", "update", "set", "remove", "delete", "register", "append", "put", "upsert", "record", "write", "persist"];

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum RecoveryMode {
    /// Invalid JSON is caught and silently replaced with an empty default (`[]`, `{}`, `{ projects: [] }`).
    SilentEmpty,
    /// Invalid JSON throws (no catch around parse, or catch only handles `ENOENT` and rethrows).
    StrictThrow,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum WriteStrategy {
    /// Writes serialized JSON directly to the destination path.
    DirectWrite,
    /// Writes to a sibling temporary path and atomically replaces the exact destination via `rename`.
    AtomicTempRename { temp_expr: String },
    /// Uses temp+`rename` when available, with a direct-write fallback branch when `rename` is absent.
    AtomicWithDirectFallback { temp_expr: String, guard_expr: String },
    /// Writes to a temp path and renames, but the rename source or destination does not match the target.
    BrokenRename { temp_expr: String, rename_dest: String, reason: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StoreShape {
    /// Object with a primary record array field, e.g. `{"projects":["/a"]}`.
    ObjectArrayField { field: String },
    /// Top-level JSON array, e.g. `["/a"]`.
    Array,
    /// Top-level JSON object map, e.g. `{"/a":true}`.
    ObjectMap,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SiteInfo {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub excerpt: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReaderInfo {
    pub function_name: String,
    pub target_key: String,
    pub target_display: String,
    pub recovery: RecoveryMode,
    pub fallback_excerpt: Option<String>,
    pub shape: StoreShape,
    pub site: SiteInfo,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WriterInfo {
    pub function_name: String,
    pub target_key: String,
    pub target_display: String,
    pub strategy: WriteStrategy,
    pub site: SiteInfo,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MutatorInfo {
    pub function_name: String,
    pub site: SiteInfo,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PersistencePair {
    pub key: String,
    pub file_path: String,
    pub source_digest: String,
    pub store_name: String,
    pub reader: ReaderInfo,
    pub writer: WriterInfo,
    pub mutator: Option<MutatorInfo>,
}

/// Extracts all JSON persistence read/write pairs from non-test production source files in `program`.
pub fn extract_program(program: &Program) -> Vec<PersistencePair> {
    let mut raw_files: BTreeMap<String, FileExtracted> = BTreeMap::new();
    for file in &program.files {
        if file.kind != FileKind::Source || !file.parsed || is_non_prod_path(file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        if !looks_like_persistence_candidate(text) {
            continue;
        }
        if let Some(extracted) = extract_file(file.path.as_str(), text) {
            raw_files.insert(file.path.as_str().to_owned(), extracted);
        }
    }

    let imported_writers = collect_exported_writers(&raw_files);
    let mut pairs = Vec::new();
    for (file_idx, file) in program.files.iter().enumerate() {
        let Some(extracted) = raw_files.get(file.path.as_str()) else { continue };
        let imported_map = build_import_writer_map(program, file_idx, &imported_writers);
        pairs.extend(pair_file(extracted, &imported_map));
    }

    pairs.sort_by(|a, b| {
        a.file_path
            .cmp(&b.file_path)
            .then_with(|| a.reader.site.line.cmp(&b.reader.site.line))
            .then_with(|| a.writer.site.line.cmp(&b.writer.site.line))
            .then_with(|| a.key.cmp(&b.key))
    });
    pairs
}

fn is_non_prod_path(path: &str) -> bool {
    let lower = path.to_ascii_lowercase();
    if lower.ends_with(".snap")
        || lower.ends_with(".generated.ts")
        || lower.ends_with(".generated.js")
        || lower.ends_with(".g.ts")
        || lower.contains(".test.")
        || lower.contains(".spec.")
    {
        return true;
    }
    lower.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn looks_like_persistence_candidate(text: &str) -> bool {
    const NEEDLES: &[&str] = &[
        "JSON.parse",
        "JSON.stringify",
        "readFile",
        "writeFile",
        "readText",
        "writeText",
        "readJson",
        "writeJson",
        "readJSON",
        "writeJSON",
        "outputJson",
        "rename",
    ];
    NEEDLES.iter().any(|needle| text.contains(needle))
}

struct FileCtx<'s, 'a> {
    semantic: &'s Semantic<'a>,
    lines: &'s LineIndex<'s>,
    file_path: &'s str,
    text: &'a str,
}

impl<'s, 'a> FileCtx<'s, 'a> {
    fn site(&self, start: u32, end: u32) -> SiteInfo {
        let span = self.lines.span(start, end);
        let raw = self.text.get(start as usize..end as usize).unwrap_or("");
        SiteInfo { path: self.file_path.to_owned(), line: span.line, column: span.column, excerpt: compact_excerpt(raw, 140) }
    }
}

#[derive(Default)]
struct FnAcc {
    read_calls: Vec<ReadCall>,
    json_parse_nodes: Vec<NodeId>,
    write_calls: Vec<WriteCall>,
    rename_calls: Vec<RenameCall>,
    calls_by_name: Vec<CalledFn>,
    mutated_array_fields: Vec<String>,
    has_json_stringify: bool,
    has_mutation: bool,
}

#[derive(Clone)]
struct FnUnitData {
    name: String,
    owner_scope: Option<NodeId>,
    site: SiteInfo,
    readers: Vec<ReaderInfo>,
    writers: Vec<WriterCandidate>,
    calls_by_name: Vec<CalledFn>,
    mutated_array_fields: Vec<String>,
    has_json_stringify: bool,
    has_mutation: bool,
}

#[derive(Clone)]
struct WriterCandidate {
    target_key: String,
    target_display: String,
    strategy: WriteStrategy,
    has_json: bool,
    rename_dest_key: Option<String>,
    rename_dest_display: Option<String>,
    site: SiteInfo,
}

#[derive(Clone)]
struct CalledFn {
    name: String,
    arg_keys: Vec<(String, String)>,
    has_json_arg: bool,
    site: SiteInfo,
}

struct FileExtracted {
    file_path: String,
    source_digest: String,
    units: Vec<FnUnitData>,
}

struct ReadCall {
    node_id: NodeId,
    span_start: u32,
    span_end: u32,
    target_key: String,
    target_display: String,
    direct_json: bool,
    promise_catch_silent: Option<(StoreShape, String)>,
}

struct WriteCall {
    node_id: NodeId,
    span_start: u32,
    span_end: u32,
    path_key: String,
    path_display: String,
    temp_base: Option<(String, String)>,
    direct_json: bool,
    arg_has_json: bool,
}

struct RenameCall {
    node_id: NodeId,
    src_key: String,
    dst_key: String,
    dst_display: String,
}

fn collect_exported_writers(files: &BTreeMap<String, FileExtracted>) -> BTreeMap<(String, String), WriterCandidate> {
    let mut out = BTreeMap::new();
    for (path, f) in files {
        for unit in &f.units {
            if let Some(w) = unit.writers.first() {
                out.insert((path.clone(), unit.name.clone()), w.clone());
            }
        }
    }
    out
}

fn build_import_writer_map(
    program: &Program,
    file_idx: usize,
    exported_writers: &BTreeMap<(String, String), WriterCandidate>,
) -> BTreeMap<String, WriterCandidate> {
    let mut map = BTreeMap::new();
    let file = &program.files[file_idx];
    let resolutions = &program.resolutions[file_idx];
    for (imp, res) in file.imports.iter().zip(resolutions.iter()) {
        let Resolution::File(target_path) = res else { continue };
        let target_str = target_path.as_str().to_owned();
        if let crate::model::Uses::Names(names) = &imp.uses {
            for used in names {
                if let Some(w) = exported_writers.get(&(target_str.clone(), used.name.clone())) {
                    map.insert(used.name.clone(), w.clone());
                }
            }
        }
    }
    map
}

fn extract_file(file_path: &str, text: &str) -> Option<FileExtracted> {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(file_path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return None;
    }
    let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
    let lines = LineIndex::new(text);
    let ctx = FileCtx { semantic: &semantic, lines: &lines, file_path, text };
    let source_digest = format!("xxh3:{:016x}", xxhash_rust::xxh3::xxh3_64(text.as_bytes()));

    // Single linear O(N) pass over AST nodes, bucketing operations into their enclosing function unit.
    let mut fn_order: Vec<NodeId> = Vec::new();
    let mut accs: BTreeMap<NodeId, FnAcc> = BTreeMap::new();
    for node in semantic.nodes().iter() {
        let nid = node.id();
        if matches!(node.kind(), AstKind::Function(_) | AstKind::ArrowFunctionExpression(_)) && !is_inline_promise_callback(&semantic, nid)
        {
            fn_order.push(nid);
            accs.entry(nid).or_default();
            continue;
        }
        let Some(owner_fn) = enclosing_unit_fn(&semantic, nid) else { continue };
        let acc = accs.entry(owner_fn).or_default();
        match node.kind() {
            AstKind::CallExpression(call) => inspect_call(&ctx, nid, call, acc),
            AstKind::AssignmentExpression(assign) => {
                if matches!(&assign.left, AssignmentTarget::StaticMemberExpression(_) | AssignmentTarget::ComputedMemberExpression(_)) {
                    acc.has_mutation = true;
                }
            }
            AstKind::SpreadElement(_) => acc.has_mutation = true,
            _ => {}
        }
    }

    let units = fn_order.into_iter().map(|fn_id| build_fn_unit(&ctx, fn_id, accs.remove(&fn_id).unwrap_or_default())).collect();

    Some(FileExtracted { file_path: file_path.to_owned(), source_digest, units })
}

fn enclosing_unit_fn(semantic: &Semantic<'_>, node_id: NodeId) -> Option<NodeId> {
    let nodes = semantic.nodes();
    for anc in nodes.ancestor_ids(node_id) {
        if matches!(nodes.kind(anc), AstKind::Function(_) | AstKind::ArrowFunctionExpression(_))
            && !is_inline_promise_callback(semantic, anc)
        {
            return Some(anc);
        }
    }
    None
}

fn is_inline_promise_callback(semantic: &Semantic<'_>, node_id: NodeId) -> bool {
    let parent_id = semantic.nodes().parent_id(node_id);
    let AstKind::CallExpression(call) = semantic.nodes().kind(parent_id) else { return false };
    matches!(callee_name(&call.callee), Some("then" | "catch" | "finally" | "map" | "filter" | "forEach" | "some" | "every" | "find"))
}

fn owner_scope(semantic: &Semantic<'_>, fn_id: NodeId) -> Option<NodeId> {
    let nodes = semantic.nodes();
    for anc in nodes.ancestor_ids(fn_id) {
        if matches!(nodes.kind(anc), AstKind::Class(_) | AstKind::Function(_) | AstKind::ArrowFunctionExpression(_)) {
            return Some(anc);
        }
    }
    None
}

fn function_name(semantic: &Semantic<'_>, fn_id: NodeId) -> String {
    let nodes = semantic.nodes();
    if let AstKind::Function(f) = nodes.kind(fn_id)
        && let Some(id) = &f.id
    {
        return id.name.as_str().to_owned();
    }
    let parent_id = nodes.parent_id(fn_id);
    match nodes.kind(parent_id) {
        AstKind::MethodDefinition(m) => {
            let method = key_name(&m.key).unwrap_or("method");
            if let Some(cls) = enclosing_class_name(semantic, parent_id) {
                return format!("{cls}.{method}");
            }
            return method.to_owned();
        }
        AstKind::PropertyDefinition(p) => {
            let prop = key_name(&p.key).unwrap_or("prop");
            if let Some(cls) = enclosing_class_name(semantic, parent_id) {
                return format!("{cls}.{prop}");
            }
            return prop.to_owned();
        }
        AstKind::VariableDeclarator(d) => {
            if let Some(id) = d.id.get_binding_identifier() {
                return id.name.as_str().to_owned();
            }
        }
        AstKind::ObjectProperty(p) => {
            if let Some(k) = key_name(&p.key) {
                return k.to_owned();
            }
        }
        _ => {}
    }
    "<anonymous>".to_owned()
}

fn short_method_name(name: &str) -> &str {
    name.rsplit_once('.').map_or(name, |(_, m)| m)
}

fn enclosing_class_name<'a>(semantic: &'a Semantic<'a>, node_id: NodeId) -> Option<&'a str> {
    for anc in semantic.nodes().ancestor_ids(node_id) {
        if let AstKind::Class(c) = semantic.nodes().kind(anc) {
            return c.id.as_ref().map(|id| id.name.as_str());
        }
    }
    None
}

fn fn_param_names(semantic: &Semantic<'_>, fn_id: NodeId) -> Vec<String> {
    let params = match semantic.nodes().kind(fn_id) {
        AstKind::Function(f) => &f.params,
        AstKind::ArrowFunctionExpression(f) => &f.params,
        _ => return Vec::new(),
    };
    params.items.iter().filter_map(|p| p.pattern.get_binding_identifier().map(|id| id.name.as_str().to_owned())).collect()
}

fn compact_excerpt(raw: &str, max_len: usize) -> String {
    let single: String = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    if single.chars().count() <= max_len {
        single
    } else {
        let mut s: String = single.chars().take(max_len.saturating_sub(1)).collect();
        s.push('…');
        s
    }
}

fn build_fn_unit(ctx: &FileCtx<'_, '_>, fn_id: NodeId, acc: FnAcc) -> FnUnitData {
    let span = ctx.semantic.nodes().kind(fn_id).span();
    let name = function_name(ctx.semantic, fn_id);
    let owner = owner_scope(ctx.semantic, fn_id);
    let params = fn_param_names(ctx.semantic, fn_id);
    let site = ctx.site(span.start, span.end);

    let mut readers = Vec::new();
    for rc in &acc.read_calls {
        if !rc.direct_json && acc.json_parse_nodes.is_empty() {
            continue;
        }
        let check_node = if rc.direct_json { rc.node_id } else { acc.json_parse_nodes.first().copied().unwrap_or(rc.node_id) };
        let (recovery, shape, fallback_excerpt) = if let Some((shape, excerpt)) = &rc.promise_catch_silent {
            (RecoveryMode::SilentEmpty, shape.clone(), Some(excerpt.clone()))
        } else {
            analyze_recovery(ctx.semantic, ctx.text, check_node, fn_id)
        };
        readers.push(ReaderInfo {
            function_name: name.clone(),
            target_key: rc.target_key.clone(),
            target_display: rc.target_display.clone(),
            recovery,
            fallback_excerpt,
            shape: refine_shape(shape, &acc.mutated_array_fields),
            site: ctx.site(rc.span_start, rc.span_end),
        });
    }

    let writers = classify_writers(ctx, fn_id, &params, &acc);

    FnUnitData {
        name,
        owner_scope: owner,
        site,
        readers,
        writers,
        calls_by_name: acc.calls_by_name,
        mutated_array_fields: acc.mutated_array_fields,
        has_json_stringify: acc.has_json_stringify,
        has_mutation: acc.has_mutation,
    }
}

fn inspect_call(ctx: &FileCtx<'_, '_>, nid: NodeId, call: &CallExpression<'_>, acc: &mut FnAcc) {
    let chain = callee_chain(&call.callee);
    let method = callee_name(&call.callee);

    if chain.as_slice() == ["JSON", "parse"] {
        acc.json_parse_nodes.push(nid);
        return;
    }
    if chain.as_slice() == ["JSON", "stringify"] {
        acc.has_json_stringify = true;
        return;
    }

    if matches!(method, Some("push" | "unshift" | "splice" | "concat")) {
        acc.has_mutation = true;
        if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
            && let Expression::StaticMemberExpression(obj) = m.object.get_inner_expression()
        {
            let field = obj.property.name.as_str().to_owned();
            if !acc.mutated_array_fields.contains(&field) {
                acc.mutated_array_fields.push(field);
            }
        }
    }

    if matches!(method, Some("json" | "text"))
        && let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
        && let Expression::CallExpression(inner) = m.object.get_inner_expression()
        && callee_chain(&inner.callee).as_slice() == ["Bun", "file"]
        && let Some(arg0) = inner.arguments.first().and_then(Argument::as_expression)
    {
        let (target_key, target_display) = normalize_path(ctx.semantic, ctx.text, arg0, 0);
        acc.read_calls.push(ReadCall {
            node_id: nid,
            span_start: call.span.start,
            span_end: call.span.end,
            target_key,
            target_display,
            direct_json: method == Some("json"),
            promise_catch_silent: find_chained_catch(ctx.semantic, ctx.text, nid),
        });
        return;
    }

    let Some(m) = method else { return };

    if READ_METHODS.contains(&m)
        && let Some(arg0) = call.arguments.first().and_then(Argument::as_expression)
    {
        let (target_key, target_display) = normalize_path(ctx.semantic, ctx.text, arg0, 0);
        acc.read_calls.push(ReadCall {
            node_id: nid,
            span_start: call.span.start,
            span_end: call.span.end,
            target_key,
            target_display,
            direct_json: DIRECT_JSON_READ_METHODS.contains(&m),
            promise_catch_silent: find_chained_catch(ctx.semantic, ctx.text, nid),
        });
        return;
    }

    let is_write = (m != "write" && WRITE_METHODS.contains(&m)) || chain.as_slice() == ["Bun", "write"];
    if is_write && let Some(arg0) = call.arguments.first().and_then(Argument::as_expression) {
        let (path_key, path_display) = normalize_path(ctx.semantic, ctx.text, arg0, 0);
        let temp_base = extract_temp_base(ctx.semantic, ctx.text, arg0, 0);
        let arg_has_json = call
            .arguments
            .get(1)
            .and_then(Argument::as_expression)
            .is_some_and(|e| expr_mentions_json_stringify(ctx.semantic, ctx.text, e, 0));
        acc.write_calls.push(WriteCall {
            node_id: nid,
            span_start: call.span.start,
            span_end: call.span.end,
            path_key,
            path_display,
            temp_base,
            direct_json: DIRECT_JSON_WRITE_METHODS.contains(&m),
            arg_has_json,
        });
        return;
    }

    if RENAME_METHODS.contains(&m)
        && call.arguments.len() >= 2
        && let (Some(src), Some(dst)) = (call.arguments[0].as_expression(), call.arguments[1].as_expression())
    {
        let (src_key, _) = normalize_path(ctx.semantic, ctx.text, src, 0);
        let (dst_key, dst_display) = normalize_path(ctx.semantic, ctx.text, dst, 0);
        acc.rename_calls.push(RenameCall { node_id: nid, src_key, dst_key, dst_display });
        return;
    }

    let arg_keys =
        call.arguments.iter().filter_map(Argument::as_expression).map(|e| normalize_path(ctx.semantic, ctx.text, e, 0)).collect();
    let has_json_arg =
        call.arguments.iter().filter_map(Argument::as_expression).any(|e| expr_mentions_json_stringify(ctx.semantic, ctx.text, e, 0));
    acc.calls_by_name.push(CalledFn { name: m.to_owned(), arg_keys, has_json_arg, site: ctx.site(call.span.start, call.span.end) });
}

fn find_chained_catch(semantic: &Semantic<'_>, text: &str, call_node: NodeId) -> Option<(StoreShape, String)> {
    let nodes = semantic.nodes();
    for anc in nodes.ancestor_ids(call_node) {
        let AstKind::CallExpression(outer) = nodes.kind(anc) else { continue };
        if callee_name(&outer.callee) != Some("catch") {
            continue;
        }
        let Some(arg0) = outer.arguments.first().and_then(Argument::as_expression) else { continue };
        match arg0.get_inner_expression() {
            Expression::ArrowFunctionExpression(arrow) => match &arrow.body {
                ArrowFunctionBody::FunctionBody(body) => {
                    if !statements_throw_outside_enoent(&body.statements) {
                        let shape = infer_shape_from_statements(semantic, &body.statements).unwrap_or(StoreShape::Array);
                        return Some((shape, compact_excerpt(arrow.span.source_text(text), 80)));
                    }
                }
                expr_body => {
                    if let Some(expr) = expr_body.as_expression() {
                        let shape = infer_shape_from_expr(semantic, expr, 0).unwrap_or(StoreShape::Array);
                        return Some((shape, compact_excerpt(arrow.span.source_text(text), 80)));
                    }
                }
            },
            Expression::FunctionExpression(f) => {
                if let Some(body) = &f.body
                    && !statements_throw_outside_enoent(&body.statements)
                {
                    let shape = infer_shape_from_statements(semantic, &body.statements).unwrap_or(StoreShape::Array);
                    return Some((shape, compact_excerpt(f.span.source_text(text), 80)));
                }
            }
            _ => {}
        }
    }
    None
}

fn analyze_recovery(semantic: &Semantic<'_>, text: &str, parse_node: NodeId, fn_id: NodeId) -> (RecoveryMode, StoreShape, Option<String>) {
    let nodes = semantic.nodes();
    for anc in nodes.ancestor_ids(parse_node) {
        if anc == fn_id {
            break;
        }
        if let AstKind::TryStatement(try_stmt) = nodes.kind(anc) {
            let p_span = nodes.kind(parse_node).span();
            if p_span.start < try_stmt.block.span.start || p_span.end > try_stmt.block.span.end {
                continue;
            }
            let Some(handler) = &try_stmt.handler else { continue };
            let stmts = &handler.body.body;
            if statements_throw_outside_enoent(stmts) {
                return (RecoveryMode::StrictThrow, infer_shape_from_fn(semantic, fn_id), None);
            }
            let shape = infer_shape_from_statements(semantic, stmts).unwrap_or_else(|| infer_shape_from_fn(semantic, fn_id));
            return (RecoveryMode::SilentEmpty, shape, Some(compact_excerpt(handler.span.source_text(text), 100)));
        }
    }
    (RecoveryMode::StrictThrow, infer_shape_from_fn(semantic, fn_id), None)
}

/// Returns `true` when a `catch` body rethrows non-`ENOENT` errors (e.g. `SyntaxError` on corrupt JSON).
fn statements_throw_outside_enoent(stmts: &[Statement<'_>]) -> bool {
    if !contains_throw(stmts) {
        return false;
    }
    for stmt in stmts {
        match stmt {
            Statement::ThrowStatement(_) => return true,
            Statement::IfStatement(if_stmt) => {
                if expr_checks_syntax_error(&if_stmt.test) && !contains_throw(std::slice::from_ref(&if_stmt.consequent)) {
                    return false;
                }
                if contains_throw(std::slice::from_ref(&if_stmt.consequent))
                    || if_stmt.alternate.as_ref().is_some_and(|alt| contains_throw(std::slice::from_ref(alt)))
                {
                    return true;
                }
            }
            Statement::ReturnStatement(_) => return false,
            _ => {}
        }
    }
    true
}

fn contains_throw(stmts: &[Statement<'_>]) -> bool {
    stmts.iter().any(|stmt| match stmt {
        Statement::ThrowStatement(_) => true,
        Statement::BlockStatement(b) => contains_throw(&b.body),
        Statement::IfStatement(i) => {
            contains_throw(std::slice::from_ref(&i.consequent))
                || i.alternate.as_ref().is_some_and(|a| contains_throw(std::slice::from_ref(a)))
        }
        Statement::TryStatement(t) => contains_throw(&t.block.body) || t.handler.as_ref().is_some_and(|h| contains_throw(&h.body.body)),
        _ => false,
    })
}

fn expr_checks_syntax_error(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::BinaryExpression(b) => {
            matches!(b.right.get_inner_expression(), Expression::Identifier(id) if id.name == "SyntaxError")
                || expr_checks_syntax_error(&b.left)
                || expr_checks_syntax_error(&b.right)
        }
        Expression::LogicalExpression(l) => expr_checks_syntax_error(&l.left) || expr_checks_syntax_error(&l.right),
        _ => false,
    }
}

fn infer_shape_from_statements(semantic: &Semantic<'_>, stmts: &[Statement<'_>]) -> Option<StoreShape> {
    for stmt in stmts {
        match stmt {
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument
                    && let Some(shape) = infer_shape_from_expr(semantic, arg, 0)
                {
                    return Some(shape);
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::AssignmentExpression(assign) = es.expression.get_inner_expression()
                    && let Some(shape) = infer_shape_from_expr(semantic, &assign.right, 0)
                {
                    return Some(shape);
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(shape) = infer_shape_from_statements(semantic, &b.body) {
                    return Some(shape);
                }
            }
            Statement::IfStatement(i) => {
                if let Some(shape) = infer_shape_from_statements(semantic, std::slice::from_ref(&i.consequent)) {
                    return Some(shape);
                }
            }
            _ => {}
        }
    }
    None
}

fn infer_shape_from_fn(semantic: &Semantic<'_>, fn_id: NodeId) -> StoreShape {
    let stmts = match semantic.nodes().kind(fn_id) {
        AstKind::Function(f) => f.body.as_ref().map(|b| b.statements.as_slice()),
        AstKind::ArrowFunctionExpression(f) => match &f.body {
            ArrowFunctionBody::FunctionBody(b) => Some(b.statements.as_slice()),
            _ => None,
        },
        _ => None,
    };
    if let Some(stmts) = stmts {
        for stmt in stmts {
            if let Statement::VariableDeclaration(vd) = stmt {
                for decl in &vd.declarations {
                    if let Some(init) = &decl.init
                        && let Some(shape) = infer_shape_from_expr(semantic, init, 0)
                    {
                        return shape;
                    }
                }
            }
        }
    }
    StoreShape::ObjectArrayField { field: "projects".to_owned() }
}

fn infer_shape_from_expr(semantic: &Semantic<'_>, expr: &Expression<'_>, depth: usize) -> Option<StoreShape> {
    if depth > 4 {
        return None;
    }
    match expr.get_inner_expression() {
        Expression::ArrayExpression(_) => Some(StoreShape::Array),
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop
                    && matches!(p.value.get_inner_expression(), Expression::ArrayExpression(_))
                    && let Some(name) = key_name(&p.key)
                {
                    return Some(StoreShape::ObjectArrayField { field: name.to_owned() });
                }
            }
            Some(StoreShape::ObjectMap)
        }
        Expression::Identifier(id) => {
            let init = resolve_ident_init(semantic, id)?;
            infer_shape_from_expr(semantic, init, depth + 1)
        }
        Expression::CallExpression(call) => {
            if let Expression::Identifier(id) = call.callee.get_inner_expression()
                && let Some(sym) = ident_symbol(semantic, id)
            {
                let decl = semantic.scoping().symbol_declaration(sym);
                let stmts = match semantic.nodes().kind(decl) {
                    AstKind::Function(f) => f.body.as_ref().map(|b| b.statements.as_slice()),
                    AstKind::VariableDeclarator(d) => match d.init.as_ref().map(Expression::get_inner_expression) {
                        Some(Expression::ArrowFunctionExpression(a)) => match &a.body {
                            ArrowFunctionBody::FunctionBody(b) => Some(b.statements.as_slice()),
                            expr_body => {
                                if let Some(e) = expr_body.as_expression() {
                                    return infer_shape_from_expr(semantic, e, depth + 1);
                                }
                                None
                            }
                        },
                        Some(Expression::FunctionExpression(f)) => f.body.as_ref().map(|b| b.statements.as_slice()),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(stmts) = stmts {
                    return infer_shape_from_statements(semantic, stmts);
                }
            }
            None
        }
        _ => None,
    }
}

fn refine_shape(shape: StoreShape, mutated_array_fields: &[String]) -> StoreShape {
    if matches!(shape, StoreShape::ObjectMap)
        && let Some(field) = mutated_array_fields.first()
    {
        return StoreShape::ObjectArrayField { field: field.clone() };
    }
    shape
}

fn classify_writers(ctx: &FileCtx<'_, '_>, fn_id: NodeId, params: &[String], acc: &FnAcc) -> Vec<WriterCandidate> {
    if acc.write_calls.is_empty() {
        return Vec::new();
    }
    let fn_has_json = acc.has_json_stringify || acc.write_calls.iter().any(|w| w.direct_json || w.arg_has_json);

    if !acc.rename_calls.is_empty() {
        let mut out = Vec::new();
        for rc in &acc.rename_calls {
            let Some(temp_write) = acc.write_calls.iter().find(|w| w.path_key == rc.src_key) else {
                let w = &acc.write_calls[0];
                let (target_key, target_display) = expected_dest_for_writer(w, params, &rc.dst_key, &rc.dst_display);
                out.push(WriterCandidate {
                    target_key,
                    target_display,
                    strategy: WriteStrategy::BrokenRename {
                        temp_expr: w.path_display.clone(),
                        rename_dest: rc.dst_display.clone(),
                        reason: format!("rename moves `{}` which differs from written temp path `{}`", rc.src_key, w.path_display),
                    },
                    has_json: fn_has_json,
                    rename_dest_key: Some(rc.dst_key.clone()),
                    rename_dest_display: Some(rc.dst_display.clone()),
                    site: ctx.site(w.span_start, w.span_end),
                });
                continue;
            };

            let (expected_key, expected_display) = expected_dest_for_writer(temp_write, params, &rc.dst_key, &rc.dst_display);

            if temp_write.path_key == expected_key {
                out.push(WriterCandidate {
                    target_key: expected_key,
                    target_display: expected_display,
                    strategy: WriteStrategy::BrokenRename {
                        temp_expr: temp_write.path_display.clone(),
                        rename_dest: rc.dst_display.clone(),
                        reason: format!("writes directly to target `{}` instead of a separate temporary file", temp_write.path_display),
                    },
                    has_json: fn_has_json,
                    rename_dest_key: Some(rc.dst_key.clone()),
                    rename_dest_display: Some(rc.dst_display.clone()),
                    site: ctx.site(temp_write.span_start, temp_write.span_end),
                });
                continue;
            }

            if rc.dst_key != expected_key {
                out.push(WriterCandidate {
                    target_key: expected_key,
                    target_display: expected_display.clone(),
                    strategy: WriteStrategy::BrokenRename {
                        temp_expr: temp_write.path_display.clone(),
                        rename_dest: rc.dst_display.clone(),
                        reason: format!("rename targets `{}` instead of persistence path `{}`", rc.dst_display, expected_display),
                    },
                    has_json: fn_has_json,
                    rename_dest_key: Some(rc.dst_key.clone()),
                    rename_dest_display: Some(rc.dst_display.clone()),
                    site: ctx.site(temp_write.span_start, temp_write.span_end),
                });
                continue;
            }

            let direct_fallback = acc.write_calls.iter().find(|w| w.node_id != temp_write.node_id && w.path_key == expected_key);
            if let Some(fallback_w) = direct_fallback {
                let guard = find_branch_guard(ctx.semantic, ctx.text, rc.node_id, fallback_w.node_id, fn_id)
                    .unwrap_or_else(|| "conditional rename fallback".to_owned());
                out.push(WriterCandidate {
                    target_key: expected_key,
                    target_display: expected_display,
                    strategy: WriteStrategy::AtomicWithDirectFallback { temp_expr: temp_write.path_display.clone(), guard_expr: guard },
                    has_json: fn_has_json,
                    rename_dest_key: Some(rc.dst_key.clone()),
                    rename_dest_display: Some(rc.dst_display.clone()),
                    site: ctx.site(fallback_w.span_start, fallback_w.span_end),
                });
            } else {
                out.push(WriterCandidate {
                    target_key: expected_key,
                    target_display: expected_display,
                    strategy: WriteStrategy::AtomicTempRename { temp_expr: temp_write.path_display.clone() },
                    has_json: fn_has_json,
                    rename_dest_key: Some(rc.dst_key.clone()),
                    rename_dest_display: Some(rc.dst_display.clone()),
                    site: ctx.site(temp_write.span_start, temp_write.span_end),
                });
            }
        }
        return out;
    }

    acc.write_calls
        .iter()
        .map(|w| WriterCandidate {
            target_key: w.path_key.clone(),
            target_display: w.path_display.clone(),
            strategy: WriteStrategy::DirectWrite,
            has_json: fn_has_json,
            rename_dest_key: None,
            rename_dest_display: None,
            site: ctx.site(w.span_start, w.span_end),
        })
        .collect()
}

fn expected_dest_for_writer(temp_write: &WriteCall, params: &[String], rename_dst_key: &str, rename_dst_display: &str) -> (String, String) {
    if let Some((base_key, base_display)) = &temp_write.temp_base {
        return (base_key.clone(), base_display.clone());
    }
    if let Some(p) = params.iter().find(|p| is_path_param_name(p)) {
        let param_key = format!("param:{p}");
        if rename_dst_key == param_key {
            return (param_key, p.clone());
        }
    }
    (rename_dst_key.to_owned(), rename_dst_display.to_owned())
}

fn is_path_param_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    lower.contains("path") || lower.contains("file") || lower == "dest" || lower == "target" || lower == "store"
}

fn find_branch_guard(semantic: &Semantic<'_>, text: &str, atomic_node: NodeId, direct_node: NodeId, fn_id: NodeId) -> Option<String> {
    let nodes = semantic.nodes();
    for nid in [atomic_node, direct_node] {
        for anc in nodes.ancestor_ids(nid) {
            if anc == fn_id {
                break;
            }
            match nodes.kind(anc) {
                AstKind::IfStatement(if_stmt) => {
                    let guard = compact_excerpt(if_stmt.test.span().source_text(text), 80);
                    if guard.contains("rename") || guard.contains("move") {
                        return Some(guard);
                    }
                }
                AstKind::CatchClause(_) => return Some("catch fallback".to_owned()),
                _ => {}
            }
        }
    }
    for nid in [atomic_node, direct_node] {
        for anc in nodes.ancestor_ids(nid) {
            if anc == fn_id {
                break;
            }
            if let AstKind::IfStatement(if_stmt) = nodes.kind(anc) {
                return Some(compact_excerpt(if_stmt.test.span().source_text(text), 80));
            }
        }
    }
    None
}

struct PairSink<'f> {
    file: &'f FileExtracted,
    pairs: Vec<PersistencePair>,
    seen: BTreeSet<(u32, u32, u32, u32)>,
}

impl<'f> PairSink<'f> {
    fn push(&mut self, reader: &ReaderInfo, writer_fn: &str, writer: &WriterCandidate, mutator: Option<MutatorInfo>) {
        let dedup_key = (reader.site.line, reader.site.column, writer.site.line, writer.site.column);
        if !self.seen.insert(dedup_key) {
            return;
        }
        let strategy = verify_paired_strategy(reader, writer);
        let store_name = derive_store_name(reader, writer_fn, mutator.as_ref());
        let key = format!("{}::{}::{}", self.file.file_path, store_name, reader.target_key);
        self.pairs.push(PersistencePair {
            key,
            file_path: self.file.file_path.clone(),
            source_digest: self.file.source_digest.clone(),
            store_name,
            reader: reader.clone(),
            writer: WriterInfo {
                function_name: writer_fn.to_owned(),
                target_key: writer.target_key.clone(),
                target_display: writer.target_display.clone(),
                strategy,
                site: writer.site.clone(),
            },
            mutator,
        });
    }
}

fn pair_file(file: &FileExtracted, imported_writers: &BTreeMap<String, WriterCandidate>) -> Vec<PersistencePair> {
    let mut sink = PairSink { file, pairs: Vec::new(), seen: BTreeSet::new() };

    let mut readers_by_name: BTreeMap<String, Vec<(usize, &ReaderInfo)>> = BTreeMap::new();
    let mut writers_by_name: BTreeMap<String, Vec<(usize, &WriterCandidate)>> = BTreeMap::new();
    for (idx, u) in file.units.iter().enumerate() {
        let short = short_method_name(&u.name).to_owned();
        for r in &u.readers {
            readers_by_name.entry(short.clone()).or_default().push((idx, r));
        }
        for w in &u.writers {
            writers_by_name.entry(short.clone()).or_default().push((idx, w));
        }
    }

    let mut effective_writers: Vec<(usize, String, WriterCandidate)> = Vec::new();
    for (idx, u) in file.units.iter().enumerate() {
        for w in &u.writers {
            effective_writers.push((idx, u.name.clone(), w.clone()));
        }
        if u.writers.is_empty() {
            for call in &u.calls_by_name {
                if let Some(imported) = imported_writers.get(&call.name) {
                    let mut adapted = imported.clone();
                    if let Some((k, d)) = call.arg_keys.first() {
                        adapted.target_key = k.clone();
                        adapted.target_display = d.clone();
                    }
                    adapted.has_json = adapted.has_json || u.has_json_stringify || call.has_json_arg;
                    adapted.site = call.site.clone();
                    effective_writers.push((idx, u.name.clone(), adapted));
                }
            }
        }
    }

    // 1. Inline read-modify-write functions operating on the same symbolic path.
    for (idx, u) in file.units.iter().enumerate() {
        for r in &u.readers {
            for (w_idx, _, w) in &effective_writers {
                if *w_idx == idx && (w.has_json || u.has_json_stringify) && r.target_key == w.target_key {
                    sink.push(r, &u.name, w, Some(MutatorInfo { function_name: u.name.clone(), site: u.site.clone() }));
                }
            }
        }
    }

    // 2. Mutator-mediated pairs: a function calling both a reader and a writer on the same store.
    for u in &file.units {
        let mut called_readers: Vec<(&ReaderInfo, &CalledFn)> = Vec::new();
        let mut called_writers: Vec<(String, WriterCandidate, &CalledFn)> = Vec::new();
        for call in &u.calls_by_name {
            if let Some(rlist) = readers_by_name.get(&call.name) {
                for (r_idx, r) in rlist {
                    if scopes_compatible(file.units[*r_idx].owner_scope, u.owner_scope) {
                        called_readers.push((*r, call));
                    }
                }
            }
            if let Some(wlist) = writers_by_name.get(&call.name) {
                for (w_idx, w) in wlist {
                    if scopes_compatible(file.units[*w_idx].owner_scope, u.owner_scope) {
                        let mut wc = (*w).clone();
                        wc.has_json = wc.has_json || u.has_json_stringify || call.has_json_arg;
                        called_writers.push((file.units[*w_idx].name.clone(), wc, call));
                    }
                }
            } else if let Some(imported) = imported_writers.get(&call.name) {
                let mut wc = imported.clone();
                if let Some((k, d)) = call.arg_keys.first() {
                    wc.target_key = k.clone();
                    wc.target_display = d.clone();
                }
                wc.has_json = wc.has_json || u.has_json_stringify || call.has_json_arg;
                wc.site = call.site.clone();
                called_writers.push((call.name.clone(), wc, call));
            }
        }
        for (r, r_call) in &called_readers {
            for (w_fn, w, w_call) in &called_writers {
                if !w.has_json {
                    continue;
                }
                let shares_call_arg = r_call.arg_keys.iter().any(|(rk, _)| w_call.arg_keys.iter().any(|(wk, _)| rk == wk));
                let both_zero_arg = r_call.arg_keys.is_empty() && w_call.arg_keys.is_empty();
                let compatible = r.target_key == w.target_key
                    || ((shares_call_arg || both_zero_arg) && !distinct_concrete_literals(&r.target_key, &w.target_key));
                if compatible {
                    let mut r_refined = (*r).clone();
                    r_refined.shape = refine_shape(r_refined.shape, &u.mutated_array_fields);
                    sink.push(&r_refined, w_fn, w, Some(MutatorInfo { function_name: u.name.clone(), site: u.site.clone() }));
                }
            }
        }
    }

    // 3. Direct same-target pairs across functions in the same class or module.
    let all_readers: Vec<(usize, &ReaderInfo)> =
        file.units.iter().enumerate().flat_map(|(i, u)| u.readers.iter().map(move |r| (i, r))).collect();
    for (r_idx, r) in &all_readers {
        for (w_idx, w_fn, w) in &effective_writers {
            if !w.has_json || !scopes_compatible(file.units[*r_idx].owner_scope, file.units[*w_idx].owner_scope) {
                continue;
            }
            let unique_in_scope = count_in_scope(&all_readers, file, file.units[*r_idx].owner_scope) == 1
                && count_writers_in_scope(&effective_writers, file, file.units[*w_idx].owner_scope) == 1;
            let same_target = r.target_key == w.target_key;
            let param_alias = unique_in_scope && (r.target_key.starts_with("param:") || w.target_key.starts_with("param:"));
            let broken_in_unique = unique_in_scope && matches!(w.strategy, WriteStrategy::BrokenRename { .. });
            if same_target || param_alias || broken_in_unique {
                let mutator = find_mutator_for_pair(file, &r.function_name, w_fn, file.units[*r_idx].owner_scope);
                let mut r_refined = (*r).clone();
                if let Some(m_unit) = mutator.as_ref().and_then(|m| file.units.iter().find(|u| u.name == m.function_name)) {
                    r_refined.shape = refine_shape(r_refined.shape, &m_unit.mutated_array_fields);
                }
                sink.push(&r_refined, w_fn, w, mutator);
            }
        }
    }

    sink.pairs
}

fn distinct_concrete_literals(a: &str, b: &str) -> bool {
    a.starts_with("lit:") && b.starts_with("lit:") && a != b
}

fn verify_paired_strategy(r: &ReaderInfo, w: &WriterCandidate) -> WriteStrategy {
    if let WriteStrategy::AtomicTempRename { temp_expr } = &w.strategy
        && let Some(rename_dst_key) = &w.rename_dest_key
        && !rename_target_matches_reader(&r.target_key, rename_dst_key, &w.target_key)
    {
        let dst_disp = w.rename_dest_display.clone().unwrap_or_else(|| rename_dst_key.clone());
        return WriteStrategy::BrokenRename {
            temp_expr: temp_expr.clone(),
            rename_dest: dst_disp.clone(),
            reason: format!("rename replaces `{dst_disp}` instead of reader target `{}`", r.target_display),
        };
    }
    w.strategy.clone()
}

fn rename_target_matches_reader(reader_key: &str, rename_dst_key: &str, writer_key: &str) -> bool {
    if reader_key == rename_dst_key {
        return true;
    }
    reader_key.starts_with("param:") && rename_dst_key.starts_with("param:") && writer_key == rename_dst_key
}

fn scopes_compatible(a: Option<NodeId>, b: Option<NodeId>) -> bool {
    a == b || a.is_none() || b.is_none()
}

fn count_in_scope(readers: &[(usize, &ReaderInfo)], file: &FileExtracted, scope: Option<NodeId>) -> usize {
    readers.iter().filter(|(idx, _)| file.units[*idx].owner_scope == scope).count()
}

fn count_writers_in_scope(writers: &[(usize, String, WriterCandidate)], file: &FileExtracted, scope: Option<NodeId>) -> usize {
    writers.iter().filter(|(idx, _, _)| file.units[*idx].owner_scope == scope).count()
}

fn find_mutator_for_pair(file: &FileExtracted, reader_fn: &str, writer_fn: &str, scope: Option<NodeId>) -> Option<MutatorInfo> {
    let r_short = short_method_name(reader_fn);
    let w_short = short_method_name(writer_fn);
    let mut candidates: Vec<&FnUnitData> = file
        .units
        .iter()
        .filter(|u| {
            scopes_compatible(u.owner_scope, scope)
                && u.calls_by_name.iter().any(|c| c.name == r_short)
                && u.calls_by_name.iter().any(|c| c.name == w_short)
        })
        .collect();
    candidates.sort_by_key(|u| {
        let lower = short_method_name(&u.name).to_ascii_lowercase();
        let pref = usize::from(!MUTATOR_PREFIXES.iter().any(|p| lower.starts_with(p)));
        let mutated = usize::from(!u.has_mutation);
        (pref, mutated, u.site.line)
    });
    candidates.first().map(|u| MutatorInfo { function_name: u.name.clone(), site: u.site.clone() })
}

fn derive_store_name(reader: &ReaderInfo, writer_fn: &str, mutator: Option<&MutatorInfo>) -> String {
    if let Some(m) = mutator {
        return m.function_name.clone();
    }
    if reader.function_name == writer_fn {
        return reader.function_name.clone();
    }
    format!("{}/{}", reader.function_name, writer_fn)
}

// ---------------------------------------------------------------------------
// Symbolic path normalization & temp-file derivation
// ---------------------------------------------------------------------------

fn ident_symbol(semantic: &Semantic<'_>, id: &IdentifierReference<'_>) -> Option<SymbolId> {
    id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id())
}

fn resolve_ident_init<'a>(semantic: &'a Semantic<'a>, id: &IdentifierReference<'a>) -> Option<&'a Expression<'a>> {
    let sym = ident_symbol(semantic, id)?;
    if semantic.scoping().get_resolved_references(sym).any(|r| r.is_write()) {
        return None;
    }
    let decl = semantic.scoping().symbol_declaration(sym);
    let AstKind::VariableDeclarator(d) = semantic.nodes().kind(decl) else { return None };
    d.init.as_ref()
}

fn is_param_ident(semantic: &Semantic<'_>, id: &IdentifierReference<'_>) -> bool {
    let Some(sym) = ident_symbol(semantic, id) else { return false };
    let decl = semantic.scoping().symbol_declaration(sym);
    matches!(semantic.nodes().kind(decl), AstKind::FormalParameter(_))
        || matches!(semantic.nodes().parent_kind(decl), AstKind::FormalParameter(_))
}

fn expr_mentions_json_stringify(semantic: &Semantic<'_>, text: &str, expr: &Expression<'_>, depth: usize) -> bool {
    if depth > 4 {
        return false;
    }
    if expr.span().source_text(text).contains("JSON.stringify") {
        return true;
    }
    match expr.get_inner_expression() {
        Expression::Identifier(id) => {
            resolve_ident_init(semantic, id).is_some_and(|init| expr_mentions_json_stringify(semantic, text, init, depth + 1))
        }
        Expression::AwaitExpression(a) => expr_mentions_json_stringify(semantic, text, &a.argument, depth + 1),
        _ => false,
    }
}

fn normalize_path(semantic: &Semantic<'_>, text: &str, expr: &Expression<'_>, depth: usize) -> (String, String) {
    let display = compact_excerpt(expr.span().source_text(text), 80);
    if depth > 4 {
        return (format!("expr:{display}"), display);
    }
    match unwrap_expr(expr) {
        Expression::StringLiteral(s) => (format!("lit:{}", s.value.as_str().unwrap_or("")), display),
        Expression::TemplateLiteral(tpl) => {
            if tpl.expressions.is_empty() {
                let v = tpl.quasis.first().and_then(|q| q.value.cooked.as_ref().and_then(|c| c.as_str())).unwrap_or("");
                return (format!("lit:{v}"), display);
            }
            let mut key = String::from("tpl:");
            for (i, q) in tpl.quasis.iter().enumerate() {
                key.push_str(q.value.raw.as_str());
                if let Some(e) = tpl.expressions.get(i) {
                    let (sub, _) = normalize_path(semantic, text, e, depth + 1);
                    key.push_str("${");
                    key.push_str(&sub);
                    key.push('}');
                }
            }
            (key, display)
        }
        Expression::Identifier(id) => {
            if let Some(init) = resolve_ident_init(semantic, id) {
                let (k, _) = normalize_path(semantic, text, init, depth + 1);
                return (k, display);
            }
            if is_param_ident(semantic, id) {
                return (format!("param:{}", id.name.as_str()), display);
            }
            (format!("id:{}", id.name.as_str()), display)
        }
        Expression::StaticMemberExpression(m) => {
            let prop = m.property.name.as_str();
            if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) {
                return (format!("this.{prop}"), display);
            }
            let (obj_k, _) = normalize_path(semantic, text, &m.object, depth + 1);
            (format!("{obj_k}.{prop}"), display)
        }
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
            let (lk, _) = normalize_path(semantic, text, &b.left, depth + 1);
            let (rk, _) = normalize_path(semantic, text, &b.right, depth + 1);
            (format!("concat({lk},{rk})"), display)
        }
        Expression::CallExpression(c) => {
            let name = callee_name(&c.callee).unwrap_or("call");
            let args: Vec<String> =
                c.arguments.iter().filter_map(Argument::as_expression).map(|a| normalize_path(semantic, text, a, depth + 1).0).collect();
            (format!("call:{name}({})", args.join(",")), display)
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => (format!("expr:{display}"), display),
        _ => (format!("expr:{display}"), display),
    }
}

/// If `expr` constructs a temporary sibling path derived from a base path `B` (such as
/// `` `${filePath}.tmp` ``, `filePath + '.tmp'`, or `path.join(path.dirname(filePath), ...)`),
/// returns `(normalized_base_key, base_display)`.
fn extract_temp_base(semantic: &Semantic<'_>, text: &str, expr: &Expression<'_>, depth: usize) -> Option<(String, String)> {
    if depth > 4 {
        return None;
    }
    match unwrap_expr(expr) {
        Expression::Identifier(id) => {
            let init = resolve_ident_init(semantic, id)?;
            extract_temp_base(semantic, text, init, depth + 1)
        }
        Expression::TemplateLiteral(tpl) => {
            let first_quasi = tpl.quasis.first().map(|q| q.value.raw.as_str()).unwrap_or("");
            let tail: String = tpl.quasis.iter().skip(1).map(|q| q.value.raw.as_str()).collect();
            if first_quasi.is_empty() && !tpl.expressions.is_empty() && is_temp_suffix(&tail, tpl.expressions.len()) {
                return Some(normalize_path(semantic, text, &tpl.expressions[0], depth + 1));
            }
            None
        }
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
            let right_raw = b.right.span().source_text(text).to_ascii_lowercase();
            if right_raw.contains("tmp") || right_raw.contains("temp") || right_raw.contains("part") || right_raw.contains("pid") {
                if let Some(nested) = extract_temp_base(semantic, text, &b.left, depth + 1) {
                    return Some(nested);
                }
                return Some(normalize_path(semantic, text, &b.left, depth + 1));
            }
            None
        }
        Expression::CallExpression(call) => {
            let name = callee_name(&call.callee)?;
            if matches!(name, "join" | "resolve") {
                for arg in &call.arguments {
                    let Some(arg_expr) = arg.as_expression() else { continue };
                    if let Expression::CallExpression(inner) = unwrap_expr(arg_expr)
                        && callee_name(&inner.callee) == Some("dirname")
                        && let Some(dir_arg) = inner.arguments.first().and_then(Argument::as_expression)
                    {
                        return Some(normalize_path(semantic, text, dir_arg, depth + 1));
                    }
                }
            }
            None
        }
        _ => None,
    }
}

fn is_temp_suffix(tail: &str, expr_count: usize) -> bool {
    let lower = tail.to_ascii_lowercase();
    lower.contains("tmp")
        || lower.contains("temp")
        || lower.contains(".part")
        || lower.contains(".new")
        || lower.contains(".writing")
        || lower.contains(".atomic")
        || (expr_count >= 2 && (lower.starts_with('.') || lower.starts_with('-')))
}

fn unwrap_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        expr = expr.get_inner_expression();
        match expr {
            Expression::AwaitExpression(a) => expr = &a.argument,
            Expression::ChainExpression(c) => match &c.expression {
                ChainElement::StaticMemberExpression(_) | ChainElement::ComputedMemberExpression(_) | ChainElement::CallExpression(_) => {
                    return expr;
                }
                _ => return expr,
            },
            _ => return expr,
        }
    }
}
