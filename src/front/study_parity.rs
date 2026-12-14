//! Front-end AST extractor for Fast-Path vs Fallback Transcript Equivalence (`--study parity`).
//! Keeps all Oxc parser and semantic inspection inside `src/front/` and returns plain-data IR.

use crate::front::local::{LineIndex, callee_chain, callee_name, key_name};
use crate::model::{FileKind, Program, Resolution};
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, ChainElement,
    Expression, FormalParameters, Function, ObjectPropertyKind, Statement, UnaryOperator,
};
use oxc_parser::Parser;
use oxc_semantic::{NodeId, Semantic, SemanticBuilder};
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];

const CHILD_PROCESS_CALLEES: &[&str] = &["execFile", "execFileSync", "spawn", "spawnSync", "exec", "execSync"];

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AccumMode {
    /// Appends each write followed by `'\n'` (e.g. `buf += `${line}\n`` or `lines.push(line)` joined by `'\n'`).
    AppendWithNewline,
    /// Appends raw chunks without inserting a separator (e.g. `buf += chunk` or `chunks.join('')`).
    AppendRaw,
    /// Replaces the tracked variable on every write (e.g. `said = line`).
    OverwriteLast,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SplitMode {
    /// Splits on `'\n'` only (leaves trailing `'\r'` unless trimmed).
    Lf,
    /// Splits on `/\r?\n/` (or replaces `\r\n` before splitting).
    CrLf,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LineRule {
    FirstNonBlankLine,
    LastNonBlankLine,
    FullTrimmed,
    ConstantFallback(String),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExitRule {
    pub exit_code: i32,
    pub rule: LineRule,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StreamReducerIr {
    pub accum_mode: AccumMode,
    pub split_mode: SplitMode,
    pub trims_input: bool,
    pub trims_selected_line: bool,
    pub filters_blank_lines: bool,
    pub exit_rules: Vec<ExitRule>,
    pub default_rule: LineRule,
    pub empty_fallback: Option<String>,
    pub is_child_process: bool,
}

impl StreamReducerIr {
    pub fn rule_for_exit(&self, exit_code: i32) -> &LineRule {
        self.exit_rules.iter().find(|r| r.exit_code == exit_code).map_or(&self.default_rule, |r| &r.rule)
    }

    pub fn handles_crlf(&self) -> bool {
        self.split_mode == SplitMode::CrLf || self.trims_selected_line
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReturnShape {
    TaggedObject { discriminant: Option<(String, String)>, payload_key: String },
    PlainString,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SiteInfo {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub excerpt: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PairExtraction {
    Ready { fallback: Box<StreamReducerIr>, fast: Box<StreamReducerIr>, return_shape: ReturnShape },
    Unknown { reason: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParityPair {
    pub key: String,
    pub fast_name: String,
    pub fallback_name: String,
    pub fast_site: SiteInfo,
    pub fallback_site: SiteInfo,
    pub guard_site: SiteInfo,
    pub source_digests: Vec<(String, String)>,
    pub extraction: PairExtraction,
}

/// Extracts all paired fast-path / fallback stream-reducer handlers across production source files.
pub fn extract_program(program: &Program) -> Vec<ParityPair> {
    let mut parsed_files: BTreeMap<String, FileExtracted> = BTreeMap::new();
    let mut helper_catalog: BTreeMap<(String, String), HelperSelector> = BTreeMap::new();

    for file in &program.files {
        if file.kind != FileKind::Source || !file.parsed || is_non_prod_path(file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        if !looks_like_parity_candidate(text) {
            continue;
        }
        if let Some((extracted, helpers)) = extract_file_pass1(file.path.as_str(), text) {
            for (name, h) in helpers {
                helper_catalog.insert((file.path.as_str().to_owned(), name), h);
            }
            parsed_files.insert(file.path.as_str().to_owned(), extracted);
        }
    }

    // Second pass resolves cross-file imported helpers and re-extracts any unresolved helper calls,
    // then resolves same-file and directly imported fast-path / fallback pairs.
    let mut exported_fns: BTreeMap<(String, String), ExtractedFn> = BTreeMap::new();
    let mut file_digests: BTreeMap<String, String> = BTreeMap::new();
    for (file_idx, file) in program.files.iter().enumerate() {
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        if !parsed_files.contains_key(file.path.as_str()) {
            continue;
        }
        let imported_helpers = collect_imported_helpers(program, file_idx, &helper_catalog);
        if !imported_helpers.is_empty()
            && let Some(reextracted) = extract_file_with_helpers(file.path.as_str(), text, &imported_helpers)
        {
            parsed_files.insert(file.path.as_str().to_owned(), reextracted);
        }
    }

    for (path, f) in &parsed_files {
        file_digests.insert(path.clone(), f.source_digest.clone());
        for func in &f.functions {
            exported_fns.insert((path.clone(), func.name.clone()), func.clone());
        }
    }

    let mut pairs = Vec::new();
    for (file_idx, file) in program.files.iter().enumerate() {
        let Some(f) = parsed_files.get(file.path.as_str()) else { continue };
        let imported_fns = collect_imported_fns(program, file_idx, &exported_fns);
        let local_fns: BTreeMap<&str, &ExtractedFn> = f.functions.iter().map(|u| (u.name.as_str(), u)).collect();

        for fast in &f.functions {
            for edge in &fast.fallback_edges {
                let target: Option<(&ExtractedFn, &str)> = if let Some(fb) = local_fns.get(edge.callee_name.as_str()) {
                    Some((*fb, f.file_path.as_str()))
                } else {
                    imported_fns.get(edge.callee_name.as_str()).map(|(fb, p)| (fb, p.as_str()))
                };
                let Some((fallback, fb_path)) = target else { continue };
                if fallback.name == fast.name && fb_path == f.file_path {
                    continue;
                }
                if !is_parity_pair_candidate(fast, fallback) {
                    continue;
                }
                let mut digests = vec![(f.file_path.clone(), f.source_digest.clone())];
                if fb_path != f.file_path
                    && let Some(d) = file_digests.get(fb_path)
                {
                    digests.push((fb_path.to_owned(), d.clone()));
                }
                digests.sort();
                digests.dedup();
                let extraction = evaluate_pair(fast, fallback, edge);
                let key = format!("{}:{}:{}", f.file_path, fast.name, fallback.name);
                pairs.push(ParityPair {
                    key,
                    fast_name: fast.name.clone(),
                    fallback_name: fallback.name.clone(),
                    fast_site: fast.site.clone(),
                    fallback_site: fallback.site.clone(),
                    guard_site: edge.site.clone(),
                    source_digests: digests,
                    extraction,
                });
            }
        }
    }

    pairs.sort_by(|a, b| a.key.cmp(&b.key).then_with(|| a.fast_site.line.cmp(&b.fast_site.line)));
    pairs.dedup_by(|a, b| a.key == b.key);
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

fn looks_like_parity_candidate(text: &str) -> bool {
    const NEEDLES: &[&str] = &["stderr", "stdout", "execFile", "spawn", "split(", ".trim()", "runCli"];
    NEEDLES.iter().any(|needle| text.contains(needle))
}

#[derive(Debug, Clone)]
struct ParamInfo {
    name: Option<String>,
    optional: bool,
    is_rest: bool,
}

#[derive(Debug, Clone)]
enum ForwardArg {
    /// Forwards parameter `name` directly (or via `[...name]` / `{ ...name }`).
    Param { name: String },
    /// Constant, transformed, or computed expression (not a direct forward).
    NonForward(String),
}

#[derive(Debug, Clone)]
struct FallbackEdge {
    callee_name: String,
    args: Vec<ForwardArg>,
    site: SiteInfo,
}

#[derive(Debug, Clone)]
enum ReducerResult {
    Parsed(StreamReducerIr),
    Opaque(String),
    None,
}

#[derive(Debug, Clone)]
struct ExtractedFn {
    name: String,
    params: Vec<ParamInfo>,
    site: SiteInfo,
    fallback_edges: Vec<FallbackEdge>,
    return_shape: Option<ReturnShape>,
    opaque_return_reason: Option<String>,
    reducer: ReducerResult,
    local_args_mismatch: Option<String>,
    child_extra_flags: Option<String>,
    mentions_stream_io: bool,
}

#[derive(Debug, Clone)]
struct LineSelectorIr {
    split_mode: SplitMode,
    trims_input: bool,
    trims_selected_line: bool,
    filters_blank_lines: bool,
    exit_rules: Vec<ExitRule>,
    default_rule: LineRule,
    empty_fallback: Option<String>,
}

#[derive(Debug, Clone)]
struct HelperSelector {
    stderr_param_idx: usize,
    selector: LineSelectorIr,
}

struct FileExtracted {
    file_path: String,
    source_digest: String,
    functions: Vec<ExtractedFn>,
}

fn collect_imported_helpers(
    program: &Program,
    file_idx: usize,
    catalog: &BTreeMap<(String, String), HelperSelector>,
) -> BTreeMap<String, HelperSelector> {
    let mut out = BTreeMap::new();
    let file = &program.files[file_idx];
    let resolutions = &program.resolutions[file_idx];
    for (imp, res) in file.imports.iter().zip(resolutions.iter()) {
        let Resolution::File(target_path) = res else { continue };
        let target_str = target_path.as_str().to_owned();
        if let crate::model::Uses::Names(names) = &imp.uses {
            for used in names {
                if let Some(h) = catalog.get(&(target_str.clone(), used.name.clone())) {
                    out.insert(used.name.clone(), h.clone());
                }
            }
        }
    }
    out
}

fn collect_imported_fns(
    program: &Program,
    file_idx: usize,
    catalog: &BTreeMap<(String, String), ExtractedFn>,
) -> BTreeMap<String, (ExtractedFn, String)> {
    let mut out = BTreeMap::new();
    let file = &program.files[file_idx];
    let resolutions = &program.resolutions[file_idx];
    for (imp, res) in file.imports.iter().zip(resolutions.iter()) {
        let Resolution::File(target_path) = res else { continue };
        let target_str = target_path.as_str().to_owned();
        if let crate::model::Uses::Names(names) = &imp.uses {
            for used in names {
                if let Some(f) = catalog.get(&(target_str.clone(), used.name.clone())) {
                    out.insert(used.name.clone(), (f.clone(), target_str.clone()));
                }
            }
        }
    }
    out
}

fn extract_file_pass1(file_path: &str, text: &str) -> Option<(FileExtracted, BTreeMap<String, HelperSelector>)> {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(file_path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return None;
    }
    let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
    let lines = LineIndex::new(text);
    let source_digest = format!("xxh3:{:016x}", xxhash_rust::xxh3::xxh3_64(text.as_bytes()));
    let ctx = FileCtx { semantic: &semantic, lines: &lines, file_path, text };

    let fn_nodes = collect_unit_functions(&semantic);
    let helpers = extract_helpers(&ctx, &fn_nodes, &BTreeMap::new());
    let functions = fn_nodes.iter().filter_map(|&nid| extract_fn(&ctx, nid, &helpers)).collect();
    Some((FileExtracted { file_path: file_path.to_owned(), source_digest, functions }, helpers))
}

fn extract_file_with_helpers(file_path: &str, text: &str, imported_helpers: &BTreeMap<String, HelperSelector>) -> Option<FileExtracted> {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(file_path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return None;
    }
    let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
    let lines = LineIndex::new(text);
    let source_digest = format!("xxh3:{:016x}", xxhash_rust::xxh3::xxh3_64(text.as_bytes()));
    let ctx = FileCtx { semantic: &semantic, lines: &lines, file_path, text };

    let fn_nodes = collect_unit_functions(&semantic);
    let mut helpers = imported_helpers.clone();
    helpers.extend(extract_helpers(&ctx, &fn_nodes, imported_helpers));
    let functions = fn_nodes.iter().filter_map(|&nid| extract_fn(&ctx, nid, &helpers)).collect();
    Some(FileExtracted { file_path: file_path.to_owned(), source_digest, functions })
}

struct FileCtx<'s, 'a> {
    semantic: &'s Semantic<'a>,
    lines: &'s LineIndex<'s>,
    file_path: &'s str,
    text: &'a str,
}

impl FileCtx<'_, '_> {
    fn site(&self, start: u32, end: u32) -> SiteInfo {
        let span = self.lines.span(start, end);
        let raw = self.text.get(start as usize..end as usize).unwrap_or("");
        SiteInfo { path: self.file_path.to_owned(), line: span.line, column: span.column, excerpt: compact_excerpt(raw, 120) }
    }

    fn snippet(&self, span: Span) -> String {
        compact_excerpt(self.text.get(span.start as usize..span.end as usize).unwrap_or(""), 100)
    }
}

fn collect_unit_functions(semantic: &Semantic<'_>) -> Vec<NodeId> {
    let nodes = semantic.nodes();
    let mut out = Vec::new();
    for node in nodes.iter() {
        let nid = node.id();
        if !matches!(node.kind(), AstKind::Function(_) | AstKind::ArrowFunctionExpression(_)) {
            continue;
        }
        // Only collect named top-level / module / class-method functions, not inner callbacks.
        if has_enclosing_function(semantic, nid) {
            continue;
        }
        if fn_name(semantic, nid).is_some() {
            out.push(nid);
        }
    }
    out
}

fn has_enclosing_function(semantic: &Semantic<'_>, nid: NodeId) -> bool {
    let nodes = semantic.nodes();
    nodes.ancestor_ids(nid).any(|anc| matches!(nodes.kind(anc), AstKind::Function(_) | AstKind::ArrowFunctionExpression(_)))
}

fn fn_name(semantic: &Semantic<'_>, nid: NodeId) -> Option<String> {
    let nodes = semantic.nodes();
    if let AstKind::Function(f) = nodes.kind(nid)
        && let Some(id) = &f.id
    {
        return Some(id.name.as_str().to_owned());
    }
    let parent = nodes.parent_id(nid);
    match nodes.kind(parent) {
        AstKind::VariableDeclarator(d) => d.id.get_binding_identifier().map(|id| id.name.as_str().to_owned()),
        AstKind::MethodDefinition(m) => key_name(&m.key).map(ToOwned::to_owned),
        AstKind::PropertyDefinition(p) => key_name(&p.key).map(ToOwned::to_owned),
        AstKind::ObjectProperty(p) => key_name(&p.key).map(ToOwned::to_owned),
        _ => None,
    }
}

fn extract_params(params: &FormalParameters<'_>) -> Vec<ParamInfo> {
    let mut out = Vec::new();
    for item in &params.items {
        let (name, optional) = match &item.pattern {
            BindingPattern::BindingIdentifier(id) => (Some(id.name.as_str().to_owned()), item.optional),
            BindingPattern::AssignmentPattern(ap) => (ap.left.get_binding_identifier().map(|id| id.name.as_str().to_owned()), true),
            _ => (None, item.optional),
        };
        out.push(ParamInfo { name, optional, is_rest: false });
    }
    if let Some(rest) = &params.rest {
        let name = rest.rest.argument.get_binding_identifier().map(|id| id.name.as_str().to_owned());
        out.push(ParamInfo { name, optional: true, is_rest: true });
    }
    out
}

fn fn_params_and_body<'a>(semantic: &'a Semantic<'a>, nid: NodeId) -> Option<(Vec<ParamInfo>, FnBody<'a>)> {
    match semantic.nodes().kind(nid) {
        AstKind::Function(f) => Some((extract_params(&f.params), FnBody::Block(f.body.as_ref()?.statements.as_slice()))),
        AstKind::ArrowFunctionExpression(a) => {
            let body = match &a.body {
                ArrowFunctionBody::FunctionBody(b) => FnBody::Block(b.statements.as_slice()),
                other => FnBody::Expr(other.as_expression()?),
            };
            Some((extract_params(&a.params), body))
        }
        _ => None,
    }
}

#[derive(Clone, Copy)]
enum FnBody<'a> {
    Block(&'a [Statement<'a>]),
    Expr(&'a Expression<'a>),
}

// ---------------------------------------------------------------------------
// Helper Line-Selector Extraction (e.g. `failureLine(stderr, code)`)
// ---------------------------------------------------------------------------

fn extract_helpers(
    ctx: &FileCtx<'_, '_>,
    fn_nodes: &[NodeId],
    imported: &BTreeMap<String, HelperSelector>,
) -> BTreeMap<String, HelperSelector> {
    let mut helpers = imported.clone();
    for &nid in fn_nodes {
        let Some(name) = fn_name(ctx.semantic, nid) else { continue };
        let Some((params, body)) = fn_params_and_body(ctx.semantic, nid) else { continue };
        if params.is_empty() || params.len() > 3 {
            continue;
        }
        let Some(stderr_idx) = params.iter().position(|p| {
            p.name
                .as_deref()
                .is_some_and(|n| matches!(n, "stderr" | "text" | "output" | "input" | "raw" | "err" | "said" | "buf" | "log" | "str"))
        }) else {
            continue;
        };
        let Some(stderr_name) = params[stderr_idx].name.as_deref() else { continue };
        let code_idx = params.iter().enumerate().find_map(|(i, p)| {
            if i == stderr_idx {
                return None;
            }
            p.name.as_deref().filter(|n| matches!(*n, "code" | "exitCode" | "status" | "exit")).map(|_| i)
        });
        let code_name = code_idx.and_then(|i| params[i].name.as_deref());

        let env = LocalEnv::from_body(body);
        if let Ok(Some(selector)) = analyze_body_selector(ctx, body, &env, stderr_name, code_name, &helpers) {
            helpers.insert(name, HelperSelector { stderr_param_idx: stderr_idx, selector });
        }
    }
    helpers
}

// ---------------------------------------------------------------------------
// Main Function Extraction (Fallback Edges, Stream Reducer IR, Return Shape)
// ---------------------------------------------------------------------------

fn extract_fn(ctx: &FileCtx<'_, '_>, nid: NodeId, helpers: &BTreeMap<String, HelperSelector>) -> Option<ExtractedFn> {
    let name = fn_name(ctx.semantic, nid)?;
    let (params, body) = fn_params_and_body(ctx.semantic, nid)?;
    let span = ctx.semantic.nodes().kind(nid).span();
    let site = ctx.site(span.start, span.end);

    let param_names: BTreeSet<String> = params.iter().filter_map(|p| p.name.clone()).collect();
    let mut fallback_edges = Vec::new();
    if let FnBody::Block(stmts) = body {
        collect_fallback_edges(ctx, stmts, &param_names, &mut fallback_edges);
    } else if let FnBody::Expr(expr) = body {
        collect_fallback_edges_from_expr(ctx, expr, &param_names, &mut fallback_edges);
    }

    let raw_text = ctx.text.get(span.start as usize..span.end as usize).unwrap_or("");
    let mentions_stream_io =
        raw_text.contains("stderr") || raw_text.contains("stdout") || CHILD_PROCESS_CALLEES.iter().any(|c| raw_text.contains(c));

    let (return_shape, opaque_return_reason, error_return_exprs) = extract_error_returns(ctx, body, &fallback_edges);

    let (reducer, local_args_mismatch, child_extra_flags) = extract_stream_reducer(ctx, body, &params, &error_return_exprs, helpers);

    Some(ExtractedFn {
        name,
        params,
        site,
        fallback_edges,
        return_shape,
        opaque_return_reason,
        reducer,
        local_args_mismatch,
        child_extra_flags,
        mentions_stream_io,
    })
}

fn collect_fallback_edges(ctx: &FileCtx<'_, '_>, stmts: &[Statement<'_>], param_names: &BTreeSet<String>, out: &mut Vec<FallbackEdge>) {
    for stmt in stmts {
        match stmt {
            Statement::IfStatement(if_stmt) => {
                if let Some((callee, call)) = find_direct_return_call(&if_stmt.consequent) {
                    out.push(build_fallback_edge(ctx, callee, call, param_names));
                }
                if let Some(alt) = &if_stmt.alternate
                    && let Some((callee, call)) = find_direct_return_call(alt)
                {
                    out.push(build_fallback_edge(ctx, callee, call, param_names));
                }
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    collect_fallback_edges_from_expr(ctx, arg, param_names, out);
                }
            }
            Statement::TryStatement(t) => {
                collect_fallback_edges(ctx, &t.block.body, param_names, out);
                if let Some(h) = &t.handler
                    && let Some((callee, call)) = find_direct_return_call_in_slice(&h.body.body)
                {
                    out.push(build_fallback_edge(ctx, callee, call, param_names));
                }
            }
            Statement::BlockStatement(b) => collect_fallback_edges(ctx, &b.body, param_names, out),
            _ => {}
        }
    }
}

fn collect_fallback_edges_from_expr(
    ctx: &FileCtx<'_, '_>,
    expr: &Expression<'_>,
    param_names: &BTreeSet<String>,
    out: &mut Vec<FallbackEdge>,
) {
    if let Expression::ConditionalExpression(cond) = unwrap_expr(expr) {
        if let Some((callee, call)) = extract_direct_call(&cond.alternate) {
            out.push(build_fallback_edge(ctx, callee, call, param_names));
        } else if let Some((callee, call)) = extract_direct_call(&cond.consequent) {
            out.push(build_fallback_edge(ctx, callee, call, param_names));
        }
    }
}

fn find_direct_return_call<'a>(stmt: &'a Statement<'a>) -> Option<(&'a str, &'a CallExpression<'a>)> {
    match stmt {
        Statement::ReturnStatement(ret) => ret.argument.as_ref().and_then(|e| extract_direct_call(e)),
        Statement::BlockStatement(b) => find_direct_return_call_in_slice(&b.body),
        _ => None,
    }
}

fn find_direct_return_call_in_slice<'a>(stmts: &'a [Statement<'a>]) -> Option<(&'a str, &'a CallExpression<'a>)> {
    for stmt in stmts {
        if let Statement::ReturnStatement(ret) = stmt
            && let Some(arg) = &ret.argument
            && let Some(found) = extract_direct_call(arg)
        {
            return Some(found);
        }
    }
    None
}

fn extract_direct_call<'a>(expr: &'a Expression<'a>) -> Option<(&'a str, &'a CallExpression<'a>)> {
    let inner = unwrap_await_and_parens(expr);
    if let Expression::CallExpression(call) = inner
        && let Expression::Identifier(id) = call.callee.get_inner_expression()
    {
        return Some((id.name.as_str(), call));
    }
    None
}

fn build_fallback_edge(ctx: &FileCtx<'_, '_>, callee: &str, call: &CallExpression<'_>, param_names: &BTreeSet<String>) -> FallbackEdge {
    let args = call.arguments.iter().map(|arg| classify_forward_arg(ctx, arg, param_names)).collect();
    FallbackEdge { callee_name: callee.to_owned(), args, site: ctx.site(call.span.start, call.span.end) }
}

fn classify_forward_arg(ctx: &FileCtx<'_, '_>, arg: &Argument<'_>, param_names: &BTreeSet<String>) -> ForwardArg {
    if let Argument::SpreadElement(sp) = arg {
        if let Expression::Identifier(id) = unwrap_expr(&sp.argument)
            && param_names.contains(id.name.as_str())
        {
            return ForwardArg::Param { name: id.name.as_str().to_owned() };
        }
        return ForwardArg::NonForward(ctx.snippet(sp.span));
    }
    let Some(expr) = arg.as_expression() else {
        return ForwardArg::NonForward("<arg>".to_owned());
    };
    let inner = unwrap_expr(expr);
    match inner {
        Expression::Identifier(id) if param_names.contains(id.name.as_str()) => ForwardArg::Param { name: id.name.as_str().to_owned() },
        Expression::ArrayExpression(arr) if arr.elements.len() == 1 => {
            if let oxc_ast::ast::ArrayExpressionElement::SpreadElement(sp) = &arr.elements[0]
                && let Expression::Identifier(id) = unwrap_expr(&sp.argument)
                && param_names.contains(id.name.as_str())
            {
                return ForwardArg::Param { name: id.name.as_str().to_owned() };
            }
            ForwardArg::NonForward(ctx.snippet(expr.span()))
        }
        Expression::ObjectExpression(obj) if obj.properties.len() == 1 => {
            if let ObjectPropertyKind::SpreadProperty(sp) = &obj.properties[0]
                && let Expression::Identifier(id) = unwrap_expr(&sp.argument)
                && param_names.contains(id.name.as_str())
            {
                return ForwardArg::Param { name: id.name.as_str().to_owned() };
            }
            ForwardArg::NonForward(ctx.snippet(expr.span()))
        }
        _ => ForwardArg::NonForward(ctx.snippet(expr.span())),
    }
}

fn is_parity_pair_candidate(fast: &ExtractedFn, fallback: &ExtractedFn) -> bool {
    let any_reducer = !matches!(fast.reducer, ReducerResult::None) || !matches!(fallback.reducer, ReducerResult::None);
    let both_stream_io = fast.mentions_stream_io && fallback.mentions_stream_io;
    any_reducer || both_stream_io
}

fn evaluate_pair(fast: &ExtractedFn, fallback: &ExtractedFn, edge: &FallbackEdge) -> PairExtraction {
    // 1. Verify forwarded arguments equivalence (both to fallback and to local fast-path runner).
    if let Err(reason) = check_forwarded_args(&fast.params, &fallback.params, edge) {
        return PairExtraction::Unknown { reason };
    }
    if let Some(reason) = &fast.local_args_mismatch {
        return PairExtraction::Unknown { reason: reason.clone() };
    }
    if let Some(reason) = &fallback.child_extra_flags {
        return PairExtraction::Unknown { reason: reason.clone() };
    }

    // 2. Verify returned error result shapes match.
    let return_shape = match (&fast.return_shape, &fallback.return_shape) {
        (Some(a), Some(b)) if a == b => a.clone(),
        (Some(a), Some(b)) => {
            return PairExtraction::Unknown {
                reason: format!("returned result shapes differ between `{}` ({a:?}) and `{}` ({b:?})", fast.name, fallback.name),
            };
        }
        _ => {
            let detail = fast
                .opaque_return_reason
                .as_deref()
                .or(fallback.opaque_return_reason.as_deref())
                .unwrap_or("unable to prove matching error return shape on both paths");
            return PairExtraction::Unknown { reason: detail.to_owned() };
        }
    };

    // 3. Verify both sides extracted into supported StreamReducerIr.
    match (&fallback.reducer, &fast.reducer) {
        (ReducerResult::Parsed(fb_ir), ReducerResult::Parsed(fast_ir)) => {
            PairExtraction::Ready { fallback: Box::new(fb_ir.clone()), fast: Box::new(fast_ir.clone()), return_shape }
        }
        (ReducerResult::Opaque(r), _) => {
            PairExtraction::Unknown { reason: format!("fallback `{}` uses unsupported transform: {r}", fallback.name) }
        }
        (_, ReducerResult::Opaque(r)) => {
            PairExtraction::Unknown { reason: format!("fast path `{}` uses unsupported transform: {r}", fast.name) }
        }
        (ReducerResult::None, _) => {
            PairExtraction::Unknown { reason: format!("fallback `{}` has no extractable stderr stream reducer", fallback.name) }
        }
        (_, ReducerResult::None) => {
            PairExtraction::Unknown { reason: format!("fast path `{}` has no extractable stderr stream reducer", fast.name) }
        }
    }
}

fn check_forwarded_args(fast_params: &[ParamInfo], fb_params: &[ParamInfo], edge: &FallbackEdge) -> Result<(), String> {
    let required_fb = fb_params.iter().take_while(|p| !p.optional && !p.is_rest).count();
    let has_rest = fb_params.iter().any(|p| p.is_rest);
    if edge.args.len() < required_fb {
        return Err(format!(
            "inequivalent forwarded arguments: fallback `{}` requires {} argument(s), call passes {}",
            edge.callee_name,
            required_fb,
            edge.args.len()
        ));
    }
    if !has_rest && edge.args.len() > fb_params.len() {
        return Err(format!(
            "inequivalent forwarded arguments: fallback `{}` accepts {} argument(s), call passes {}",
            edge.callee_name,
            fb_params.len(),
            edge.args.len()
        ));
    }
    for (idx, arg) in edge.args.iter().enumerate() {
        match arg {
            ForwardArg::NonForward(snippet) => {
                return Err(format!(
                    "inequivalent forwarded arguments: argument {} (`{snippet}`) to `{}` is transformed or constant",
                    idx + 1,
                    edge.callee_name
                ));
            }
            ForwardArg::Param { name } => {
                let fast_pos = fast_params.iter().position(|p| p.name.as_deref() == Some(name.as_str()));
                let fb_name = fb_params.get(idx).and_then(|p| p.name.as_deref());
                // Accept when parameter is forwarded in the same position OR matches the callee parameter name explicitly.
                if fast_pos != Some(idx) && fb_name != Some(name.as_str()) {
                    return Err(format!(
                        "inequivalent forwarded arguments: parameter `{name}` is reordered at position {} in call to `{}`",
                        idx + 1,
                        edge.callee_name
                    ));
                }
            }
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Error Return Shape & Expression Collection
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct ErrorReturn<'a> {
    guard_exit_code: Option<(i32, bool)>,
    expr: &'a Expression<'a>,
}

fn extract_error_returns<'a>(
    ctx: &FileCtx<'_, 'a>,
    body: FnBody<'a>,
    fallback_edges: &[FallbackEdge],
) -> (Option<ReturnShape>, Option<String>, Vec<ErrorReturn<'a>>) {
    let fallback_callees: BTreeSet<&str> = fallback_edges.iter().map(|e| e.callee_name.as_str()).collect();
    let mut returns = Vec::new();
    match body {
        FnBody::Block(stmts) => collect_error_returns_in_stmts(stmts, None, &fallback_callees, &mut returns),
        FnBody::Expr(expr) => {
            if let Some((shape, payload)) = classify_return_expr(expr, &fallback_callees) {
                returns.push((shape, ErrorReturn { guard_exit_code: None, expr: payload }));
            }
        }
    }

    if returns.is_empty() {
        return (None, Some(format!("no error return statement found in `{}`", ctx.file_path)), Vec::new());
    }

    // Prefer TaggedObject with `ok: false` (or similar falsy discriminant) if multiple return kinds appear.
    let preferred_shape = returns
        .iter()
        .find_map(|(s, _)| match s {
            ReturnShape::TaggedObject { discriminant: Some((_, v)), .. } if v == "false" || v == "error" || v == "err" => Some(s.clone()),
            _ => None,
        })
        .unwrap_or_else(|| returns[0].0.clone());

    let exprs: Vec<ErrorReturn<'a>> = returns.into_iter().filter(|(s, _)| *s == preferred_shape).map(|(_, er)| er).collect();

    (Some(preferred_shape), None, exprs)
}

fn collect_error_returns_in_stmts<'a>(
    stmts: &'a [Statement<'a>],
    guard: Option<(i32, bool)>,
    fallback_callees: &BTreeSet<&str>,
    out: &mut Vec<(ReturnShape, ErrorReturn<'a>)>,
) {
    for stmt in stmts {
        match stmt {
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument
                    && let Some((shape, payload)) = classify_return_expr(arg, fallback_callees)
                {
                    out.push((shape, ErrorReturn { guard_exit_code: guard, expr: payload }));
                }
            }
            Statement::IfStatement(if_stmt) => {
                let test_guard = parse_exit_code_guard(&if_stmt.test);
                let cons_guard = test_guard.or(guard);
                let alt_guard = test_guard.map(|(c, neg)| (c, !neg)).or(guard);
                collect_error_returns_in_stmts(std::slice::from_ref(&if_stmt.consequent), cons_guard, fallback_callees, out);
                if let Some(alt) = &if_stmt.alternate {
                    collect_error_returns_in_stmts(std::slice::from_ref(alt), alt_guard, fallback_callees, out);
                }
            }
            Statement::SwitchStatement(sw) => {
                let mut seen_cases = Vec::new();
                for case in &sw.cases {
                    let case_guard = case.test.as_ref().and_then(int_literal).map(|c| {
                        seen_cases.push(c);
                        (c, false)
                    });
                    collect_error_returns_in_stmts(&case.consequent, case_guard.or(guard), fallback_callees, out);
                }
            }
            Statement::BlockStatement(b) => collect_error_returns_in_stmts(&b.body, guard, fallback_callees, out),
            Statement::TryStatement(t) => {
                collect_error_returns_in_stmts(&t.block.body, guard, fallback_callees, out);
                if let Some(h) = &t.handler {
                    collect_error_returns_in_stmts(&h.body.body, guard, fallback_callees, out);
                }
            }
            _ => {}
        }
    }
}

fn classify_return_expr<'a>(expr: &'a Expression<'a>, fallback_callees: &BTreeSet<&str>) -> Option<(ReturnShape, &'a Expression<'a>)> {
    let inner = unwrap_await_and_parens(expr);
    // Ignore the delegation return itself (`return fallbackFn(...)`).
    if let Expression::CallExpression(call) = inner
        && let Expression::Identifier(id) = call.callee.get_inner_expression()
        && fallback_callees.contains(id.name.as_str())
    {
        return None;
    }
    match inner {
        Expression::ObjectExpression(obj) => {
            let mut discriminant: Option<(String, String)> = None;
            let mut payload: Option<(String, &'a Expression<'a>)> = None;
            for prop in &obj.properties {
                let ObjectPropertyKind::ObjectProperty(p) = prop else { continue };
                let Some(k) = key_name(&p.key) else { continue };
                if matches!(k, "ok" | "success" | "status" | "kind" | "type") {
                    if let Some(lit) = literal_discriminant(&p.value) {
                        if matches!(lit.as_str(), "true" | "ok" | "success") {
                            return None; // Success return, not an error return.
                        }
                        discriminant = Some((k.to_owned(), lit));
                    }
                } else if matches!(k, "error" | "err" | "message" | "reason" | "failed" | "stderr") {
                    // Skip synthetic JSON parse error returns like `` `${name} printed no JSON` ``.
                    if is_json_parse_error_template(&p.value) {
                        return None;
                    }
                    payload = Some((k.to_owned(), &p.value));
                }
            }
            let (payload_key, payload_expr) = payload?;
            Some((ReturnShape::TaggedObject { discriminant, payload_key }, payload_expr))
        }
        Expression::StringLiteral(_) | Expression::TemplateLiteral(_) => {
            if is_json_parse_error_template(inner) {
                return None;
            }
            Some((ReturnShape::PlainString, inner))
        }
        Expression::Identifier(_)
        | Expression::CallExpression(_)
        | Expression::StaticMemberExpression(_)
        | Expression::ComputedMemberExpression(_)
        | Expression::LogicalExpression(_)
        | Expression::ConditionalExpression(_)
        | Expression::ChainExpression(_) => Some((ReturnShape::PlainString, inner)),
        _ => None,
    }
}

fn literal_discriminant(expr: &Expression<'_>) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::BooleanLiteral(b) => Some(if b.value { "true" } else { "false" }.to_owned()),
        Expression::StringLiteral(s) => s.value.as_str().map(ToOwned::to_owned),
        _ => None,
    }
}

fn is_json_parse_error_template(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::TemplateLiteral(t) => t.quasis.iter().any(|q| q.value.raw.contains("JSON")),
        Expression::StringLiteral(s) => s.value.as_str().is_some_and(|v| v.contains("JSON")),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Stream Accumulation & Line-Selection Reducer Extraction
// ---------------------------------------------------------------------------

struct StreamContext<'a> {
    accum_mode: AccumMode,
    stderr_var: String,
    code_var: Option<String>,
    is_child_process: bool,
    extra_env: BTreeMap<String, &'a Expression<'a>>,
    local_args_mismatch: Option<String>,
    child_extra_flags: Option<String>,
}

fn extract_stream_reducer<'a>(
    ctx: &FileCtx<'_, 'a>,
    body: FnBody<'a>,
    params: &[ParamInfo],
    error_returns: &[ErrorReturn<'a>],
    helpers: &BTreeMap<String, HelperSelector>,
) -> (ReducerResult, Option<String>, Option<String>) {
    let FnBody::Block(stmts) = body else {
        return (ReducerResult::None, None, None);
    };

    let Some(sc) = detect_stream_source(ctx, stmts, params) else {
        return (ReducerResult::None, None, None);
    };

    let mut env = LocalEnv::from_stmts(stmts);
    for (k, v) in sc.extra_env {
        env.bindings.insert(k, v);
    }

    let selector_res = extract_selector_from_returns(ctx, error_returns, &env, &sc.stderr_var, sc.code_var.as_deref(), helpers);

    let accum_mode = if sc.accum_mode == AccumMode::AppendWithNewline && uses_empty_join_on_var(stmts, &sc.stderr_var) {
        AccumMode::AppendRaw
    } else {
        sc.accum_mode
    };

    let reducer = match selector_res {
        Ok(Some(sel)) => ReducerResult::Parsed(StreamReducerIr {
            accum_mode,
            split_mode: sel.split_mode,
            trims_input: sel.trims_input,
            trims_selected_line: sel.trims_selected_line,
            filters_blank_lines: sel.filters_blank_lines,
            exit_rules: sel.exit_rules,
            default_rule: sel.default_rule,
            empty_fallback: sel.empty_fallback,
            is_child_process: sc.is_child_process,
        }),
        Ok(None) => ReducerResult::None,
        Err(reason) => ReducerResult::Opaque(reason),
    };

    (reducer, sc.local_args_mismatch, sc.child_extra_flags)
}

/// Detects either a child-process runner (`execFile`/`spawn`/`execFileSync`/`spawnSync`) OR an
/// in-process CLI / callback runner (`cli([...args], { stdout, stderr: line => ... })`).
fn detect_stream_source<'a>(ctx: &FileCtx<'_, 'a>, stmts: &'a [Statement<'a>], params: &[ParamInfo]) -> Option<StreamContext<'a>> {
    let param_names: BTreeSet<&str> = params.iter().filter_map(|p| p.name.as_deref()).collect();
    let mut found_child: Option<StreamContext<'a>> = None;
    let mut found_callback: Option<StreamContext<'a>> = None;
    let mut opaque_callback: Option<String> = None;

    walk_stmts_for_stream_source(ctx, stmts, &param_names, &mut found_child, &mut found_callback, &mut opaque_callback);

    if let Some(c) = found_child {
        return Some(c);
    }
    if let Some(cb) = found_callback {
        return Some(cb);
    }
    if let Some(reason) = opaque_callback {
        return Some(StreamContext {
            accum_mode: AccumMode::AppendWithNewline,
            stderr_var: "__opaque__".to_owned(),
            code_var: None,
            is_child_process: false,
            extra_env: BTreeMap::new(),
            local_args_mismatch: Some(reason),
            child_extra_flags: None,
        });
    }
    None
}

fn walk_stmts_for_stream_source<'a>(
    ctx: &FileCtx<'_, 'a>,
    stmts: &'a [Statement<'a>],
    param_names: &BTreeSet<&str>,
    found_child: &mut Option<StreamContext<'a>>,
    found_callback: &mut Option<StreamContext<'a>>,
    opaque_callback: &mut Option<String>,
) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    let lhs_name = decl.id.get_binding_identifier().map(|id| id.name.as_str());
                    if let Some(init) = &decl.init {
                        inspect_expr_for_stream_source(ctx, init, lhs_name, param_names, found_child, found_callback, opaque_callback);
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                inspect_expr_for_stream_source(ctx, &es.expression, None, param_names, found_child, found_callback, opaque_callback);
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    inspect_expr_for_stream_source(ctx, arg, None, param_names, found_child, found_callback, opaque_callback);
                }
            }
            Statement::BlockStatement(b) => {
                walk_stmts_for_stream_source(ctx, &b.body, param_names, found_child, found_callback, opaque_callback);
            }
            Statement::IfStatement(i) => {
                walk_stmts_for_stream_source(
                    ctx,
                    std::slice::from_ref(&i.consequent),
                    param_names,
                    found_child,
                    found_callback,
                    opaque_callback,
                );
                if let Some(alt) = &i.alternate {
                    walk_stmts_for_stream_source(ctx, std::slice::from_ref(alt), param_names, found_child, found_callback, opaque_callback);
                }
            }
            Statement::TryStatement(t) => {
                walk_stmts_for_stream_source(ctx, &t.block.body, param_names, found_child, found_callback, opaque_callback);
                if let Some(h) = &t.handler {
                    walk_stmts_for_stream_source(ctx, &h.body.body, param_names, found_child, found_callback, opaque_callback);
                }
            }
            _ => {}
        }
    }
}

fn inspect_expr_for_stream_source<'a>(
    ctx: &FileCtx<'_, 'a>,
    expr: &'a Expression<'a>,
    assigned_name: Option<&str>,
    param_names: &BTreeSet<&str>,
    found_child: &mut Option<StreamContext<'a>>,
    found_callback: &mut Option<StreamContext<'a>>,
    opaque_callback: &mut Option<String>,
) {
    let inner = unwrap_await_and_parens(expr);
    match inner {
        // `const run = await new Promise(resolve => { execFile(..., (error, stdout, stderr) => { ... }) })`
        Expression::NewExpression(ne) if callee_name(&ne.callee) == Some("Promise") => {
            if let Some(arg0) = ne.arguments.first().and_then(Argument::as_expression)
                && let Some((_, FnBody::Block(body))) = extract_fn_expr_parts(arg0)
            {
                let mut inner_child = None;
                let mut inner_cb = None;
                let mut inner_op = None;
                walk_stmts_for_stream_source(ctx, body, param_names, &mut inner_child, &mut inner_cb, &mut inner_op);
                if let Some(mut c) = inner_child {
                    // Bind `resolvePromise({ failed, stdout })` properties onto `<assigned_name>.<prop>`!
                    if let Some(var) = assigned_name {
                        bind_promise_resolve_props(body, var, &mut c.extra_env);
                    }
                    *found_child = Some(c);
                } else if let Some(mut cb) = inner_cb {
                    if let Some(var) = assigned_name {
                        bind_promise_resolve_props(body, var, &mut cb.extra_env);
                    }
                    *found_callback = Some(cb);
                }
            }
        }
        Expression::CallExpression(call) => {
            // Handle `.catch(...)` chained on `await cli([...args], { stderr: ... }).catch(...)`!
            if callee_name(&call.callee) == Some("catch")
                && let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
            {
                inspect_expr_for_stream_source(ctx, &m.object, assigned_name, param_names, found_child, found_callback, opaque_callback);
                return;
            }

            let cname = callee_name(&call.callee);
            if cname.is_some_and(|n| matches!(n, "execFile" | "exec"))
                && let Some(c) = parse_exec_file_call(ctx, call, param_names)
            {
                *found_child = Some(c);
                return;
            }
            if cname.is_some_and(|n| matches!(n, "execFileSync" | "spawnSync")) {
                let child_extra_flags = check_child_argv(ctx, call.arguments.get(1).and_then(Argument::as_expression), param_names);
                let base = assigned_name.unwrap_or("res");
                *found_child = Some(StreamContext {
                    accum_mode: AccumMode::AppendWithNewline,
                    stderr_var: format!("{base}.stderr"),
                    code_var: Some(format!("{base}.status")),
                    is_child_process: true,
                    extra_env: BTreeMap::new(),
                    local_args_mismatch: None,
                    child_extra_flags,
                });
                return;
            }

            // Check in-process CLI / io callback pattern: `cli([...args], { cwd, stdout, stderr: line => ... })`
            if let Some(cb) = parse_io_callback_call(ctx, call, assigned_name, param_names, opaque_callback) {
                *found_callback = Some(cb);
                return;
            }

            // Check `child.stderr.on('data', chunk => { ... })`
            if matches!(cname, Some("on" | "addListener"))
                && let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
                && callee_chain(&m.object).last().copied() == Some("stderr")
                && call.arguments.first().and_then(Argument::as_expression).and_then(string_lit) == Some("data")
                && let Some(cb_expr) = call.arguments.get(1).and_then(Argument::as_expression)
                && let Some((stderr_var, accum_mode)) = parse_stream_write_callback(cb_expr, opaque_callback)
            {
                *found_child = Some(StreamContext {
                    accum_mode,
                    stderr_var,
                    code_var: Some("code".to_owned()),
                    is_child_process: true,
                    extra_env: BTreeMap::new(),
                    local_args_mismatch: None,
                    child_extra_flags: None,
                });
            }
        }
        _ => {}
    }
}

fn parse_exec_file_call<'a>(
    ctx: &FileCtx<'_, 'a>,
    call: &'a CallExpression<'a>,
    param_names: &BTreeSet<&str>,
) -> Option<StreamContext<'a>> {
    let child_extra_flags = check_child_argv(ctx, call.arguments.get(1).and_then(Argument::as_expression), param_names);
    let cb_expr = call.arguments.last()?.as_expression()?;
    let (cb_params, FnBody::Block(cb_stmts)) = extract_fn_expr_parts(cb_expr)? else { return None };
    let error_param = cb_params.first().and_then(|p| p.name.clone());
    let stderr_param = cb_params.get(2).and_then(|p| p.name.clone()).unwrap_or_else(|| "stderr".to_owned());

    let mut extra_env = BTreeMap::new();
    collect_local_bindings_in_stmts(cb_stmts, &mut extra_env);
    bind_promise_resolve_props(cb_stmts, "__resolve__", &mut extra_env);

    let code_var = error_param.map(|e| format!("{e}.code"));
    Some(StreamContext {
        accum_mode: AccumMode::AppendWithNewline,
        stderr_var: stderr_param,
        code_var,
        is_child_process: true,
        extra_env,
        local_args_mismatch: None,
        child_extra_flags,
    })
}

fn check_child_argv(ctx: &FileCtx<'_, '_>, argv_expr: Option<&Expression<'_>>, param_names: &BTreeSet<&str>) -> Option<String> {
    let expr = argv_expr.map(unwrap_expr)?;
    let Expression::ArrayExpression(arr) = expr else { return None };
    // Typical child argv is `[bin, ...args]` or `[...args]`. Flag extra literal flags like `[bin, '--strict', ...args]`.
    let has_spread_param = arr.elements.iter().any(|el| match el {
        oxc_ast::ast::ArrayExpressionElement::SpreadElement(sp) => {
            matches!(unwrap_expr(&sp.argument), Expression::Identifier(id) if param_names.contains(id.name.as_str()))
        }
        _ => false,
    });
    if !has_spread_param {
        return None;
    }
    for (idx, el) in arr.elements.iter().enumerate() {
        if let Some(e) = el.as_expression()
            && let Some(lit) = string_lit(e)
            && (idx > 0 || lit.starts_with('-'))
        {
            return Some(format!(
                "inequivalent forwarded arguments: child process argv injects extra literal `{lit}` (`{}`)",
                ctx.snippet(arr.span)
            ));
        }
    }
    None
}

fn parse_io_callback_call<'a>(
    ctx: &FileCtx<'_, 'a>,
    call: &'a CallExpression<'a>,
    assigned_name: Option<&str>,
    param_names: &BTreeSet<&str>,
    opaque_callback: &mut Option<String>,
) -> Option<StreamContext<'a>> {
    // Look for an object argument containing a `stderr` / `onStderr` callback property.
    for arg in &call.arguments {
        let Some(Expression::ObjectExpression(obj)) = arg.as_expression().map(unwrap_expr) else {
            continue;
        };
        for prop in &obj.properties {
            let ObjectPropertyKind::ObjectProperty(p) = prop else { continue };
            let Some(k) = key_name(&p.key) else { continue };
            if !matches!(k, "stderr" | "onStderr" | "writeStderr" | "err") {
                continue;
            }
            let (stderr_var, accum_mode) = parse_stream_write_callback(&p.value, opaque_callback)?;
            let local_args_mismatch = check_local_cli_args(ctx, call, param_names);
            return Some(StreamContext {
                accum_mode,
                stderr_var,
                code_var: assigned_name.map(ToOwned::to_owned),
                is_child_process: false,
                extra_env: BTreeMap::new(),
                local_args_mismatch,
                child_extra_flags: None,
            });
        }
    }
    None
}

fn check_local_cli_args(ctx: &FileCtx<'_, '_>, call: &CallExpression<'_>, param_names: &BTreeSet<&str>) -> Option<String> {
    let first = call.arguments.first().and_then(Argument::as_expression).map(unwrap_expr)?;
    match first {
        Expression::ArrayExpression(arr) => {
            if arr.elements.len() > 1 {
                let has_param_spread = arr.elements.iter().any(|el| match el {
                    oxc_ast::ast::ArrayExpressionElement::SpreadElement(sp) => {
                        matches!(unwrap_expr(&sp.argument), Expression::Identifier(id) if param_names.contains(id.name.as_str()))
                    }
                    _ => false,
                });
                if has_param_spread {
                    return Some(format!(
                        "inequivalent forwarded arguments: fast path modifies argument array (`{}`)",
                        ctx.snippet(arr.span)
                    ));
                }
            }
        }
        Expression::CallExpression(c) => {
            if let Some(m) = callee_name(&c.callee)
                && matches!(m, "slice" | "concat" | "filter" | "map")
            {
                return Some(format!(
                    "inequivalent forwarded arguments: fast path transforms args via `.{m}()` (`{}`)",
                    ctx.snippet(c.span)
                ));
            }
        }
        _ => {}
    }
    None
}

fn parse_stream_write_callback(expr: &Expression<'_>, opaque_callback: &mut Option<String>) -> Option<(String, AccumMode)> {
    let (params, body) = extract_fn_expr_parts(expr)?;
    let line_param = params.first()?.name.as_deref()?;

    let expr_to_check: Option<&Expression<'_>> = match body {
        FnBody::Expr(e) => Some(e),
        FnBody::Block(stmts) => {
            if stmts.len() != 1 {
                *opaque_callback = Some("stderr callback has multiple statements outside supported accumulation model".to_owned());
                return None;
            }
            match &stmts[0] {
                Statement::ExpressionStatement(es) => Some(&es.expression),
                Statement::ReturnStatement(r) => r.argument.as_ref(),
                _ => {
                    *opaque_callback = Some("stderr callback uses unsupported control flow".to_owned());
                    return None;
                }
            }
        }
    };

    let inner = unwrap_expr(expr_to_check?);
    match inner {
        // `said = line` OR `stderr += line` OR `stderr += `${line}\n`` OR `stderr += line + '\n'`
        Expression::AssignmentExpression(assign) => {
            let target = assign_target_name(&assign.left)?;
            match assign.operator {
                AssignmentOperator::Assign => {
                    if is_ident_named(&assign.right, line_param) {
                        return Some((target, AccumMode::OverwriteLast));
                    }
                    if is_concat_self_plus_line(&assign.right, &target, line_param) {
                        let with_nl = expr_appends_newline(&assign.right, line_param);
                        return Some((target, if with_nl { AccumMode::AppendWithNewline } else { AccumMode::AppendRaw }));
                    }
                    *opaque_callback = Some("stderr callback applies unsupported transform before assignment".to_owned());
                    None
                }
                AssignmentOperator::Addition => {
                    if is_ident_named(&assign.right, line_param) {
                        return Some((target, AccumMode::AppendRaw));
                    }
                    if is_line_plus_newline(&assign.right, line_param) {
                        return Some((target, AccumMode::AppendWithNewline));
                    }
                    if is_ident_tostring_of(&assign.right, line_param) {
                        return Some((target, AccumMode::AppendRaw));
                    }
                    *opaque_callback = Some("stderr callback applies unsupported transform before `+=`".to_owned());
                    None
                }
                _ => {
                    *opaque_callback = Some("stderr callback uses unsupported assignment operator".to_owned());
                    None
                }
            }
        }
        // `chunks.push(line)`
        Expression::CallExpression(call) => {
            if callee_name(&call.callee) == Some("push")
                && let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
                && let Expression::Identifier(arr) = unwrap_expr(&m.object)
                && call.arguments.len() == 1
                && call.arguments[0].as_expression().is_some_and(|e| is_ident_named(e, line_param))
            {
                return Some((arr.name.as_str().to_owned(), AccumMode::AppendWithNewline));
            }
            *opaque_callback = Some("stderr callback invokes unsupported function".to_owned());
            None
        }
        _ => {
            *opaque_callback = Some("stderr callback body is not a recognized accumulator".to_owned());
            None
        }
    }
}

fn is_line_plus_newline(expr: &Expression<'_>, param: &str) -> bool {
    match unwrap_expr(expr) {
        Expression::TemplateLiteral(t) if t.expressions.len() == 1 && t.quasis.len() == 2 => {
            is_ident_named(&t.expressions[0], param)
                && t.quasis[0].value.cooked.as_ref().and_then(|s| s.as_str()) == Some("")
                && t.quasis[1].value.cooked.as_ref().and_then(|s| s.as_str()) == Some("\n")
        }
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
            is_ident_named(&b.left, param) && string_lit(&b.right) == Some("\n")
        }
        _ => false,
    }
}

fn is_ident_tostring_of(expr: &Expression<'_>, param: &str) -> bool {
    if let Expression::CallExpression(call) = unwrap_expr(expr)
        && callee_name(&call.callee) == Some("toString")
        && let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
    {
        return is_ident_named(&m.object, param);
    }
    if let Expression::CallExpression(call) = unwrap_expr(expr)
        && matches!(call.callee.get_inner_expression(), Expression::Identifier(id) if id.name == "String")
        && call.arguments.len() == 1
    {
        return call.arguments[0].as_expression().is_some_and(|e| is_ident_named(e, param));
    }
    false
}

fn is_concat_self_plus_line(expr: &Expression<'_>, target: &str, param: &str) -> bool {
    match unwrap_expr(expr) {
        Expression::TemplateLiteral(t) if t.expressions.len() == 2 => {
            is_ident_named(&t.expressions[0], target) && is_ident_named(&t.expressions[1], param)
        }
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
            (is_ident_named(&b.left, target) && (is_ident_named(&b.right, param) || is_line_plus_newline(&b.right, param)))
                || (matches!(unwrap_expr(&b.left), Expression::BinaryExpression(inner) if inner.operator == BinaryOperator::Addition && is_ident_named(&inner.left, target) && is_ident_named(&inner.right, param))
                    && string_lit(&b.right) == Some("\n"))
        }
        _ => false,
    }
}

fn expr_appends_newline(expr: &Expression<'_>, param: &str) -> bool {
    match unwrap_expr(expr) {
        Expression::TemplateLiteral(t) => t.quasis.last().and_then(|q| q.value.cooked.as_ref().and_then(|s| s.as_str())) == Some("\n"),
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
            string_lit(&b.right) == Some("\n") || is_line_plus_newline(&b.right, param)
        }
        _ => false,
    }
}

fn bind_promise_resolve_props<'a>(stmts: &'a [Statement<'a>], promise_var: &str, env: &mut BTreeMap<String, &'a Expression<'a>>) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => bind_resolve_in_expr(&es.expression, promise_var, env),
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    bind_resolve_in_expr(arg, promise_var, env);
                }
            }
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let Some(init) = &decl.init {
                        bind_resolve_in_expr(init, promise_var, env);
                    }
                }
            }
            Statement::BlockStatement(b) => bind_promise_resolve_props(&b.body, promise_var, env),
            Statement::IfStatement(i) => {
                bind_promise_resolve_props(std::slice::from_ref(&i.consequent), promise_var, env);
                if let Some(alt) = &i.alternate {
                    bind_promise_resolve_props(std::slice::from_ref(alt), promise_var, env);
                }
            }
            _ => {}
        }
    }
}

fn bind_resolve_in_expr<'a>(expr: &'a Expression<'a>, promise_var: &str, env: &mut BTreeMap<String, &'a Expression<'a>>) {
    let inner = unwrap_await_and_parens(expr);
    if let Expression::CallExpression(call) = inner {
        if let Expression::Identifier(id) = call.callee.get_inner_expression()
            && id.name.as_str().to_ascii_lowercase().contains("resolve")
            && let Some(Expression::ObjectExpression(obj)) = call.arguments.first().and_then(Argument::as_expression).map(unwrap_expr)
        {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop
                    && let Some(k) = key_name(&p.key)
                {
                    // Prefer the object literal carrying `failed`/`error` over early `{ stdout }` resolves.
                    if matches!(k, "failed" | "error" | "err" | "message") {
                        env.insert(format!("{promise_var}.{k}"), &p.value);
                    }
                }
            }
        }
        // Recurse into callback arguments like `execFile(..., (err, stdout, stderr) => { resolvePromise({ failed, stdout }) })`.
        for arg in &call.arguments {
            if let Some(e) = arg.as_expression()
                && let Some((_, FnBody::Block(body))) = extract_fn_expr_parts(e)
            {
                bind_promise_resolve_props(body, promise_var, env);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Local Binding Environment & Selector Expression Analyzer
// ---------------------------------------------------------------------------

struct LocalEnv<'a> {
    bindings: BTreeMap<String, &'a Expression<'a>>,
}

impl<'a> LocalEnv<'a> {
    fn from_body(body: FnBody<'a>) -> Self {
        let mut bindings = BTreeMap::new();
        if let FnBody::Block(stmts) = body {
            collect_local_bindings_in_stmts(stmts, &mut bindings);
        }
        Self { bindings }
    }

    fn from_stmts(stmts: &'a [Statement<'a>]) -> Self {
        let mut bindings = BTreeMap::new();
        collect_local_bindings_in_stmts(stmts, &mut bindings);
        Self { bindings }
    }
}

fn collect_local_bindings_in_stmts<'a>(stmts: &'a [Statement<'a>], out: &mut BTreeMap<String, &'a Expression<'a>>) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let Some(id) = decl.id.get_binding_identifier()
                        && let Some(init) = &decl.init
                    {
                        // Do not overwrite with an empty-string initializer if a richer binding exists.
                        if string_lit(init) == Some("") && out.contains_key(id.name.as_str()) {
                            continue;
                        }
                        out.insert(id.name.as_str().to_owned(), init);
                    }
                }
            }
            Statement::BlockStatement(b) => collect_local_bindings_in_stmts(&b.body, out),
            Statement::IfStatement(i) => {
                collect_local_bindings_in_stmts(std::slice::from_ref(&i.consequent), out);
                if let Some(alt) = &i.alternate {
                    collect_local_bindings_in_stmts(std::slice::from_ref(alt), out);
                }
            }
            Statement::TryStatement(t) => {
                collect_local_bindings_in_stmts(&t.block.body, out);
            }
            _ => {}
        }
    }
}

fn analyze_body_selector<'a>(
    ctx: &FileCtx<'_, 'a>,
    body: FnBody<'a>,
    env: &LocalEnv<'a>,
    stderr_var: &str,
    code_var: Option<&str>,
    helpers: &BTreeMap<String, HelperSelector>,
) -> Result<Option<LineSelectorIr>, String> {
    match body {
        FnBody::Expr(expr) => analyze_selector_expr(ctx, expr, env, stderr_var, code_var, helpers, 0),
        FnBody::Block(stmts) => {
            let empty_set = BTreeSet::new();
            let mut returns = Vec::new();
            collect_error_returns_in_stmts(stmts, None, &empty_set, &mut returns);
            let ers: Vec<ErrorReturn<'a>> = returns.into_iter().map(|(_, er)| er).collect();
            extract_selector_from_returns(ctx, &ers, env, stderr_var, code_var, helpers)
        }
    }
}

fn extract_selector_from_returns<'a>(
    ctx: &FileCtx<'_, 'a>,
    returns: &[ErrorReturn<'a>],
    env: &LocalEnv<'a>,
    stderr_var: &str,
    code_var: Option<&str>,
    helpers: &BTreeMap<String, HelperSelector>,
) -> Result<Option<LineSelectorIr>, String> {
    if returns.is_empty() {
        return Ok(None);
    }

    let mut combined: Option<LineSelectorIr> = None;
    for er in returns {
        let Some(sel) = analyze_selector_expr(ctx, er.expr, env, stderr_var, code_var, helpers, 0)? else {
            continue;
        };
        if let Some((code, negated)) = er.guard_exit_code {
            match &mut combined {
                None => {
                    let mut next = sel.clone();
                    if !negated {
                        next.exit_rules.push(ExitRule { exit_code: code, rule: sel.default_rule.clone() });
                    }
                    combined = Some(next);
                }
                Some(acc) => {
                    if !negated {
                        if !acc.exit_rules.iter().any(|r| r.exit_code == code) {
                            acc.exit_rules.push(ExitRule { exit_code: code, rule: sel.default_rule });
                        }
                    } else {
                        acc.default_rule = sel.default_rule;
                    }
                    if acc.empty_fallback.is_none() {
                        acc.empty_fallback = sel.empty_fallback;
                    }
                }
            }
        } else {
            let sel_is_const_only = matches!(sel.default_rule, LineRule::ConstantFallback(_)) && sel.exit_rules.is_empty();
            match &mut combined {
                None => combined = Some(sel),
                Some(acc) => {
                    let acc_is_const_only = matches!(acc.default_rule, LineRule::ConstantFallback(_)) && acc.exit_rules.is_empty();
                    if sel_is_const_only && !acc_is_const_only {
                        continue;
                    }
                    if acc_is_const_only && !sel_is_const_only {
                        *acc = sel;
                        continue;
                    }
                    acc.default_rule = sel.default_rule;
                    for r in sel.exit_rules {
                        if !acc.exit_rules.iter().any(|x| x.exit_code == r.exit_code) {
                            acc.exit_rules.push(r);
                        }
                    }
                    if acc.empty_fallback.is_none() {
                        acc.empty_fallback = sel.empty_fallback;
                    }
                }
            }
        }
    }

    if let Some(sel) = &mut combined {
        sel.exit_rules.sort_by_key(|r| r.exit_code);
    }
    Ok(combined)
}

#[derive(Debug, Clone)]
struct LinesOrigin {
    split_mode: SplitMode,
    trims_input: bool,
    trims_lines: bool,
    filters_blank: bool,
}

fn analyze_selector_expr<'a>(
    ctx: &FileCtx<'_, 'a>,
    expr: &'a Expression<'a>,
    env: &LocalEnv<'a>,
    stderr_var: &str,
    code_var: Option<&str>,
    helpers: &BTreeMap<String, HelperSelector>,
    depth: u8,
) -> Result<Option<LineSelectorIr>, String> {
    if depth > 24 {
        return Err("selector expression exceeded recursion depth".to_owned());
    }
    let inner = unwrap_expr(expr);

    // Unwrap optional chaining wrapper (`(... )?.trim()`).
    if let Expression::ChainExpression(chain) = inner {
        return analyze_chain_selector(ctx, &chain.expression, env, stderr_var, code_var, helpers, depth + 1);
    }

    // `expr || fallback` or `expr ?? fallback`
    if let Expression::LogicalExpression(log) = inner
        && matches!(log.operator, oxc_ast::ast::LogicalOperator::Or | oxc_ast::ast::LogicalOperator::Coalesce)
    {
        let fallback_text = ctx.snippet(log.right.span());
        if let Some(mut sel) = analyze_selector_expr(ctx, &log.left, env, stderr_var, code_var, helpers, depth + 1)? {
            if sel.empty_fallback.is_none() {
                sel.empty_fallback = Some(fallback_text);
            }
            return Ok(Some(sel));
        }
        return Ok(None);
    }

    // Conditional expression: either exit-code branch (`code === 2 ? first : last`) or outer infra guard (`error.killed ? ... : said || ...`).
    if let Expression::ConditionalExpression(cond) = inner {
        if let Some((code, negated)) = parse_exit_code_guard(&cond.test) {
            let (code_branch, default_branch) =
                if negated { (&cond.alternate, &cond.consequent) } else { (&cond.consequent, &cond.alternate) };
            let c_sel = analyze_selector_expr(ctx, code_branch, env, stderr_var, code_var, helpers, depth + 1)?;
            let d_sel = analyze_selector_expr(ctx, default_branch, env, stderr_var, code_var, helpers, depth + 1)?;
            if let (Some(c_sel), Some(mut d_sel)) = (c_sel, d_sel) {
                d_sel.exit_rules.push(ExitRule { exit_code: code, rule: c_sel.default_rule });
                d_sel.trims_selected_line |= c_sel.trims_selected_line;
                d_sel.filters_blank_lines |= c_sel.filters_blank_lines;
                if c_sel.split_mode == SplitMode::CrLf {
                    d_sel.split_mode = SplitMode::CrLf;
                }
                if d_sel.empty_fallback.is_none() {
                    d_sel.empty_fallback = c_sel.empty_fallback;
                }
                return Ok(Some(d_sel));
            }
        }
        // Infrastructure guard (`error.killed`, `ERR_CHILD_PROCESS_STDIO_MAXBUFFER`, `error.signal`): descend into alternate.
        if is_infra_error_guard(ctx, &cond.test) {
            return analyze_selector_expr(ctx, &cond.alternate, env, stderr_var, code_var, helpers, depth + 1);
        }
        // Emptiness guard (`stderr.trim() ? ... : fallback` or `lines.length ? ... : fallback`).
        if (expr_mentions_ident(&cond.test, stderr_var) || expr_mentions_lines_check(&cond.test))
            && let Some(mut sel) = analyze_selector_expr(ctx, &cond.consequent, env, stderr_var, code_var, helpers, depth + 1)?
        {
            if sel.empty_fallback.is_none() {
                sel.empty_fallback = Some(ctx.snippet(cond.alternate.span()));
            }
            return Ok(Some(sel));
        }
        return Err(format!("unsupported conditional transform `{}`", ctx.snippet(cond.span)));
    }

    // Resolve local variables or `run.failed` bindings.
    if let Some(key) = expr_path_key(inner) {
        if key == stderr_var {
            return Ok(Some(LineSelectorIr {
                split_mode: SplitMode::Lf,
                trims_input: false,
                trims_selected_line: false,
                filters_blank_lines: false,
                exit_rules: Vec::new(),
                default_rule: LineRule::FullTrimmed,
                empty_fallback: None,
            }));
        }
        if let Some(bound) = env.bindings.get(&key) {
            return analyze_selector_expr(ctx, bound, env, stderr_var, code_var, helpers, depth + 1);
        }
    }

    // Call expression: helper call (`failureLine(stderr, code)`), `.trim()`, `.at(...)`, `.find(...)`, `.pop()`, or opaque!
    if let Expression::CallExpression(call) = inner {
        return analyze_call_selector(ctx, call, env, stderr_var, code_var, helpers, depth + 1);
    }

    // Indexed access: `lines[0]` or `lines[lines.length - 1]`.
    if let Expression::ComputedMemberExpression(comp) = inner {
        if let Some(origin) = resolve_lines_origin(&comp.object, env, stderr_var, depth + 1)? {
            if int_literal(&comp.expression) == Some(0) {
                return Ok(Some(selector_from_origin(origin, LineRule::FirstNonBlankLine)));
            }
            if is_last_index_expr(&comp.expression) {
                return Ok(Some(selector_from_origin(origin, LineRule::LastNonBlankLine)));
            }
            return Err(format!("unsupported array index `{}`", ctx.snippet(comp.span)));
        }
        return Err(format!("unsupported computed access `{}`", ctx.snippet(comp.span)));
    }

    // Constant string/template fallback (does not reference stderr).
    if matches!(inner, Expression::StringLiteral(_) | Expression::TemplateLiteral(_)) && !expr_mentions_ident(inner, stderr_var) {
        return Ok(Some(LineSelectorIr {
            split_mode: SplitMode::Lf,
            trims_input: false,
            trims_selected_line: false,
            filters_blank_lines: false,
            exit_rules: Vec::new(),
            default_rule: LineRule::ConstantFallback(ctx.snippet(inner.span())),
            empty_fallback: None,
        }));
    }

    if expr_mentions_ident(inner, stderr_var) {
        return Err(format!("unsupported stderr expression `{}`", ctx.snippet(inner.span())));
    }
    Ok(None)
}

fn analyze_chain_selector<'a>(
    ctx: &FileCtx<'_, 'a>,
    elem: &'a ChainElement<'a>,
    env: &LocalEnv<'a>,
    stderr_var: &str,
    code_var: Option<&str>,
    helpers: &BTreeMap<String, HelperSelector>,
    depth: u8,
) -> Result<Option<LineSelectorIr>, String> {
    match elem {
        ChainElement::CallExpression(call) => analyze_call_selector(ctx, call, env, stderr_var, code_var, helpers, depth + 1),
        ChainElement::ComputedMemberExpression(comp) => {
            if let Some(origin) = resolve_lines_origin(&comp.object, env, stderr_var, depth + 1)? {
                if int_literal(&comp.expression) == Some(0) {
                    return Ok(Some(selector_from_origin(origin, LineRule::FirstNonBlankLine)));
                }
                if is_last_index_expr(&comp.expression) {
                    return Ok(Some(selector_from_origin(origin, LineRule::LastNonBlankLine)));
                }
            }
            Err(format!("unsupported chained index `{}`", ctx.snippet(comp.span)))
        }
        _ => Ok(None),
    }
}

fn analyze_call_selector<'a>(
    ctx: &FileCtx<'_, 'a>,
    call: &'a CallExpression<'a>,
    env: &LocalEnv<'a>,
    stderr_var: &str,
    code_var: Option<&str>,
    helpers: &BTreeMap<String, HelperSelector>,
    depth: u8,
) -> Result<Option<LineSelectorIr>, String> {
    // 1. Direct helper function call, e.g. `failureLine(stderr, code)` or `selectErrorLine(stderr, code)`.
    if let Expression::Identifier(id) = call.callee.get_inner_expression() {
        if let Some(helper) = helpers.get(id.name.as_str()) {
            let stderr_arg_ok = call
                .arguments
                .get(helper.stderr_param_idx)
                .and_then(Argument::as_expression)
                .is_some_and(|e| expr_resolves_to_stderr(e, env, stderr_var, 0));
            if stderr_arg_ok {
                return Ok(Some(helper.selector.clone()));
            }
        }
        // Any other function call taking stderr is opaque!
        let passes_stderr = call
            .arguments
            .iter()
            .filter_map(Argument::as_expression)
            .any(|e| expr_resolves_to_stderr(e, env, stderr_var, 0) || expr_mentions_ident(e, stderr_var));
        if passes_stderr {
            return Err(format!("opaque helper call `{}`", ctx.snippet(call.span)));
        }
        return Ok(None);
    }

    // 2. Method calls on expressions (`?.trim()`, `.at(-1)`, `.find(...)`, `.pop()`, etc.).
    let Expression::StaticMemberExpression(member) = call.callee.get_inner_expression() else {
        return Err(format!("unsupported call `{}`", ctx.snippet(call.span)));
    };
    let prop = member.property.name.as_str();
    match prop {
        "trim" | "trimEnd" | "trimStart" => {
            if expr_resolves_to_stderr(&member.object, env, stderr_var, 0) {
                return Ok(Some(LineSelectorIr {
                    split_mode: SplitMode::Lf,
                    trims_input: true,
                    trims_selected_line: true,
                    filters_blank_lines: false,
                    exit_rules: Vec::new(),
                    default_rule: LineRule::FullTrimmed,
                    empty_fallback: None,
                }));
            }
            if let Some(mut inner_sel) = analyze_selector_expr(ctx, &member.object, env, stderr_var, code_var, helpers, depth + 1)? {
                inner_sel.trims_selected_line = true;
                return Ok(Some(inner_sel));
            }
            Ok(None)
        }
        "at" => {
            let Some(origin) = resolve_lines_origin(&member.object, env, stderr_var, depth + 1)? else {
                return Err(format!("unsupported `.at()` receiver `{}`", ctx.snippet(call.span)));
            };
            match call.arguments.first().and_then(Argument::as_expression).and_then(int_literal) {
                Some(0) => Ok(Some(selector_from_origin(origin, LineRule::FirstNonBlankLine))),
                Some(-1) => Ok(Some(selector_from_origin(origin, LineRule::LastNonBlankLine))),
                _ => Err(format!("unsupported `.at(...)` index in `{}`", ctx.snippet(call.span))),
            }
        }
        "pop" => {
            let Some(origin) = resolve_lines_origin(&member.object, env, stderr_var, depth + 1)? else {
                return Err(format!("unsupported `.pop()` receiver `{}`", ctx.snippet(call.span)));
            };
            Ok(Some(selector_from_origin(origin, LineRule::LastNonBlankLine)))
        }
        "shift" => {
            let Some(origin) = resolve_lines_origin(&member.object, env, stderr_var, depth + 1)? else {
                return Err(format!("unsupported `.shift()` receiver `{}`", ctx.snippet(call.span)));
            };
            Ok(Some(selector_from_origin(origin, LineRule::FirstNonBlankLine)))
        }
        "find" | "findLast" => {
            let Some(mut origin) = resolve_lines_origin(&member.object, env, stderr_var, depth + 1)? else {
                return Err(format!("unsupported `.{prop}()` receiver `{}`", ctx.snippet(call.span)));
            };
            let pred = call.arguments.first().and_then(Argument::as_expression);
            if !pred.is_some_and(is_nonblank_predicate) {
                return Err(format!("unsupported `.{prop}()` predicate in `{}`", ctx.snippet(call.span)));
            }
            origin.filters_blank = true;
            let rule = if prop == "findLast" { LineRule::LastNonBlankLine } else { LineRule::FirstNonBlankLine };
            Ok(Some(selector_from_origin(origin, rule)))
        }
        _ => {
            if expr_mentions_ident(&member.object, stderr_var)
                || expr_resolves_to_stderr(&member.object, env, stderr_var, 0)
                || resolve_lines_origin(&member.object, env, stderr_var, depth + 1)?.is_some()
            {
                return Err(format!("unsupported string/array transform `.{prop}()` in `{}`", ctx.snippet(call.span)));
            }
            Ok(None)
        }
    }
}

fn selector_from_origin(origin: LinesOrigin, rule: LineRule) -> LineSelectorIr {
    LineSelectorIr {
        split_mode: origin.split_mode,
        trims_input: origin.trims_input,
        trims_selected_line: origin.trims_lines,
        filters_blank_lines: origin.filters_blank,
        exit_rules: Vec::new(),
        default_rule: rule,
        empty_fallback: None,
    }
}

fn resolve_lines_origin<'a>(
    expr: &'a Expression<'a>,
    env: &LocalEnv<'a>,
    stderr_var: &str,
    depth: u8,
) -> Result<Option<LinesOrigin>, String> {
    if depth > 24 {
        return Ok(None);
    }
    let inner = unwrap_expr(expr);
    if let Expression::ChainExpression(c) = inner {
        if let ChainElement::CallExpression(call) = &c.expression {
            return resolve_lines_origin_call(call, env, stderr_var, depth + 1);
        }
        return Ok(None);
    }
    if let Some(key) = expr_path_key(inner) {
        if let Some(bound) = env.bindings.get(&key) {
            return resolve_lines_origin(bound, env, stderr_var, depth + 1);
        }
        return Ok(None);
    }
    if let Expression::CallExpression(call) = inner {
        return resolve_lines_origin_call(call, env, stderr_var, depth + 1);
    }
    Ok(None)
}

fn resolve_lines_origin_call<'a>(
    call: &'a CallExpression<'a>,
    env: &LocalEnv<'a>,
    stderr_var: &str,
    depth: u8,
) -> Result<Option<LinesOrigin>, String> {
    let Expression::StaticMemberExpression(member) = call.callee.get_inner_expression() else {
        return Ok(None);
    };
    let prop = member.property.name.as_str();
    match prop {
        "split" => {
            let Some(sep) = call.arguments.first().and_then(Argument::as_expression) else {
                return Err("`.split()` without separator is unsupported".to_owned());
            };
            let split_mode = match parse_newline_separator(sep) {
                Some(m) => m,
                None => return Err("`.split()` uses a non-newline separator".to_owned()),
            };
            let (trims_input, crlf_replaced) = analyze_stderr_pre_split(&member.object, env, stderr_var, 0)?;
            let effective_split = if crlf_replaced { SplitMode::CrLf } else { split_mode };
            Ok(Some(LinesOrigin { split_mode: effective_split, trims_input, trims_lines: false, filters_blank: false }))
        }
        "filter" => {
            let Some(mut origin) = resolve_lines_origin(&member.object, env, stderr_var, depth + 1)? else {
                return Ok(None);
            };
            let pred = call.arguments.first().and_then(Argument::as_expression);
            if !pred.is_some_and(is_nonblank_predicate) {
                return Err("`.filter()` uses an opaque predicate".to_owned());
            }
            origin.filters_blank = true;
            Ok(Some(origin))
        }
        "map" => {
            let Some(mut origin) = resolve_lines_origin(&member.object, env, stderr_var, depth + 1)? else {
                return Ok(None);
            };
            let mapper = call.arguments.first().and_then(Argument::as_expression);
            if !mapper.is_some_and(is_trim_mapper) {
                return Err("`.map()` uses an opaque transform".to_owned());
            }
            origin.trims_lines = true;
            Ok(Some(origin))
        }
        _ => Ok(None),
    }
}

/// Checks `<stderr>`, `<stderr>.trim()`, `<chunks>.join('\n')`, `<stderr>.replace(/\r\n/g, '\n')`.
/// Returns `(trims_input, crlf_normalized)`.
fn analyze_stderr_pre_split(expr: &Expression<'_>, env: &LocalEnv<'_>, stderr_var: &str, depth: u8) -> Result<(bool, bool), String> {
    if depth > 12 {
        return Err("stderr pre-split chain exceeded depth".to_owned());
    }
    let inner = unwrap_expr(expr);
    if let Some(key) = expr_path_key(inner) {
        if key == stderr_var {
            return Ok((false, false));
        }
        if let Some(bound) = env.bindings.get(&key) {
            return analyze_stderr_pre_split(bound, env, stderr_var, depth + 1);
        }
    }
    if let Expression::CallExpression(call) = inner
        && let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
    {
        match m.property.name.as_str() {
            "trim" | "trimEnd" | "trimStart" => {
                let (_, crlf) = analyze_stderr_pre_split(&m.object, env, stderr_var, depth + 1)?;
                return Ok((true, crlf));
            }
            "join" => {
                let (_, crlf) = analyze_stderr_pre_split(&m.object, env, stderr_var, depth + 1)?;
                return Ok((false, crlf));
            }
            "replace" | "replaceAll" => {
                let is_crlf_norm = call.arguments.first().and_then(Argument::as_expression).is_some_and(is_crlf_pattern)
                    && call.arguments.get(1).and_then(Argument::as_expression).and_then(string_lit) == Some("\n");
                if !is_crlf_norm {
                    return Err("unsupported `.replace()` transform on stderr".to_owned());
                }
                let (trimmed, _) = analyze_stderr_pre_split(&m.object, env, stderr_var, depth + 1)?;
                return Ok((trimmed, true));
            }
            other => {
                return Err(format!("unsupported `.{other}()` transform before `.split()`"));
            }
        }
    }
    Err("expression before `.split()` does not trace to stderr".to_owned())
}

fn expr_resolves_to_stderr(expr: &Expression<'_>, env: &LocalEnv<'_>, stderr_var: &str, depth: u8) -> bool {
    if depth > 6 {
        return false;
    }
    let inner = unwrap_expr(expr);
    if let Some(key) = expr_path_key(inner) {
        if key == stderr_var {
            return true;
        }
        if let Some(bound) = env.bindings.get(&key) {
            return expr_resolves_to_stderr(bound, env, stderr_var, depth + 1);
        }
    }
    if let Expression::CallExpression(call) = inner
        && let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
        && m.property.name.as_str() == "join"
    {
        return expr_resolves_to_stderr(&m.object, env, stderr_var, depth + 1);
    }
    false
}

fn parse_newline_separator(expr: &Expression<'_>) -> Option<SplitMode> {
    match unwrap_expr(expr) {
        Expression::StringLiteral(s) => match s.value.as_str() {
            Some("\n") => Some(SplitMode::Lf),
            Some("\r\n") => Some(SplitMode::CrLf),
            _ => None,
        },
        Expression::RegExpLiteral(r) => {
            let pat = r.regex.pattern.text.as_str();
            if pat == "\\n" {
                Some(SplitMode::Lf)
            } else if matches!(pat, "\\r?\\n" | "\\r\\n|\\n" | "\\n|\\r\\n" | "(?:\\r?\\n)" | "[\\r\\n]+") {
                Some(SplitMode::CrLf)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn is_crlf_pattern(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::StringLiteral(s) => s.value.as_str() == Some("\r\n"),
        Expression::RegExpLiteral(r) => matches!(r.regex.pattern.text.as_str(), "\\r\\n" | "\\r?\\n"),
        _ => false,
    }
}

fn is_nonblank_predicate(expr: &Expression<'_>) -> bool {
    let inner = unwrap_expr(expr);
    if matches!(inner, Expression::Identifier(id) if id.name == "Boolean") {
        return true;
    }
    let Some((params, body)) = extract_fn_expr_parts(inner) else { return false };
    let Some(p) = params.first().and_then(|p| p.name.as_deref()) else { return false };
    let body_expr = match body {
        FnBody::Expr(e) => e,
        FnBody::Block(stmts) => match stmts {
            [Statement::ReturnStatement(r)] => match &r.argument {
                Some(e) => e,
                None => return false,
            },
            _ => return false,
        },
    };
    is_trimmed_truthy_check(body_expr, p)
}

fn is_trimmed_truthy_check(expr: &Expression<'_>, param: &str) -> bool {
    let inner = unwrap_expr(expr);
    if is_trim_call_on(inner, param) || is_ident_named(inner, param) {
        return true;
    }
    match inner {
        Expression::StaticMemberExpression(m) if m.property.name == "length" => {
            is_trim_call_on(&m.object, param) || is_ident_named(&m.object, param)
        }
        Expression::BinaryExpression(b) => match b.operator {
            BinaryOperator::GreaterThan | BinaryOperator::StrictInequality | BinaryOperator::Inequality => {
                is_trimmed_truthy_check(&b.left, param) && (int_literal(&b.right) == Some(0) || string_lit(&b.right) == Some(""))
            }
            _ => false,
        },
        _ => false,
    }
}

fn is_trim_mapper(expr: &Expression<'_>) -> bool {
    let Some((params, body)) = extract_fn_expr_parts(unwrap_expr(expr)) else { return false };
    let Some(p) = params.first().and_then(|p| p.name.as_deref()) else { return false };
    let body_expr = match body {
        FnBody::Expr(e) => e,
        FnBody::Block([Statement::ReturnStatement(r)]) => match &r.argument {
            Some(e) => e,
            None => return false,
        },
        _ => return false,
    };
    is_trim_call_on(body_expr, p)
}

fn is_trim_call_on(expr: &Expression<'_>, param: &str) -> bool {
    if let Expression::CallExpression(call) = unwrap_expr(expr)
        && let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
        && matches!(m.property.name.as_str(), "trim" | "trimEnd" | "trimStart")
    {
        return is_ident_named(&m.object, param);
    }
    false
}

fn parse_exit_code_guard(expr: &Expression<'_>) -> Option<(i32, bool)> {
    let Expression::BinaryExpression(b) = unwrap_expr(expr) else { return None };
    let negated = match b.operator {
        BinaryOperator::StrictEquality | BinaryOperator::Equality => false,
        BinaryOperator::StrictInequality | BinaryOperator::Inequality => true,
        _ => return None,
    };
    if let Some(n) = int_literal(&b.right)
        && is_exit_code_expr(&b.left)
        && n != 0
    {
        return Some((n, negated));
    }
    if let Some(n) = int_literal(&b.left)
        && is_exit_code_expr(&b.right)
        && n != 0
    {
        return Some((n, negated));
    }
    None
}

fn is_exit_code_expr(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => matches!(id.name.as_str(), "code" | "exitCode" | "status" | "exit"),
        Expression::StaticMemberExpression(m) => matches!(m.property.name.as_str(), "code" | "exitCode" | "status"),
        _ => false,
    }
}

fn is_infra_error_guard(ctx: &FileCtx<'_, '_>, expr: &Expression<'_>) -> bool {
    let s = ctx.snippet(expr.span());
    s.contains("killed") || s.contains("MAXBUFFER") || s.contains("signal") || s.contains("timedOut") || s.contains("timeout")
}

fn is_last_index_expr(expr: &Expression<'_>) -> bool {
    if let Expression::BinaryExpression(b) = unwrap_expr(expr)
        && b.operator == BinaryOperator::Subtraction
        && int_literal(&b.right) == Some(1)
        && let Expression::StaticMemberExpression(m) = unwrap_expr(&b.left)
    {
        return m.property.name == "length";
    }
    false
}

fn expr_mentions_lines_check(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(m) => m.property.name == "length",
        Expression::BinaryExpression(b) => expr_mentions_lines_check(&b.left) || expr_mentions_lines_check(&b.right),
        _ => false,
    }
}

fn expr_mentions_ident(expr: &Expression<'_>, name: &str) -> bool {
    let target = name.split('.').next().unwrap_or(name);
    match unwrap_expr(expr) {
        Expression::Identifier(id) => id.name == target,
        Expression::StaticMemberExpression(m) => expr_mentions_ident(&m.object, target),
        Expression::ComputedMemberExpression(m) => expr_mentions_ident(&m.object, target) || expr_mentions_ident(&m.expression, target),
        Expression::CallExpression(c) => {
            expr_mentions_ident(&c.callee, target)
                || c.arguments.iter().filter_map(Argument::as_expression).any(|e| expr_mentions_ident(e, target))
        }
        Expression::BinaryExpression(b) => expr_mentions_ident(&b.left, target) || expr_mentions_ident(&b.right, target),
        Expression::LogicalExpression(l) => expr_mentions_ident(&l.left, target) || expr_mentions_ident(&l.right, target),
        Expression::ConditionalExpression(c) => {
            expr_mentions_ident(&c.test, target) || expr_mentions_ident(&c.consequent, target) || expr_mentions_ident(&c.alternate, target)
        }
        Expression::ChainExpression(c) => match &c.expression {
            ChainElement::CallExpression(call) => {
                expr_mentions_ident(&call.callee, target)
                    || call.arguments.iter().filter_map(Argument::as_expression).any(|e| expr_mentions_ident(e, target))
            }
            ChainElement::StaticMemberExpression(m) => expr_mentions_ident(&m.object, target),
            ChainElement::ComputedMemberExpression(m) => {
                expr_mentions_ident(&m.object, target) || expr_mentions_ident(&m.expression, target)
            }
            _ => false,
        },
        Expression::TemplateLiteral(t) => t.expressions.iter().any(|e| expr_mentions_ident(e, target)),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// AST Micro-Helpers
// ---------------------------------------------------------------------------

fn extract_fn_expr_parts<'a>(expr: &'a Expression<'a>) -> Option<(Vec<ParamInfo>, FnBody<'a>)> {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(a) => {
            let body = match &a.body {
                ArrowFunctionBody::FunctionBody(b) => FnBody::Block(b.statements.as_slice()),
                other => FnBody::Expr(other.as_expression()?),
            };
            Some((extract_params(&a.params), body))
        }
        Expression::FunctionExpression(f) => extract_function_parts(f),
        _ => None,
    }
}

fn extract_function_parts<'a>(f: &'a Function<'a>) -> Option<(Vec<ParamInfo>, FnBody<'a>)> {
    Some((extract_params(&f.params), FnBody::Block(f.body.as_ref()?.statements.as_slice())))
}

fn unwrap_expr<'a>(expr: &'a Expression<'a>) -> &'a Expression<'a> {
    let mut cur = expr.get_inner_expression();
    loop {
        match cur {
            Expression::ParenthesizedExpression(p) => cur = p.expression.get_inner_expression(),
            Expression::TSAsExpression(a) => cur = a.expression.get_inner_expression(),
            Expression::TSSatisfiesExpression(s) => cur = s.expression.get_inner_expression(),
            Expression::TSNonNullExpression(n) => cur = n.expression.get_inner_expression(),
            Expression::TSTypeAssertion(t) => cur = t.expression.get_inner_expression(),
            _ => return cur,
        }
    }
}

fn unwrap_await_and_parens<'a>(expr: &'a Expression<'a>) -> &'a Expression<'a> {
    let inner = unwrap_expr(expr);
    if let Expression::AwaitExpression(a) = inner { unwrap_expr(&a.argument) } else { inner }
}

fn assign_target_name(target: &AssignmentTarget<'_>) -> Option<String> {
    match target {
        AssignmentTarget::AssignmentTargetIdentifier(id) => Some(id.name.as_str().to_owned()),
        _ => None,
    }
}

fn expr_path_key(expr: &Expression<'_>) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => Some(id.name.as_str().to_owned()),
        Expression::StaticMemberExpression(m) => {
            let obj = expr_path_key(&m.object)?;
            Some(format!("{obj}.{}", m.property.name.as_str()))
        }
        _ => None,
    }
}

fn is_ident_named(expr: &Expression<'_>, name: &str) -> bool {
    matches!(unwrap_expr(expr), Expression::Identifier(id) if id.name == name)
}

fn string_lit<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match unwrap_expr(expr) {
        Expression::StringLiteral(s) => s.value.as_str(),
        Expression::TemplateLiteral(t) if t.expressions.is_empty() => t.quasis.first()?.value.cooked.as_ref().and_then(|s| s.as_str()),
        _ => None,
    }
}

fn int_literal(expr: &Expression<'_>) -> Option<i32> {
    match unwrap_expr(expr) {
        Expression::NumericLiteral(n) if n.value.fract() == 0.0 => Some(n.value as i32),
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation => int_literal(&u.argument).map(|v| -v),
        _ => None,
    }
}

fn uses_empty_join_on_var(stmts: &[Statement<'_>], var: &str) -> bool {
    fn expr_has_empty_join(expr: &Expression<'_>, var: &str) -> bool {
        match unwrap_expr(expr) {
            Expression::CallExpression(call) => {
                if callee_name(&call.callee) == Some("join")
                    && let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
                    && is_ident_named(&m.object, var)
                    && call.arguments.first().and_then(Argument::as_expression).and_then(string_lit) == Some("")
                {
                    return true;
                }
                expr_has_empty_join(&call.callee, var)
                    || call.arguments.iter().filter_map(Argument::as_expression).any(|e| expr_has_empty_join(e, var))
            }
            Expression::StaticMemberExpression(m) => expr_has_empty_join(&m.object, var),
            Expression::LogicalExpression(l) => expr_has_empty_join(&l.left, var) || expr_has_empty_join(&l.right, var),
            Expression::ConditionalExpression(c) => {
                expr_has_empty_join(&c.test, var) || expr_has_empty_join(&c.consequent, var) || expr_has_empty_join(&c.alternate, var)
            }
            Expression::ObjectExpression(o) => o.properties.iter().any(|p| match p {
                ObjectPropertyKind::ObjectProperty(prop) => expr_has_empty_join(&prop.value, var),
                _ => false,
            }),
            _ => false,
        }
    }
    stmts.iter().any(|stmt| match stmt {
        Statement::VariableDeclaration(vd) => vd.declarations.iter().any(|d| d.init.as_ref().is_some_and(|e| expr_has_empty_join(e, var))),
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(|e| expr_has_empty_join(e, var)),
        Statement::ExpressionStatement(e) => expr_has_empty_join(&e.expression, var),
        Statement::BlockStatement(b) => uses_empty_join_on_var(&b.body, var),
        Statement::IfStatement(i) => {
            uses_empty_join_on_var(std::slice::from_ref(&i.consequent), var)
                || i.alternate.as_ref().is_some_and(|a| uses_empty_join_on_var(std::slice::from_ref(a), var))
        }
        _ => false,
    })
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
