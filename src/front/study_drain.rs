//! Front-end Oxc AST extractor for `--study drain`: extracts Node/Web streaming write loops
//! (`while`, `for await`, `for`, `do`) that pull chunks from a reader/iterable and call
//! `<sink>.write(chunk)`, resolves sink aliases, traces local and cross-file helper functions
//! (up to 8 frames) including error/close race monitors, and lowers each loop into a parser-free
//! control-flow graph (`DrainLoopIr`) for `src/study/drain.rs`.

use crate::front::local::LineIndex;
use crate::model::{FileKind, Program};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentTarget, BinaryOperator, BindingPattern, Class, ClassElement, Declaration,
    ExportDefaultDeclarationKind, Expression, FormalParameters, FunctionBody, ImportDeclarationSpecifier, LogicalOperator,
    ObjectPropertyKind, PropertyKey, Statement, TSType, UnaryOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_STATES: usize = 4_096;
pub const MAX_SINKS: usize = 4;
pub const MAX_HELPER_FRAMES: usize = 8;

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];

const STREAM_TYPE_NAMES: &[&str] = &[
    "Writable",
    "ServerResponse",
    "Http2ServerResponse",
    "WriteStream",
    "Duplex",
    "Transform",
    "PassThrough",
    "Socket",
    "TLSSocket",
    "WritableStream",
    "Stream",
];

const STREAM_LIFECYCLE_METHODS: &[&str] =
    &["end", "destroy", "writeHead", "once", "on", "off", "addListener", "removeListener", "cork", "uncork", "flush"];

const STREAM_LIFECYCLE_PROPS: &[&str] =
    &["writableEnded", "destroyed", "writableNeedDrain", "writableFinished", "writableHighWaterMark", "writableLength"];

const NON_STREAM_RECEIVERS: &[&str] =
    &["document", "window", "clipboard", "Buffer", "fs", "Deno", "console", "localStorage", "sessionStorage", "Reflect", "Atomics"];

// ---------------------------------------------------------------------------
// Public Parser-Free IR
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DrainSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SourceKind {
    ReadableStreamReader,
    AsyncIterable,
    SyncIterable,
    PullLoop,
}

impl SourceKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::ReadableStreamReader => "ReadableStream reader",
            Self::AsyncIterable => "async iterable",
            Self::SyncIterable => "iterable",
            Self::PullLoop => "pull loop",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SourceBound {
    Unbounded,
    StaticBounded(usize),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SinkIr {
    pub name: String,
    pub evidence: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DrainWaitKind {
    /// Awaits a `'drain'` event on the same sink (optionally raced only against reject-only failure monitors).
    CertifiedDrain { raced_with_error: bool, helper_frames: usize },
    /// Registers a `'drain'` listener or calls a drain helper without awaiting its completion.
    UnawaitedDrain { reason: String },
    /// Awaits `'drain'` on a different emitter than the sink written to.
    WrongEmitter { actual_receiver: String, expected_receiver: String },
    /// Awaits an event other than `'drain'` on the sink.
    WrongEvent { event_name: String },
    /// Races `'drain'` against a normally-resolving timer or non-rejecting branch.
    TimerRace { timer_kind: String },
    /// Could not prove or refute drain semantics statically.
    Unknown { reason: String },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WriteReturnKind {
    Ignored,
    Checked,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CfgEdge {
    PullChunk { next: usize, exit: usize },
    Write { sink_idx: usize, return_kind: WriteReturnKind, next: usize, site: DrainSite },
    BranchOnWriteResult { sink_idx: usize, on_false: usize, on_true: usize },
    DrainWait { sink_idx: usize, kind: DrainWaitKind, next: usize, site: DrainSite },
    OptionalFlush { sink_idx: usize, next: usize, site: DrainSite },
    SinkTerminate { sink_idx: usize, next: usize, site: DrainSite },
    Jump { next: usize },
    Exit,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DrainCfg {
    pub entry: usize,
    pub edges: Vec<CfgEdge>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DrainLoopIr {
    pub path: String,
    pub source_digest: String,
    pub fn_name: String,
    pub loop_index: usize,
    pub source_kind: SourceKind,
    pub source_bound: SourceBound,
    pub sinks: Vec<SinkIr>,
    pub primary_sink_idx: usize,
    pub loop_site: DrainSite,
    pub write_site: DrainSite,
    pub drain_site: Option<DrainSite>,
    pub extra_sites: Vec<DrainSite>,
    pub has_optional_flush: bool,
    pub max_helper_frames: usize,
    pub cfg: DrainCfg,
    pub discipline: WriteDisciplineSummary,
    pub source_digests: Vec<(String, String)>,
    pub unknown_reason: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WriteDisciplineSummary {
    IgnoredReturn,
    CheckedAndAwaitsDrainSameSink { raced_with_error: bool, helper_frames: usize },
    CheckedWithoutDrainWait(String),
    Unknown(String),
}

impl WriteDisciplineSummary {
    pub fn label(&self) -> String {
        match self {
            Self::IgnoredReturn => "discards .write() return value".to_string(),
            Self::CheckedAndAwaitsDrainSameSink { raced_with_error: true, helper_frames } if *helper_frames > 0 => {
                format!("checks .write() and awaits same-sink 'drain' raced against failure ({helper_frames}-frame helper)")
            }
            Self::CheckedAndAwaitsDrainSameSink { raced_with_error: true, .. } => {
                "checks .write() and awaits same-sink 'drain' raced against failure".to_string()
            }
            Self::CheckedAndAwaitsDrainSameSink { raced_with_error: false, helper_frames } if *helper_frames > 0 => {
                format!("checks .write() and awaits same-sink 'drain' ({helper_frames}-frame helper)")
            }
            Self::CheckedAndAwaitsDrainSameSink { raced_with_error: false, .. } => {
                "checks .write() and awaits same-sink 'drain'".to_string()
            }
            Self::CheckedWithoutDrainWait(detail) => format!("checks .write() without certified drain wait ({detail})"),
            Self::Unknown(reason) => format!("unknown ({reason})"),
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct DrainProgramIr {
    pub loops: Vec<DrainLoopIr>,
}

// ---------------------------------------------------------------------------
// Entry point
// ---------------------------------------------------------------------------

/// Extracts all streaming write loops from `program` deterministically.
pub fn extract_program(program: &Program) -> DrainProgramIr {
    let mut file_texts: BTreeMap<String, (String, String)> = BTreeMap::new();
    for file in &program.files {
        if file.kind != FileKind::Source || !file.parsed || is_non_prod_path(file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        if !looks_like_drain_candidate(text) {
            continue;
        }
        file_texts.insert(file.path.as_str().to_string(), (text.to_string(), digest_text(text)));
    }

    // Pass 1: build cross-file summaries for helpers (drain waits, error monitors, write wrappers).
    let mut exported_helpers: BTreeMap<(String, String), CrossFileHelper> = BTreeMap::new();
    for (path, (text, digest)) in &file_texts {
        collect_exported_helpers(path, text, digest, &mut exported_helpers);
    }

    // Pass 2: extract streaming write loops from each candidate file.
    let mut loops = Vec::new();
    for (path, (text, digest)) in &file_texts {
        if !text.contains(".write(") && !has_imported_write_helper(path, text, &exported_helpers) {
            continue;
        }
        loops.extend(extract_file_loops(path, text, digest, &exported_helpers));
    }

    loops.sort_by(|a, b| {
        a.path
            .cmp(&b.path)
            .then_with(|| a.write_site.line.cmp(&b.write_site.line))
            .then_with(|| a.write_site.column.cmp(&b.write_site.column))
            .then_with(|| a.fn_name.cmp(&b.fn_name))
            .then_with(|| a.loop_index.cmp(&b.loop_index))
    });
    DrainProgramIr { loops }
}

fn is_non_prod_path(path: &str) -> bool {
    path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn looks_like_drain_candidate(text: &str) -> bool {
    text.contains(".write(")
        || text.contains("'drain'")
        || text.contains("\"drain\"")
        || text.contains(".once(")
        || text.contains("Promise.race")
}

fn has_imported_write_helper(path: &str, text: &str, exported: &BTreeMap<(String, String), CrossFileHelper>) -> bool {
    if !text.contains("import") {
        return false;
    }
    exported.iter().any(|((helper_path, name), h)| helper_path != path && h.contains_write && text.contains(name.as_str()))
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
// Internal AST / Helper Analysis Types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct CrossFileHelper {
    path: String,
    digest: String,
    contains_write: bool,
    source_snippet: String,
}

#[derive(Debug, Clone)]
struct LocalHelperDef<'a> {
    name: String,
    is_async: bool,
    params: Vec<ParamBinding>,
    body: HelperBody<'a>,
    span: Span,
}

#[derive(Debug, Clone)]
enum HelperBody<'a> {
    Block(&'a FunctionBody<'a>),
    Expr(&'a Expression<'a>),
}

#[derive(Debug, Clone)]
enum ParamBinding {
    Ident(String),
    ObjectKeys(Vec<(String, String)>), // (prop_key, local_name)
    Other,
}

#[derive(Debug, Clone, Default)]
struct ImportTable {
    /// Local name -> `events.once` built-in.
    events_once_names: BTreeSet<String>,
    /// Local namespace name -> `events` module (for `events.once(...)`).
    events_ns_names: BTreeSet<String>,
    /// Local name -> `(resolved_path, exported_name)`.
    local_imports: BTreeMap<String, (String, String)>,
}

/// Abstract behavior of a Promise expression or helper return value.
#[derive(Debug, Clone, PartialEq, Eq)]
enum PromiseBehavior {
    /// Resolves only when `target` emits `'drain'`.
    DrainOn { target: TargetRef, raced_with_error: bool, helper_frames: usize, site: DrainSite },
    /// Resolves when `target` emits a non-drain event.
    OtherEvent { target: TargetRef, event: String, site: DrainSite },
    /// Never resolves normally — only rejects (e.g., error/close monitor promise).
    RejectOnly,
    /// Can resolve normally without `'drain'` (e.g. `setTimeout`, `Promise.resolve`).
    NormalResolve { kind: String, site: DrainSite },
    /// Dynamic or unresolvable promise.
    Unknown { reason: String, site: DrainSite },
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum TargetRef {
    Var(String),
    Unknown(String),
}

impl TargetRef {
    fn display(&self) -> String {
        match self {
            Self::Var(v) | Self::Unknown(v) => v.clone(),
        }
    }
}

/// Summary of an object-returning monitor factory (e.g., `monitorWritableError(sink)`).
#[derive(Debug, Clone)]
struct MonitorBinding {
    factory_name: String,
    arg_targets: Vec<TargetRef>,
}

#[derive(Debug, Clone)]
struct ScopeEnv {
    /// Variable name -> canonical target name (follows `const a = b` and `let f = w as ...`).
    aliases: BTreeMap<String, String>,
    /// Variable name -> known stream-like type annotation.
    typed_sinks: BTreeMap<String, String>,
    /// Variable name -> known non-stream receiver (e.g. from `.getWriter()`, `Buffer.alloc`, etc.).
    non_stream_vars: BTreeSet<String>,
    /// Variable name -> variables known to be `ReadableStream` readers or async iterators.
    reader_vars: BTreeSet<String>,
    async_iter_vars: BTreeSet<String>,
    /// Variable name -> statically known array length if bound to an array literal.
    static_array_lens: BTreeMap<String, usize>,
    /// Variable name -> monitor object created by calling a local helper factory.
    monitors: BTreeMap<String, MonitorBinding>,
    /// Variable name -> sibling stream lifecycle evidence observed in enclosing scope.
    lifecycle_evidence: BTreeMap<String, Vec<String>>,
    /// Variable name -> promise behavior if bound to a local promise variable (`const drainPromise = ...`).
    promise_vars: BTreeMap<String, PromiseBehavior>,
    /// Variable name -> local function/arrow that calls `resolve()` or `reject()`.
    callback_roles: BTreeMap<String, CallbackRole>,
    /// Variable name -> string literal value (for resolving `const EV = 'drain'`).
    const_strings: BTreeMap<String, String>,
    /// Local function definitions visible in current scope.
    local_fn_names: BTreeSet<String>,
}

impl ScopeEnv {
    fn new() -> Self {
        Self {
            aliases: BTreeMap::new(),
            typed_sinks: BTreeMap::new(),
            non_stream_vars: BTreeSet::new(),
            reader_vars: BTreeSet::new(),
            async_iter_vars: BTreeSet::new(),
            static_array_lens: BTreeMap::new(),
            monitors: BTreeMap::new(),
            lifecycle_evidence: BTreeMap::new(),
            promise_vars: BTreeMap::new(),
            callback_roles: BTreeMap::new(),
            const_strings: BTreeMap::new(),
            local_fn_names: BTreeSet::new(),
        }
    }

    fn resolve_alias<'a>(&'a self, name: &'a str) -> &'a str {
        let mut cur = name;
        for _ in 0..8 {
            if let Some(next) = self.aliases.get(cur)
                && next != cur
            {
                cur = next.as_str();
                continue;
            }
            break;
        }
        cur
    }

    fn record_evidence(&mut self, receiver: &str, note: String) {
        let canon = self.resolve_alias(receiver).to_string();
        let entry = self.lifecycle_evidence.entry(canon).or_default();
        if !entry.contains(&note) {
            entry.push(note);
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CallbackRole {
    CallsResolve,
    CallsRejectOnly,
    Neither,
}

// ---------------------------------------------------------------------------
// Pass 1: Exported Helper Collection (for cross-file helper tracing)
// ---------------------------------------------------------------------------

fn collect_exported_helpers(path: &str, text: &str, digest: &str, out: &mut BTreeMap<(String, String), CrossFileHelper>) {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return;
    }

    for stmt in &parsed.program.body {
        let Statement::ExportDeclaration(exp) = stmt else { continue };
        match &exp.declaration {
            Declaration::FunctionDeclaration(f) => {
                if let Some(id) = &f.id {
                    let snippet = span_text(text, f.span);
                    out.insert(
                        (path.to_string(), id.name.to_string()),
                        CrossFileHelper {
                            path: path.to_string(),
                            digest: digest.to_string(),
                            contains_write: snippet.contains(".write("),
                            source_snippet: snippet.to_string(),
                        },
                    );
                }
            }
            Declaration::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let BindingPattern::BindingIdentifier(id) = &d.id
                        && let Some(init) = &d.init
                        && matches!(unwrap_expr(init), Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_))
                    {
                        let snippet = format!("const {} = {}", id.name, span_text(text, init.span()));
                        out.insert(
                            (path.to_string(), id.name.to_string()),
                            CrossFileHelper {
                                path: path.to_string(),
                                digest: digest.to_string(),
                                contains_write: snippet.contains(".write("),
                                source_snippet: snippet,
                            },
                        );
                    }
                }
            }
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// Pass 2: File Extraction
// ---------------------------------------------------------------------------

fn extract_file_loops(
    path: &str,
    text: &str,
    digest: &str,
    exported_helpers: &BTreeMap<(String, String), CrossFileHelper>,
) -> Vec<DrainLoopIr> {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return Vec::new();
    }
    let lines = LineIndex::new(text);

    // Collect imports (including `node:events` `once` and local relative helpers).
    let imports = collect_imports(path, &parsed.program.body, exported_helpers);

    // Collect all local top-level function / arrow helpers in this file.
    let mut helpers: BTreeMap<String, LocalHelperDef<'_>> = BTreeMap::new();
    let mut top_env = ScopeEnv::new();
    collect_top_helpers_and_env(&parsed.program.body, &mut helpers, &mut top_env);

    // Walk every function, method, and top-level statement to find streaming write loops.
    let ctx = FileCtx { path, text, digest, lines: &lines, imports: &imports, helpers: &helpers, exported_helpers };

    let mut out = Vec::new();
    let mut loop_counter = 0usize;
    for stmt in &parsed.program.body {
        visit_top_stmt(&ctx, stmt, &top_env, &mut loop_counter, &mut out);
    }
    out
}

struct FileCtx<'a> {
    path: &'a str,
    text: &'a str,
    digest: &'a str,
    lines: &'a LineIndex<'a>,
    imports: &'a ImportTable,
    helpers: &'a BTreeMap<String, LocalHelperDef<'a>>,
    exported_helpers: &'a BTreeMap<(String, String), CrossFileHelper>,
}

impl<'a> FileCtx<'a> {
    fn site(&self, span: Span, label: impl Into<String>) -> DrainSite {
        let sp = self.lines.span(span.start, span.end);
        let raw = span_text(self.text, span);
        let excerpt = compact_excerpt(raw, 120);
        DrainSite { path: self.path.to_string(), line: sp.line, column: sp.column, label: label.into(), excerpt }
    }
}

fn collect_imports(
    current_path: &str,
    body: &[Statement<'_>],
    exported_helpers: &BTreeMap<(String, String), CrossFileHelper>,
) -> ImportTable {
    let mut table = ImportTable::default();
    for stmt in body {
        let Statement::ImportDeclaration(imp) = stmt else { continue };
        let Some(src) = imp.source.value.as_str() else { continue };
        let is_events = src == "events" || src == "node:events";
        let resolved_rel = if src.starts_with('.') { resolve_relative_module(current_path, src, exported_helpers) } else { None };
        let Some(specifiers) = &imp.specifiers else { continue };
        for spec in specifiers {
            match spec {
                ImportDeclarationSpecifier::ImportSpecifier(s) => {
                    let imported = s.imported.name().as_str();
                    let local = s.local.name.as_str();
                    if is_events && imported == "once" {
                        table.events_once_names.insert(local.to_string());
                    } else if let Some(ref target_path) = resolved_rel {
                        table.local_imports.insert(local.to_string(), (target_path.clone(), imported.to_string()));
                    }
                }
                ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                    if is_events {
                        table.events_ns_names.insert(s.local.name.to_string());
                    }
                }
                ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => {
                    if is_events {
                        table.events_ns_names.insert(s.local.name.to_string());
                    }
                }
            }
        }
    }
    table
}

fn resolve_relative_module(
    current_path: &str,
    specifier: &str,
    exported_helpers: &BTreeMap<(String, String), CrossFileHelper>,
) -> Option<String> {
    let base_dir = current_path.rsplit_once('/').map_or("", |(d, _)| d);
    let mut parts: Vec<&str> = if base_dir.is_empty() { Vec::new() } else { base_dir.split('/').collect() };
    for seg in specifier.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                parts.pop();
            }
            other => parts.push(other),
        }
    }
    let joined = parts.join("/");
    let stem = joined
        .strip_suffix(".js")
        .or_else(|| joined.strip_suffix(".mjs"))
        .or_else(|| joined.strip_suffix(".cjs"))
        .or_else(|| joined.strip_suffix(".ts"))
        .or_else(|| joined.strip_suffix(".mts"))
        .unwrap_or(&joined);
    let candidates = [
        joined.clone(),
        format!("{stem}.ts"),
        format!("{stem}.tsx"),
        format!("{stem}.mts"),
        format!("{stem}.js"),
        format!("{stem}.mjs"),
        format!("{stem}/index.ts"),
        format!("{stem}/index.js"),
    ];
    candidates.into_iter().find(|cand| exported_helpers.keys().any(|(p, _)| p == cand))
}

fn collect_top_helpers_and_env<'a>(stmts: &'a [Statement<'a>], helpers: &mut BTreeMap<String, LocalHelperDef<'a>>, env: &mut ScopeEnv) {
    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id
                    && let Some(body) = &f.body
                {
                    let name = id.name.to_string();
                    env.local_fn_names.insert(name.clone());
                    helpers.insert(
                        name.clone(),
                        LocalHelperDef {
                            name,
                            is_async: f.r#async,
                            params: extract_param_bindings(&f.params),
                            body: HelperBody::Block(body),
                            span: f.span,
                        },
                    );
                }
            }
            Statement::ExportDeclaration(exp) => {
                collect_decl_helper(&exp.declaration, helpers, env);
            }
            Statement::ExportDefaultDeclaration(exp) => {
                if let ExportDefaultDeclarationKind::FunctionDeclaration(f) = &exp.declaration
                    && let Some(id) = &f.id
                    && let Some(body) = &f.body
                {
                    let name = id.name.to_string();
                    env.local_fn_names.insert(name.clone());
                    helpers.insert(
                        name.clone(),
                        LocalHelperDef {
                            name,
                            is_async: f.r#async,
                            params: extract_param_bindings(&f.params),
                            body: HelperBody::Block(body),
                            span: f.span,
                        },
                    );
                }
            }
            Statement::VariableDeclaration(v) => {
                collect_var_helpers(v, helpers, env);
            }
            _ => {}
        }
    }
}

fn collect_decl_helper<'a>(decl: &'a Declaration<'a>, helpers: &mut BTreeMap<String, LocalHelperDef<'a>>, env: &mut ScopeEnv) {
    match decl {
        Declaration::FunctionDeclaration(f) => {
            if let Some(id) = &f.id
                && let Some(body) = &f.body
            {
                let name = id.name.to_string();
                env.local_fn_names.insert(name.clone());
                helpers.insert(
                    name.clone(),
                    LocalHelperDef {
                        name,
                        is_async: f.r#async,
                        params: extract_param_bindings(&f.params),
                        body: HelperBody::Block(body),
                        span: f.span,
                    },
                );
            }
        }
        Declaration::VariableDeclaration(v) => collect_var_helpers(v, helpers, env),
        _ => {}
    }
}

fn collect_var_helpers<'a>(v: &'a VariableDeclaration<'a>, helpers: &mut BTreeMap<String, LocalHelperDef<'a>>, env: &mut ScopeEnv) {
    for d in &v.declarations {
        let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
        let Some(init) = &d.init else { continue };
        let name = id.name.to_string();
        match unwrap_expr(init) {
            Expression::ArrowFunctionExpression(arrow) => {
                if let Some(hb) = arrow_to_helper_body(&arrow.body) {
                    env.local_fn_names.insert(name.clone());
                    helpers.insert(
                        name.clone(),
                        LocalHelperDef {
                            name,
                            is_async: arrow.r#async,
                            params: extract_param_bindings(&arrow.params),
                            body: hb,
                            span: arrow.span,
                        },
                    );
                }
            }
            Expression::FunctionExpression(f) => {
                if let Some(body) = &f.body {
                    env.local_fn_names.insert(name.clone());
                    helpers.insert(
                        name.clone(),
                        LocalHelperDef {
                            name,
                            is_async: f.r#async,
                            params: extract_param_bindings(&f.params),
                            body: HelperBody::Block(body),
                            span: f.span,
                        },
                    );
                }
            }
            Expression::StringLiteral(s) => {
                if let Some(val) = s.value.as_str() {
                    env.const_strings.insert(name, val.to_string());
                }
            }
            _ => {}
        }
    }
}

fn arrow_to_helper_body<'a>(body: &'a ArrowFunctionBody<'a>) -> Option<HelperBody<'a>> {
    match body {
        ArrowFunctionBody::FunctionBody(fb) => Some(HelperBody::Block(fb)),
        other => other.as_expression().map(HelperBody::Expr),
    }
}

fn extract_param_bindings(params: &FormalParameters<'_>) -> Vec<ParamBinding> {
    params
        .items
        .iter()
        .map(|item| match &item.pattern {
            BindingPattern::BindingIdentifier(id) => ParamBinding::Ident(id.name.to_string()),
            BindingPattern::ObjectPattern(obj) => {
                let mut pairs = Vec::new();
                for prop in &obj.properties {
                    if let Some(key) = prop_key_name(&prop.key)
                        && let Some(local) = binding_ident_name(&prop.value)
                    {
                        pairs.push((key, local));
                    }
                }
                ParamBinding::ObjectKeys(pairs)
            }
            BindingPattern::AssignmentPattern(assign) => match &assign.left {
                BindingPattern::BindingIdentifier(id) => ParamBinding::Ident(id.name.to_string()),
                BindingPattern::ObjectPattern(obj) => {
                    let mut pairs = Vec::new();
                    for prop in &obj.properties {
                        if let Some(key) = prop_key_name(&prop.key)
                            && let Some(local) = binding_ident_name(&prop.value)
                        {
                            pairs.push((key, local));
                        }
                    }
                    ParamBinding::ObjectKeys(pairs)
                }
                _ => ParamBinding::Other,
            },
            _ => ParamBinding::Other,
        })
        .collect()
}

fn visit_top_stmt<'a>(
    ctx: &FileCtx<'a>,
    stmt: &'a Statement<'a>,
    top_env: &ScopeEnv,
    loop_counter: &mut usize,
    out: &mut Vec<DrainLoopIr>,
) {
    match stmt {
        Statement::FunctionDeclaration(f) => {
            if let Some(body) = &f.body {
                let fn_name = f.id.as_ref().map_or_else(|| "<anonymous>".to_string(), |i| i.name.to_string());
                analyze_function(ctx, &fn_name, &f.params, &body.statements, top_env, loop_counter, out);
            }
        }
        Statement::ExportDeclaration(exp) => {
            visit_decl(ctx, &exp.declaration, top_env, loop_counter, out);
        }
        Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
            ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    let fn_name = f.id.as_ref().map_or_else(|| "default".to_string(), |i| i.name.to_string());
                    analyze_function(ctx, &fn_name, &f.params, &body.statements, top_env, loop_counter, out);
                }
            }
            ExportDefaultDeclarationKind::ClassDeclaration(c) => visit_class(ctx, c, top_env, loop_counter, out),
            _ => {}
        },
        Statement::ClassDeclaration(c) => visit_class(ctx, c, top_env, loop_counter, out),
        Statement::VariableDeclaration(v) => visit_var_decl_top(ctx, v, top_env, loop_counter, out),
        _ => {}
    }
}

fn visit_decl<'a>(ctx: &FileCtx<'a>, decl: &'a Declaration<'a>, top_env: &ScopeEnv, loop_counter: &mut usize, out: &mut Vec<DrainLoopIr>) {
    match decl {
        Declaration::FunctionDeclaration(f) => {
            if let Some(body) = &f.body {
                let fn_name = f.id.as_ref().map_or_else(|| "<anonymous>".to_string(), |i| i.name.to_string());
                analyze_function(ctx, &fn_name, &f.params, &body.statements, top_env, loop_counter, out);
            }
        }
        Declaration::ClassDeclaration(c) => visit_class(ctx, c, top_env, loop_counter, out),
        Declaration::VariableDeclaration(v) => visit_var_decl_top(ctx, v, top_env, loop_counter, out),
        _ => {}
    }
}

fn visit_var_decl_top<'a>(
    ctx: &FileCtx<'a>,
    v: &'a VariableDeclaration<'a>,
    top_env: &ScopeEnv,
    loop_counter: &mut usize,
    out: &mut Vec<DrainLoopIr>,
) {
    for d in &v.declarations {
        let Some(init) = &d.init else { continue };
        let base_name = binding_ident_name(&d.id).unwrap_or_else(|| "<anonymous>".to_string());
        match unwrap_expr(init) {
            Expression::ArrowFunctionExpression(arrow) => {
                if let ArrowFunctionBody::FunctionBody(body) = &arrow.body {
                    analyze_function(ctx, &base_name, &arrow.params, &body.statements, top_env, loop_counter, out);
                }
            }
            Expression::FunctionExpression(f) => {
                if let Some(body) = &f.body {
                    analyze_function(ctx, &base_name, &f.params, &body.statements, top_env, loop_counter, out);
                }
            }
            _ => {}
        }
    }
}

fn visit_class<'a>(ctx: &FileCtx<'a>, c: &'a Class<'a>, top_env: &ScopeEnv, loop_counter: &mut usize, out: &mut Vec<DrainLoopIr>) {
    let cls_name = c.id.as_ref().map_or_else(|| "<class>".to_string(), |i| i.name.to_string());
    for elem in &c.body.body {
        match elem {
            ClassElement::MethodDefinition(m) => {
                if let Some(body) = &m.value.body {
                    let m_name = prop_key_name(&m.key).unwrap_or_else(|| "<method>".to_string());
                    let full = format!("{cls_name}.{m_name}");
                    analyze_function(ctx, &full, &m.value.params, &body.statements, top_env, loop_counter, out);
                }
            }
            ClassElement::PropertyDefinition(p) => {
                if let Some(val) = &p.value
                    && let Expression::ArrowFunctionExpression(arrow) = unwrap_expr(val)
                    && let ArrowFunctionBody::FunctionBody(body) = &arrow.body
                {
                    let p_name = prop_key_name(&p.key).unwrap_or_else(|| "<field>".to_string());
                    let full = format!("{cls_name}.{p_name}");
                    analyze_function(ctx, &full, &arrow.params, &body.statements, top_env, loop_counter, out);
                }
            }
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// Function & Scope Analysis
// ---------------------------------------------------------------------------

fn analyze_function<'a>(
    ctx: &FileCtx<'a>,
    fn_name: &str,
    params: &'a FormalParameters<'a>,
    stmts: &'a [Statement<'a>],
    parent_env: &ScopeEnv,
    loop_counter: &mut usize,
    out: &mut Vec<DrainLoopIr>,
) {
    let mut env = parent_env.clone();
    bind_params_into_env(params, &mut env);
    prescan_scope_evidence(ctx, stmts, &mut env);
    walk_stmts_for_loops(ctx, fn_name, stmts, &mut env, loop_counter, out);
}

fn bind_params_into_env(params: &FormalParameters<'_>, env: &mut ScopeEnv) {
    for item in &params.items {
        bind_pattern_types(&item.pattern, item.type_annotation.as_deref(), env);
    }
}

fn bind_pattern_types(pattern: &BindingPattern<'_>, ann: Option<&oxc_ast::ast::TSTypeAnnotation<'_>>, env: &mut ScopeEnv) {
    match pattern {
        BindingPattern::BindingIdentifier(id) => {
            if let Some(ann) = ann
                && let Some(kind) = stream_type_label(&ann.type_annotation)
            {
                env.typed_sinks.insert(id.name.to_string(), kind);
            }
            if let Some(ann) = ann
                && is_writer_type(&ann.type_annotation)
            {
                env.non_stream_vars.insert(id.name.to_string());
            }
        }
        BindingPattern::ObjectPattern(obj) => {
            let prop_types = ann.map(|a| extract_object_type_props(&a.type_annotation)).unwrap_or_default();
            for prop in &obj.properties {
                if let Some(key) = prop_key_name(&prop.key)
                    && let Some(local) = binding_ident_name(&prop.value)
                    && let Some(ty) = prop_types.get(&key)
                {
                    if is_writer_type(ty) {
                        env.non_stream_vars.insert(local);
                    } else if let Some(kind) = stream_type_label(ty) {
                        env.typed_sinks.insert(local, kind);
                    }
                }
            }
        }
        BindingPattern::AssignmentPattern(a) => {
            bind_pattern_types(&a.left, ann, env);
        }
        _ => {}
    }
}

fn extract_object_type_props<'a>(ty: &'a TSType<'a>) -> BTreeMap<String, &'a TSType<'a>> {
    let mut map = BTreeMap::new();
    match ty {
        TSType::TSTypeLiteral(lit) => {
            for member in &lit.members {
                if let oxc_ast::ast::TSSignature::TSPropertySignature(prop) = member
                    && let Some(key) = prop_key_name(&prop.key)
                    && let Some(ann) = &prop.type_annotation
                {
                    map.insert(key, &ann.type_annotation);
                }
            }
        }
        TSType::TSIntersectionType(inter) => {
            for t in &inter.types {
                map.extend(extract_object_type_props(t));
            }
        }
        TSType::TSParenthesizedType(p) => {
            map.extend(extract_object_type_props(&p.type_annotation));
        }
        _ => {}
    }
    map
}

fn is_writer_type(ty: &TSType<'_>) -> bool {
    match ty {
        TSType::TSTypeReference(r) => {
            let name = ts_type_name_str(&r.type_name);
            name.ends_with("WritableStreamDefaultWriter") || name.ends_with("Buffer") || name.ends_with("Uint8Array")
        }
        TSType::TSParenthesizedType(p) => is_writer_type(&p.type_annotation),
        _ => false,
    }
}

fn stream_type_label(ty: &TSType<'_>) -> Option<String> {
    match ty {
        TSType::TSTypeReference(r) => {
            let name = ts_type_name_str(&r.type_name);
            let leaf = name.rsplit('.').next().unwrap_or(&name);
            if name == "NodeJS.WritableStream" || STREAM_TYPE_NAMES.contains(&leaf) && leaf != "WritableStream" {
                return Some(name);
            }
            None
        }
        TSType::TSTypeLiteral(lit) => {
            for member in &lit.members {
                if let oxc_ast::ast::TSSignature::TSMethodSignature(m) = member
                    && prop_key_name(&m.key).as_deref() == Some("write")
                    && let Some(ret) = &m.return_type
                    && matches!(ret.type_annotation, TSType::TSBooleanKeyword(_))
                {
                    return Some("structural write(): boolean".to_string());
                }
            }
            None
        }
        TSType::TSIntersectionType(inter) => inter.types.iter().find_map(stream_type_label),
        TSType::TSUnionType(u) => u.types.iter().find_map(stream_type_label),
        TSType::TSParenthesizedType(p) => stream_type_label(&p.type_annotation),
        _ => None,
    }
}

fn ts_type_name_str(name: &oxc_ast::ast::TSTypeName<'_>) -> String {
    match name {
        oxc_ast::ast::TSTypeName::IdentifierReference(i) => i.name.to_string(),
        oxc_ast::ast::TSTypeName::QualifiedName(q) => format!("{}.{}", ts_type_name_str(&q.left), q.right.name),
        oxc_ast::ast::TSTypeName::ThisExpression(_) => "this".to_string(),
    }
}

/// Pre-scans statements (including nested try/finally and nested closures) for sink lifecycle calls
/// (`.end()`, `.destroy()`, `.writeHead()`, `.once()`, `.writableNeedDrain`), aliases, readers,
/// async iterators, and error monitor bindings.
fn prescan_scope_evidence(ctx: &FileCtx<'_>, stmts: &[Statement<'_>], env: &mut ScopeEnv) {
    for stmt in stmts {
        prescan_stmt(ctx, stmt, env);
    }
}

fn prescan_stmt(ctx: &FileCtx<'_>, stmt: &Statement<'_>, env: &mut ScopeEnv) {
    match stmt {
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(init) = &d.init {
                    prescan_expr(ctx, init, env);
                    if let BindingPattern::BindingIdentifier(id) = &d.id {
                        let lhs = id.name.to_string();
                        if let Some(ann) = &d.type_annotation
                            && let Some(kind) = stream_type_label(&ann.type_annotation)
                        {
                            env.typed_sinks.insert(lhs.clone(), kind);
                        }
                        match unwrap_expr(init) {
                            Expression::Identifier(rhs) => {
                                env.aliases.insert(lhs, rhs.name.to_string());
                            }
                            Expression::StringLiteral(s) => {
                                if let Some(val) = s.value.as_str() {
                                    env.const_strings.insert(lhs, val.to_string());
                                }
                            }
                            Expression::ArrayExpression(arr) => {
                                env.static_array_lens.insert(lhs, arr.elements.len());
                            }
                            Expression::CallExpression(call) => {
                                if let Some((_, method)) = member_callee_parts(&call.callee) {
                                    match method.as_str() {
                                        "getReader" => {
                                            env.reader_vars.insert(lhs);
                                        }
                                        "getWriter" => {
                                            env.non_stream_vars.insert(lhs);
                                        }
                                        "alloc" | "allocUnsafe" | "from" => {
                                            if matches!(member_callee_parts(&call.callee), Some((r, _)) if r == "Buffer") {
                                                env.non_stream_vars.insert(lhs);
                                            }
                                        }
                                        _ => {}
                                    }
                                } else if is_async_iterator_call(&call.callee) {
                                    env.async_iter_vars.insert(lhs);
                                } else if let Expression::Identifier(callee_id) = unwrap_expr(&call.callee) {
                                    let fn_name = callee_id.name.as_str();
                                    if ctx.helpers.contains_key(fn_name) {
                                        let arg_targets = call.arguments.iter().map(|a| arg_to_target(a, env)).collect();
                                        env.monitors.insert(lhs, MonitorBinding { factory_name: fn_name.to_string(), arg_targets });
                                    }
                                }
                            }
                            Expression::NewExpression(ne) => {
                                if let Expression::Identifier(cid) = unwrap_expr(&ne.callee)
                                    && matches!(cid.name.as_str(), "Uint8Array" | "Buffer" | "DataView" | "ArrayBuffer")
                                {
                                    env.non_stream_vars.insert(lhs);
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
        Statement::ExpressionStatement(e) => prescan_expr(ctx, &e.expression, env),
        Statement::BlockStatement(b) => prescan_scope_evidence(ctx, &b.body, env),
        Statement::IfStatement(i) => {
            prescan_expr(ctx, &i.test, env);
            prescan_stmt(ctx, &i.consequent, env);
            if let Some(alt) = &i.alternate {
                prescan_stmt(ctx, alt, env);
            }
        }
        Statement::TryStatement(t) => {
            prescan_scope_evidence(ctx, &t.block.body, env);
            if let Some(h) = &t.handler {
                prescan_scope_evidence(ctx, &h.body.body, env);
            }
            if let Some(f) = &t.finalizer {
                prescan_scope_evidence(ctx, &f.body, env);
            }
        }
        Statement::WhileStatement(w) => {
            prescan_expr(ctx, &w.test, env);
            prescan_stmt(ctx, &w.body, env);
        }
        Statement::DoWhileStatement(w) => {
            prescan_stmt(ctx, &w.body, env);
            prescan_expr(ctx, &w.test, env);
        }
        Statement::ForStatement(f) => prescan_stmt(ctx, &f.body, env),
        Statement::ForOfStatement(f) => prescan_stmt(ctx, &f.body, env),
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                prescan_expr(ctx, arg, env);
            }
        }
        _ => {}
    }
}

fn prescan_expr(ctx: &FileCtx<'_>, expr: &Expression<'_>, env: &mut ScopeEnv) {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            if let Some((recv, method)) = member_callee_parts(&call.callee)
                && STREAM_LIFECYCLE_METHODS.contains(&method.as_str())
            {
                env.record_evidence(&recv, format!(".{method}()"));
            }
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    prescan_expr(ctx, e, env);
                }
            }
        }
        Expression::StaticMemberExpression(m) => {
            if STREAM_LIFECYCLE_PROPS.contains(&m.property.name.as_str())
                && let Some(recv) = receiver_path(&m.object)
            {
                env.record_evidence(&recv, format!(".{}", m.property.name));
            }
        }
        Expression::AwaitExpression(a) => prescan_expr(ctx, &a.argument, env),
        Expression::ArrowFunctionExpression(arrow) => match &arrow.body {
            ArrowFunctionBody::FunctionBody(b) => prescan_scope_evidence(ctx, &b.statements, env),
            other => {
                if let Some(e) = other.as_expression() {
                    prescan_expr(ctx, e, env);
                }
            }
        },
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                prescan_scope_evidence(ctx, &body.statements, env);
            }
        }
        Expression::LogicalExpression(l) => {
            prescan_expr(ctx, &l.left, env);
            prescan_expr(ctx, &l.right, env);
        }
        Expression::BinaryExpression(b) => {
            prescan_expr(ctx, &b.left, env);
            prescan_expr(ctx, &b.right, env);
        }
        Expression::ConditionalExpression(c) => {
            prescan_expr(ctx, &c.test, env);
            prescan_expr(ctx, &c.consequent, env);
            prescan_expr(ctx, &c.alternate, env);
        }
        Expression::UnaryExpression(u) => prescan_expr(ctx, &u.argument, env),
        Expression::AssignmentExpression(a) => prescan_expr(ctx, &a.right, env),
        _ => {}
    }
}

fn walk_stmts_for_loops<'a>(
    ctx: &FileCtx<'a>,
    fn_name: &str,
    stmts: &'a [Statement<'a>],
    env: &mut ScopeEnv,
    loop_counter: &mut usize,
    out: &mut Vec<DrainLoopIr>,
) {
    for stmt in stmts {
        walk_stmt_for_loops(ctx, fn_name, stmt, env, loop_counter, out);
    }
}

fn walk_stmt_for_loops<'a>(
    ctx: &FileCtx<'a>,
    fn_name: &str,
    stmt: &'a Statement<'a>,
    env: &mut ScopeEnv,
    loop_counter: &mut usize,
    out: &mut Vec<DrainLoopIr>,
) {
    match stmt {
        Statement::WhileStatement(w) => {
            let (source_kind, source_bound) = infer_while_source(&w.test, &w.body, env);
            if let Some(ir) = try_extract_loop(ctx, fn_name, *loop_counter, w.span, Some(&w.test), &w.body, source_kind, source_bound, env)
            {
                *loop_counter += 1;
                out.push(ir);
                return;
            }
            walk_stmt_for_loops(ctx, fn_name, &w.body, env, loop_counter, out);
        }
        Statement::DoWhileStatement(w) => {
            let (source_kind, source_bound) = infer_while_source(&w.test, &w.body, env);
            if let Some(ir) = try_extract_loop(ctx, fn_name, *loop_counter, w.span, Some(&w.test), &w.body, source_kind, source_bound, env)
            {
                *loop_counter += 1;
                out.push(ir);
                return;
            }
            walk_stmt_for_loops(ctx, fn_name, &w.body, env, loop_counter, out);
        }
        Statement::ForOfStatement(f) => {
            let source_kind = if f.r#await { SourceKind::AsyncIterable } else { SourceKind::SyncIterable };
            let source_bound = infer_iterable_bound(&f.right, env);
            if let Some(ir) = try_extract_loop(ctx, fn_name, *loop_counter, f.span, None, &f.body, source_kind, source_bound, env) {
                *loop_counter += 1;
                out.push(ir);
                return;
            }
            walk_stmt_for_loops(ctx, fn_name, &f.body, env, loop_counter, out);
        }
        Statement::ForStatement(f) => {
            let source_bound = infer_for_bound(f, env);
            if let Some(ir) =
                try_extract_loop(ctx, fn_name, *loop_counter, f.span, f.test.as_ref(), &f.body, SourceKind::SyncIterable, source_bound, env)
            {
                *loop_counter += 1;
                out.push(ir);
                return;
            }
            walk_stmt_for_loops(ctx, fn_name, &f.body, env, loop_counter, out);
        }
        Statement::BlockStatement(b) => walk_stmts_for_loops(ctx, fn_name, &b.body, env, loop_counter, out),
        Statement::TryStatement(t) => {
            walk_stmts_for_loops(ctx, fn_name, &t.block.body, env, loop_counter, out);
            if let Some(h) = &t.handler {
                walk_stmts_for_loops(ctx, fn_name, &h.body.body, env, loop_counter, out);
            }
            if let Some(f) = &t.finalizer {
                walk_stmts_for_loops(ctx, fn_name, &f.body, env, loop_counter, out);
            }
        }
        Statement::IfStatement(i) => {
            walk_stmt_for_loops(ctx, fn_name, &i.consequent, env, loop_counter, out);
            if let Some(alt) = &i.alternate {
                walk_stmt_for_loops(ctx, fn_name, alt, env, loop_counter, out);
            }
        }
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(init) = &d.init {
                    match unwrap_expr(init) {
                        Expression::ArrowFunctionExpression(arrow) => {
                            if let ArrowFunctionBody::FunctionBody(body) = &arrow.body {
                                analyze_function(ctx, fn_name, &arrow.params, &body.statements, env, loop_counter, out);
                            }
                        }
                        Expression::FunctionExpression(f) => {
                            if let Some(body) = &f.body {
                                analyze_function(ctx, fn_name, &f.params, &body.statements, env, loop_counter, out);
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        Statement::FunctionDeclaration(f) => {
            if let Some(body) = &f.body {
                let inner_name = f.id.as_ref().map_or_else(|| fn_name.to_string(), |i| format!("{fn_name}.{}", i.name));
                analyze_function(ctx, &inner_name, &f.params, &body.statements, env, loop_counter, out);
            }
        }
        Statement::ExpressionStatement(e) => {
            // Walk IIFEs or `.then(async () => { while (...) ... })` callbacks.
            walk_expr_for_nested_fns(ctx, fn_name, &e.expression, env, loop_counter, out);
        }
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                walk_expr_for_nested_fns(ctx, fn_name, arg, env, loop_counter, out);
            }
        }
        _ => {}
    }
}

fn walk_expr_for_nested_fns<'a>(
    ctx: &FileCtx<'a>,
    fn_name: &str,
    expr: &'a Expression<'a>,
    env: &ScopeEnv,
    loop_counter: &mut usize,
    out: &mut Vec<DrainLoopIr>,
) {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(arrow) => {
            if let ArrowFunctionBody::FunctionBody(body) = &arrow.body {
                analyze_function(ctx, fn_name, &arrow.params, &body.statements, env, loop_counter, out);
            }
        }
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                analyze_function(ctx, fn_name, &f.params, &body.statements, env, loop_counter, out);
            }
        }
        Expression::CallExpression(call) => {
            walk_expr_for_nested_fns(ctx, fn_name, &call.callee, env, loop_counter, out);
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    walk_expr_for_nested_fns(ctx, fn_name, e, env, loop_counter, out);
                }
            }
        }
        Expression::NewExpression(ne) => {
            for arg in &ne.arguments {
                if let Some(e) = arg.as_expression() {
                    walk_expr_for_nested_fns(ctx, fn_name, e, env, loop_counter, out);
                }
            }
        }
        Expression::AwaitExpression(a) => walk_expr_for_nested_fns(ctx, fn_name, &a.argument, env, loop_counter, out),
        _ => {}
    }
}

fn infer_while_source(test: &Expression<'_>, body: &Statement<'_>, env: &ScopeEnv) -> (SourceKind, SourceBound) {
    let mut has_reader_read = false;
    let mut has_async_next = false;
    scan_stmt_for_pulls(body, env, &mut has_reader_read, &mut has_async_next);
    if has_reader_read {
        return (SourceKind::ReadableStreamReader, SourceBound::Unbounded);
    }
    if has_async_next {
        return (SourceKind::AsyncIterable, SourceBound::Unbounded);
    }
    let _ = test;
    (SourceKind::PullLoop, SourceBound::Unbounded)
}

fn scan_stmt_for_pulls(stmt: &Statement<'_>, env: &ScopeEnv, has_reader: &mut bool, has_async_next: &mut bool) {
    match stmt {
        Statement::BlockStatement(b) => {
            for s in &b.body {
                scan_stmt_for_pulls(s, env, has_reader, has_async_next);
            }
        }
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(init) = &d.init {
                    scan_expr_for_pulls(init, env, has_reader, has_async_next);
                }
            }
        }
        Statement::ExpressionStatement(e) => scan_expr_for_pulls(&e.expression, env, has_reader, has_async_next),
        Statement::TryStatement(t) => {
            for s in &t.block.body {
                scan_stmt_for_pulls(s, env, has_reader, has_async_next);
            }
        }
        Statement::IfStatement(i) => {
            scan_expr_for_pulls(&i.test, env, has_reader, has_async_next);
            scan_stmt_for_pulls(&i.consequent, env, has_reader, has_async_next);
            if let Some(alt) = &i.alternate {
                scan_stmt_for_pulls(alt, env, has_reader, has_async_next);
            }
        }
        _ => {}
    }
}

fn scan_expr_for_pulls(expr: &Expression<'_>, env: &ScopeEnv, has_reader: &mut bool, has_async_next: &mut bool) {
    match unwrap_expr(expr) {
        Expression::AwaitExpression(a) => scan_expr_for_pulls(&a.argument, env, has_reader, has_async_next),
        Expression::CallExpression(call) => {
            if let Some((recv, method)) = member_callee_parts(&call.callee) {
                let canon = env.resolve_alias(&recv);
                if method == "read" && (env.reader_vars.contains(canon) || call.arguments.is_empty()) {
                    *has_reader = true;
                } else if method == "next" && (env.async_iter_vars.contains(canon) || call.arguments.is_empty()) {
                    *has_async_next = true;
                }
            }
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    scan_expr_for_pulls(e, env, has_reader, has_async_next);
                }
            }
        }
        _ => {}
    }
}

fn infer_iterable_bound(right: &Expression<'_>, env: &ScopeEnv) -> SourceBound {
    match unwrap_expr(right) {
        Expression::ArrayExpression(arr) => SourceBound::StaticBounded(arr.elements.len()),
        Expression::Identifier(id) => env
            .static_array_lens
            .get(env.resolve_alias(id.name.as_str()))
            .copied()
            .map_or(SourceBound::Unbounded, SourceBound::StaticBounded),
        _ => SourceBound::Unbounded,
    }
}

fn infer_for_bound(f: &oxc_ast::ast::ForStatement<'_>, env: &ScopeEnv) -> SourceBound {
    let Some(test) = &f.test else { return SourceBound::Unbounded };
    if let Expression::BinaryExpression(b) = unwrap_expr(test)
        && matches!(b.operator, BinaryOperator::LessThan | BinaryOperator::LessEqualThan)
    {
        if let Expression::NumericLiteral(n) = unwrap_expr(&b.right)
            && n.value >= 0.0
            && n.value.fract() == 0.0
        {
            let bound = n.value as usize + usize::from(b.operator == BinaryOperator::LessEqualThan);
            return SourceBound::StaticBounded(bound);
        }
        if let Expression::StaticMemberExpression(m) = unwrap_expr(&b.right)
            && m.property.name == "length"
            && let Some(recv) = receiver_path(&m.object)
            && let Some(&len) = env.static_array_lens.get(env.resolve_alias(&recv))
        {
            return SourceBound::StaticBounded(len);
        }
    }
    SourceBound::Unbounded
}

// ---------------------------------------------------------------------------
// Loop Body Lowering -> DrainCfg
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum ExtractedStep {
    Write { sink_name: String, return_checked: bool, has_callback: bool, site: DrainSite },
    ConditionalDrain { sink_name: String, kind: DrainWaitKind, site: DrainSite },
    UnconditionalDrain { sink_name: String, kind: DrainWaitKind, site: DrainSite },
    ConditionalExitOnFalse { sink_name: String },
    OptionalFlush { sink_name: String, site: DrainSite },
    SinkTerminate { sink_name: String, site: DrainSite },
    HelperError(String),
}

struct LoopExtractionState {
    steps: Vec<ExtractedStep>,
    /// Tracks the sink name associated with the most recent boolean write-result variable (`const ok = sink.write(chunk)`).
    write_result_vars: BTreeMap<String, (String, usize)>, // var_name -> (sink_name, step_idx)
    extra_sites: Vec<DrainSite>,
    extra_digests: BTreeMap<String, String>,
    max_helper_frames: usize,
    unknown_reason: Option<String>,
}

#[allow(clippy::too_many_arguments)]
fn try_extract_loop<'a>(
    ctx: &FileCtx<'a>,
    fn_name: &str,
    loop_index: usize,
    loop_span: Span,
    loop_test: Option<&'a Expression<'a>>,
    body: &'a Statement<'a>,
    source_kind: SourceKind,
    source_bound: SourceBound,
    env: &ScopeEnv,
) -> Option<DrainLoopIr> {
    let body_stmts: &[Statement<'a>] = match body {
        Statement::BlockStatement(b) => &b.body,
        other => std::slice::from_ref(other),
    };

    let mut state = LoopExtractionState {
        steps: Vec::new(),
        write_result_vars: BTreeMap::new(),
        extra_sites: Vec::new(),
        extra_digests: BTreeMap::new(),
        max_helper_frames: 0,
        unknown_reason: None,
    };
    let mut local_env = env.clone();
    extract_loop_stmts(ctx, body_stmts, &mut local_env, &mut state, 0, true);

    // Filter out loops with zero stream writes.
    let write_steps: Vec<usize> =
        state.steps.iter().enumerate().filter_map(|(i, s)| matches!(s, ExtractedStep::Write { .. }).then_some(i)).collect();
    if write_steps.is_empty() {
        return None;
    }

    // Node's `Writable.writableNeedDrain` becomes `true` synchronously when `.write()` returns `false`.
    // A loop condition checking `!sink.writableNeedDrain` (or `sink.writableNeedDrain === false`) exits before any premature write.
    if let Some(test) = loop_test {
        let mut guarded_sinks = Vec::new();
        collect_negated_need_drain_sinks(test, &mut guarded_sinks);
        for guarded in guarded_sinks {
            let guarded_canon = local_env.resolve_alias(&guarded).to_string();
            let matching_writes: Vec<(usize, String)> = state
                .steps
                .iter()
                .enumerate()
                .filter_map(|(idx, step)| match step {
                    ExtractedStep::Write { sink_name, .. } if local_env.resolve_alias(sink_name) == guarded_canon => {
                        Some((idx, sink_name.clone()))
                    }
                    _ => None,
                })
                .collect();
            if let Some((_, sink_name)) = matching_writes.last().cloned() {
                for (idx, _) in &matching_writes {
                    mark_write_checked(&mut state, *idx);
                }
                state.steps.push(ExtractedStep::ConditionalExitOnFalse { sink_name });
            }
        }
    }

    // Check positive sink evidence for every sink written in the loop.
    let mut sink_names: Vec<String> = Vec::new();
    let mut sinks: Vec<SinkIr> = Vec::new();
    for step in &state.steps {
        let sink_name = match step {
            ExtractedStep::Write { sink_name, .. }
            | ExtractedStep::ConditionalDrain { sink_name, .. }
            | ExtractedStep::UnconditionalDrain { sink_name, .. }
            | ExtractedStep::ConditionalExitOnFalse { sink_name }
            | ExtractedStep::OptionalFlush { sink_name, .. }
            | ExtractedStep::SinkTerminate { sink_name, .. } => sink_name,
            ExtractedStep::HelperError(_) => continue,
        };
        if !sink_names.contains(sink_name) {
            sink_names.push(sink_name.clone());
        }
    }

    // Verify at least one written sink has stream evidence (and none is a known non-stream receiver).
    let mut any_valid_stream_sink = false;
    let is_streaming_pull = matches!(source_kind, SourceKind::ReadableStreamReader | SourceKind::AsyncIterable);
    for sname in &sink_names {
        let canon = local_env.resolve_alias(sname);
        if is_non_stream_receiver(canon, &local_env) {
            continue;
        }
        let mut evidence = Vec::new();
        if let Some(ty) = local_env.typed_sinks.get(canon) {
            evidence.push(format!("type `{ty}`"));
        }
        if let Some(ev) = local_env.lifecycle_evidence.get(canon) {
            evidence.extend(ev.iter().cloned());
        }
        if state.steps.iter().any(|st| matches!(st, ExtractedStep::Write { sink_name, return_checked: true, .. } if sink_name == sname)) {
            evidence.push("boolean .write() check".to_string());
        }
        if state
            .steps
            .iter()
            .any(|st| matches!(st, ExtractedStep::ConditionalDrain { sink_name, .. } | ExtractedStep::UnconditionalDrain { sink_name, .. } if sink_name == sname))
        {
            evidence.push("'drain' listener/wait".to_string());
        }
        if is_streaming_pull && evidence.is_empty() {
            evidence.push(format!("{} chunk write", source_kind.label()));
        }
        if !evidence.is_empty() {
            any_valid_stream_sink = true;
        }
        sinks.push(SinkIr { name: sname.clone(), evidence });
    }
    if !any_valid_stream_sink {
        return None;
    }

    // Remove non-stream sinks if mixed, or bail if primary write is non-stream.
    let first_write_idx = write_steps[0];
    let (primary_sink_name, primary_write_site) = match &state.steps[first_write_idx] {
        ExtractedStep::Write { sink_name, site, .. } => (sink_name.clone(), site.clone()),
        _ => unreachable!(),
    };
    if is_non_stream_receiver(local_env.resolve_alias(&primary_sink_name), &local_env) {
        return None;
    }

    // Check sink bound.
    if sinks.len() > MAX_SINKS && state.unknown_reason.is_none() {
        state.unknown_reason = Some(format!("loop writes to {} distinct sinks (exceeds {MAX_SINKS}-sink bound)", sinks.len()));
    }

    // Check callback service on any write.
    for step in &state.steps {
        if let ExtractedStep::Write { has_callback: true, sink_name, .. } = step
            && state.unknown_reason.is_none()
        {
            state.unknown_reason = Some(format!(
                "custom callback argument passed to `{sink_name}.write(...)` may service or gate backpressure outside the drain-event model"
            ));
        }
        if let ExtractedStep::HelperError(reason) = step
            && state.unknown_reason.is_none()
        {
            state.unknown_reason = Some(reason.clone());
        }
        if let ExtractedStep::ConditionalDrain { kind: DrainWaitKind::Unknown { reason }, .. }
        | ExtractedStep::UnconditionalDrain { kind: DrainWaitKind::Unknown { reason }, .. } = step
            && state.unknown_reason.is_none()
        {
            state.unknown_reason = Some(reason.clone());
        }
    }

    let primary_sink_idx = sinks.iter().position(|s| s.name == primary_sink_name).unwrap_or(0);
    let has_optional_flush = state.steps.iter().any(|s| matches!(s, ExtractedStep::OptionalFlush { .. }));
    let drain_site = state.steps.iter().find_map(|s| match s {
        ExtractedStep::ConditionalDrain { site, .. } | ExtractedStep::UnconditionalDrain { site, .. } => Some(site.clone()),
        _ => None,
    });

    // Build DrainCfg from the extracted steps.
    let cfg = build_cfg(&state.steps, &sinks);

    // Summarize discipline for display.
    let discipline = summarize_discipline(&state.steps, state.unknown_reason.as_deref());

    let mut source_digests = vec![(ctx.path.to_string(), ctx.digest.to_string())];
    for (p, d) in state.extra_digests {
        if !source_digests.iter().any(|(ep, _)| ep == &p) {
            source_digests.push((p, d));
        }
    }

    Some(DrainLoopIr {
        path: ctx.path.to_string(),
        source_digest: ctx.digest.to_string(),
        fn_name: fn_name.to_string(),
        loop_index,
        source_kind,
        source_bound,
        sinks,
        primary_sink_idx,
        loop_site: ctx.site(loop_span, "streaming write loop"),
        write_site: primary_write_site,
        drain_site,
        extra_sites: state.extra_sites,
        has_optional_flush,
        max_helper_frames: state.max_helper_frames,
        cfg,
        discipline,
        source_digests,
        unknown_reason: state.unknown_reason,
    })
}

fn is_non_stream_receiver(canon: &str, env: &ScopeEnv) -> bool {
    let root = canon.split('.').next().unwrap_or(canon);
    NON_STREAM_RECEIVERS.contains(&root) || env.non_stream_vars.contains(canon) || env.non_stream_vars.contains(root)
}

fn summarize_discipline(steps: &[ExtractedStep], unknown: Option<&str>) -> WriteDisciplineSummary {
    if let Some(reason) = unknown {
        return WriteDisciplineSummary::Unknown(reason.to_string());
    }
    let mut saw_checked = false;
    let mut saw_ignored = false;
    let mut certified: Option<(bool, usize)> = None;
    let mut bad_wait: Option<String> = None;

    for step in steps {
        match step {
            ExtractedStep::Write { return_checked, .. } => {
                if *return_checked {
                    saw_checked = true;
                } else {
                    saw_ignored = true;
                }
            }
            ExtractedStep::ConditionalDrain { kind, .. } | ExtractedStep::UnconditionalDrain { kind, .. } => match kind {
                DrainWaitKind::CertifiedDrain { raced_with_error, helper_frames } => {
                    certified = Some((*raced_with_error, *helper_frames));
                }
                DrainWaitKind::UnawaitedDrain { reason } => bad_wait = Some(reason.clone()),
                DrainWaitKind::WrongEmitter { actual_receiver, expected_receiver } => {
                    bad_wait = Some(format!("waits on `{actual_receiver}` instead of `{expected_receiver}`"));
                }
                DrainWaitKind::WrongEvent { event_name } => {
                    bad_wait = Some(format!("listens for `'{event_name}'` instead of `'drain'`"));
                }
                DrainWaitKind::TimerRace { timer_kind } => {
                    bad_wait = Some(format!("races `'drain'` against normally-resolving {timer_kind}"));
                }
                DrainWaitKind::Unknown { reason } => return WriteDisciplineSummary::Unknown(reason.clone()),
            },
            _ => {}
        }
    }

    if let Some(reason) = bad_wait {
        return WriteDisciplineSummary::CheckedWithoutDrainWait(reason);
    }
    if saw_ignored {
        return WriteDisciplineSummary::IgnoredReturn;
    }
    if let Some((raced_with_error, helper_frames)) = certified {
        return WriteDisciplineSummary::CheckedAndAwaitsDrainSameSink { raced_with_error, helper_frames };
    }
    if saw_checked {
        return WriteDisciplineSummary::CheckedWithoutDrainWait("no `'drain'` wait in false branch".to_string());
    }
    WriteDisciplineSummary::IgnoredReturn
}

fn build_cfg(steps: &[ExtractedStep], sinks: &[SinkIr]) -> DrainCfg {
    let mut edges: Vec<CfgEdge> = Vec::new();
    // Node 0: PullChunk -> next=1, exit=will be patched at the end.
    edges.push(CfgEdge::PullChunk { next: 1, exit: 0 });
    let mut idx = 0usize;
    while idx < steps.len() {
        match &steps[idx] {
            ExtractedStep::Write { sink_name, return_checked, site, .. } => {
                let sink_idx = sinks.iter().position(|s| &s.name == sink_name).unwrap_or(0);
                let next_node = edges.len() + 1;
                edges.push(CfgEdge::Write {
                    sink_idx,
                    return_kind: if *return_checked { WriteReturnKind::Checked } else { WriteReturnKind::Ignored },
                    next: next_node,
                    site: site.clone(),
                });
            }
            ExtractedStep::ConditionalDrain { sink_name, kind, site } => {
                let sink_idx = sinks.iter().position(|s| &s.name == sink_name).unwrap_or(0);
                let branch_node = edges.len();
                let wait_node = branch_node + 1;
                let after_node = branch_node + 2;
                edges.push(CfgEdge::BranchOnWriteResult { sink_idx, on_false: wait_node, on_true: after_node });
                edges.push(CfgEdge::DrainWait { sink_idx, kind: kind.clone(), next: after_node, site: site.clone() });
            }
            ExtractedStep::UnconditionalDrain { sink_name, kind, site } => {
                let sink_idx = sinks.iter().position(|s| &s.name == sink_name).unwrap_or(0);
                let next_node = edges.len() + 1;
                edges.push(CfgEdge::DrainWait { sink_idx, kind: kind.clone(), next: next_node, site: site.clone() });
            }
            ExtractedStep::ConditionalExitOnFalse { sink_name } => {
                let sink_idx = sinks.iter().position(|s| &s.name == sink_name).unwrap_or(0);
                let after_node = edges.len() + 1;
                // We patch `on_false` to the final exit node below via usize::MAX sentinel.
                edges.push(CfgEdge::BranchOnWriteResult { sink_idx, on_false: usize::MAX, on_true: after_node });
            }
            ExtractedStep::OptionalFlush { sink_name, site } => {
                let sink_idx = sinks.iter().position(|s| &s.name == sink_name).unwrap_or(0);
                let next_node = edges.len() + 1;
                edges.push(CfgEdge::OptionalFlush { sink_idx, next: next_node, site: site.clone() });
            }
            ExtractedStep::SinkTerminate { sink_name, site } => {
                let sink_idx = sinks.iter().position(|s| &s.name == sink_name).unwrap_or(0);
                let next_node = edges.len() + 1;
                edges.push(CfgEdge::SinkTerminate { sink_idx, next: next_node, site: site.clone() });
            }
            ExtractedStep::HelperError(_) => {}
        }
        idx += 1;
    }

    // Jump back to entry (node 0).
    edges.push(CfgEdge::Jump { next: 0 });
    let exit_node = edges.len();
    edges.push(CfgEdge::Exit);

    // Patch exit targets.
    if let CfgEdge::PullChunk { exit, .. } = &mut edges[0] {
        *exit = exit_node;
    }
    for edge in &mut edges {
        match edge {
            CfgEdge::BranchOnWriteResult { on_false, .. } if *on_false == usize::MAX => {
                *on_false = exit_node;
            }
            CfgEdge::Jump { next } if *next == usize::MAX => {
                *next = exit_node;
            }
            _ => {}
        }
    }

    DrainCfg { entry: 0, edges }
}

// ---------------------------------------------------------------------------
// Statement Lowering inside a Loop Body (and Inlined Write Helpers)
// ---------------------------------------------------------------------------

fn extract_loop_stmts<'a>(
    ctx: &FileCtx<'a>,
    stmts: &'a [Statement<'a>],
    env: &mut ScopeEnv,
    state: &mut LoopExtractionState,
    frame_depth: usize,
    call_is_awaited: bool,
) {
    let mut i = 0;
    while i < stmts.len() {
        let stmt = &stmts[i];
        match stmt {
            Statement::BlockStatement(b) => {
                extract_loop_stmts(ctx, &b.body, env, state, frame_depth, call_is_awaited);
            }
            Statement::TryStatement(t) => {
                extract_loop_stmts(ctx, &t.block.body, env, state, frame_depth, call_is_awaited);
            }
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    let Some(init) = &d.init else { continue };
                    let lhs = binding_ident_name(&d.id);
                    if let Some(ref name) = lhs {
                        if let Expression::Identifier(rhs) = unwrap_expr(init) {
                            env.aliases.insert(name.clone(), rhs.name.to_string());
                        } else if let Expression::StringLiteral(s) = unwrap_expr(init)
                            && let Some(val) = s.value.as_str()
                        {
                            env.const_strings.insert(name.clone(), val.to_string());
                        }
                    }
                    if let Some(w) = try_extract_write_expr(ctx, init, lhs.clone(), env, state, frame_depth, call_is_awaited) {
                        let step_idx = state.steps.len();
                        let sink_name = w.0.clone();
                        state.steps.push(ExtractedStep::Write {
                            sink_name: sink_name.clone(),
                            return_checked: false,
                            has_callback: w.1,
                            site: w.2,
                        });
                        if let Some(var_name) = lhs {
                            state.write_result_vars.insert(var_name, (sink_name, step_idx));
                        }
                    } else if let Some(ref var_name) = lhs {
                        // Record local promise variables if constructed inside loop.
                        if let Some(pb) = classify_promise_expr(ctx, init, env, frame_depth) {
                            env.promise_vars.insert(var_name.clone(), pb);
                        }
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                extract_loop_expr_stmt(ctx, &es.expression, env, state, frame_depth, call_is_awaited);
            }
            Statement::IfStatement(if_stmt) => {
                if handle_if_statement(ctx, if_stmt, &stmts[i + 1..], env, state, frame_depth, call_is_awaited) {
                    // Consumed remaining statements after `if (ok) continue; <drain wait>`.
                    break;
                }
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    extract_loop_expr_stmt(ctx, arg, env, state, frame_depth, call_is_awaited);
                }
            }
            _ => {}
        }
        i += 1;
    }
}

fn extract_loop_expr_stmt<'a>(
    ctx: &FileCtx<'a>,
    expr: &'a Expression<'a>,
    env: &mut ScopeEnv,
    state: &mut LoopExtractionState,
    frame_depth: usize,
    call_is_awaited: bool,
) {
    match unwrap_expr(expr) {
        // Assignment: `canContinue = sink.write(chunk)`
        Expression::AssignmentExpression(assign) => {
            let lhs = match &assign.left {
                AssignmentTarget::AssignmentTargetIdentifier(id) => Some(id.name.to_string()),
                _ => None,
            };
            if let Some((sink_name, has_cb, site)) =
                try_extract_write_expr(ctx, &assign.right, lhs.clone(), env, state, frame_depth, call_is_awaited)
            {
                let step_idx = state.steps.len();
                state.steps.push(ExtractedStep::Write { sink_name: sink_name.clone(), return_checked: false, has_callback: has_cb, site });
                if let Some(var_name) = lhs {
                    state.write_result_vars.insert(var_name, (sink_name, step_idx));
                }
            }
        }
        // Short-circuit: `ok || (await waitForDrain(sink))` or `!ok && (await waitForDrain(sink))` or `sink.write(chunk) || (await ...)`
        Expression::LogicalExpression(log) => {
            if matches!(log.operator, LogicalOperator::Or) {
                if let Some((sink_name, has_cb, site)) =
                    try_extract_write_expr(ctx, &log.left, None, env, state, frame_depth, call_is_awaited)
                {
                    state.steps.push(ExtractedStep::Write {
                        sink_name: sink_name.clone(),
                        return_checked: true,
                        has_callback: has_cb,
                        site,
                    });
                    let (kind, wait_site) = analyze_drain_expr(ctx, &log.right, &sink_name, env, frame_depth, call_is_awaited, state);
                    state.steps.push(ExtractedStep::ConditionalDrain { sink_name, kind, site: wait_site });
                    return;
                }
                if let Some((sink_name, step_idx)) = match_positive_write_test(&log.left, state) {
                    mark_write_checked(state, step_idx);
                    let (kind, wait_site) = analyze_drain_expr(ctx, &log.right, &sink_name, env, frame_depth, call_is_awaited, state);
                    state.steps.push(ExtractedStep::ConditionalDrain { sink_name, kind, site: wait_site });
                }
            } else if matches!(log.operator, LogicalOperator::And) {
                if let Some((sink_name, has_cb, site)) =
                    match_negated_inline_write(ctx, &log.left, env, state, frame_depth, call_is_awaited)
                {
                    state.steps.push(ExtractedStep::Write {
                        sink_name: sink_name.clone(),
                        return_checked: true,
                        has_callback: has_cb,
                        site,
                    });
                    let (kind, wait_site) = analyze_drain_expr(ctx, &log.right, &sink_name, env, frame_depth, call_is_awaited, state);
                    state.steps.push(ExtractedStep::ConditionalDrain { sink_name, kind, site: wait_site });
                    return;
                }
                if let Some((sink_name, step_idx)) = match_negated_write_test(&log.left, state) {
                    mark_write_checked(state, step_idx);
                    let (kind, wait_site) = analyze_drain_expr(ctx, &log.right, &sink_name, env, frame_depth, call_is_awaited, state);
                    state.steps.push(ExtractedStep::ConditionalDrain { sink_name, kind, site: wait_site });
                }
            }
        }
        // Ternary: `ok ? undefined : await waitForDrain(sink)`
        Expression::ConditionalExpression(cond) => {
            if let Some((sink_name, step_idx)) = match_positive_write_test(&cond.test, state) {
                mark_write_checked(state, step_idx);
                let (kind, wait_site) = analyze_drain_expr(ctx, &cond.alternate, &sink_name, env, frame_depth, call_is_awaited, state);
                state.steps.push(ExtractedStep::ConditionalDrain { sink_name, kind, site: wait_site });
                return;
            }
            if let Some((sink_name, step_idx)) = match_negated_write_test(&cond.test, state) {
                mark_write_checked(state, step_idx);
                let (kind, wait_site) = analyze_drain_expr(ctx, &cond.consequent, &sink_name, env, frame_depth, call_is_awaited, state);
                state.steps.push(ExtractedStep::ConditionalDrain { sink_name, kind, site: wait_site });
            }
        }
        // `await writeChunk(sink, chunk)` or `await waitForDrain(sink)`
        Expression::AwaitExpression(aw) => {
            if try_inline_write_helper_call(ctx, &aw.argument, env, state, frame_depth, true) {
                return;
            }
            // Check if awaiting a direct drain promise unconditionally after a write.
            if let Some(last_sink) = last_written_sink(state)
                && looks_like_drain_wait_expr(ctx, &aw.argument, env)
            {
                let (kind, wait_site) = analyze_drain_expr(ctx, expr, &last_sink, env, frame_depth, call_is_awaited, state);
                state.steps.push(ExtractedStep::UnconditionalDrain { sink_name: last_sink, kind, site: wait_site });
            }
        }
        // Direct call: `sink.write(chunk)`, `flushable.flush()`, `sink.end()`, or unawaited `writeChunk(sink, chunk)`
        Expression::CallExpression(call) => {
            if let Some((sink_name, has_cb, site)) = try_extract_direct_write_call(ctx, call, env) {
                state.steps.push(ExtractedStep::Write { sink_name, return_checked: false, has_callback: has_cb, site });
                return;
            }
            if let Some((recv, method)) = member_callee_parts(&call.callee) {
                let canon = env.resolve_alias(&recv).to_string();
                if method == "flush" {
                    state.steps.push(ExtractedStep::OptionalFlush { sink_name: canon, site: ctx.site(call.span, "optional flush") });
                    return;
                }
                if matches!(method.as_str(), "end" | "destroy") {
                    state.steps.push(ExtractedStep::SinkTerminate { sink_name: canon, site: ctx.site(call.span, "sink close") });
                    return;
                }
            }
            // Unawaited local write-wrapper helper: `writeChunk(sink, chunk)`
            let _ = try_inline_write_helper_call(ctx, expr, env, state, frame_depth, false);
        }
        _ => {}
    }
}

/// Handles `if` statements inside a loop body. Returns `true` if `tail` statements after the `if`
/// were consumed (for the `if (ok) continue; await waitForDrain(sink)` idiom).
fn handle_if_statement<'a>(
    ctx: &FileCtx<'a>,
    if_stmt: &'a oxc_ast::ast::IfStatement<'a>,
    tail: &'a [Statement<'a>],
    env: &mut ScopeEnv,
    state: &mut LoopExtractionState,
    frame_depth: usize,
    call_is_awaited: bool,
) -> bool {
    // Pattern 1: `if (typeof flushable.flush === 'function') { flushable.flush(); }`
    if is_flush_guard_if(if_stmt, env) {
        if let Some((sink_name, site)) = extract_flush_in_stmt(ctx, &if_stmt.consequent, env) {
            state.steps.push(ExtractedStep::OptionalFlush { sink_name, site });
        }
        return false;
    }

    // Pattern 2: `if (done) { ... break; }` (exit-guard branch — ignore writes that only happen before breaking unless there is a prior write!)
    if is_loop_exit_guard(&if_stmt.consequent) && if_stmt.alternate.is_none() {
        // Check if this is `if (!ok) break;` (exiting the loop when write returns false)!
        if let Some((sink_name, step_idx)) = match_negated_write_test(&if_stmt.test, state) {
            mark_write_checked(state, step_idx);
            state.steps.push(ExtractedStep::ConditionalExitOnFalse { sink_name });
            return false;
        }
        if let Some((sink_name, has_cb, site)) = match_negated_inline_write(ctx, &if_stmt.test, env, state, frame_depth, call_is_awaited) {
            state.steps.push(ExtractedStep::Write { sink_name: sink_name.clone(), return_checked: true, has_callback: has_cb, site });
            state.steps.push(ExtractedStep::ConditionalExitOnFalse { sink_name });
            return false;
        }
        // `if (sink.writableNeedDrain) break;` exits immediately after `.write()` returned `false`.
        if let Some(guarded) = match_positive_need_drain(&if_stmt.test) {
            let guarded_canon = env.resolve_alias(&guarded).to_string();
            let matching_writes: Vec<(usize, String)> = state
                .steps
                .iter()
                .enumerate()
                .filter_map(|(idx, step)| match step {
                    ExtractedStep::Write { sink_name, .. } if env.resolve_alias(sink_name) == guarded_canon => {
                        Some((idx, sink_name.clone()))
                    }
                    _ => None,
                })
                .collect();
            if let Some((_, sink_name)) = matching_writes.last().cloned() {
                for (idx, _) in &matching_writes {
                    mark_write_checked(state, *idx);
                }
                state.steps.push(ExtractedStep::ConditionalExitOnFalse { sink_name });
                return false;
            }
        }
        // Ordinary `if (done) { writable.end(); break; }`: does NOT execute on non-final iterations.
        return false;
    }

    // Pattern 3: `if (!sink.write(chunk)) { <drain wait> }` or `if (sink.write(chunk) === false) { ... }`
    if let Some((sink_name, has_cb, site)) = match_negated_inline_write(ctx, &if_stmt.test, env, state, frame_depth, call_is_awaited) {
        state.steps.push(ExtractedStep::Write { sink_name: sink_name.clone(), return_checked: true, has_callback: has_cb, site });
        let (kind, wait_site) = analyze_drain_stmt(ctx, &if_stmt.consequent, &sink_name, env, frame_depth, call_is_awaited, state);
        state.steps.push(ExtractedStep::ConditionalDrain { sink_name, kind, site: wait_site });
        return false;
    }

    // Pattern 4: `if (sink.write(chunk)) { ... } else { <drain wait> }`
    if let Some((sink_name, has_cb, site)) = try_extract_write_expr(ctx, &if_stmt.test, None, env, state, frame_depth, call_is_awaited) {
        state.steps.push(ExtractedStep::Write { sink_name: sink_name.clone(), return_checked: true, has_callback: has_cb, site });
        if let Some(alt) = &if_stmt.alternate {
            let (kind, wait_site) = analyze_drain_stmt(ctx, alt, &sink_name, env, frame_depth, call_is_awaited, state);
            state.steps.push(ExtractedStep::ConditionalDrain { sink_name, kind, site: wait_site });
        } else if stmt_ends_with_continue(&if_stmt.consequent) && !tail.is_empty() {
            let (kind, wait_site) = analyze_drain_stmts(ctx, tail, &sink_name, env, frame_depth, call_is_awaited, state);
            state.steps.push(ExtractedStep::ConditionalDrain { sink_name, kind, site: wait_site });
            return true;
        }
        return false;
    }

    // Pattern 5: `if (!canContinue) { <drain wait> }` or `if (canContinue === false) { ... }`
    if let Some((sink_name, step_idx)) = match_negated_write_test(&if_stmt.test, state) {
        mark_write_checked(state, step_idx);
        let (kind, wait_site) = analyze_drain_stmt(ctx, &if_stmt.consequent, &sink_name, env, frame_depth, call_is_awaited, state);
        state.steps.push(ExtractedStep::ConditionalDrain { sink_name, kind, site: wait_site });
        return false;
    }

    // Pattern 6: `if (sink.writableNeedDrain) { <drain wait> }` right after a write on the same sink
    if let Some(sink_name) = match_need_drain_prop(&if_stmt.test, env)
        && let Some(step_idx) = last_write_idx_for_sink(state, &sink_name)
    {
        mark_write_checked(state, step_idx);
        let (kind, wait_site) = analyze_drain_stmt(ctx, &if_stmt.consequent, &sink_name, env, frame_depth, call_is_awaited, state);
        state.steps.push(ExtractedStep::ConditionalDrain { sink_name, kind, site: wait_site });
        return false;
    }

    // Pattern 7: `if (canContinue) { continue; } <drain wait>` or `if (canContinue) { ... } else { <drain wait> }`
    if let Some((sink_name, step_idx)) = match_positive_write_test(&if_stmt.test, state) {
        if let Some(alt) = &if_stmt.alternate {
            mark_write_checked(state, step_idx);
            let (kind, wait_site) = analyze_drain_stmt(ctx, alt, &sink_name, env, frame_depth, call_is_awaited, state);
            state.steps.push(ExtractedStep::ConditionalDrain { sink_name, kind, site: wait_site });
            return false;
        }
        if stmt_ends_with_continue(&if_stmt.consequent) && !tail.is_empty() {
            mark_write_checked(state, step_idx);
            let (kind, wait_site) = analyze_drain_stmts(ctx, tail, &sink_name, env, frame_depth, call_is_awaited, state);
            state.steps.push(ExtractedStep::ConditionalDrain { sink_name, kind, site: wait_site });
            return true;
        }
    }

    // General nested `if` body (e.g. `if (value) { sink.write(value); }` or `if (chunk.length > 0) { ... }`):
    let cons_stmts: &[Statement<'a>] = match &if_stmt.consequent {
        Statement::BlockStatement(b) => &b.body,
        other => std::slice::from_ref(other),
    };
    extract_loop_stmts(ctx, cons_stmts, env, state, frame_depth, call_is_awaited);
    if let Some(alt) = &if_stmt.alternate {
        let alt_stmts: &[Statement<'a>] = match alt {
            Statement::BlockStatement(b) => &b.body,
            other => std::slice::from_ref(other),
        };
        extract_loop_stmts(ctx, alt_stmts, env, state, frame_depth, call_is_awaited);
    }
    false
}

fn mark_write_checked(state: &mut LoopExtractionState, step_idx: usize) {
    if let Some(ExtractedStep::Write { return_checked, .. }) = state.steps.get_mut(step_idx) {
        *return_checked = true;
    }
}

fn last_written_sink(state: &LoopExtractionState) -> Option<String> {
    state.steps.iter().rev().find_map(|s| match s {
        ExtractedStep::Write { sink_name, .. } => Some(sink_name.clone()),
        _ => None,
    })
}

fn last_write_idx_for_sink(state: &LoopExtractionState, sink_name: &str) -> Option<usize> {
    state.steps.iter().enumerate().rev().find_map(|(i, s)| match s {
        ExtractedStep::Write { sink_name: sn, .. } if sn == sink_name => Some(i),
        _ => None,
    })
}

fn is_loop_exit_guard(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::BreakStatement(_) | Statement::ReturnStatement(_) | Statement::ThrowStatement(_) => true,
        Statement::BlockStatement(b) => b
            .body
            .last()
            .is_some_and(|s| matches!(s, Statement::BreakStatement(_) | Statement::ReturnStatement(_) | Statement::ThrowStatement(_))),
        _ => false,
    }
}

fn stmt_ends_with_continue(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ContinueStatement(_) => true,
        Statement::BlockStatement(b) => matches!(b.body.last(), Some(Statement::ContinueStatement(_))),
        _ => false,
    }
}

fn is_flush_guard_if(if_stmt: &oxc_ast::ast::IfStatement<'_>, env: &ScopeEnv) -> bool {
    let test_is_flush = match unwrap_expr(&if_stmt.test) {
        Expression::BinaryExpression(b) => expr_mentions_prop(&b.left, "flush") || expr_mentions_prop(&b.right, "flush"),
        other => expr_mentions_prop(other, "flush"),
    };
    test_is_flush && extract_flush_in_stmt_only_check(&if_stmt.consequent, env)
}

fn expr_mentions_prop(expr: &Expression<'_>, prop: &str) -> bool {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(m) => m.property.name == prop,
        Expression::UnaryExpression(u) => expr_mentions_prop(&u.argument, prop),
        _ => false,
    }
}

fn extract_flush_in_stmt_only_check(stmt: &Statement<'_>, _env: &ScopeEnv) -> bool {
    let stmts: &[Statement<'_>] = match stmt {
        Statement::BlockStatement(b) => &b.body,
        other => std::slice::from_ref(other),
    };
    stmts.len() == 1
        && matches!(&stmts[0], Statement::ExpressionStatement(es)
            if matches!(unwrap_expr(&es.expression), Expression::CallExpression(c)
                if matches!(member_callee_parts(&c.callee), Some((_, m)) if m == "flush")))
}

fn extract_flush_in_stmt(ctx: &FileCtx<'_>, stmt: &Statement<'_>, env: &ScopeEnv) -> Option<(String, DrainSite)> {
    let stmts: &[Statement<'_>] = match stmt {
        Statement::BlockStatement(b) => &b.body,
        other => std::slice::from_ref(other),
    };
    if let Some(Statement::ExpressionStatement(es)) = stmts.first()
        && let Expression::CallExpression(c) = unwrap_expr(&es.expression)
        && let Some((recv, m)) = member_callee_parts(&c.callee)
        && m == "flush"
    {
        return Some((env.resolve_alias(&recv).to_string(), ctx.site(c.span, "optional flush")));
    }
    None
}

// ---------------------------------------------------------------------------
// Direct `.write(...)` and Write-Wrapper Helper Extraction
// ---------------------------------------------------------------------------

fn try_extract_write_expr<'a>(
    ctx: &FileCtx<'a>,
    expr: &'a Expression<'a>,
    _lhs: Option<String>,
    env: &ScopeEnv,
    state: &mut LoopExtractionState,
    frame_depth: usize,
    call_is_awaited: bool,
) -> Option<(String, bool, DrainSite)> {
    // Do NOT match `await writer.write(chunk)` (Web WritableStreamDefaultWriter returns Promise<void>).
    if matches!(unwrap_expr(expr), Expression::AwaitExpression(_)) {
        return None;
    }
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return None };
    if let Some(direct) = try_extract_direct_write_call(ctx, call, env) {
        return Some(direct);
    }
    // Check if calling a local boolean-returning write helper `return sink.write(chunk)`.
    if let Expression::Identifier(callee) = unwrap_expr(&call.callee)
        && let Some(helper) = ctx.helpers.get(callee.name.as_str())
        && !helper.is_async
    {
        if frame_depth >= MAX_HELPER_FRAMES {
            state.steps.push(ExtractedStep::HelperError(format!(
                "helper call chain exceeded {MAX_HELPER_FRAMES}-frame bound at `{}`",
                callee.name
            )));
            return None;
        }
        let next_depth = frame_depth + 1;
        state.max_helper_frames = state.max_helper_frames.max(next_depth);
        let mapped_env = bind_helper_call_env(helper, &call.arguments, env);
        let ret_expr = single_returned_expr(&helper.body)?;
        let _ = call_is_awaited;
        if let Some((sink_name, has_cb, _)) = try_extract_write_expr(ctx, ret_expr, None, &mapped_env, state, next_depth, false) {
            state.extra_sites.push(ctx.site(helper.span, format!("write helper `{}`", helper.name)));
            return Some((sink_name, has_cb, ctx.site(call.span, "write via helper")));
        }
    }
    None
}

fn try_extract_direct_write_call(
    ctx: &FileCtx<'_>,
    call: &oxc_ast::ast::CallExpression<'_>,
    env: &ScopeEnv,
) -> Option<(String, bool, DrainSite)> {
    let (recv, method) = member_callee_parts(&call.callee)?;
    if method != "write" || call.arguments.is_empty() {
        return None;
    }
    let canon = env.resolve_alias(&recv).to_string();
    if is_non_stream_receiver(&canon, env) {
        return None;
    }
    // Reject `Buffer.write(str, offset, ...)` where 2nd arg is a numeric offset.
    if call.arguments.len() >= 2
        && let Some(arg1) = call.arguments[1].as_expression()
        && matches!(unwrap_expr(arg1), Expression::NumericLiteral(_))
    {
        return None;
    }
    let has_callback = has_write_callback_arg(&call.arguments, env);
    Some((canon, has_callback, ctx.site(call.span, "stream .write()")))
}

fn has_write_callback_arg(args: &[Argument<'_>], env: &ScopeEnv) -> bool {
    // Node `writable.write(chunk[, encoding][, callback])`
    let candidate = match args.len() {
        0 | 1 => return false,
        2 => args[1].as_expression(),
        _ => args[2].as_expression(),
    };
    let Some(expr) = candidate else { return false };
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_) => true,
        Expression::StringLiteral(_) | Expression::NullLiteral(_) => false,
        Expression::Identifier(id) if id.name == "undefined" => false,
        Expression::Identifier(id) => {
            // If it's a known string constant (encoding like 'utf8'), it's not a callback.
            if env.const_strings.contains_key(id.name.as_str()) {
                return false;
            }
            // With 3 args, arg[2] is always the callback position in Node Writable.write.
            if args.len() >= 3 {
                return true;
            }
            // With 2 args, a local function identifier is a callback.
            env.local_fn_names.contains(id.name.as_str())
        }
        _ => args.len() >= 3,
    }
}

/// Attempts to inline a local (or cross-file) write-wrapper helper such as `await writeChunk(sink, value)`.
fn try_inline_write_helper_call<'a>(
    ctx: &FileCtx<'a>,
    call_expr: &'a Expression<'a>,
    env: &ScopeEnv,
    state: &mut LoopExtractionState,
    frame_depth: usize,
    call_is_awaited: bool,
) -> bool {
    let Expression::CallExpression(call) = unwrap_expr(call_expr) else { return false };
    let Expression::Identifier(callee) = unwrap_expr(&call.callee) else { return false };
    let callee_name = callee.name.as_str();

    if let Some(helper) = ctx.helpers.get(callee_name) {
        if !helper_body_mentions_write(&helper.body, ctx.text) {
            return false;
        }
        if frame_depth >= MAX_HELPER_FRAMES {
            state
                .steps
                .push(ExtractedStep::HelperError(format!("helper call chain exceeded {MAX_HELPER_FRAMES}-frame bound at `{callee_name}`")));
            return true;
        }
        let next_depth = frame_depth + 1;
        state.max_helper_frames = state.max_helper_frames.max(next_depth);
        state.extra_sites.push(ctx.site(helper.span, format!("write helper `{}`", helper.name)));
        let mut mapped_env = bind_helper_call_env(helper, &call.arguments, env);
        let before_len = state.steps.len();
        match helper.body {
            HelperBody::Block(block) => {
                extract_loop_stmts(ctx, &block.statements, &mut mapped_env, state, next_depth, call_is_awaited);
            }
            HelperBody::Expr(expr) => {
                extract_loop_expr_stmt(ctx, expr, &mut mapped_env, state, next_depth, call_is_awaited);
            }
        }
        // If helper was called WITHOUT `await`, any certified drain wait inside it is unawaited!
        if !call_is_awaited {
            for step in &mut state.steps[before_len..] {
                if let ExtractedStep::ConditionalDrain { kind, .. } | ExtractedStep::UnconditionalDrain { kind, .. } = step
                    && matches!(kind, DrainWaitKind::CertifiedDrain { .. })
                {
                    *kind = DrainWaitKind::UnawaitedDrain { reason: format!("call to `{callee_name}(...)` is not awaited") };
                }
            }
        }
        return state.steps.len() > before_len;
    }

    // Cross-file imported write helper.
    if let Some((target_path, export_name)) = ctx.imports.local_imports.get(callee_name)
        && let Some(ext) = ctx.exported_helpers.get(&(target_path.clone(), export_name.clone()))
        && ext.contains_write
    {
        if frame_depth >= MAX_HELPER_FRAMES {
            state
                .steps
                .push(ExtractedStep::HelperError(format!("helper call chain exceeded {MAX_HELPER_FRAMES}-frame bound at `{callee_name}`")));
            return true;
        }
        let next_depth = frame_depth + 1;
        state.max_helper_frames = state.max_helper_frames.max(next_depth);
        state.extra_digests.insert(ext.path.clone(), ext.digest.clone());
        return inline_cross_file_write_helper(ext, &call.arguments, env, state, next_depth, call_is_awaited);
    }

    false
}

fn inline_cross_file_write_helper(
    ext: &CrossFileHelper,
    args: &[Argument<'_>],
    env: &ScopeEnv,
    state: &mut LoopExtractionState,
    next_depth: usize,
    call_is_awaited: bool,
) -> bool {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(&ext.path).unwrap_or_default();
    let parsed = Parser::new(&allocator, &ext.source_snippet, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return false;
    }
    let lines = LineIndex::new(&ext.source_snippet);
    let imports = ImportTable::default();
    let mut helpers = BTreeMap::new();
    let mut sub_env = ScopeEnv::new();
    collect_top_helpers_and_env(&parsed.program.body, &mut helpers, &mut sub_env);
    let empty_exp = BTreeMap::new();
    let sub_ctx = FileCtx {
        path: &ext.path,
        text: &ext.source_snippet,
        digest: &ext.digest,
        lines: &lines,
        imports: &imports,
        helpers: &helpers,
        exported_helpers: &empty_exp,
    };
    let Some(helper) = helpers.values().next() else { return false };
    let mut mapped_env = bind_helper_call_env(helper, args, env);
    let before_len = state.steps.len();
    match helper.body {
        HelperBody::Block(block) => {
            extract_loop_stmts(&sub_ctx, &block.statements, &mut mapped_env, state, next_depth, call_is_awaited);
        }
        HelperBody::Expr(expr) => {
            extract_loop_expr_stmt(&sub_ctx, expr, &mut mapped_env, state, next_depth, call_is_awaited);
        }
    }
    if !call_is_awaited {
        for step in &mut state.steps[before_len..] {
            if let ExtractedStep::ConditionalDrain { kind, .. } | ExtractedStep::UnconditionalDrain { kind, .. } = step
                && matches!(kind, DrainWaitKind::CertifiedDrain { .. })
            {
                *kind = DrainWaitKind::UnawaitedDrain { reason: format!("call to `{}(...)` is not awaited", helper.name) };
            }
        }
    }
    state.steps.len() > before_len
}

fn helper_body_mentions_write(body: &HelperBody<'_>, text: &str) -> bool {
    match body {
        HelperBody::Block(b) => span_text(text, b.span).contains(".write("),
        HelperBody::Expr(e) => span_text(text, e.span()).contains(".write("),
    }
}

fn bind_helper_call_env(helper: &LocalHelperDef<'_>, args: &[Argument<'_>], caller_env: &ScopeEnv) -> ScopeEnv {
    let mut env = caller_env.clone();
    for (idx, param) in helper.params.iter().enumerate() {
        let Some(arg_expr) = args.get(idx).and_then(Argument::as_expression) else { continue };
        match param {
            ParamBinding::Ident(p_name) => {
                if let Some(arg_path) = receiver_path(arg_expr) {
                    let canon = caller_env.resolve_alias(&arg_path).to_string();
                    env.aliases.insert(p_name.clone(), canon.clone());
                    if let Some(mon) = caller_env.monitors.get(&arg_path).or_else(|| caller_env.monitors.get(&canon)) {
                        env.monitors.insert(p_name.clone(), mon.clone());
                    }
                    if let Some(pb) = caller_env.promise_vars.get(&arg_path).or_else(|| caller_env.promise_vars.get(&canon)) {
                        env.promise_vars.insert(p_name.clone(), pb.clone());
                    }
                } else if let Some(s) = string_literal_value(arg_expr, caller_env) {
                    env.const_strings.insert(p_name.clone(), s);
                }
            }
            ParamBinding::ObjectKeys(pairs) => {
                if let Expression::ObjectExpression(obj) = unwrap_expr(arg_expr) {
                    for (prop_key, local_name) in pairs {
                        for prop in &obj.properties {
                            if let ObjectPropertyKind::ObjectProperty(p) = prop
                                && prop_key_name(&p.key).as_deref() == Some(prop_key.as_str())
                                && let Some(val_path) = receiver_path(&p.value)
                            {
                                let canon = caller_env.resolve_alias(&val_path).to_string();
                                env.aliases.insert(local_name.clone(), canon);
                            }
                        }
                    }
                }
            }
            ParamBinding::Other => {}
        }
    }
    env
}

// ---------------------------------------------------------------------------
// Write-Result Condition Matchers
// ---------------------------------------------------------------------------

fn match_negated_inline_write<'a>(
    ctx: &FileCtx<'a>,
    test: &'a Expression<'a>,
    env: &ScopeEnv,
    state: &mut LoopExtractionState,
    frame_depth: usize,
    call_is_awaited: bool,
) -> Option<(String, bool, DrainSite)> {
    match unwrap_expr(test) {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            try_extract_write_expr(ctx, &u.argument, None, env, state, frame_depth, call_is_awaited)
        }
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            if matches!(unwrap_expr(&b.right), Expression::BooleanLiteral(bl) if !bl.value) {
                return try_extract_write_expr(ctx, &b.left, None, env, state, frame_depth, call_is_awaited);
            }
            if matches!(unwrap_expr(&b.left), Expression::BooleanLiteral(bl) if !bl.value) {
                return try_extract_write_expr(ctx, &b.right, None, env, state, frame_depth, call_is_awaited);
            }
            None
        }
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality) => {
            if matches!(unwrap_expr(&b.right), Expression::BooleanLiteral(bl) if bl.value) {
                return try_extract_write_expr(ctx, &b.left, None, env, state, frame_depth, call_is_awaited);
            }
            if matches!(unwrap_expr(&b.left), Expression::BooleanLiteral(bl) if bl.value) {
                return try_extract_write_expr(ctx, &b.right, None, env, state, frame_depth, call_is_awaited);
            }
            None
        }
        _ => None,
    }
}

fn collect_negated_need_drain_sinks(expr: &Expression<'_>, out: &mut Vec<String>) {
    match expr.without_parentheses() {
        Expression::LogicalExpression(l) if matches!(l.operator, LogicalOperator::And) => {
            collect_negated_need_drain_sinks(&l.left, out);
            collect_negated_need_drain_sinks(&l.right, out);
        }
        Expression::UnaryExpression(u) if matches!(u.operator, UnaryOperator::LogicalNot) => {
            if let Some(sink) = match_need_drain_member(&u.argument) {
                out.push(sink);
            }
        }
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            if matches!(b.right.without_parentheses(), Expression::BooleanLiteral(bl) if !bl.value)
                && let Some(sink) = match_need_drain_member(&b.left)
            {
                out.push(sink);
            } else if matches!(b.left.without_parentheses(), Expression::BooleanLiteral(bl) if !bl.value)
                && let Some(sink) = match_need_drain_member(&b.right)
            {
                out.push(sink);
            }
        }
        _ => {}
    }
}

fn match_positive_need_drain(expr: &Expression<'_>) -> Option<String> {
    match expr.without_parentheses() {
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            if matches!(b.right.without_parentheses(), Expression::BooleanLiteral(bl) if bl.value) {
                return match_need_drain_member(&b.left);
            }
            if matches!(b.left.without_parentheses(), Expression::BooleanLiteral(bl) if bl.value) {
                return match_need_drain_member(&b.right);
            }
            None
        }
        other => match_need_drain_member(other),
    }
}

fn match_need_drain_member(expr: &Expression<'_>) -> Option<String> {
    match expr.without_parentheses() {
        Expression::StaticMemberExpression(m) if m.property.name.as_str() == "writableNeedDrain" => receiver_path(&m.object),
        _ => None,
    }
}

fn match_negated_write_test(test: &Expression<'_>, state: &LoopExtractionState) -> Option<(String, usize)> {
    match unwrap_expr(test) {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            let Expression::Identifier(id) = unwrap_expr(&u.argument) else { return None };
            state.write_result_vars.get(id.name.as_str()).cloned()
        }
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            if matches!(unwrap_expr(&b.right), Expression::BooleanLiteral(bl) if !bl.value)
                && let Expression::Identifier(id) = unwrap_expr(&b.left)
            {
                return state.write_result_vars.get(id.name.as_str()).cloned();
            }
            if matches!(unwrap_expr(&b.left), Expression::BooleanLiteral(bl) if !bl.value)
                && let Expression::Identifier(id) = unwrap_expr(&b.right)
            {
                return state.write_result_vars.get(id.name.as_str()).cloned();
            }
            None
        }
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality) => {
            if matches!(unwrap_expr(&b.right), Expression::BooleanLiteral(bl) if bl.value)
                && let Expression::Identifier(id) = unwrap_expr(&b.left)
            {
                return state.write_result_vars.get(id.name.as_str()).cloned();
            }
            if matches!(unwrap_expr(&b.left), Expression::BooleanLiteral(bl) if bl.value)
                && let Expression::Identifier(id) = unwrap_expr(&b.right)
            {
                return state.write_result_vars.get(id.name.as_str()).cloned();
            }
            None
        }
        _ => None,
    }
}

fn match_positive_write_test(test: &Expression<'_>, state: &LoopExtractionState) -> Option<(String, usize)> {
    match unwrap_expr(test) {
        Expression::Identifier(id) => state.write_result_vars.get(id.name.as_str()).cloned(),
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            if matches!(unwrap_expr(&b.right), Expression::BooleanLiteral(bl) if bl.value)
                && let Expression::Identifier(id) = unwrap_expr(&b.left)
            {
                return state.write_result_vars.get(id.name.as_str()).cloned();
            }
            if matches!(unwrap_expr(&b.left), Expression::BooleanLiteral(bl) if bl.value)
                && let Expression::Identifier(id) = unwrap_expr(&b.right)
            {
                return state.write_result_vars.get(id.name.as_str()).cloned();
            }
            None
        }
        _ => None,
    }
}

fn match_need_drain_prop(test: &Expression<'_>, env: &ScopeEnv) -> Option<String> {
    if let Expression::StaticMemberExpression(m) = unwrap_expr(test)
        && m.property.name == "writableNeedDrain"
        && let Some(recv) = receiver_path(&m.object)
    {
        return Some(env.resolve_alias(&recv).to_string());
    }
    None
}

// ---------------------------------------------------------------------------
// Drain-Wait Analyzer (inline, Promise.race, monitor factories, helpers up to 8 frames)
// ---------------------------------------------------------------------------

fn analyze_drain_stmt<'a>(
    ctx: &FileCtx<'a>,
    stmt: &'a Statement<'a>,
    expected_sink: &str,
    env: &ScopeEnv,
    frame_depth: usize,
    call_is_awaited: bool,
    state: &mut LoopExtractionState,
) -> (DrainWaitKind, DrainSite) {
    let stmts: &[Statement<'a>] = match stmt {
        Statement::BlockStatement(b) => &b.body,
        other => std::slice::from_ref(other),
    };
    analyze_drain_stmts(ctx, stmts, expected_sink, env, frame_depth, call_is_awaited, state)
}

fn analyze_drain_stmts<'a>(
    ctx: &FileCtx<'a>,
    stmts: &'a [Statement<'a>],
    expected_sink: &str,
    env: &ScopeEnv,
    frame_depth: usize,
    call_is_awaited: bool,
    state: &mut LoopExtractionState,
) -> (DrainWaitKind, DrainSite) {
    let mut local_env = env.clone();
    let mut unawaited_candidate: Option<(DrainWaitKind, DrainSite)> = None;

    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(init) = &d.init
                        && let Some(lhs) = binding_ident_name(&d.id)
                    {
                        if let Expression::AwaitExpression(aw) = unwrap_expr(init) {
                            let (k, s) =
                                analyze_awaited_promise(ctx, &aw.argument, expected_sink, &local_env, frame_depth, call_is_awaited, state);
                            return (k, s);
                        }
                        if let Some(pb) = classify_promise_expr(ctx, init, &local_env, frame_depth) {
                            local_env.promise_vars.insert(lhs, pb);
                        } else if let Expression::StringLiteral(s) = unwrap_expr(init)
                            && let Some(val) = s.value.as_str()
                        {
                            local_env.const_strings.insert(lhs, val.to_string());
                        } else if let Expression::Identifier(rhs) = unwrap_expr(init) {
                            local_env.aliases.insert(lhs, rhs.name.to_string());
                        }
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                match unwrap_expr(&es.expression) {
                    Expression::AwaitExpression(aw) => {
                        return analyze_awaited_promise(ctx, &aw.argument, expected_sink, &local_env, frame_depth, call_is_awaited, state);
                    }
                    other => {
                        // Unawaited expression in the `!canContinue` branch!
                        if let Some(pb) = classify_promise_expr(ctx, other, &local_env, frame_depth) {
                            let site = ctx.site(es.span, "unawaited drain wait");
                            let kind = match pb {
                                PromiseBehavior::DrainOn { target, .. } => {
                                    let actual = local_env.resolve_alias(&target.display()).to_string();
                                    if actual != expected_sink {
                                        DrainWaitKind::WrongEmitter {
                                            actual_receiver: actual,
                                            expected_receiver: expected_sink.to_string(),
                                        }
                                    } else {
                                        DrainWaitKind::UnawaitedDrain {
                                            reason: "drain promise is created or called without `await`".to_string(),
                                        }
                                    }
                                }
                                PromiseBehavior::OtherEvent { event, .. } => DrainWaitKind::WrongEvent { event_name: event },
                                PromiseBehavior::NormalResolve { kind, .. } => DrainWaitKind::TimerRace { timer_kind: kind },
                                _ => DrainWaitKind::UnawaitedDrain { reason: "backpressure wait is not awaited".to_string() },
                            };
                            unawaited_candidate = Some((kind, site));
                        } else if let Some((recv, event, site)) = extract_direct_listener_call(ctx, other, &local_env) {
                            let actual = local_env.resolve_alias(&recv).to_string();
                            let kind = if event != "drain" {
                                DrainWaitKind::WrongEvent { event_name: event }
                            } else if actual != expected_sink {
                                DrainWaitKind::WrongEmitter { actual_receiver: actual, expected_receiver: expected_sink.to_string() }
                            } else {
                                DrainWaitKind::UnawaitedDrain { reason: format!("`{actual}.once('drain', ...)` listener is not awaited") }
                            };
                            unawaited_candidate = Some((kind, site));
                        }
                    }
                }
            }
            Statement::TryStatement(t) => {
                let (k, s) = analyze_drain_stmts(ctx, &t.block.body, expected_sink, &local_env, frame_depth, call_is_awaited, state);
                if !matches!(k, DrainWaitKind::UnawaitedDrain { .. }) {
                    return (k, s);
                }
                unawaited_candidate = Some((k, s));
            }
            _ => {}
        }
    }

    if let Some(cand) = unawaited_candidate {
        return cand;
    }

    let fallback_span = stmts.first().map_or(Span::new(0, 0), GetSpan::span);
    (
        DrainWaitKind::UnawaitedDrain { reason: "backpressure branch does not await a `'drain'` event".to_string() },
        ctx.site(fallback_span, "missing drain wait"),
    )
}

fn analyze_drain_expr<'a>(
    ctx: &FileCtx<'a>,
    expr: &'a Expression<'a>,
    expected_sink: &str,
    env: &ScopeEnv,
    frame_depth: usize,
    call_is_awaited: bool,
    state: &mut LoopExtractionState,
) -> (DrainWaitKind, DrainSite) {
    if let Expression::AwaitExpression(aw) = unwrap_expr(expr) {
        return analyze_awaited_promise(ctx, &aw.argument, expected_sink, env, frame_depth, call_is_awaited, state);
    }
    let site = ctx.site(expr.span(), "unawaited drain wait");
    (DrainWaitKind::UnawaitedDrain { reason: "backpressure expression is not awaited".to_string() }, site)
}

fn analyze_awaited_promise<'a>(
    ctx: &FileCtx<'a>,
    promise_expr: &'a Expression<'a>,
    expected_sink: &str,
    env: &ScopeEnv,
    frame_depth: usize,
    call_is_awaited: bool,
    state: &mut LoopExtractionState,
) -> (DrainWaitKind, DrainSite) {
    let pb = classify_promise_expr(ctx, promise_expr, env, frame_depth);
    let default_site = ctx.site(promise_expr.span(), "drain wait");

    let Some(behavior) = pb else {
        // Check if this is an unresolved external helper call `await externalWait(sink)`.
        if let Expression::CallExpression(call) = unwrap_expr(promise_expr) {
            if let Expression::Identifier(id) = unwrap_expr(&call.callee)
                && !ctx.helpers.contains_key(id.name.as_str())
                && !ctx.imports.events_once_names.contains(id.name.as_str())
                && !ctx.imports.local_imports.contains_key(id.name.as_str())
            {
                return (
                    DrainWaitKind::Unknown { reason: format!("drain-wait helper `{}` is external or unresolved", id.name) },
                    default_site,
                );
            }
            if let Some((recv, method)) = member_callee_parts(&call.callee)
                && !ctx.imports.events_ns_names.contains(&recv)
                && !env.monitors.contains_key(env.resolve_alias(&recv))
                && method != "race"
                && method != "all"
                && method != "finally"
                && method != "then"
                && method != "catch"
            {
                return (
                    DrainWaitKind::Unknown { reason: format!("drain-wait call `{recv}.{method}(...)` has unresolved semantics") },
                    default_site,
                );
            }
        }
        return (DrainWaitKind::UnawaitedDrain { reason: "awaited expression does not listen for `'drain'`".to_string() }, default_site);
    };

    if !call_is_awaited {
        return (DrainWaitKind::UnawaitedDrain { reason: "enclosing async write helper is not awaited".to_string() }, default_site);
    }

    match behavior {
        PromiseBehavior::DrainOn { target, raced_with_error, helper_frames, site } => {
            state.max_helper_frames = state.max_helper_frames.max(helper_frames);
            let actual = env.resolve_alias(&target.display()).to_string();
            if actual == expected_sink {
                (DrainWaitKind::CertifiedDrain { raced_with_error, helper_frames }, site)
            } else {
                (DrainWaitKind::WrongEmitter { actual_receiver: actual, expected_receiver: expected_sink.to_string() }, site)
            }
        }
        PromiseBehavior::OtherEvent { event, site, .. } => (DrainWaitKind::WrongEvent { event_name: event }, site),
        PromiseBehavior::NormalResolve { kind, site } => (DrainWaitKind::TimerRace { timer_kind: kind }, site),
        PromiseBehavior::RejectOnly => (
            DrainWaitKind::UnawaitedDrain { reason: "awaited promise only rejects and never resolves on `'drain'`".to_string() },
            default_site,
        ),
        PromiseBehavior::Unknown { reason, site } => (DrainWaitKind::Unknown { reason }, site),
    }
}

fn looks_like_drain_wait_expr(ctx: &FileCtx<'_>, expr: &Expression<'_>, env: &ScopeEnv) -> bool {
    classify_promise_expr(ctx, expr, env, 0)
        .is_some_and(|pb| matches!(pb, PromiseBehavior::DrainOn { .. } | PromiseBehavior::OtherEvent { .. }))
}

// ---------------------------------------------------------------------------
// First-Principles Promise Behavior Classifier
// ---------------------------------------------------------------------------

fn classify_promise_expr<'a>(ctx: &FileCtx<'a>, expr: &'a Expression<'a>, env: &ScopeEnv, frame_depth: usize) -> Option<PromiseBehavior> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => {
            let canon = env.resolve_alias(id.name.as_str());
            env.promise_vars.get(id.name.as_str()).or_else(|| env.promise_vars.get(canon)).cloned()
        }
        Expression::NewExpression(ne) => {
            let Expression::Identifier(cid) = unwrap_expr(&ne.callee) else { return None };
            if cid.name != "Promise" {
                return None;
            }
            let exec = ne.arguments.first()?.as_expression()?;
            classify_promise_executor(ctx, exec, ne.span, env)
        }
        Expression::CallExpression(call) => classify_promise_call(ctx, call, env, frame_depth),
        _ => None,
    }
}

fn classify_promise_executor<'a>(
    ctx: &FileCtx<'a>,
    exec: &'a Expression<'a>,
    promise_span: Span,
    env: &ScopeEnv,
) -> Option<PromiseBehavior> {
    let (params, body_stmts, single_expr): (&FormalParameters<'a>, Option<&'a [Statement<'a>]>, Option<&'a Expression<'a>>) =
        match unwrap_expr(exec) {
            Expression::ArrowFunctionExpression(arrow) => match &arrow.body {
                ArrowFunctionBody::FunctionBody(fb) => (&arrow.params, Some(fb.statements.as_slice()), None),
                other => (&arrow.params, None, other.as_expression()),
            },
            Expression::FunctionExpression(f) => (&f.params, f.body.as_deref().map(|b| b.statements.as_slice()), None),
            _ => return None,
        };

    let resolve_name = params.items.first().and_then(|p| binding_ident_name(&p.pattern));
    let reject_name = params.items.get(1).and_then(|p| binding_ident_name(&p.pattern));

    // Track local callback functions inside the executor (e.g., `function onDrain() { cleanup(); resolve(); }`).
    let mut exec_env = env.clone();
    let mut listener_resolves: Vec<(String, String, Span)> = Vec::new();
    let mut dynamic_event_site: Option<Span> = None;
    let mut timer_resolve_kind: Option<(String, Span)> = None;
    let mut direct_resolve_called = false;
    let mut reject_used = false;

    if let Some(expr) = single_expr {
        inspect_executor_expr(
            expr,
            resolve_name.as_deref(),
            reject_name.as_deref(),
            &exec_env,
            &mut listener_resolves,
            &mut dynamic_event_site,
            &mut timer_resolve_kind,
            &mut direct_resolve_called,
            &mut reject_used,
        );
    } else if let Some(stmts) = body_stmts {
        // First collect nested function / arrow callback roles (`onDrain`, `onError`, etc.).
        for stmt in stmts {
            collect_executor_callbacks(stmt, resolve_name.as_deref(), reject_name.as_deref(), &mut exec_env);
        }
        for stmt in stmts {
            inspect_executor_stmt(
                stmt,
                resolve_name.as_deref(),
                reject_name.as_deref(),
                &exec_env,
                &mut listener_resolves,
                &mut dynamic_event_site,
                &mut timer_resolve_kind,
                &mut direct_resolve_called,
                &mut reject_used,
            );
        }
    }

    if let Some((kind, sp)) = timer_resolve_kind {
        return Some(PromiseBehavior::NormalResolve { kind, site: ctx.site(sp, "timer race") });
    }
    if let Some(sp) = dynamic_event_site {
        return Some(PromiseBehavior::Unknown {
            reason: "dynamic event name in listener prevents static drain certification".to_string(),
            site: ctx.site(sp, "dynamic event listener"),
        });
    }
    if !listener_resolves.is_empty() {
        // If any non-drain listener can resolve this promise, report OtherEvent.
        if let Some((recv, ev, sp)) = listener_resolves.iter().find(|(_, ev, _)| ev != "drain") {
            return Some(PromiseBehavior::OtherEvent {
                target: TargetRef::Var(exec_env.resolve_alias(recv).to_string()),
                event: ev.clone(),
                site: ctx.site(*sp, format!("event listener '{ev}'")),
            });
        }
        let (recv, _, sp) = &listener_resolves[0];
        return Some(PromiseBehavior::DrainOn {
            target: TargetRef::Var(exec_env.resolve_alias(recv).to_string()),
            raced_with_error: false,
            helper_frames: 0,
            site: ctx.site(*sp, "'drain' listener"),
        });
    }
    if !direct_resolve_called && reject_used {
        return Some(PromiseBehavior::RejectOnly);
    }
    if direct_resolve_called {
        return Some(PromiseBehavior::NormalResolve {
            kind: "immediate resolve".to_string(),
            site: ctx.site(promise_span, "resolving promise"),
        });
    }
    None
}

fn collect_executor_callbacks(stmt: &Statement<'_>, resolve_name: Option<&str>, reject_name: Option<&str>, env: &mut ScopeEnv) {
    match stmt {
        Statement::FunctionDeclaration(f) => {
            if let Some(id) = &f.id
                && let Some(body) = &f.body
            {
                let role = classify_callback_stmts(&body.statements, resolve_name, reject_name);
                env.callback_roles.insert(id.name.to_string(), role);
            }
        }
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let BindingPattern::BindingIdentifier(id) = &d.id
                    && let Some(init) = &d.init
                {
                    match unwrap_expr(init) {
                        Expression::ArrowFunctionExpression(a) => {
                            let role = classify_callback_arrow(&a.body, resolve_name, reject_name);
                            env.callback_roles.insert(id.name.to_string(), role);
                        }
                        Expression::FunctionExpression(f) => {
                            if let Some(b) = &f.body {
                                let role = classify_callback_stmts(&b.statements, resolve_name, reject_name);
                                env.callback_roles.insert(id.name.to_string(), role);
                            }
                        }
                        Expression::StringLiteral(s) => {
                            if let Some(val) = s.value.as_str() {
                                env.const_strings.insert(id.name.to_string(), val.to_string());
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        _ => {}
    }
}

fn classify_callback_arrow(body: &ArrowFunctionBody<'_>, resolve_name: Option<&str>, reject_name: Option<&str>) -> CallbackRole {
    match body {
        ArrowFunctionBody::FunctionBody(fb) => classify_callback_stmts(&fb.statements, resolve_name, reject_name),
        other => {
            let Some(expr) = other.as_expression() else { return CallbackRole::Neither };
            let mut calls_resolve = false;
            let mut calls_reject = false;
            scan_expr_for_resolve_reject(expr, resolve_name, reject_name, &mut calls_resolve, &mut calls_reject);
            if calls_resolve {
                CallbackRole::CallsResolve
            } else if calls_reject {
                CallbackRole::CallsRejectOnly
            } else {
                CallbackRole::Neither
            }
        }
    }
}

fn classify_callback_stmts(stmts: &[Statement<'_>], resolve_name: Option<&str>, reject_name: Option<&str>) -> CallbackRole {
    let mut calls_resolve = false;
    let mut calls_reject = false;
    for stmt in stmts {
        scan_stmt_for_resolve_reject(stmt, resolve_name, reject_name, &mut calls_resolve, &mut calls_reject);
    }
    if calls_resolve {
        CallbackRole::CallsResolve
    } else if calls_reject {
        CallbackRole::CallsRejectOnly
    } else {
        CallbackRole::Neither
    }
}

fn scan_stmt_for_resolve_reject(
    stmt: &Statement<'_>,
    resolve_name: Option<&str>,
    reject_name: Option<&str>,
    calls_resolve: &mut bool,
    calls_reject: &mut bool,
) {
    match stmt {
        Statement::ExpressionStatement(es) => {
            scan_expr_for_resolve_reject(&es.expression, resolve_name, reject_name, calls_resolve, calls_reject);
        }
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                scan_expr_for_resolve_reject(arg, resolve_name, reject_name, calls_resolve, calls_reject);
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                scan_stmt_for_resolve_reject(s, resolve_name, reject_name, calls_resolve, calls_reject);
            }
        }
        Statement::IfStatement(i) => {
            scan_stmt_for_resolve_reject(&i.consequent, resolve_name, reject_name, calls_resolve, calls_reject);
            if let Some(alt) = &i.alternate {
                scan_stmt_for_resolve_reject(alt, resolve_name, reject_name, calls_resolve, calls_reject);
            }
        }
        _ => {}
    }
}

fn scan_expr_for_resolve_reject(
    expr: &Expression<'_>,
    resolve_name: Option<&str>,
    reject_name: Option<&str>,
    calls_resolve: &mut bool,
    calls_reject: &mut bool,
) {
    match unwrap_expr(expr) {
        Expression::CallExpression(c) => {
            if let Expression::Identifier(id) = unwrap_expr(&c.callee) {
                if resolve_name == Some(id.name.as_str()) {
                    *calls_resolve = true;
                }
                if reject_name == Some(id.name.as_str()) {
                    *calls_reject = true;
                }
            }
        }
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(b) => {
                for s in &b.statements {
                    scan_stmt_for_resolve_reject(s, resolve_name, reject_name, calls_resolve, calls_reject);
                }
            }
            other => {
                if let Some(e) = other.as_expression() {
                    scan_expr_for_resolve_reject(e, resolve_name, reject_name, calls_resolve, calls_reject);
                }
            }
        },
        Expression::FunctionExpression(f) => {
            if let Some(b) = &f.body {
                for s in &b.statements {
                    scan_stmt_for_resolve_reject(s, resolve_name, reject_name, calls_resolve, calls_reject);
                }
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn inspect_executor_stmt(
    stmt: &Statement<'_>,
    resolve_name: Option<&str>,
    reject_name: Option<&str>,
    env: &ScopeEnv,
    listener_resolves: &mut Vec<(String, String, Span)>,
    dynamic_event_site: &mut Option<Span>,
    timer_resolve_kind: &mut Option<(String, Span)>,
    direct_resolve_called: &mut bool,
    reject_used: &mut bool,
) {
    match stmt {
        Statement::ExpressionStatement(es) => inspect_executor_expr(
            &es.expression,
            resolve_name,
            reject_name,
            env,
            listener_resolves,
            dynamic_event_site,
            timer_resolve_kind,
            direct_resolve_called,
            reject_used,
        ),
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                inspect_executor_expr(
                    arg,
                    resolve_name,
                    reject_name,
                    env,
                    listener_resolves,
                    dynamic_event_site,
                    timer_resolve_kind,
                    direct_resolve_called,
                    reject_used,
                );
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                inspect_executor_stmt(
                    s,
                    resolve_name,
                    reject_name,
                    env,
                    listener_resolves,
                    dynamic_event_site,
                    timer_resolve_kind,
                    direct_resolve_called,
                    reject_used,
                );
            }
        }
        Statement::IfStatement(i) => {
            inspect_executor_stmt(
                &i.consequent,
                resolve_name,
                reject_name,
                env,
                listener_resolves,
                dynamic_event_site,
                timer_resolve_kind,
                direct_resolve_called,
                reject_used,
            );
            if let Some(alt) = &i.alternate {
                inspect_executor_stmt(
                    alt,
                    resolve_name,
                    reject_name,
                    env,
                    listener_resolves,
                    dynamic_event_site,
                    timer_resolve_kind,
                    direct_resolve_called,
                    reject_used,
                );
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn inspect_executor_expr(
    expr: &Expression<'_>,
    resolve_name: Option<&str>,
    reject_name: Option<&str>,
    env: &ScopeEnv,
    listener_resolves: &mut Vec<(String, String, Span)>,
    dynamic_event_site: &mut Option<Span>,
    timer_resolve_kind: &mut Option<(String, Span)>,
    direct_resolve_called: &mut bool,
    reject_used: &mut bool,
) {
    match unwrap_expr(expr) {
        Expression::AssignmentExpression(a) => {
            // `rejectWritableError = reject;` -> reject captured!
            if let Expression::Identifier(rhs) = unwrap_expr(&a.right)
                && reject_name == Some(rhs.name.as_str())
            {
                *reject_used = true;
            }
            if let Expression::Identifier(rhs) = unwrap_expr(&a.right)
                && resolve_name == Some(rhs.name.as_str())
            {
                *direct_resolve_called = true;
            }
        }
        Expression::CallExpression(call) => {
            // Timer / microtask resolution: `setTimeout(resolve, ms)` / `setImmediate(resolve)` / `queueMicrotask(resolve)`
            if let Expression::Identifier(callee) = unwrap_expr(&call.callee) {
                let cname = callee.name.as_str();
                if matches!(cname, "setTimeout" | "setImmediate" | "queueMicrotask") {
                    if let Some(arg0) = call.arguments.first().and_then(Argument::as_expression)
                        && expr_invokes_resolve(arg0, resolve_name, env)
                    {
                        *timer_resolve_kind = Some((format!("`{cname}` timer"), call.span));
                    }
                    return;
                }
                if resolve_name == Some(cname) {
                    *direct_resolve_called = true;
                    return;
                }
                if reject_name == Some(cname) {
                    *reject_used = true;
                    return;
                }
            }

            // Event listener registration: `<recv>.once(event, handler)` / `.on(...)` / `.addListener(...)`
            if let Some((recv, method)) = member_callee_parts(&call.callee)
                && matches!(method.as_str(), "once" | "on" | "addListener")
                && call.arguments.len() >= 2
            {
                let Some(ev_expr) = call.arguments[0].as_expression() else { return };
                let Some(cb_expr) = call.arguments[1].as_expression() else { return };
                if expr_invokes_resolve(cb_expr, resolve_name, env) {
                    if let Some(ev_name) = string_literal_value(ev_expr, env) {
                        listener_resolves.push((recv, ev_name, call.span));
                    } else {
                        *dynamic_event_site = Some(call.span);
                    }
                } else if expr_invokes_reject(cb_expr, reject_name, env) {
                    *reject_used = true;
                }
            }
        }
        _ => {}
    }
}

fn expr_invokes_resolve(expr: &Expression<'_>, resolve_name: Option<&str>, env: &ScopeEnv) -> bool {
    let Some(rname) = resolve_name else { return false };
    match unwrap_expr(expr) {
        Expression::Identifier(id) => id.name == rname || env.callback_roles.get(id.name.as_str()) == Some(&CallbackRole::CallsResolve),
        Expression::ArrowFunctionExpression(a) => classify_callback_arrow(&a.body, Some(rname), None) == CallbackRole::CallsResolve,
        Expression::FunctionExpression(f) => {
            f.body.as_deref().is_some_and(|b| classify_callback_stmts(&b.statements, Some(rname), None) == CallbackRole::CallsResolve)
        }
        _ => false,
    }
}

fn expr_invokes_reject(expr: &Expression<'_>, reject_name: Option<&str>, env: &ScopeEnv) -> bool {
    let Some(jname) = reject_name else { return false };
    match unwrap_expr(expr) {
        Expression::Identifier(id) => id.name == jname || env.callback_roles.get(id.name.as_str()) == Some(&CallbackRole::CallsRejectOnly),
        Expression::ArrowFunctionExpression(a) => classify_callback_arrow(&a.body, None, Some(jname)) == CallbackRole::CallsRejectOnly,
        Expression::FunctionExpression(f) => {
            f.body.as_deref().is_some_and(|b| classify_callback_stmts(&b.statements, None, Some(jname)) == CallbackRole::CallsRejectOnly)
        }
        _ => false,
    }
}

fn classify_promise_call<'a>(
    ctx: &FileCtx<'a>,
    call: &'a oxc_ast::ast::CallExpression<'a>,
    env: &ScopeEnv,
    frame_depth: usize,
) -> Option<PromiseBehavior> {
    // 1. Promise method chains: `p.finally(...)`, `p.then(...)`, `p.catch(...)`
    if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) {
        let method = m.property.name.as_str();
        if method == "finally" {
            return classify_promise_expr(ctx, &m.object, env, frame_depth);
        }
        if method == "then" {
            return classify_promise_expr(ctx, &m.object, env, frame_depth);
        }
        if method == "resolve" && matches!(unwrap_expr(&m.object), Expression::Identifier(id) if id.name == "Promise") {
            return Some(PromiseBehavior::NormalResolve {
                kind: "`Promise.resolve`".to_string(),
                site: ctx.site(call.span, "Promise.resolve"),
            });
        }
        if method == "reject" && matches!(unwrap_expr(&m.object), Expression::Identifier(id) if id.name == "Promise") {
            return Some(PromiseBehavior::RejectOnly);
        }
        // `Promise.race([...])` and `Promise.all([...])`
        if matches!(method, "race" | "all") && matches!(unwrap_expr(&m.object), Expression::Identifier(id) if id.name == "Promise") {
            let arg0 = call.arguments.first()?.as_expression()?;
            let Expression::ArrayExpression(arr) = unwrap_expr(arg0) else {
                return Some(PromiseBehavior::Unknown {
                    reason: format!("`Promise.{method}` argument is not a static array literal"),
                    site: ctx.site(call.span, format!("Promise.{method}")),
                });
            };
            return combine_promise_array(ctx, method == "race", arr, env, frame_depth, call.span);
        }

        // `events.once(sink, 'drain')`
        if method == "once"
            && let Expression::Identifier(ns) = unwrap_expr(&m.object)
            && ctx.imports.events_ns_names.contains(ns.name.as_str())
        {
            return classify_events_once_call(ctx, call, env);
        }

        // Monitor object method call: `writableError.race(drainPromise)`
        if let Some(recv) = receiver_path(&m.object) {
            let canon = env.resolve_alias(&recv).to_string();
            if let Some(mon) = env.monitors.get(&recv).or_else(|| env.monitors.get(&canon)) {
                return classify_monitor_method_call(ctx, mon, method, &call.arguments, env, frame_depth, call.span);
            }
        }
    }

    // 2. Direct `once(sink, 'drain')` imported from `node:events` / `events`
    if let Expression::Identifier(id) = unwrap_expr(&call.callee) {
        let name = id.name.as_str();
        if ctx.imports.events_once_names.contains(name) {
            return classify_events_once_call(ctx, call, env);
        }

        // 3. Local helper function call (up to MAX_HELPER_FRAMES = 8)
        if let Some(helper) = ctx.helpers.get(name) {
            if frame_depth >= MAX_HELPER_FRAMES {
                return Some(PromiseBehavior::Unknown {
                    reason: format!("helper call chain exceeded {MAX_HELPER_FRAMES}-frame bound at `{name}`"),
                    site: ctx.site(call.span, "helper frame cap"),
                });
            }
            let next_depth = frame_depth + 1;
            let mapped_env = bind_helper_call_env(helper, &call.arguments, env);
            let mut res = classify_helper_promise_body(ctx, helper, &mapped_env, next_depth)?;
            if let PromiseBehavior::DrainOn { helper_frames, .. } = &mut res {
                *helper_frames = (*helper_frames).max(next_depth);
            }
            return Some(res);
        }

        // 4. Cross-file imported drain helper
        if let Some((target_path, export_name)) = ctx.imports.local_imports.get(name)
            && let Some(ext) = ctx.exported_helpers.get(&(target_path.clone(), export_name.clone()))
        {
            if frame_depth >= MAX_HELPER_FRAMES {
                return Some(PromiseBehavior::Unknown {
                    reason: format!("helper call chain exceeded {MAX_HELPER_FRAMES}-frame bound at `{name}`"),
                    site: ctx.site(call.span, "helper frame cap"),
                });
            }
            let next_depth = frame_depth + 1;
            return classify_cross_file_promise_helper(ext, &call.arguments, env, next_depth);
        }
    }

    None
}

fn classify_events_once_call(ctx: &FileCtx<'_>, call: &oxc_ast::ast::CallExpression<'_>, env: &ScopeEnv) -> Option<PromiseBehavior> {
    let sink_expr = call.arguments.first()?.as_expression()?;
    let event_expr = call.arguments.get(1)?.as_expression()?;
    let recv = receiver_path(sink_expr)?;
    let canon = env.resolve_alias(&recv).to_string();
    let Some(ev_name) = string_literal_value(event_expr, env) else {
        return Some(PromiseBehavior::Unknown {
            reason: "dynamic event name in `events.once(...)`".to_string(),
            site: ctx.site(call.span, "dynamic event"),
        });
    };
    if ev_name == "drain" {
        Some(PromiseBehavior::DrainOn {
            target: TargetRef::Var(canon),
            raced_with_error: call.arguments.len() >= 3,
            helper_frames: 0,
            site: ctx.site(call.span, "events.once('drain')"),
        })
    } else {
        Some(PromiseBehavior::OtherEvent { target: TargetRef::Var(canon), event: ev_name, site: ctx.site(call.span, "events.once") })
    }
}

fn combine_promise_array<'a>(
    ctx: &FileCtx<'a>,
    is_race: bool,
    arr: &'a oxc_ast::ast::ArrayExpression<'a>,
    env: &ScopeEnv,
    frame_depth: usize,
    span: Span,
) -> Option<PromiseBehavior> {
    let mut arms = Vec::new();
    for elem in &arr.elements {
        let Some(expr) = elem.as_expression() else {
            return Some(PromiseBehavior::Unknown {
                reason: "spread or elision in Promise combinator".to_string(),
                site: ctx.site(span, "Promise combinator"),
            });
        };
        match classify_promise_expr(ctx, expr, env, frame_depth) {
            Some(pb) => arms.push(pb),
            None => {
                return Some(PromiseBehavior::Unknown {
                    reason: "unmodeled branch in Promise combinator".to_string(),
                    site: ctx.site(expr.span(), "unmodeled promise"),
                });
            }
        }
    }

    if is_race {
        // In `Promise.race`, ANY normally-resolving arm can finish before `'drain'`!
        if let Some(nr) = arms.iter().find(|a| matches!(a, PromiseBehavior::NormalResolve { .. })) {
            return Some(nr.clone());
        }
        if let Some(unk) = arms.iter().find(|a| matches!(a, PromiseBehavior::Unknown { .. })) {
            return Some(unk.clone());
        }
        if let Some(oe) = arms.iter().find(|a| matches!(a, PromiseBehavior::OtherEvent { .. })) {
            return Some(oe.clone());
        }
        let has_reject_only = arms.iter().any(|a| matches!(a, PromiseBehavior::RejectOnly));
        if let Some(PromiseBehavior::DrainOn { target, raced_with_error, helper_frames, site }) =
            arms.into_iter().find(|a| matches!(a, PromiseBehavior::DrainOn { .. }))
        {
            return Some(PromiseBehavior::DrainOn { target, raced_with_error: raced_with_error || has_reject_only, helper_frames, site });
        }
        return Some(PromiseBehavior::RejectOnly);
    }

    // `Promise.all`: all arms must resolve; any DrainOn arm guarantees waiting for `'drain'`.
    if let Some(unk) = arms.iter().find(|a| matches!(a, PromiseBehavior::Unknown { .. })) {
        return Some(unk.clone());
    }
    if let Some(drain) = arms.into_iter().find(|a| matches!(a, PromiseBehavior::DrainOn { .. })) {
        return Some(drain);
    }
    None
}

fn classify_monitor_method_call<'a>(
    ctx: &FileCtx<'a>,
    mon: &MonitorBinding,
    method_name: &str,
    call_args: &'a [Argument<'a>],
    caller_env: &ScopeEnv,
    frame_depth: usize,
    call_span: Span,
) -> Option<PromiseBehavior> {
    if frame_depth >= MAX_HELPER_FRAMES {
        return Some(PromiseBehavior::Unknown {
            reason: format!("helper call chain exceeded {MAX_HELPER_FRAMES}-frame bound at `.{method_name}`"),
            site: ctx.site(call_span, "helper frame cap"),
        });
    }
    let factory = ctx.helpers.get(&mon.factory_name)?;
    let HelperBody::Block(block) = factory.body else { return None };

    // Build factory body env: bind factory params to `mon.arg_targets` and scan its local promise variables.
    let mut factory_env = caller_env.clone();
    for (idx, param) in factory.params.iter().enumerate() {
        if let ParamBinding::Ident(pname) = param
            && let Some(t) = mon.arg_targets.get(idx)
        {
            factory_env.aliases.insert(pname.clone(), t.display());
        }
    }
    // Scan factory statements for local promise vars (e.g., `writableErrorPromise = new Promise((_, reject) => ...)`)
    // and find the returned object literal's method `method_name`.
    for stmt in &block.statements {
        if let Statement::VariableDeclaration(v) = stmt {
            for d in &v.declarations {
                if let BindingPattern::BindingIdentifier(id) = &d.id
                    && let Some(init) = &d.init
                    && let Some(pb) = classify_promise_expr(ctx, init, &factory_env, frame_depth + 1)
                {
                    factory_env.promise_vars.insert(id.name.to_string(), pb);
                }
            }
        }
    }
    let ret_obj = block.statements.iter().rev().find_map(|s| match s {
        Statement::ReturnStatement(r) => r.argument.as_ref().and_then(|e| match unwrap_expr(e) {
            Expression::ObjectExpression(o) => Some(o),
            _ => None,
        }),
        _ => None,
    })?;

    for prop in &ret_obj.properties {
        let (m_params, m_body) = match prop {
            ObjectPropertyKind::ObjectProperty(p) => {
                if prop_key_name(&p.key).as_deref() != Some(method_name) {
                    continue;
                }
                match unwrap_expr(&p.value) {
                    Expression::FunctionExpression(f) => (&f.params, f.body.as_deref().map(HelperBody::Block)?),
                    Expression::ArrowFunctionExpression(a) => (&a.params, arrow_to_helper_body(&a.body)?),
                    _ => continue,
                }
            }
            ObjectPropertyKind::MethodProperty(m) => {
                if prop_key_name(&m.key).as_deref() != Some(method_name) {
                    continue;
                }
                (&m.value.params, m.value.body.as_deref().map(HelperBody::Block)?)
            }
            ObjectPropertyKind::SpreadProperty(_) => continue,
        };
        let mut method_env = factory_env.clone();
        let param_bindings = extract_param_bindings(m_params);
        for (idx, pb_param) in param_bindings.iter().enumerate() {
            if let ParamBinding::Ident(pname) = pb_param
                && let Some(arg_expr) = call_args.get(idx).and_then(Argument::as_expression)
                && let Some(arg_pb) = classify_promise_expr(ctx, arg_expr, caller_env, frame_depth + 1)
            {
                method_env.promise_vars.insert(pname.clone(), arg_pb);
            }
        }
        let ret_expr = single_returned_expr(&m_body)?;
        let mut res = classify_promise_expr(ctx, ret_expr, &method_env, frame_depth + 1)?;
        if let PromiseBehavior::DrainOn { helper_frames, .. } = &mut res {
            *helper_frames = (*helper_frames).max(frame_depth + 1);
        }
        return Some(res);
    }

    None
}

fn classify_helper_promise_body<'a>(
    ctx: &FileCtx<'a>,
    helper: &LocalHelperDef<'a>,
    env: &ScopeEnv,
    frame_depth: usize,
) -> Option<PromiseBehavior> {
    match helper.body {
        HelperBody::Expr(expr) => classify_promise_expr(ctx, expr, env, frame_depth),
        HelperBody::Block(block) => {
            let mut local_env = env.clone();
            for stmt in &block.statements {
                match stmt {
                    Statement::VariableDeclaration(v) => {
                        for d in &v.declarations {
                            if let BindingPattern::BindingIdentifier(id) = &d.id
                                && let Some(init) = &d.init
                            {
                                if let Some(pb) = classify_promise_expr(ctx, init, &local_env, frame_depth) {
                                    local_env.promise_vars.insert(id.name.to_string(), pb);
                                } else if let Expression::StringLiteral(s) = unwrap_expr(init)
                                    && let Some(val) = s.value.as_str()
                                {
                                    local_env.const_strings.insert(id.name.to_string(), val.to_string());
                                } else if let Expression::Identifier(rhs) = unwrap_expr(init) {
                                    local_env.aliases.insert(id.name.to_string(), rhs.name.to_string());
                                }
                            }
                        }
                    }
                    Statement::ExpressionStatement(es) => {
                        if let Expression::AwaitExpression(aw) = unwrap_expr(&es.expression)
                            && let Some(pb) = classify_promise_expr(ctx, &aw.argument, &local_env, frame_depth)
                        {
                            return Some(pb);
                        }
                    }
                    Statement::ReturnStatement(r) => {
                        if let Some(arg) = &r.argument {
                            let target_expr = match unwrap_expr(arg) {
                                Expression::AwaitExpression(aw) => &aw.argument,
                                other => other,
                            };
                            if let Some(pb) = classify_promise_expr(ctx, target_expr, &local_env, frame_depth) {
                                return Some(pb);
                            }
                        }
                    }
                    _ => {}
                }
            }
            None
        }
    }
}

fn classify_cross_file_promise_helper(
    ext: &CrossFileHelper,
    args: &[Argument<'_>],
    caller_env: &ScopeEnv,
    next_depth: usize,
) -> Option<PromiseBehavior> {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(&ext.path).unwrap_or_default();
    let parsed = Parser::new(&allocator, &ext.source_snippet, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return None;
    }
    let lines = LineIndex::new(&ext.source_snippet);
    let imports = ImportTable::default();
    let mut helpers = BTreeMap::new();
    let mut sub_env = ScopeEnv::new();
    collect_top_helpers_and_env(&parsed.program.body, &mut helpers, &mut sub_env);
    let empty_exp = BTreeMap::new();
    let sub_ctx = FileCtx {
        path: &ext.path,
        text: &ext.source_snippet,
        digest: &ext.digest,
        lines: &lines,
        imports: &imports,
        helpers: &helpers,
        exported_helpers: &empty_exp,
    };
    let helper = helpers.values().next()?;
    let mapped_env = bind_helper_call_env(helper, args, caller_env);
    let mut res = classify_helper_promise_body(&sub_ctx, helper, &mapped_env, next_depth)?;
    if let PromiseBehavior::DrainOn { helper_frames, .. } = &mut res {
        *helper_frames = (*helper_frames).max(next_depth);
    }
    Some(res)
}

fn extract_direct_listener_call(ctx: &FileCtx<'_>, expr: &Expression<'_>, env: &ScopeEnv) -> Option<(String, String, DrainSite)> {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return None };
    let (recv, method) = member_callee_parts(&call.callee)?;
    if !matches!(method.as_str(), "once" | "on" | "addListener") {
        return None;
    }
    let ev_expr = call.arguments.first()?.as_expression()?;
    let ev_name = string_literal_value(ev_expr, env)?;
    Some((recv, ev_name, ctx.site(call.span, "unawaited event listener")))
}

fn single_returned_expr<'a>(body: &HelperBody<'a>) -> Option<&'a Expression<'a>> {
    match body {
        HelperBody::Expr(e) => Some(e),
        HelperBody::Block(b) => b.statements.iter().rev().find_map(|s| match s {
            Statement::ReturnStatement(r) => r.argument.as_ref(),
            _ => None,
        }),
    }
}

// ---------------------------------------------------------------------------
// Small AST Utilities
// ---------------------------------------------------------------------------

fn unwrap_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(a) => expr = &a.expression,
            Expression::TSTypeAssertion(a) => expr = &a.expression,
            Expression::TSNonNullExpression(a) => expr = &a.expression,
            Expression::TSSatisfiesExpression(a) => expr = &a.expression,
            _ => return expr,
        }
    }
}

fn binding_ident_name(pattern: &BindingPattern<'_>) -> Option<String> {
    match pattern {
        BindingPattern::BindingIdentifier(id) => Some(id.name.to_string()),
        BindingPattern::AssignmentPattern(a) => binding_ident_name(&a.left),
        _ => None,
    }
}

fn prop_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.to_string()),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(str::to_string),
        _ => None,
    }
}

fn receiver_path(expr: &Expression<'_>) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => Some(id.name.to_string()),
        Expression::ThisExpression(_) => Some("this".to_string()),
        Expression::StaticMemberExpression(m) => Some(format!("{}.{}", receiver_path(&m.object)?, m.property.name)),
        Expression::ChainExpression(c) => match &c.expression {
            oxc_ast::ast::ChainElement::StaticMemberExpression(m) => Some(format!("{}.{}", receiver_path(&m.object)?, m.property.name)),
            _ => None,
        },
        _ => None,
    }
}

fn member_callee_parts(callee: &Expression<'_>) -> Option<(String, String)> {
    match unwrap_expr(callee) {
        Expression::StaticMemberExpression(m) => Some((receiver_path(&m.object)?, m.property.name.to_string())),
        Expression::ChainExpression(c) => match &c.expression {
            oxc_ast::ast::ChainElement::StaticMemberExpression(m) => Some((receiver_path(&m.object)?, m.property.name.to_string())),
            _ => None,
        },
        _ => None,
    }
}

fn is_async_iterator_call(callee: &Expression<'_>) -> bool {
    match unwrap_expr(callee) {
        Expression::ComputedMemberExpression(m) => {
            matches!(unwrap_expr(&m.expression), Expression::StaticMemberExpression(sm) if sm.property.name == "asyncIterator")
        }
        _ => false,
    }
}

fn arg_to_target(arg: &Argument<'_>, env: &ScopeEnv) -> TargetRef {
    let Some(expr) = arg.as_expression() else { return TargetRef::Unknown("<spread>".to_string()) };
    if let Some(p) = receiver_path(expr) {
        TargetRef::Var(env.resolve_alias(&p).to_string())
    } else {
        TargetRef::Unknown("<expr>".to_string())
    }
}

fn string_literal_value(expr: &Expression<'_>, env: &ScopeEnv) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::StringLiteral(s) => s.value.as_str().map(str::to_string),
        Expression::TemplateLiteral(t) if t.expressions.is_empty() => {
            t.quasis.first().and_then(|q| q.value.cooked.as_ref().and_then(|c| c.as_str()).map(str::to_string))
        }
        Expression::Identifier(id) => env.const_strings.get(id.name.as_str()).cloned(),
        _ => None,
    }
}

fn span_text(text: &str, span: Span) -> &str {
    let start = (span.start as usize).min(text.len());
    let end = (span.end as usize).min(text.len()).max(start);
    text.get(start..end).unwrap_or("")
}

fn compact_excerpt(raw: &str, max_len: usize) -> String {
    let collapsed: String = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    if collapsed.chars().count() <= max_len {
        collapsed
    } else {
        let mut out: String = collapsed.chars().take(max_len.saturating_sub(1)).collect();
        out.push('…');
        out
    }
}
