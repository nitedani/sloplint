//! Front-end Oxc AST extractor for `--study leases`: extracts paired client-side lease renewers,
//! server-side lease expiry holders, numeric duration constants (intra- and cross-file), timeout
//! guards, retry-on-failure semantics, and protocol/route tokens as parser-free plain data.

use crate::front::local::{LineIndex, callee_name, key_name};
use crate::model::{FileId, FileKind, Program};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentTarget, BinaryOperator, BindingPattern, Class, ClassElement, Declaration,
    ExportDefaultDeclarationKind, Expression, FormalParameter, Function, ImportDeclarationSpecifier, ObjectPropertyKind, Statement,
    UnaryOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];

const TRANSPORT_CALLEES: &[&str] = &[
    "fetch",
    "post",
    "send",
    "request",
    "rpc",
    "renew",
    "heartbeat",
    "keepalive",
    "ping",
    "transport",
    "sendRequest",
    "postFlow",
    "sendFlow",
    "renewLease",
    "sendRenew",
    "sendHeartbeat",
];

const REPLY_READ_METHODS: &[&str] = &["text", "json", "arrayBuffer", "bytes", "blob", "ok"];

const STATE_RELEASE_METHODS: &[&str] =
    &["clear", "delete", "remove", "splice", "pop", "shift", "reset", "release", "expire", "resume", "wake"];

const STOP_NAMES: &[&str] = &["stop", "close", "dispose", "cancel", "abort", "destroy", "shutdown"];

const IN_FLIGHT_NAMES: &[&str] = &["inFlight", "inflight", "sending", "pending", "busy", "running", "locked", "renewing"];

const GENERIC_TOKENS: &[&str] = &[
    "client",
    "server",
    "sender",
    "handler",
    "manager",
    "controller",
    "service",
    "helper",
    "utils",
    "util",
    "index",
    "value",
    "values",
    "data",
    "item",
    "items",
    "state",
    "timer",
    "timeout",
    "interval",
    "ms",
    "default",
    "async",
    "response",
    "request",
    "body",
    "post",
    "get",
    "put",
    "patch",
    "delete",
    "http",
    "https",
    "json",
    "text",
    "application",
    "content",
    "type",
    "method",
    "headers",
    "signal",
    "abort",
    "error",
    "status",
    "true",
    "false",
    "null",
    "undefined",
    "string",
    "number",
    "object",
    "function",
    "const",
    "return",
    "start",
    "stop",
    "create",
    "init",
    "main",
    "src",
    "lib",
    "packages",
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeaseSpan {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub excerpt: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DurationValue {
    Known(u64),
    Symbolic(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HolderTimerKind {
    TimeoutHandle,
    DeadlineCheck,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RenewerTopology {
    PostReplyTimeout,
    AsyncSleepLoop,
    FixedInterval,
    FixedIntervalGuarded,
}

impl RenewerTopology {
    pub fn is_blocking_reply_wait(self) -> bool {
        matches!(self, Self::PostReplyTimeout | Self::AsyncSleepLoop | Self::FixedIntervalGuarded)
    }

    pub fn label(self) -> &'static str {
        match self {
            Self::PostReplyTimeout => "post-reply setTimeout chain",
            Self::AsyncSleepLoop => "async await/sleep loop",
            Self::FixedInterval => "non-blocking setInterval",
            Self::FixedIntervalGuarded => "in-flight-guarded setInterval",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeaseHolderIr {
    pub key: String,
    pub path: String,
    pub source_digest: String,
    pub owner_name: String,
    pub timer_kind: HolderTimerKind,
    pub expire_ms: DurationValue,
    pub cancels_on_refresh: bool,
    pub guarded_state: Option<String>,
    pub release_action: String,
    pub timer_site: LeaseSpan,
    pub refresh_site: Option<LeaseSpan>,
    pub protocol_tokens: Vec<String>,
    pub imported_const_modules: Vec<String>,
    pub exported_symbols: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeaseRenewerIr {
    pub key: String,
    pub path: String,
    pub source_digest: String,
    pub owner_name: String,
    pub topology: RenewerTopology,
    pub renew_ms: DurationValue,
    pub awaits_reply_before_rearm: bool,
    pub unbounded_reply_wait: bool,
    pub reply_timeout_ms: Option<u64>,
    pub retries_on_failure: bool,
    pub stops_on_terminal_status: bool,
    pub unchanged_state_guard: Option<String>,
    pub timer_site: LeaseSpan,
    pub send_site: Option<LeaseSpan>,
    pub protocol_tokens: Vec<String>,
    pub imported_const_modules: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RouteLinkIr {
    pub path: String,
    pub line: u32,
    pub tokens: Vec<String>,
    pub target_paths: Vec<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LeaseProgramIr {
    pub holders: Vec<LeaseHolderIr>,
    pub renewers: Vec<LeaseRenewerIr>,
    pub route_links: Vec<RouteLinkIr>,
}

/// Extracts all lease holders, renewers, and route links from `program` deterministically.
pub fn extract_program(program: &Program) -> LeaseProgramIr {
    let mut source_files: Vec<(FileId, &str, &str)> = Vec::new();
    let mut path_by_id: BTreeMap<FileId, &str> = BTreeMap::new();
    for (id, file) in program.files.iter().enumerate() {
        path_by_id.insert(id, file.path.as_str());
        if file.kind != FileKind::Source || !file.parsed || is_non_prod_path(file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        source_files.push((id, file.path.as_str(), text));
    }

    // Identify timer/lease candidate files first so we only parse relevant files and their imports.
    let mut candidate_ids: BTreeSet<FileId> = BTreeSet::new();
    for &(id, _, text) in &source_files {
        if looks_like_lease_candidate(text) {
            candidate_ids.insert(id);
        }
    }
    if candidate_ids.is_empty() {
        return LeaseProgramIr::default();
    }

    // Expand to direct and 2-hop imported files (e.g. constants.ts, re-export barrels) for constant resolution.
    let mut const_scope_ids = candidate_ids.clone();
    for _ in 0..2 {
        let current: Vec<FileId> = const_scope_ids.iter().copied().collect();
        for fid in current {
            for (_, target, _) in program.imports.of(fid) {
                const_scope_ids.insert(target);
            }
        }
    }

    // Pass 1: resolve numeric constants (and object-literal numeric properties) across all relevant files.
    let const_table = resolve_numeric_constants(program, &source_files, &const_scope_ids);

    // Pass 2: extract holders and renewers from candidate files.
    let mut out = LeaseProgramIr::default();
    let mut holder_paths: BTreeSet<String> = BTreeSet::new();
    for &(id, path, text) in &source_files {
        if !candidate_ids.contains(&id) {
            continue;
        }
        let file_consts = const_table.get(&id);
        let imported_modules: Vec<String> = program
            .imports
            .of(id)
            .filter_map(|(_, target, _)| path_by_id.get(&target).map(|p| (*p).to_string()))
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        extract_file(path, text, file_consts, &imported_modules, &mut out);
    }

    for h in &out.holders {
        holder_paths.insert(h.path.clone());
    }

    // Pass 3: collect lightweight route/dispatcher links from files that import a holder module.
    if !holder_paths.is_empty() && !out.renewers.is_empty() {
        for &(id, path, text) in &source_files {
            if holder_paths.contains(path) {
                continue;
            }
            let target_paths: Vec<String> = program
                .imports
                .of(id)
                .filter_map(|(_, target, _)| {
                    let tp = path_by_id.get(&target)?;
                    holder_paths.contains(*tp).then(|| (*tp).to_string())
                })
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect();
            if target_paths.is_empty() {
                continue;
            }
            let tokens = extract_route_tokens_from_file(path, text);
            if !tokens.is_empty() {
                out.route_links.push(RouteLinkIr { path: path.to_string(), line: 1, tokens, target_paths });
            }
        }
    }

    out.holders.sort_by(|a, b| a.path.cmp(&b.path).then_with(|| a.timer_site.line.cmp(&b.timer_site.line)).then_with(|| a.key.cmp(&b.key)));
    out.renewers
        .sort_by(|a, b| a.path.cmp(&b.path).then_with(|| a.timer_site.line.cmp(&b.timer_site.line)).then_with(|| a.key.cmp(&b.key)));
    out.route_links.sort_by(|a, b| a.path.cmp(&b.path).then_with(|| a.line.cmp(&b.line)));
    out
}

fn is_non_prod_path(path: &str) -> bool {
    path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn looks_like_lease_candidate(text: &str) -> bool {
    text.contains("setTimeout") || text.contains("setInterval") || text.contains("Date.now") || text.contains("performance.now")
}

fn make_span(path: &str, text: &str, lines: &LineIndex<'_>, span: Span) -> LeaseSpan {
    let loc = lines.span(span.start, span.end);
    let raw = text.get(span.start as usize..span.end as usize).unwrap_or("");
    LeaseSpan { path: path.to_owned(), line: loc.line, column: loc.column, excerpt: compact_excerpt(raw, 120) }
}

fn compact_excerpt(raw: &str, max_chars: usize) -> String {
    let first_line = raw.lines().map(str::trim).find(|l| !l.is_empty()).unwrap_or("");
    let mut out = String::new();
    let mut prev_ws = false;
    for ch in first_line.chars() {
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

// ---------------------------------------------------------------------------
// Pass 1: Cross-file & intra-file numeric constant resolver
// ---------------------------------------------------------------------------

#[derive(Debug, Default, Clone)]
struct FileConstEnv {
    /// Local & imported scalar constants (`NAME` -> ms) and dotted object constants (`OBJ.PROP` -> ms).
    values: BTreeMap<String, u64>,
    /// Exported scalar & dotted constants visible to importers.
    exports: BTreeMap<String, u64>,
}

fn resolve_numeric_constants(
    program: &Program,
    source_files: &[(FileId, &str, &str)],
    scope_ids: &BTreeSet<FileId>,
) -> BTreeMap<FileId, FileConstEnv> {
    let mut envs: BTreeMap<FileId, FileConstEnv> = BTreeMap::new();
    let scoped: Vec<(FileId, &str, &str)> = source_files.iter().copied().filter(|(id, _, _)| scope_ids.contains(id)).collect();

    // Run up to 4 fixed-point passes so cross-file imported constants propagate cleanly.
    for _round in 0..4 {
        let mut changed = false;
        for &(id, path, text) in &scoped {
            let allocator = Allocator::default();
            let source_type = SourceType::from_path(path).unwrap_or_default();
            let parsed = Parser::new(&allocator, text, source_type).parse();
            if !parsed.diagnostics.is_empty() {
                continue;
            }

            let mut env = envs.get(&id).cloned().unwrap_or_default();

            // Pull imported constants from resolved target modules.
            let mut import_map: BTreeMap<String, FileId> = BTreeMap::new();
            for (imp_idx, target_id, _) in program.imports.of(id) {
                if let Some(imp) = program.files[id].imports.get(imp_idx) {
                    import_map.insert(imp.specifier.clone(), target_id);
                }
            }

            for stmt in &parsed.program.body {
                if let Statement::ImportDeclaration(imp) = stmt
                    && let Some(src_str) = imp.source.value.as_str()
                    && let Some(&target_id) = import_map.get(src_str)
                    && let Some(target_env) = envs.get(&target_id)
                    && let Some(specs) = &imp.specifiers
                {
                    for spec in specs {
                        match spec {
                            ImportDeclarationSpecifier::ImportSpecifier(s) => {
                                let imported = s.imported.name().as_str();
                                let local = s.local.name.as_str();
                                if let Some(&val) = target_env.exports.get(imported)
                                    && env.values.insert(local.to_string(), val) != Some(val)
                                {
                                    changed = true;
                                }
                                let prefix = format!("{imported}.");
                                for (k, &v) in &target_env.exports {
                                    if let Some(rest) = k.strip_prefix(&prefix) {
                                        let mapped = format!("{local}.{rest}");
                                        if env.values.insert(mapped, v) != Some(v) {
                                            changed = true;
                                        }
                                    }
                                }
                            }
                            ImportDeclarationSpecifier::ImportNamespaceSpecifier(ns) => {
                                let local = ns.local.name.as_str();
                                for (k, &v) in &target_env.exports {
                                    let mapped = format!("{local}.{k}");
                                    if env.values.insert(mapped, v) != Some(v) {
                                        changed = true;
                                    }
                                }
                            }
                            ImportDeclarationSpecifier::ImportDefaultSpecifier(def) => {
                                let local = def.local.name.as_str();
                                if let Some(&val) = target_env.exports.get("default")
                                    && env.values.insert(local.to_string(), val) != Some(val)
                                {
                                    changed = true;
                                }
                            }
                        }
                    }
                }
            }

            // Evaluate local & exported const declarations.
            for stmt in &parsed.program.body {
                match stmt {
                    Statement::VariableDeclaration(vd) => {
                        if eval_var_decl_consts(vd, false, &mut env) {
                            changed = true;
                        }
                    }
                    Statement::ExportDeclaration(ed) => {
                        if let Declaration::VariableDeclaration(vd) = &ed.declaration
                            && eval_var_decl_consts(vd, true, &mut env)
                        {
                            changed = true;
                        }
                    }
                    Statement::ExportNamedDeclaration(ed) => {
                        for spec in &ed.specifiers {
                            let from_name = spec.local.name().as_str();
                            let to_name = spec.exported.name().as_str();
                            if let Some(&v) = env.values.get(from_name)
                                && env.exports.insert(to_name.to_string(), v) != Some(v)
                            {
                                changed = true;
                            }
                        }
                    }
                    Statement::ExportFromDeclaration(ef) => {
                        if let Some(src_str) = ef.source.value.as_str()
                            && let Some(&target_id) = import_map.get(src_str)
                            && let Some(target_env) = envs.get(&target_id)
                        {
                            for spec in &ef.specifiers {
                                let from_name = spec.local.name().as_str();
                                let to_name = spec.exported.name().as_str();
                                if let Some(&v) = target_env.exports.get(from_name)
                                    && env.exports.insert(to_name.to_string(), v) != Some(v)
                                {
                                    changed = true;
                                }
                            }
                        }
                    }
                    Statement::ExportAllDeclaration(ea) => {
                        if let Some(src_str) = ea.source.value.as_str()
                            && let Some(&target_id) = import_map.get(src_str)
                            && let Some(target_env) = envs.get(&target_id)
                        {
                            for (k, &v) in &target_env.exports {
                                if env.exports.insert(k.clone(), v) != Some(v) {
                                    changed = true;
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }

            envs.insert(id, env);
        }
        if !changed {
            break;
        }
    }
    envs
}

fn eval_var_decl_consts(vd: &VariableDeclaration<'_>, exported: bool, env: &mut FileConstEnv) -> bool {
    let mut changed = false;
    for decl in &vd.declarations {
        let Some(init) = &decl.init else { continue };
        let BindingPattern::BindingIdentifier(id) = &decl.id else { continue };
        let name = id.name.as_str();
        if let Some(val) = eval_numeric_expr(init, &env.values, None) {
            if env.values.insert(name.to_string(), val) != Some(val) {
                changed = true;
            }
            if exported && env.exports.insert(name.to_string(), val) != Some(val) {
                changed = true;
            }
        } else if let Expression::ObjectExpression(obj) = init.get_inner_expression() {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop
                    && let Some(k) = key_name(&p.key)
                    && let Some(val) = eval_numeric_expr(&p.value, &env.values, None)
                {
                    let dotted = format!("{name}.{k}");
                    if env.values.insert(dotted.clone(), val) != Some(val) {
                        changed = true;
                    }
                    if exported && env.exports.insert(dotted, val) != Some(val) {
                        changed = true;
                    }
                }
            }
        }
    }
    changed
}

fn eval_numeric_expr(expr: &Expression<'_>, env: &BTreeMap<String, u64>, local: Option<&BTreeMap<String, u64>>) -> Option<u64> {
    let f = eval_numeric_f64(expr, env, local, 0)?;
    if !f.is_finite() || f <= 0.0 || f > (u64::MAX as f64) {
        return None;
    }
    Some(f.round() as u64)
}

fn eval_numeric_f64(
    expr: &Expression<'_>,
    env: &BTreeMap<String, u64>,
    local: Option<&BTreeMap<String, u64>>,
    depth: usize,
) -> Option<f64> {
    if depth > 16 {
        return None;
    }
    match expr.get_inner_expression() {
        Expression::NumericLiteral(n) => Some(n.value),
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            if let Some(v) = local.and_then(|m| m.get(name)) {
                return Some(*v as f64);
            }
            env.get(name).map(|v| *v as f64)
        }
        Expression::StaticMemberExpression(m) => {
            let prop = m.property.name.as_str();
            match m.object.get_inner_expression() {
                Expression::ThisExpression(_) => {
                    let key = format!("this.{prop}");
                    local.and_then(|map| map.get(&key)).map(|v| *v as f64)
                }
                Expression::Identifier(obj) => {
                    let key = format!("{}.{prop}", obj.name.as_str());
                    local.and_then(|map| map.get(&key)).or_else(|| env.get(&key)).map(|v| *v as f64)
                }
                _ => None,
            }
        }
        Expression::UnaryExpression(u) => {
            let v = eval_numeric_f64(&u.argument, env, local, depth + 1)?;
            match u.operator {
                UnaryOperator::UnaryPlus => Some(v),
                UnaryOperator::UnaryNegation => Some(-v),
                _ => None,
            }
        }
        Expression::BinaryExpression(b) => {
            let l = eval_numeric_f64(&b.left, env, local, depth + 1)?;
            let r = eval_numeric_f64(&b.right, env, local, depth + 1)?;
            match b.operator {
                BinaryOperator::Addition => Some(l + r),
                BinaryOperator::Subtraction => Some(l - r),
                BinaryOperator::Multiplication => Some(l * r),
                BinaryOperator::Division if r != 0.0 => Some(l / r),
                _ => None,
            }
        }
        _ => None,
    }
}

fn eval_duration(expr: &Expression<'_>, text: &str, env: &BTreeMap<String, u64>, local: &BTreeMap<String, u64>) -> DurationValue {
    if let Some(ms) = eval_numeric_expr(expr, env, Some(local)) {
        DurationValue::Known(ms)
    } else {
        DurationValue::Symbolic(compact_excerpt(slice_text(text, expr.span()), 48))
    }
}

// ---------------------------------------------------------------------------
// Pass 2: Per-file scope-unit extraction (classes, factories, module scopes)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct TimerArmSite {
    is_interval: bool,
    handle: Option<String>,
    duration: DurationValue,
    span: Span,
    callback_calls: Vec<String>,
    callback_has_transport: bool,
    callback_mutated_state: Option<(String, String)>,
    callback_calls_abort: bool,
}

#[derive(Debug, Clone)]
struct ClearTimerSite {
    handle: Option<String>,
    span: Span,
}

#[derive(Debug, Clone)]
struct DeadlineSite {
    duration: DurationValue,
    span: Span,
    refreshed: bool,
    mutated_state: Option<(String, String)>,
}

#[derive(Debug, Clone)]
struct AsyncMethodFacts {
    name: String,
    is_async: bool,
    has_transport_call: bool,
    send_span: Option<Span>,
    awaits_transport_or_reply: bool,
    rearms_after_await: bool,
    rearm_targets: Vec<String>,
    reply_timeout_ms: Option<u64>,
    retries_on_failure: bool,
    stops_on_terminal_status: bool,
    has_in_flight_guard: bool,
    unchanged_state_guard: Option<String>,
    async_sleep_loop_duration: Option<(DurationValue, Span)>,
}

#[derive(Debug, Default)]
struct ScopeFacts {
    local_consts: BTreeMap<String, u64>,
    sleep_helpers: BTreeMap<String, (DurationValue, Span)>,
    timer_arms: Vec<TimerArmSite>,
    clear_timers: Vec<ClearTimerSite>,
    deadlines: Vec<DeadlineSite>,
    methods: Vec<AsyncMethodFacts>,
    protocol_tokens: BTreeSet<String>,
    exported_symbols: BTreeSet<String>,
    has_any_state_release: Option<(String, String)>,
}

fn extract_file(path: &str, text: &str, file_consts: Option<&FileConstEnv>, imported_modules: &[String], out: &mut LeaseProgramIr) {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return;
    }

    let lines = LineIndex::new(text);
    let source_digest = format!("xxh3:{:016x}", xxhash_rust::xxh3::xxh3_64(text.as_bytes()));
    let empty_env = BTreeMap::new();
    let env = file_consts.map_or(&empty_env, |c| &c.values);

    // Collect file-wide exported symbols & top-level constants/tokens.
    let mut file_exports = BTreeSet::new();
    let mut module_stmts: Vec<&Statement<'_>> = Vec::new();
    let mut handled_any_unit = false;

    for stmt in &parsed.program.body {
        match stmt {
            Statement::ClassDeclaration(cls) => {
                let name = cls.id.as_ref().map_or_else(|| file_stem(path), |id| id.name.as_str().to_string());
                if analyze_class(cls, &name, false, path, text, &lines, &source_digest, env, imported_modules, out) {
                    handled_any_unit = true;
                }
            }
            Statement::ExportDeclaration(ed) => match &ed.declaration {
                Declaration::ClassDeclaration(cls) => {
                    let name = cls.id.as_ref().map_or_else(|| file_stem(path), |id| id.name.as_str().to_string());
                    file_exports.insert(name.clone());
                    if analyze_class(cls, &name, true, path, text, &lines, &source_digest, env, imported_modules, out) {
                        handled_any_unit = true;
                    }
                }
                Declaration::FunctionDeclaration(f) => {
                    let name = f.id.as_ref().map_or_else(|| file_stem(path), |id| id.name.as_str().to_string());
                    file_exports.insert(name.clone());
                    if analyze_factory_function(f, &name, true, path, text, &lines, &source_digest, env, imported_modules, out) {
                        handled_any_unit = true;
                    } else {
                        module_stmts.push(stmt);
                    }
                }
                Declaration::VariableDeclaration(vd) => {
                    let mut consumed = false;
                    for decl in &vd.declarations {
                        if let BindingPattern::BindingIdentifier(id) = &decl.id {
                            file_exports.insert(id.name.as_str().to_string());
                        }
                        if let Some(init) = &decl.init
                            && analyze_var_unit(decl, init, true, path, text, &lines, &source_digest, env, imported_modules, out)
                        {
                            consumed = true;
                            handled_any_unit = true;
                        }
                    }
                    if !consumed {
                        module_stmts.push(stmt);
                    }
                }
                _ => module_stmts.push(stmt),
            },
            Statement::ExportDefaultDeclaration(ed) => match &ed.declaration {
                ExportDefaultDeclarationKind::ClassDeclaration(cls) => {
                    let name = cls.id.as_ref().map_or_else(|| file_stem(path), |id| id.name.as_str().to_string());
                    file_exports.insert(name.clone());
                    if analyze_class(cls, &name, true, path, text, &lines, &source_digest, env, imported_modules, out) {
                        handled_any_unit = true;
                    }
                }
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    let name = f.id.as_ref().map_or_else(|| file_stem(path), |id| id.name.as_str().to_string());
                    file_exports.insert(name.clone());
                    if analyze_factory_function(f, &name, true, path, text, &lines, &source_digest, env, imported_modules, out) {
                        handled_any_unit = true;
                    } else {
                        module_stmts.push(stmt);
                    }
                }
                _ => module_stmts.push(stmt),
            },
            Statement::FunctionDeclaration(f) => {
                let name = f.id.as_ref().map_or_else(|| file_stem(path), |id| id.name.as_str().to_string());
                if analyze_factory_function(f, &name, false, path, text, &lines, &source_digest, env, imported_modules, out) {
                    handled_any_unit = true;
                } else {
                    module_stmts.push(stmt);
                }
            }
            Statement::VariableDeclaration(vd) => {
                let mut consumed = false;
                for decl in &vd.declarations {
                    if let Some(init) = &decl.init
                        && analyze_var_unit(decl, init, false, path, text, &lines, &source_digest, env, imported_modules, out)
                    {
                        consumed = true;
                        handled_any_unit = true;
                    }
                }
                if !consumed {
                    module_stmts.push(stmt);
                }
            }
            _ => module_stmts.push(stmt),
        }
    }

    // Fallback: module-scoped singleton (top-level functions sharing module-level let timer/state).
    if !module_stmts.is_empty() && (!handled_any_unit || module_stmts.len() >= 2) {
        let owner = file_stem(path);
        let mut facts = ScopeFacts { exported_symbols: file_exports, ..Default::default() };
        add_identifier_tokens(&owner, &mut facts.protocol_tokens);
        for s in &module_stmts {
            scan_stmt_into_scope(s, text, env, &mut facts);
        }
        finalize_scope_unit(&owner, path, text, &lines, &source_digest, imported_modules, &facts, out);
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_var_unit(
    decl: &oxc_ast::ast::VariableDeclarator<'_>,
    init: &Expression<'_>,
    exported: bool,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    source_digest: &str,
    env: &BTreeMap<String, u64>,
    imported_modules: &[String],
    out: &mut LeaseProgramIr,
) -> bool {
    let name = match &decl.id {
        BindingPattern::BindingIdentifier(id) => id.name.as_str().to_string(),
        _ => return false,
    };
    match init.get_inner_expression() {
        Expression::ClassExpression(cls) => {
            analyze_class(cls, &name, exported, path, text, lines, source_digest, env, imported_modules, out)
        }
        Expression::ArrowFunctionExpression(arrow) => {
            let ArrowFunctionBody::FunctionBody(body) = &arrow.body else { return false };
            analyze_factory_body(
                &name,
                exported,
                &arrow.params.items,
                &body.statements,
                path,
                text,
                lines,
                source_digest,
                env,
                imported_modules,
                out,
            )
        }
        Expression::FunctionExpression(f) => {
            analyze_factory_function(f, &name, exported, path, text, lines, source_digest, env, imported_modules, out)
        }
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_class(
    cls: &Class<'_>,
    name: &str,
    exported: bool,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    source_digest: &str,
    env: &BTreeMap<String, u64>,
    imported_modules: &[String],
    out: &mut LeaseProgramIr,
) -> bool {
    let mut facts = ScopeFacts::default();
    if exported {
        facts.exported_symbols.insert(name.to_string());
    }
    add_identifier_tokens(name, &mut facts.protocol_tokens);

    // Pass A: collect class field numeric defaults & constructor param defaults.
    for elem in &cls.body.body {
        match elem {
            ClassElement::PropertyDefinition(prop) => {
                if let Some(k) = key_name(&prop.key) {
                    add_identifier_tokens(k, &mut facts.protocol_tokens);
                    if let Some(val_expr) = &prop.value
                        && let Some(ms) = eval_numeric_expr(val_expr, env, Some(&facts.local_consts))
                    {
                        facts.local_consts.insert(format!("this.{k}"), ms);
                        facts.local_consts.insert(k.to_string(), ms);
                    }
                }
            }
            ClassElement::MethodDefinition(m) if key_name(&m.key) == Some("constructor") => {
                collect_param_defaults(&m.value.params.items, env, &mut facts.local_consts);
                if let Some(body) = &m.value.body {
                    collect_constructor_field_defaults(&body.statements, env, &mut facts.local_consts);
                }
            }
            ClassElement::MethodDefinition(m) => {
                if let Some(mname) = key_name(&m.key)
                    && let Some(body) = &m.value.body
                    && let Some(sleep_dur) = extract_sleep_helper_duration(&body.statements, text, env, &facts.local_consts)
                {
                    facts.sleep_helpers.insert(mname.to_string(), sleep_dur);
                }
            }
            _ => {}
        }
    }

    // Pass B: scan every class method & arrow property body.
    for elem in &cls.body.body {
        match elem {
            ClassElement::MethodDefinition(m) => {
                let mname = key_name(&m.key).unwrap_or("method");
                add_identifier_tokens(mname, &mut facts.protocol_tokens);
                if let Some(body) = &m.value.body {
                    let mut method_local = facts.local_consts.clone();
                    collect_param_defaults(&m.value.params.items, env, &mut method_local);
                    scan_method_body(mname, m.value.r#async, &body.statements, text, env, &method_local, &mut facts);
                }
            }
            ClassElement::PropertyDefinition(prop) => {
                let pname = key_name(&prop.key).unwrap_or("prop");
                if let Some(val) = &prop.value {
                    match val.get_inner_expression() {
                        Expression::ArrowFunctionExpression(a) => {
                            if let ArrowFunctionBody::FunctionBody(body) = &a.body {
                                let mut method_local = facts.local_consts.clone();
                                collect_param_defaults(&a.params.items, env, &mut method_local);
                                scan_method_body(pname, a.r#async, &body.statements, text, env, &method_local, &mut facts);
                            }
                        }
                        Expression::FunctionExpression(f) => {
                            if let Some(body) = &f.body {
                                let mut method_local = facts.local_consts.clone();
                                collect_param_defaults(&f.params.items, env, &mut method_local);
                                scan_method_body(pname, f.r#async, &body.statements, text, env, &method_local, &mut facts);
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    finalize_scope_unit(name, path, text, lines, source_digest, imported_modules, &facts, out)
}

#[allow(clippy::too_many_arguments)]
fn analyze_factory_function(
    f: &Function<'_>,
    name: &str,
    exported: bool,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    source_digest: &str,
    env: &BTreeMap<String, u64>,
    imported_modules: &[String],
    out: &mut LeaseProgramIr,
) -> bool {
    let Some(body) = &f.body else { return false };
    analyze_factory_body(name, exported, &f.params.items, &body.statements, path, text, lines, source_digest, env, imported_modules, out)
}

#[allow(clippy::too_many_arguments)]
fn analyze_factory_body(
    name: &str,
    exported: bool,
    params: &[FormalParameter<'_>],
    stmts: &[Statement<'_>],
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    source_digest: &str,
    env: &BTreeMap<String, u64>,
    imported_modules: &[String],
    out: &mut LeaseProgramIr,
) -> bool {
    let mut facts = ScopeFacts::default();
    if exported {
        facts.exported_symbols.insert(name.to_string());
    }
    add_identifier_tokens(name, &mut facts.protocol_tokens);
    collect_param_defaults(params, env, &mut facts.local_consts);

    // Collect local const numeric declarations inside the factory first.
    for stmt in stmts {
        if let Statement::VariableDeclaration(vd) = stmt {
            for decl in &vd.declarations {
                if let BindingPattern::BindingIdentifier(id) = &decl.id
                    && let Some(init) = &decl.init
                    && let Some(ms) = eval_numeric_expr(init, env, Some(&facts.local_consts))
                {
                    facts.local_consts.insert(id.name.as_str().to_string(), ms);
                }
            }
        }
    }

    for stmt in stmts {
        scan_stmt_into_scope(stmt, text, env, &mut facts);
    }

    // Also inspect top-level body itself as a method if it has an async loop or direct setInterval/setTimeout.
    let local_copy = facts.local_consts.clone();
    let method_facts = extract_async_method_facts(name, false, stmts, text, env, &local_copy, &facts.sleep_helpers);
    if method_facts.has_transport_call || method_facts.async_sleep_loop_duration.is_some() {
        facts.methods.push(method_facts);
    }

    finalize_scope_unit(name, path, text, lines, source_digest, imported_modules, &facts, out)
}

fn collect_param_defaults(params: &[FormalParameter<'_>], env: &BTreeMap<String, u64>, local: &mut BTreeMap<String, u64>) {
    for param in params {
        collect_binding_defaults(&param.pattern, env, local);
    }
}

fn collect_binding_defaults(pat: &BindingPattern<'_>, env: &BTreeMap<String, u64>, local: &mut BTreeMap<String, u64>) {
    match pat {
        BindingPattern::AssignmentPattern(ap) => {
            if let BindingPattern::BindingIdentifier(id) = &ap.left
                && let Some(ms) = eval_numeric_expr(&ap.right, env, Some(local))
            {
                local.insert(id.name.as_str().to_string(), ms);
                local.insert(format!("this.{}", id.name.as_str()), ms);
            } else {
                collect_binding_defaults(&ap.left, env, local);
            }
        }
        BindingPattern::ObjectPattern(obj) => {
            for prop in &obj.properties {
                collect_binding_defaults(&prop.value, env, local);
            }
        }
        _ => {}
    }
}

fn collect_constructor_field_defaults(stmts: &[Statement<'_>], env: &BTreeMap<String, u64>, local: &mut BTreeMap<String, u64>) {
    for stmt in stmts {
        if let Statement::ExpressionStatement(es) = stmt
            && let Expression::AssignmentExpression(assign) = es.expression.get_inner_expression()
            && let AssignmentTarget::StaticMemberExpression(m) = &assign.left
            && matches!(m.object.get_inner_expression(), Expression::ThisExpression(_))
        {
            let prop = m.property.name.as_str();
            if let Some(ms) = eval_numeric_expr(&assign.right, env, Some(local)) {
                local.insert(format!("this.{prop}"), ms);
            } else if let Expression::LogicalExpression(log) = assign.right.get_inner_expression()
                && let Some(ms) = eval_numeric_expr(&log.right, env, Some(local))
            {
                local.insert(format!("this.{prop}"), ms);
            }
        }
    }
}

fn scan_stmt_into_scope(stmt: &Statement<'_>, text: &str, env: &BTreeMap<String, u64>, facts: &mut ScopeFacts) {
    let local_copy = facts.local_consts.clone();
    match stmt {
        Statement::FunctionDeclaration(f) => {
            let name = f.id.as_ref().map_or("fn", |id| id.name.as_str());
            if let Some(body) = &f.body {
                let mut mlocal = local_copy;
                collect_param_defaults(&f.params.items, env, &mut mlocal);
                scan_method_body(name, f.r#async, &body.statements, text, env, &mlocal, facts);
            }
        }
        Statement::ExportDeclaration(ed) => {
            if let Declaration::FunctionDeclaration(f) = &ed.declaration {
                let name = f.id.as_ref().map_or("fn", |id| id.name.as_str());
                if let Some(body) = &f.body {
                    let mut mlocal = local_copy;
                    collect_param_defaults(&f.params.items, env, &mut mlocal);
                    scan_method_body(name, f.r#async, &body.statements, text, env, &mlocal, facts);
                }
            } else if let Declaration::VariableDeclaration(vd) = &ed.declaration {
                scan_var_decl_into_scope(vd, text, env, facts);
            }
        }
        Statement::VariableDeclaration(vd) => scan_var_decl_into_scope(vd, text, env, facts),
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                scan_expr_for_methods_and_timers(arg, text, env, &local_copy, facts);
            }
        }
        _ => {
            scan_stmts_for_timers(std::slice::from_ref(stmt), text, env, &local_copy, facts);
        }
    }
}

fn scan_var_decl_into_scope(vd: &VariableDeclaration<'_>, text: &str, env: &BTreeMap<String, u64>, facts: &mut ScopeFacts) {
    for decl in &vd.declarations {
        let Some(init) = &decl.init else { continue };
        let name = match &decl.id {
            BindingPattern::BindingIdentifier(id) => id.name.as_str(),
            _ => "anon",
        };
        if let Some(ms) = eval_numeric_expr(init, env, Some(&facts.local_consts)) {
            facts.local_consts.insert(name.to_string(), ms);
        }
        let local_copy = facts.local_consts.clone();
        match init.get_inner_expression() {
            Expression::ArrowFunctionExpression(a) => {
                let mut mlocal = local_copy;
                collect_param_defaults(&a.params.items, env, &mut mlocal);
                if let ArrowFunctionBody::FunctionBody(b) = &a.body {
                    scan_method_body(name, a.r#async, &b.statements, text, env, &mlocal, facts);
                }
            }
            Expression::FunctionExpression(f) => {
                if let Some(b) = &f.body {
                    let mut mlocal = local_copy;
                    collect_param_defaults(&f.params.items, env, &mut mlocal);
                    scan_method_body(name, f.r#async, &b.statements, text, env, &mlocal, facts);
                }
            }
            _ => {
                scan_expr_for_methods_and_timers(init, text, env, &local_copy, facts);
            }
        }
    }
}

fn scan_expr_for_methods_and_timers(
    expr: &Expression<'_>,
    text: &str,
    env: &BTreeMap<String, u64>,
    local: &BTreeMap<String, u64>,
    facts: &mut ScopeFacts,
) {
    match expr.get_inner_expression() {
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop {
                    let pname = key_name(&p.key).unwrap_or("prop");
                    match p.value.get_inner_expression() {
                        Expression::FunctionExpression(f) => {
                            if let Some(b) = &f.body {
                                let mut mlocal = local.clone();
                                collect_param_defaults(&f.params.items, env, &mut mlocal);
                                scan_method_body(pname, f.r#async, &b.statements, text, env, &mlocal, facts);
                            }
                        }
                        Expression::ArrowFunctionExpression(a) => {
                            if let ArrowFunctionBody::FunctionBody(b) = &a.body {
                                let mut mlocal = local.clone();
                                collect_param_defaults(&a.params.items, env, &mut mlocal);
                                scan_method_body(pname, a.r#async, &b.statements, text, env, &mlocal, facts);
                            }
                        }
                        _ => scan_expr_for_timers(&p.value, None, text, env, local, facts),
                    }
                }
            }
        }
        _ => scan_expr_for_timers(expr, None, text, env, local, facts),
    }
}

fn scan_method_body(
    name: &str,
    is_async: bool,
    stmts: &[Statement<'_>],
    text: &str,
    env: &BTreeMap<String, u64>,
    local: &BTreeMap<String, u64>,
    facts: &mut ScopeFacts,
) {
    let mut mlocal = local.clone();
    for stmt in stmts {
        if let Statement::VariableDeclaration(vd) = stmt {
            for decl in &vd.declarations {
                if let BindingPattern::BindingIdentifier(id) = &decl.id
                    && let Some(init) = &decl.init
                    && let Some(ms) = eval_numeric_expr(init, env, Some(&mlocal))
                {
                    mlocal.insert(id.name.as_str().to_string(), ms);
                }
            }
        }
    }

    scan_stmts_for_timers(stmts, text, env, &mlocal, facts);
    collect_protocol_tokens_from_stmts(stmts, &mut facts.protocol_tokens);

    let mf = extract_async_method_facts(name, is_async, stmts, text, env, &mlocal, &facts.sleep_helpers);
    if mf.has_transport_call || mf.async_sleep_loop_duration.is_some() || mf.rearms_after_await || mf.reply_timeout_ms.is_some() {
        facts.methods.push(mf);
    }
}

fn scan_stmts_for_timers(
    stmts: &[Statement<'_>],
    text: &str,
    env: &BTreeMap<String, u64>,
    local: &BTreeMap<String, u64>,
    facts: &mut ScopeFacts,
) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => scan_expr_for_timers(&es.expression, None, text, env, local, facts),
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    let handle = match &d.id {
                        BindingPattern::BindingIdentifier(id) => Some(id.name.as_str().to_string()),
                        _ => None,
                    };
                    if let Some(init) = &d.init {
                        scan_expr_for_timers(init, handle.as_deref(), text, env, local, facts);
                    }
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    scan_expr_for_timers(arg, None, text, env, local, facts);
                }
            }
            Statement::BlockStatement(b) => scan_stmts_for_timers(&b.body, text, env, local, facts),
            Statement::IfStatement(i) => {
                scan_expr_for_timers(&i.test, None, text, env, local, facts);
                scan_stmts_for_timers(std::slice::from_ref(&i.consequent), text, env, local, facts);
                if let Some(alt) = &i.alternate {
                    scan_stmts_for_timers(std::slice::from_ref(alt), text, env, local, facts);
                }
            }
            Statement::TryStatement(t) => {
                scan_stmts_for_timers(&t.block.body, text, env, local, facts);
                if let Some(h) = &t.handler {
                    scan_stmts_for_timers(&h.body.body, text, env, local, facts);
                }
                if let Some(f) = &t.finalizer {
                    scan_stmts_for_timers(&f.body, text, env, local, facts);
                }
            }
            Statement::WhileStatement(w) => {
                scan_expr_for_timers(&w.test, None, text, env, local, facts);
                scan_stmts_for_timers(std::slice::from_ref(&w.body), text, env, local, facts);
            }
            Statement::ForStatement(f) => {
                scan_stmts_for_timers(std::slice::from_ref(&f.body), text, env, local, facts);
            }
            Statement::ForOfStatement(f) => {
                scan_stmts_for_timers(std::slice::from_ref(&f.body), text, env, local, facts);
            }
            Statement::ForInStatement(f) => {
                scan_stmts_for_timers(std::slice::from_ref(&f.body), text, env, local, facts);
            }
            Statement::SwitchStatement(sw) => {
                for case in &sw.cases {
                    scan_stmts_for_timers(&case.consequent, text, env, local, facts);
                }
            }
            _ => {}
        }
    }
}

fn scan_expr_for_timers(
    expr: &Expression<'_>,
    assigned_to: Option<&str>,
    text: &str,
    env: &BTreeMap<String, u64>,
    local: &BTreeMap<String, u64>,
    facts: &mut ScopeFacts,
) {
    match expr.get_inner_expression() {
        Expression::AssignmentExpression(assign) => {
            let target_name = assignment_target_name(&assign.left);
            // Check for deadline refresh: `expiresAt = Date.now() + T`.
            if let Some(dur) = extract_now_plus_duration(&assign.right, text, env, local) {
                facts.deadlines.push(DeadlineSite { duration: dur, span: assign.span, refreshed: true, mutated_state: None });
            }
            if let Some((state, action)) = detect_state_release_assignment(&assign.left, &assign.right)
                && facts.has_any_state_release.is_none()
            {
                facts.has_any_state_release = Some((state, action));
            }
            scan_expr_for_timers(&assign.right, target_name.as_deref(), text, env, local, facts);
        }
        Expression::BinaryExpression(bin) => {
            // Check for `Date.now() - updatedAt >= T` or `now - ts > T`.
            if matches!(
                bin.operator,
                BinaryOperator::GreaterEqualThan | BinaryOperator::GreaterThan | BinaryOperator::LessEqualThan | BinaryOperator::LessThan
            ) && let Some(dur) = extract_deadline_comparison(bin, text, env, local)
            {
                facts.deadlines.push(DeadlineSite {
                    duration: dur,
                    span: bin.span,
                    refreshed: false,
                    mutated_state: facts.has_any_state_release.clone(),
                });
            }
            scan_expr_for_timers(&bin.left, None, text, env, local, facts);
            scan_expr_for_timers(&bin.right, None, text, env, local, facts);
        }
        Expression::CallExpression(call) => {
            let cname = callee_name(&call.callee).unwrap_or("");
            if cname == "setTimeout" || cname == "setInterval" {
                let is_interval = cname == "setInterval";
                let duration = call
                    .arguments
                    .get(1)
                    .and_then(|a| a.as_expression())
                    .map_or(DurationValue::Symbolic("missing".to_string()), |e| eval_duration(e, text, env, local));
                let mut cb_calls = Vec::new();
                let mut cb_has_transport = false;
                let mut cb_mutated = None;
                let mut cb_abort = false;
                if let Some(cb_expr) = call.arguments.first().and_then(|a| a.as_expression()) {
                    inspect_timer_callback(cb_expr, &mut cb_calls, &mut cb_has_transport, &mut cb_mutated, &mut cb_abort);
                }
                facts.timer_arms.push(TimerArmSite {
                    is_interval,
                    handle: assigned_to.map(ToString::to_string),
                    duration,
                    span: call.span,
                    callback_calls: cb_calls,
                    callback_has_transport: cb_has_transport,
                    callback_mutated_state: cb_mutated,
                    callback_calls_abort: cb_abort,
                });
                return;
            }
            if cname == "clearTimeout" || cname == "clearInterval" {
                let handle = call.arguments.first().and_then(|a| a.as_expression()).and_then(expr_handle_name);
                facts.clear_timers.push(ClearTimerSite { handle, span: call.span });
                return;
            }
            // Handle `timers.set(id, setTimeout(...))`.
            if cname == "set"
                && call.arguments.len() >= 2
                && let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
                && let Some(map_name) = expr_handle_name(&m.object)
                && let Some(val_arg) = call.arguments.get(1).and_then(|a| a.as_expression())
            {
                scan_expr_for_timers(val_arg, Some(&map_name), text, env, local, facts);
                return;
            }
            if STATE_RELEASE_METHODS.contains(&cname)
                && let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
                && let Some(obj) = expr_handle_name(&m.object)
                && facts.has_any_state_release.is_none()
            {
                facts.has_any_state_release = Some((obj, format!("{cname}()")));
            }
            let passthrough = if call.arguments.len() == 1 { assigned_to } else { None };
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    scan_expr_for_timers(e, passthrough, text, env, local, facts);
                }
            }
        }
        Expression::AwaitExpression(a) => scan_expr_for_timers(&a.argument, assigned_to, text, env, local, facts),
        Expression::UnaryExpression(u) => scan_expr_for_timers(&u.argument, assigned_to, text, env, local, facts),
        Expression::ConditionalExpression(c) => {
            scan_expr_for_timers(&c.test, None, text, env, local, facts);
            scan_expr_for_timers(&c.consequent, assigned_to, text, env, local, facts);
            scan_expr_for_timers(&c.alternate, assigned_to, text, env, local, facts);
        }
        Expression::LogicalExpression(l) => {
            scan_expr_for_timers(&l.left, None, text, env, local, facts);
            scan_expr_for_timers(&l.right, assigned_to, text, env, local, facts);
        }
        Expression::SequenceExpression(s) => {
            for e in &s.expressions {
                scan_expr_for_timers(e, None, text, env, local, facts);
            }
        }
        Expression::ChainExpression(c) => {
            if let oxc_ast::ast::ChainElement::CallExpression(call) = &c.expression {
                for arg in &call.arguments {
                    if let Some(e) = arg.as_expression() {
                        scan_expr_for_timers(e, None, text, env, local, facts);
                    }
                }
            }
        }
        _ => {}
    }
}

fn inspect_timer_callback(
    expr: &Expression<'_>,
    calls: &mut Vec<String>,
    has_transport: &mut bool,
    mutated_state: &mut Option<(String, String)>,
    calls_abort: &mut bool,
) {
    match expr.get_inner_expression() {
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(b) => {
                inspect_callback_stmts(&b.statements, calls, has_transport, mutated_state, calls_abort);
            }
            _ => {
                if let Some(e) = a.body.as_expression() {
                    inspect_callback_expr(e, calls, has_transport, mutated_state, calls_abort);
                }
            }
        },
        Expression::FunctionExpression(f) => {
            if let Some(b) = &f.body {
                inspect_callback_stmts(&b.statements, calls, has_transport, mutated_state, calls_abort);
            }
        }
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            calls.push(name.to_string());
            if is_transport_callee_name(name) {
                *has_transport = true;
            }
        }
        Expression::StaticMemberExpression(m) => {
            let name = m.property.name.as_str();
            calls.push(name.to_string());
            if is_transport_callee_name(name) {
                *has_transport = true;
            }
        }
        Expression::CallExpression(c) if callee_name(&c.callee) == Some("bind") => {
            if let Expression::StaticMemberExpression(m) = c.callee.get_inner_expression() {
                inspect_timer_callback(&m.object, calls, has_transport, mutated_state, calls_abort);
            }
        }
        _ => {}
    }
}

fn inspect_callback_stmts(
    stmts: &[Statement<'_>],
    calls: &mut Vec<String>,
    has_transport: &mut bool,
    mutated_state: &mut Option<(String, String)>,
    calls_abort: &mut bool,
) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                inspect_callback_expr(&es.expression, calls, has_transport, mutated_state, calls_abort);
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    inspect_callback_expr(arg, calls, has_transport, mutated_state, calls_abort);
                }
            }
            Statement::BlockStatement(b) => {
                inspect_callback_stmts(&b.body, calls, has_transport, mutated_state, calls_abort);
            }
            Statement::IfStatement(i) => {
                inspect_callback_stmts(std::slice::from_ref(&i.consequent), calls, has_transport, mutated_state, calls_abort);
                if let Some(alt) = &i.alternate {
                    inspect_callback_stmts(std::slice::from_ref(alt), calls, has_transport, mutated_state, calls_abort);
                }
            }
            Statement::TryStatement(t) => {
                inspect_callback_stmts(&t.block.body, calls, has_transport, mutated_state, calls_abort);
                if let Some(h) = &t.handler {
                    inspect_callback_stmts(&h.body.body, calls, has_transport, mutated_state, calls_abort);
                }
                if let Some(f) = &t.finalizer {
                    inspect_callback_stmts(&f.body, calls, has_transport, mutated_state, calls_abort);
                }
            }
            _ => {}
        }
    }
}

fn inspect_callback_expr(
    expr: &Expression<'_>,
    calls: &mut Vec<String>,
    has_transport: &mut bool,
    mutated_state: &mut Option<(String, String)>,
    calls_abort: &mut bool,
) {
    match expr.get_inner_expression() {
        Expression::CallExpression(call) => {
            if let Some(cname) = callee_name(&call.callee) {
                calls.push(cname.to_string());
                if cname == "abort" {
                    *calls_abort = true;
                }
                if is_transport_callee_name(cname) {
                    *has_transport = true;
                }
                if STATE_RELEASE_METHODS.contains(&cname) && mutated_state.is_none() {
                    if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() {
                        if let Some(obj) = expr_handle_name(&m.object) {
                            *mutated_state = Some((obj, format!("{cname}()")));
                        }
                    } else {
                        *mutated_state = Some((cname.to_string(), format!("{cname}()")));
                    }
                }
                // Also recognize explicit expiry/wake callbacks like `this.onExpire?.()`, `onResume()`,
                // or resetting state via an empty-collection call on `this` (`this.apply([], [])`).
                if mutated_state.is_none()
                    && (looks_like_expiry_callback_name(cname)
                        || (matches!(call.callee.get_inner_expression(), Expression::StaticMemberExpression(m) if matches!(m.object.get_inner_expression(), Expression::ThisExpression(_)))
                            && call.arguments.iter().any(|a| {
                                matches!(a.as_expression().map(Expression::get_inner_expression), Some(Expression::ArrayExpression(arr)) if arr.elements.is_empty())
                            })))
                {
                    *mutated_state = Some((cname.to_string(), format!("invokes {cname}()")));
                }
            }
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    inspect_callback_expr(e, calls, has_transport, mutated_state, calls_abort);
                }
            }
        }
        Expression::ChainExpression(c) => {
            if let oxc_ast::ast::ChainElement::CallExpression(call) = &c.expression
                && let Some(cname) = callee_name(&call.callee)
            {
                calls.push(cname.to_string());
                if cname == "abort" {
                    *calls_abort = true;
                }
                if mutated_state.is_none() && (STATE_RELEASE_METHODS.contains(&cname) || looks_like_expiry_callback_name(cname)) {
                    *mutated_state = Some((cname.to_string(), format!("invokes {cname}()")));
                }
            }
        }
        Expression::AssignmentExpression(a) => {
            if mutated_state.is_none()
                && let Some(rel) = detect_state_release_assignment(&a.left, &a.right)
            {
                *mutated_state = Some(rel);
            }
            inspect_callback_expr(&a.right, calls, has_transport, mutated_state, calls_abort);
        }
        Expression::UnaryExpression(u) => inspect_callback_expr(&u.argument, calls, has_transport, mutated_state, calls_abort),
        Expression::AwaitExpression(a) => inspect_callback_expr(&a.argument, calls, has_transport, mutated_state, calls_abort),
        Expression::LogicalExpression(l) => {
            inspect_callback_expr(&l.left, calls, has_transport, mutated_state, calls_abort);
            inspect_callback_expr(&l.right, calls, has_transport, mutated_state, calls_abort);
        }
        Expression::ConditionalExpression(c) => {
            inspect_callback_expr(&c.consequent, calls, has_transport, mutated_state, calls_abort);
            inspect_callback_expr(&c.alternate, calls, has_transport, mutated_state, calls_abort);
        }
        _ => {}
    }
}

fn looks_like_expiry_callback_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    lower.contains("expire")
        || lower.contains("resume")
        || lower.contains("unpause")
        || lower.contains("wake")
        || lower.contains("release")
        || lower.contains("evict")
        || lower.contains("timeout")
        || lower.contains("flush")
}

fn detect_state_release_assignment(left: &AssignmentTarget<'_>, right: &Expression<'_>) -> Option<(String, String)> {
    let target = assignment_target_name(left)?;
    let lower = target.to_ascii_lowercase();
    // Ignore resetting the timer handle itself (`this.timer = null`).
    if lower.contains("timer") || lower.contains("timeout") || lower.contains("interval") {
        return None;
    }
    let rhs = right.get_inner_expression();
    match rhs {
        Expression::BooleanLiteral(b) if !b.value => Some((target, "sets false".to_string())),
        Expression::NullLiteral(_) => Some((target, "sets null".to_string())),
        Expression::Identifier(id) if id.name.as_str() == "undefined" => Some((target, "sets undefined".to_string())),
        Expression::NewExpression(ne) if callee_name(&ne.callee).is_some_and(|n| matches!(n, "Set" | "Map")) => {
            Some((target, "resets collection".to_string()))
        }
        Expression::ArrayExpression(arr) if arr.elements.is_empty() => Some((target, "clears array".to_string())),
        Expression::NumericLiteral(n) if n.value == 0.0 && target.ends_with(".length") => {
            Some((target.trim_end_matches(".length").to_string(), "clears array".to_string()))
        }
        _ => None,
    }
}

fn extract_now_plus_duration(
    expr: &Expression<'_>,
    text: &str,
    env: &BTreeMap<String, u64>,
    local: &BTreeMap<String, u64>,
) -> Option<DurationValue> {
    let Expression::BinaryExpression(bin) = expr.get_inner_expression() else { return None };
    if bin.operator != BinaryOperator::Addition {
        return None;
    }
    if is_now_call(&bin.left) {
        return Some(eval_duration(&bin.right, text, env, local));
    }
    if is_now_call(&bin.right) {
        return Some(eval_duration(&bin.left, text, env, local));
    }
    None
}

fn extract_deadline_comparison(
    bin: &oxc_ast::ast::BinaryExpression<'_>,
    text: &str,
    env: &BTreeMap<String, u64>,
    local: &BTreeMap<String, u64>,
) -> Option<DurationValue> {
    if let Expression::BinaryExpression(sub) = bin.left.get_inner_expression()
        && sub.operator == BinaryOperator::Subtraction
        && is_now_call(&sub.left)
    {
        return Some(eval_duration(&bin.right, text, env, local));
    }
    if let Expression::BinaryExpression(sub) = bin.right.get_inner_expression()
        && sub.operator == BinaryOperator::Subtraction
        && is_now_call(&sub.left)
    {
        return Some(eval_duration(&bin.left, text, env, local));
    }
    None
}

fn is_now_call(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::CallExpression(c) => callee_name(&c.callee) == Some("now"),
        Expression::Identifier(id) => matches!(id.name.as_str(), "now" | "nowMs" | "currentTime"),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Async transport / retry / timeout / reply-wait analysis
// ---------------------------------------------------------------------------

fn extract_async_method_facts(
    name: &str,
    is_async: bool,
    stmts: &[Statement<'_>],
    text: &str,
    env: &BTreeMap<String, u64>,
    local: &BTreeMap<String, u64>,
    sleep_helpers: &BTreeMap<String, (DurationValue, Span)>,
) -> AsyncMethodFacts {
    let mut facts = AsyncMethodFacts {
        name: name.to_string(),
        is_async,
        has_transport_call: false,
        send_span: None,
        awaits_transport_or_reply: false,
        rearms_after_await: false,
        rearm_targets: Vec::new(),
        reply_timeout_ms: None,
        retries_on_failure: false,
        stops_on_terminal_status: false,
        has_in_flight_guard: false,
        unchanged_state_guard: None,
        async_sleep_loop_duration: None,
    };

    // Detect AbortController + setTimeout(() => ctrl.abort(), T) in this method.
    let mut abort_timeout_ms: Option<u64> = None;
    let mut seen_await = false;

    walk_async_stmts(stmts, text, env, local, sleep_helpers, &mut seen_await, &mut abort_timeout_ms, &mut facts);
    if facts.reply_timeout_ms.is_none() {
        facts.reply_timeout_ms = abort_timeout_ms;
    }
    facts
}

#[allow(clippy::too_many_arguments)]
fn walk_async_stmts(
    stmts: &[Statement<'_>],
    text: &str,
    env: &BTreeMap<String, u64>,
    local: &BTreeMap<String, u64>,
    sleep_helpers: &BTreeMap<String, (DurationValue, Span)>,
    seen_await: &mut bool,
    abort_timeout_ms: &mut Option<u64>,
    facts: &mut AsyncMethodFacts,
) {
    for stmt in stmts {
        match stmt {
            Statement::IfStatement(i) => {
                check_if_guards(i, text, facts);
                walk_async_expr(&i.test, text, env, local, seen_await, abort_timeout_ms, facts);
                let before = *seen_await;
                walk_async_stmts(std::slice::from_ref(&i.consequent), text, env, local, sleep_helpers, seen_await, abort_timeout_ms, facts);
                let after_cons = *seen_await;
                if let Some(alt) = &i.alternate {
                    let mut alt_seen = before;
                    walk_async_stmts(std::slice::from_ref(alt), text, env, local, sleep_helpers, &mut alt_seen, abort_timeout_ms, facts);
                    *seen_await = after_cons || alt_seen;
                }
            }
            Statement::TryStatement(t) => {
                let mut try_seen = *seen_await;
                walk_async_stmts(&t.block.body, text, env, local, sleep_helpers, &mut try_seen, abort_timeout_ms, facts);
                *seen_await = try_seen;

                let mut catch_stops = false;
                if let Some(h) = &t.handler {
                    let mut catch_seen = try_seen;
                    let before_rearm = facts.rearm_targets.len();
                    walk_async_stmts(&h.body.body, text, env, local, sleep_helpers, &mut catch_seen, abort_timeout_ms, facts);
                    if facts.rearm_targets.len() > before_rearm {
                        facts.retries_on_failure = true;
                    }
                    catch_stops = block_unconditionally_exits_or_stops(&h.body.body);
                }

                if let Some(f) = &t.finalizer {
                    let mut fin_seen = try_seen;
                    let before_rearm = facts.rearm_targets.len();
                    walk_async_stmts(&f.body, text, env, local, sleep_helpers, &mut fin_seen, abort_timeout_ms, facts);
                    if facts.rearm_targets.len() > before_rearm {
                        facts.retries_on_failure = true;
                        if try_seen {
                            facts.rearms_after_await = true;
                        }
                    }
                } else if t.handler.is_some() && !catch_stops {
                    // Mark tentative retry if subsequent statements in this block re-arm after try/catch.
                    let rest_pos = stmts.iter().position(|s| std::ptr::eq(s, stmt));
                    if let Some(pos) = rest_pos
                        && stmts_contain_rearm(&stmts[pos + 1..])
                    {
                        facts.retries_on_failure = true;
                    }
                }
            }
            Statement::WhileStatement(w) => {
                let mut loop_seen = *seen_await;
                walk_async_stmts(std::slice::from_ref(&w.body), text, env, local, sleep_helpers, &mut loop_seen, abort_timeout_ms, facts);
                if let Some(dur) = find_awaited_sleep_in_stmt(&w.body, text, env, local, sleep_helpers) {
                    facts.async_sleep_loop_duration = Some(dur);
                    facts.rearms_after_await = true;
                    facts.retries_on_failure = true;
                }
                *seen_await = loop_seen;
            }
            Statement::BlockStatement(b) => {
                walk_async_stmts(&b.body, text, env, local, sleep_helpers, seen_await, abort_timeout_ms, facts);
            }
            Statement::ExpressionStatement(es) => {
                walk_async_expr(&es.expression, text, env, local, seen_await, abort_timeout_ms, facts);
            }
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let Some(init) = &d.init {
                        walk_async_expr(init, text, env, local, seen_await, abort_timeout_ms, facts);
                    }
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    walk_async_expr(arg, text, env, local, seen_await, abort_timeout_ms, facts);
                }
            }
            _ => {}
        }
    }
}

fn walk_async_expr(
    expr: &Expression<'_>,
    text: &str,
    env: &BTreeMap<String, u64>,
    local: &BTreeMap<String, u64>,
    seen_await: &mut bool,
    abort_timeout_ms: &mut Option<u64>,
    facts: &mut AsyncMethodFacts,
) {
    match expr.get_inner_expression() {
        Expression::AwaitExpression(a) => {
            walk_async_expr(&a.argument, text, env, local, seen_await, abort_timeout_ms, facts);
            *seen_await = true;
            if expr_is_transport_or_reply(&a.argument) {
                facts.awaits_transport_or_reply = true;
                facts.has_transport_call = true;
                if facts.send_span.is_none() {
                    facts.send_span = Some(a.span);
                }
            }
        }
        Expression::CallExpression(call) => {
            let cname = callee_name(&call.callee).unwrap_or("");
            if is_transport_callee_name(cname) {
                facts.has_transport_call = true;
                if facts.send_span.is_none() {
                    facts.send_span = Some(call.span);
                }
                // Check options object for `signal: AbortSignal.timeout(T)` or `timeout: T`.
                if let Some(t) = extract_timeout_from_call_args(&call.arguments, env, local) {
                    facts.reply_timeout_ms = Some(facts.reply_timeout_ms.map_or(t, |prev| prev.min(t)));
                }
            }
            if cname == "timeout"
                && let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
                && matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name.as_str() == "AbortSignal")
                && let Some(arg) = call.arguments.first().and_then(|a| a.as_expression())
                && let Some(ms) = eval_numeric_expr(arg, env, Some(local))
            {
                facts.reply_timeout_ms = Some(facts.reply_timeout_ms.map_or(ms, |prev| prev.min(ms)));
            }
            if (cname == "withTimeout" || cname == "race")
                && let Some(ms) = extract_timeout_from_call_args(&call.arguments, env, local)
            {
                facts.reply_timeout_ms = Some(facts.reply_timeout_ms.map_or(ms, |prev| prev.min(ms)));
            }
            if cname == "setTimeout" {
                let mut cb_calls = Vec::new();
                let mut cb_tr = false;
                let mut cb_mut = None;
                let mut cb_abort = false;
                if let Some(cb) = call.arguments.first().and_then(|a| a.as_expression()) {
                    inspect_timer_callback(cb, &mut cb_calls, &mut cb_tr, &mut cb_mut, &mut cb_abort);
                }
                if cb_abort {
                    if let Some(arg) = call.arguments.get(1).and_then(|a| a.as_expression())
                        && let Some(ms) = eval_numeric_expr(arg, env, Some(local))
                    {
                        *abort_timeout_ms = Some(abort_timeout_ms.map_or(ms, |prev| prev.min(ms)));
                    }
                } else {
                    facts.rearm_targets.push("setTimeout".to_string());
                    if *seen_await {
                        facts.rearms_after_await = true;
                    }
                }
            } else if looks_like_schedule_name(cname) {
                facts.rearm_targets.push(cname.to_string());
                if *seen_await {
                    facts.rearms_after_await = true;
                }
            }
            // Promise chains: `.catch(...)` / `.finally(...)` re-arming.
            if cname == "finally" || cname == "catch" {
                if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() {
                    walk_async_expr(&m.object, text, env, local, seen_await, abort_timeout_ms, facts);
                }
                let mut chain_seen = true;
                for arg in &call.arguments {
                    if let Some(e) = arg.as_expression() {
                        let before = facts.rearm_targets.len();
                        walk_async_expr(e, text, env, local, &mut chain_seen, abort_timeout_ms, facts);
                        if facts.rearm_targets.len() > before {
                            facts.rearms_after_await = true;
                            facts.retries_on_failure = true;
                        }
                    }
                }
                return;
            }
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    walk_async_expr(e, text, env, local, seen_await, abort_timeout_ms, facts);
                }
            }
        }
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(b) => {
                let empty_helpers = BTreeMap::new();
                walk_async_stmts(&b.statements, text, env, local, &empty_helpers, seen_await, abort_timeout_ms, facts);
            }
            _ => {
                if let Some(e) = a.body.as_expression() {
                    walk_async_expr(e, text, env, local, seen_await, abort_timeout_ms, facts);
                }
            }
        },
        Expression::FunctionExpression(f) => {
            if let Some(b) = &f.body {
                let empty_helpers = BTreeMap::new();
                walk_async_stmts(&b.statements, text, env, local, &empty_helpers, seen_await, abort_timeout_ms, facts);
            }
        }
        Expression::AssignmentExpression(a) => {
            walk_async_expr(&a.right, text, env, local, seen_await, abort_timeout_ms, facts);
        }
        Expression::UnaryExpression(u) => walk_async_expr(&u.argument, text, env, local, seen_await, abort_timeout_ms, facts),
        Expression::LogicalExpression(l) => {
            walk_async_expr(&l.left, text, env, local, seen_await, abort_timeout_ms, facts);
            walk_async_expr(&l.right, text, env, local, seen_await, abort_timeout_ms, facts);
        }
        Expression::ConditionalExpression(c) => {
            walk_async_expr(&c.test, text, env, local, seen_await, abort_timeout_ms, facts);
            walk_async_expr(&c.consequent, text, env, local, seen_await, abort_timeout_ms, facts);
            walk_async_expr(&c.alternate, text, env, local, seen_await, abort_timeout_ms, facts);
        }
        Expression::ObjectExpression(o) => {
            for prop in &o.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop {
                    walk_async_expr(&p.value, text, env, local, seen_await, abort_timeout_ms, facts);
                }
            }
        }
        _ => {}
    }
}

fn check_if_guards(if_stmt: &oxc_ast::ast::IfStatement<'_>, text: &str, facts: &mut AsyncMethodFacts) {
    let test_text = compact_excerpt(slice_text(text, if_stmt.test.span()), 64);
    let lower = test_text.to_ascii_lowercase();
    let cons_exits = block_unconditionally_exits_or_stops(std::slice::from_ref(&if_stmt.consequent));

    // In-flight guard: `if (this.inFlight) return`.
    if cons_exits && IN_FLIGHT_NAMES.iter().any(|n| lower.contains(&n.to_ascii_lowercase())) {
        facts.has_in_flight_guard = true;
    }

    // Terminal status stop: `if (res.status === 404) { this.stop(); return }` or `410` or `'not_found'`.
    if (lower.contains("404") || lower.contains("410") || lower.contains("not_found") || lower.contains("gone")) && cons_exits {
        facts.stops_on_terminal_status = true;
    }

    // Unchanged-state guard: `if (this.paused.size === 0) return` or `if (!this.active) return`.
    if facts.unchanged_state_guard.is_none()
        && cons_exits
        && (lower.contains("paused")
            || lower.contains("active")
            || lower.contains("stopped")
            || lower.contains("closed")
            || lower.contains("size === 0")
            || lower.contains("length === 0"))
    {
        facts.unchanged_state_guard = Some(test_text);
    }
}

fn block_unconditionally_exits_or_stops(stmts: &[Statement<'_>]) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::ReturnStatement(_) | Statement::ThrowStatement(_) | Statement::BreakStatement(_) => return true,
            Statement::BlockStatement(b) => {
                if block_unconditionally_exits_or_stops(&b.body) {
                    return true;
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::CallExpression(c) = es.expression.get_inner_expression()
                    && callee_name(&c.callee).is_some_and(|n| STOP_NAMES.contains(&n))
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn stmts_contain_rearm(stmts: &[Statement<'_>]) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                if expr_contains_rearm(&es.expression) {
                    return true;
                }
            }
            Statement::IfStatement(i) => {
                if stmts_contain_rearm(std::slice::from_ref(&i.consequent))
                    || i.alternate.as_ref().is_some_and(|a| stmts_contain_rearm(std::slice::from_ref(a)))
                {
                    return true;
                }
            }
            Statement::BlockStatement(b) if stmts_contain_rearm(&b.body) => return true,
            _ => {}
        }
    }
    false
}

fn expr_contains_rearm(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::CallExpression(c) => {
            let n = callee_name(&c.callee).unwrap_or("");
            n == "setTimeout" || looks_like_schedule_name(n)
        }
        Expression::AssignmentExpression(a) => expr_contains_rearm(&a.right),
        Expression::LogicalExpression(l) => expr_contains_rearm(&l.left) || expr_contains_rearm(&l.right),
        _ => false,
    }
}

fn extract_sleep_helper_duration(
    stmts: &[Statement<'_>],
    text: &str,
    env: &BTreeMap<String, u64>,
    local: &BTreeMap<String, u64>,
) -> Option<(DurationValue, Span)> {
    for stmt in stmts {
        if let Statement::ReturnStatement(r) = stmt
            && let Some(arg) = &r.argument
            && let Expression::NewExpression(ne) = arg.get_inner_expression()
            && callee_name(&ne.callee) == Some("Promise")
            && let Some(exec) = ne.arguments.first().and_then(|x| x.as_expression())
            && let Some(call) = find_set_timeout_in_expr(exec)
            && let Some(dur_arg) = call.arguments.get(1).and_then(|x| x.as_expression())
        {
            return Some((eval_duration(dur_arg, text, env, local), call.span));
        }
    }
    None
}

fn find_awaited_sleep_in_stmt(
    stmt: &Statement<'_>,
    text: &str,
    env: &BTreeMap<String, u64>,
    local: &BTreeMap<String, u64>,
    sleep_helpers: &BTreeMap<String, (DurationValue, Span)>,
) -> Option<(DurationValue, Span)> {
    match stmt {
        Statement::BlockStatement(b) => b.body.iter().find_map(|s| find_awaited_sleep_in_stmt(s, text, env, local, sleep_helpers)),
        Statement::ExpressionStatement(es) => find_awaited_sleep_in_expr(&es.expression, text, env, local, sleep_helpers),
        Statement::IfStatement(i) => find_awaited_sleep_in_stmt(&i.consequent, text, env, local, sleep_helpers)
            .or_else(|| i.alternate.as_ref().and_then(|a| find_awaited_sleep_in_stmt(a, text, env, local, sleep_helpers))),
        Statement::TryStatement(t) => {
            t.block.body.iter().find_map(|s| find_awaited_sleep_in_stmt(s, text, env, local, sleep_helpers)).or_else(|| {
                t.finalizer
                    .as_ref()
                    .and_then(|f| f.body.iter().find_map(|s| find_awaited_sleep_in_stmt(s, text, env, local, sleep_helpers)))
            })
        }
        _ => None,
    }
}

fn find_awaited_sleep_in_expr(
    expr: &Expression<'_>,
    text: &str,
    env: &BTreeMap<String, u64>,
    local: &BTreeMap<String, u64>,
    sleep_helpers: &BTreeMap<String, (DurationValue, Span)>,
) -> Option<(DurationValue, Span)> {
    let Expression::AwaitExpression(a) = expr.get_inner_expression() else { return None };
    match a.argument.get_inner_expression() {
        Expression::CallExpression(c) => {
            if let Some(raw_name) = callee_name(&c.callee)
                && let Some(helper) = sleep_helpers.get(raw_name)
            {
                return Some(helper.clone());
            }
            let n = callee_name(&c.callee).unwrap_or("").to_ascii_lowercase();
            if matches!(n.as_str(), "sleep" | "delay" | "wait" | "waitms")
                && let Some(arg) = c.arguments.first().and_then(|x| x.as_expression())
            {
                return Some((eval_duration(arg, text, env, local), c.span));
            }
            None
        }
        Expression::NewExpression(ne) if callee_name(&ne.callee) == Some("Promise") => {
            // `await new Promise((r) => setTimeout(r, renewMs))`
            let arg = ne.arguments.first().and_then(|x| x.as_expression())?;
            let call = find_set_timeout_in_expr(arg)?;
            let dur_arg = call.arguments.get(1).and_then(|x| x.as_expression())?;
            Some((eval_duration(dur_arg, text, env, local), call.span))
        }
        _ => None,
    }
}

fn find_set_timeout_in_expr<'a>(expr: &'a Expression<'a>) -> Option<&'a oxc_ast::ast::CallExpression<'a>> {
    match expr.get_inner_expression() {
        Expression::CallExpression(c) if callee_name(&c.callee) == Some("setTimeout") => Some(c),
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(b) => b.statements.iter().find_map(|s| match s {
                Statement::ExpressionStatement(es) => find_set_timeout_in_expr(&es.expression),
                Statement::ReturnStatement(r) => r.argument.as_ref().and_then(find_set_timeout_in_expr),
                Statement::VariableDeclaration(vd) => {
                    vd.declarations.iter().filter_map(|d| d.init.as_ref()).find_map(find_set_timeout_in_expr)
                }
                _ => None,
            }),
            _ => a.body.as_expression().and_then(find_set_timeout_in_expr),
        },
        _ => None,
    }
}

fn extract_timeout_from_call_args(args: &[Argument<'_>], env: &BTreeMap<String, u64>, local: &BTreeMap<String, u64>) -> Option<u64> {
    for arg in args {
        let Some(e) = arg.as_expression() else { continue };
        if let Some(ms) = extract_timeout_from_expr(e, env, local) {
            return Some(ms);
        }
    }
    None
}

fn extract_timeout_from_expr(expr: &Expression<'_>, env: &BTreeMap<String, u64>, local: &BTreeMap<String, u64>) -> Option<u64> {
    match expr.get_inner_expression() {
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop
                    && let Some(k) = key_name(&p.key)
                {
                    let kl = k.to_ascii_lowercase();
                    if (kl == "timeout" || kl == "timeoutms" || kl == "requesttimeout" || kl == "requesttimeoutms")
                        && let Some(ms) = eval_numeric_expr(&p.value, env, Some(local))
                    {
                        return Some(ms);
                    }
                    if kl == "signal"
                        && let Some(ms) = extract_timeout_from_expr(&p.value, env, local)
                    {
                        return Some(ms);
                    }
                }
            }
            None
        }
        Expression::CallExpression(c) => {
            let cname = callee_name(&c.callee).unwrap_or("");
            if cname == "timeout" || cname == "timeoutSignal" || cname == "delay" || cname == "sleep" {
                return c.arguments.first().and_then(|a| a.as_expression()).and_then(|e| eval_numeric_expr(e, env, Some(local)));
            }
            if cname == "any" {
                return extract_timeout_from_call_args(&c.arguments, env, local);
            }
            None
        }
        Expression::ArrayExpression(arr) => {
            for el in &arr.elements {
                if let Some(e) = el.as_expression()
                    && let Some(ms) = extract_timeout_from_expr(e, env, local)
                {
                    return Some(ms);
                }
            }
            None
        }
        _ => None,
    }
}

fn expr_is_transport_or_reply(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::CallExpression(c) => {
            let cname = callee_name(&c.callee).unwrap_or("");
            is_transport_callee_name(cname) || REPLY_READ_METHODS.contains(&cname)
        }
        _ => false,
    }
}

fn is_transport_callee_name(name: &str) -> bool {
    if TRANSPORT_CALLEES.contains(&name) {
        return true;
    }
    let lower = name.to_ascii_lowercase();
    lower.contains("fetch") || lower.contains("renew") || lower.contains("heartbeat") || lower.contains("keepalive")
}

fn looks_like_schedule_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    lower.contains("schedule") || lower.contains("rearm") || lower.contains("armtimer") || lower.contains("armrenew")
}

// ---------------------------------------------------------------------------
// Finalize ScopeUnit -> LeaseRenewerIr or LeaseHolderIr
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn finalize_scope_unit(
    owner_name: &str,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    source_digest: &str,
    imported_modules: &[String],
    facts: &ScopeFacts,
    out: &mut LeaseProgramIr,
) -> bool {
    let mut emitted = false;

    // 1. Check for Lease Renewer (async transport + periodic or self-rearming timer).
    let transport_methods: Vec<&AsyncMethodFacts> = facts.methods.iter().filter(|m| m.has_transport_call).collect();
    if !transport_methods.is_empty() {
        let primary_send =
            transport_methods.iter().copied().find(|m| m.awaits_transport_or_reply || m.rearms_after_await).unwrap_or(transport_methods[0]);

        // Candidate A: setInterval calling a transport method or inline transport.
        let interval_arm = facts.timer_arms.iter().find(|t| {
            t.is_interval
                && !t.callback_calls_abort
                && (t.callback_has_transport || t.callback_calls.iter().any(|c| transport_methods.iter().any(|m| m.name == *c)))
        });

        // Candidate B: setTimeout chain where timer invokes send AND send re-arms after await.
        let timeout_arm = facts.timer_arms.iter().find(|t| {
            !t.is_interval
                && !t.callback_calls_abort
                && (t.callback_has_transport || t.callback_calls.iter().any(|c| transport_methods.iter().any(|m| m.name == *c)))
        });

        // Candidate C: async sleep loop (`while (...) { await send(); await delay(renewMs) }`).
        let sleep_loop = transport_methods.iter().find_map(|m| m.async_sleep_loop_duration.as_ref().map(|d| (*m, d)));

        let renewer_match: Option<(RenewerTopology, DurationValue, Span, &AsyncMethodFacts)> = if let Some(arm) = interval_arm {
            let called =
                arm.callback_calls.iter().find_map(|c| transport_methods.iter().copied().find(|m| m.name == *c)).unwrap_or(primary_send);
            let topo = if called.has_in_flight_guard { RenewerTopology::FixedIntervalGuarded } else { RenewerTopology::FixedInterval };
            Some((topo, arm.duration.clone(), arm.span, called))
        } else if let Some(arm) = timeout_arm {
            let called =
                arm.callback_calls.iter().find_map(|c| transport_methods.iter().copied().find(|m| m.name == *c)).unwrap_or(primary_send);
            let is_rearming = called.rearms_after_await
                || !called.rearm_targets.is_empty()
                || facts.methods.iter().any(|m| m.rearms_after_await)
                || !facts.clear_timers.is_empty();
            if is_rearming { Some((RenewerTopology::PostReplyTimeout, arm.duration.clone(), arm.span, called)) } else { None }
        } else if let Some((m, (dur, span))) = sleep_loop {
            Some((RenewerTopology::AsyncSleepLoop, dur.clone(), *span, m))
        } else {
            None
        };

        if let Some((topology, renew_ms, timer_span, send_method)) = renewer_match {
            let awaits_reply = topology.is_blocking_reply_wait() && (send_method.awaits_transport_or_reply || send_method.is_async);
            let reply_timeout_ms = send_method.reply_timeout_ms.or_else(|| facts.methods.iter().find_map(|m| m.reply_timeout_ms));
            let unbounded_reply_wait = awaits_reply && reply_timeout_ms.is_none();
            let retries_on_failure = match topology {
                RenewerTopology::FixedInterval | RenewerTopology::FixedIntervalGuarded => true,
                RenewerTopology::PostReplyTimeout | RenewerTopology::AsyncSleepLoop => {
                    send_method.retries_on_failure || facts.methods.iter().any(|m| m.retries_on_failure)
                }
            };
            let stops_on_terminal_status = send_method.stops_on_terminal_status || facts.methods.iter().any(|m| m.stops_on_terminal_status);
            let unchanged_state_guard =
                send_method.unchanged_state_guard.clone().or_else(|| facts.methods.iter().find_map(|m| m.unchanged_state_guard.clone()));

            let timer_site = make_span(path, text, lines, timer_span);
            let send_site = send_method.send_span.map(|s| make_span(path, text, lines, s));
            let key = format!("renewer:{path}:{owner_name}:{}", timer_site.line);
            if !out.renewers.iter().any(|r| r.key == key) {
                out.renewers.push(LeaseRenewerIr {
                    key,
                    path: path.to_string(),
                    source_digest: source_digest.to_string(),
                    owner_name: owner_name.to_string(),
                    topology,
                    renew_ms,
                    awaits_reply_before_rearm: awaits_reply,
                    unbounded_reply_wait,
                    reply_timeout_ms,
                    retries_on_failure,
                    stops_on_terminal_status,
                    unchanged_state_guard,
                    timer_site,
                    send_site,
                    protocol_tokens: facts.protocol_tokens.iter().cloned().collect(),
                    imported_const_modules: imported_modules.to_vec(),
                });
                emitted = true;
            }
            return emitted;
        }
    }

    // 2. Check for Lease Holder (server-side expiry timer or deadline with refresh + state release).
    let holder_timeout = facts
        .timer_arms
        .iter()
        .find(|t| !t.is_interval && !t.callback_calls_abort && !t.callback_has_transport && t.callback_mutated_state.is_some());

    if let Some(arm) = holder_timeout {
        let cancels_on_refresh = !facts.clear_timers.is_empty()
            && (arm.handle.is_none() || facts.clear_timers.iter().any(|c| c.handle.is_none() || c.handle == arm.handle));
        // Require either a clearTimeout refresh handle OR a stored timer handle so one-shot delays aren't misclassified.
        if cancels_on_refresh || arm.handle.is_some() {
            let (state_name, release_action) =
                arm.callback_mutated_state.clone().unwrap_or_else(|| ("lease".to_string(), "expires state".to_string()));
            let timer_site = make_span(path, text, lines, arm.span);
            let refresh_site = facts.clear_timers.first().map(|c| make_span(path, text, lines, c.span));
            let key = format!("holder:{path}:{owner_name}:{}", timer_site.line);
            if !out.holders.iter().any(|h| h.key == key) {
                out.holders.push(LeaseHolderIr {
                    key,
                    path: path.to_string(),
                    source_digest: source_digest.to_string(),
                    owner_name: owner_name.to_string(),
                    timer_kind: HolderTimerKind::TimeoutHandle,
                    expire_ms: arm.duration.clone(),
                    cancels_on_refresh,
                    guarded_state: Some(state_name),
                    release_action,
                    timer_site,
                    refresh_site,
                    protocol_tokens: facts.protocol_tokens.iter().cloned().collect(),
                    imported_const_modules: imported_modules.to_vec(),
                    exported_symbols: facts.exported_symbols.iter().cloned().collect(),
                });
                emitted = true;
            }
        }
    } else if !facts.deadlines.is_empty() {
        let has_refresh = facts.deadlines.iter().any(|d| d.refreshed);
        let check_site = facts.deadlines.iter().find(|d| !d.refreshed).or_else(|| facts.deadlines.first());
        if let Some(dl) = check_site
            && (has_refresh || facts.has_any_state_release.is_some())
        {
            let (state_name, release_action) = dl
                .mutated_state
                .clone()
                .or_else(|| facts.has_any_state_release.clone())
                .unwrap_or_else(|| ("lease".to_string(), "expires deadline".to_string()));
            let timer_site = make_span(path, text, lines, dl.span);
            let refresh_site = facts.deadlines.iter().find(|d| d.refreshed).map(|d| make_span(path, text, lines, d.span));
            let key = format!("holder:{path}:{owner_name}:{}", timer_site.line);
            if !out.holders.iter().any(|h| h.key == key) {
                out.holders.push(LeaseHolderIr {
                    key,
                    path: path.to_string(),
                    source_digest: source_digest.to_string(),
                    owner_name: owner_name.to_string(),
                    timer_kind: HolderTimerKind::DeadlineCheck,
                    expire_ms: dl.duration.clone(),
                    cancels_on_refresh: has_refresh,
                    guarded_state: Some(state_name),
                    release_action,
                    timer_site,
                    refresh_site,
                    protocol_tokens: facts.protocol_tokens.iter().cloned().collect(),
                    imported_const_modules: imported_modules.to_vec(),
                    exported_symbols: facts.exported_symbols.iter().cloned().collect(),
                });
                emitted = true;
            }
        }
    }

    emitted
}

// ---------------------------------------------------------------------------
// Protocol / route / payload token extraction
// ---------------------------------------------------------------------------

fn extract_route_tokens_from_file(path: &str, text: &str) -> Vec<String> {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return Vec::new();
    }
    let mut tokens = BTreeSet::new();
    collect_protocol_tokens_from_stmts(&parsed.program.body, &mut tokens);
    tokens.into_iter().collect()
}

fn collect_protocol_tokens_from_stmts(stmts: &[Statement<'_>], out: &mut BTreeSet<String>) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => collect_protocol_tokens_from_expr(&es.expression, out),
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let BindingPattern::ObjectPattern(op) = &d.id {
                        for prop in &op.properties {
                            if let Some(k) = key_name(&prop.key) {
                                add_identifier_tokens(k, out);
                            }
                        }
                    }
                    if let Some(init) = &d.init {
                        collect_protocol_tokens_from_expr(init, out);
                    }
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    collect_protocol_tokens_from_expr(arg, out);
                }
            }
            Statement::BlockStatement(b) => collect_protocol_tokens_from_stmts(&b.body, out),
            Statement::IfStatement(i) => {
                collect_protocol_tokens_from_expr(&i.test, out);
                collect_protocol_tokens_from_stmts(std::slice::from_ref(&i.consequent), out);
                if let Some(alt) = &i.alternate {
                    collect_protocol_tokens_from_stmts(std::slice::from_ref(alt), out);
                }
            }
            Statement::TryStatement(t) => {
                collect_protocol_tokens_from_stmts(&t.block.body, out);
                if let Some(h) = &t.handler {
                    collect_protocol_tokens_from_stmts(&h.body.body, out);
                }
                if let Some(f) = &t.finalizer {
                    collect_protocol_tokens_from_stmts(&f.body, out);
                }
            }
            Statement::WhileStatement(w) => {
                collect_protocol_tokens_from_expr(&w.test, out);
                collect_protocol_tokens_from_stmts(std::slice::from_ref(&w.body), out);
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(b) = &f.body {
                    collect_protocol_tokens_from_stmts(&b.statements, out);
                }
            }
            Statement::ExportDeclaration(ed) => {
                if let Declaration::FunctionDeclaration(f) = &ed.declaration
                    && let Some(b) = &f.body
                {
                    collect_protocol_tokens_from_stmts(&b.statements, out);
                }
            }
            _ => {}
        }
    }
}

fn collect_protocol_tokens_from_expr(expr: &Expression<'_>, out: &mut BTreeSet<String>) {
    match expr.get_inner_expression() {
        Expression::StringLiteral(s) => {
            if let Some(val) = s.value.as_str() {
                add_string_literal_token(val, out);
            }
        }
        Expression::TemplateLiteral(t) => {
            for q in &t.quasis {
                add_string_literal_token(q.value.raw.as_str(), out);
            }
            for e in &t.expressions {
                collect_protocol_tokens_from_expr(e, out);
            }
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop {
                    if let Some(k) = key_name(&p.key) {
                        add_identifier_tokens(k, out);
                    }
                    collect_protocol_tokens_from_expr(&p.value, out);
                }
            }
        }
        Expression::CallExpression(c) => {
            for arg in &c.arguments {
                if let Some(e) = arg.as_expression() {
                    collect_protocol_tokens_from_expr(e, out);
                }
            }
        }
        Expression::AwaitExpression(a) => collect_protocol_tokens_from_expr(&a.argument, out),
        Expression::BinaryExpression(b) => {
            collect_protocol_tokens_from_expr(&b.left, out);
            collect_protocol_tokens_from_expr(&b.right, out);
        }
        Expression::AssignmentExpression(a) => collect_protocol_tokens_from_expr(&a.right, out),
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(b) => collect_protocol_tokens_from_stmts(&b.statements, out),
            _ => {
                if let Some(e) = a.body.as_expression() {
                    collect_protocol_tokens_from_expr(e, out);
                }
            }
        },
        _ => {}
    }
}

fn add_string_literal_token(raw: &str, out: &mut BTreeSet<String>) {
    let trimmed = raw.trim();
    if trimmed.is_empty() || trimmed.len() > 64 || trimmed.contains(' ') {
        return;
    }
    let lower = trimmed.to_ascii_lowercase();
    // Preserve route paths (`/flow`, `/api/lease`) and header names (`x-flow-id`) intact.
    if trimmed.starts_with('/') || lower.starts_with("x-") {
        if !GENERIC_TOKENS.contains(&lower.as_str()) {
            out.insert(lower);
        }
        for seg in trimmed.split(['/', '-', '_', '?', '=', ':']) {
            add_single_token(seg, out);
        }
        return;
    }
    // Preserve short protocol discriminants (`pause`, `renew`, `heartbeat`, `flow`).
    if trimmed.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-') {
        add_single_token(&lower, out);
    }
}

fn add_identifier_tokens(ident: &str, out: &mut BTreeSet<String>) {
    let mut current = String::new();
    for ch in ident.chars() {
        if ch == '_' || ch == '-' || ch == '.' {
            add_single_token(&current, out);
            current.clear();
        } else if ch.is_ascii_uppercase() && !current.is_empty() {
            add_single_token(&current, out);
            current.clear();
            current.push(ch.to_ascii_lowercase());
        } else {
            current.push(ch.to_ascii_lowercase());
        }
    }
    add_single_token(&current, out);
}

fn add_single_token(raw: &str, out: &mut BTreeSet<String>) {
    let tok = raw.trim().to_ascii_lowercase();
    if tok.len() < 3 || tok.len() > 32 || !tok.chars().all(|c| c.is_ascii_alphanumeric() || c == '-') {
        return;
    }
    if GENERIC_TOKENS.contains(&tok.as_str()) {
        return;
    }
    out.insert(tok);
}

fn assignment_target_name(target: &AssignmentTarget<'_>) -> Option<String> {
    match target {
        AssignmentTarget::AssignmentTargetIdentifier(id) => Some(id.name.as_str().to_string()),
        AssignmentTarget::StaticMemberExpression(m) => {
            let prop = m.property.name.as_str();
            match m.object.get_inner_expression() {
                Expression::ThisExpression(_) => Some(format!("this.{prop}")),
                Expression::Identifier(id) => Some(format!("{}.{prop}", id.name.as_str())),
                _ => Some(prop.to_string()),
            }
        }
        _ => None,
    }
}

fn expr_handle_name(expr: &Expression<'_>) -> Option<String> {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => Some(id.name.as_str().to_string()),
        Expression::StaticMemberExpression(m) => {
            let prop = m.property.name.as_str();
            match m.object.get_inner_expression() {
                Expression::ThisExpression(_) => Some(format!("this.{prop}")),
                Expression::Identifier(id) => Some(format!("{}.{prop}", id.name.as_str())),
                _ => Some(prop.to_string()),
            }
        }
        Expression::CallExpression(c) if callee_name(&c.callee) == Some("get") => {
            if let Expression::StaticMemberExpression(m) = c.callee.get_inner_expression() { expr_handle_name(&m.object) } else { None }
        }
        _ => None,
    }
}

fn file_stem(path: &str) -> String {
    let fname = path.rsplit('/').next().unwrap_or(path);
    fname.split('.').next().unwrap_or(fname).to_string()
}
