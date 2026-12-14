//! Front-end AST extractor for `--study wake`: extracts streaming async-generator pump loops,
//! `Promise.race(...)` drain sites, disconnect/cancellation hooks, and `finally` hold-release
//! callbacks using Oxc, returning parser-free `WakeSiteIr` data with Horn-clause events and clauses.

use crate::front::local::{LineIndex, callee_name, key_name};
use crate::model::{FileKind, Program};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrayExpressionElement, ArrowFunctionBody, AssignmentTarget, BindingPattern, CallExpression, Expression, Function,
    ObjectPropertyKind, Statement, TryStatement, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];

const RELEASE_NAMES: &[&str] = &[
    "onComplete",
    "complete",
    "release",
    "releaseHold",
    "releasePending",
    "markComplete",
    "close",
    "done",
    "finish",
    "end",
    "unlock",
    "dispose",
    "cleanup",
    "decrement",
];

const TIMEOUT_NAMES: &[&str] = &["setTimeout", "timeout", "delay", "sleep", "waitForTimeout"];

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PullKind {
    PromiseRace,
    DirectNext,
    ForAwait,
}

impl PullKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::PromiseRace => "Promise.race pull loop",
            Self::DirectNext => "direct .next() pull loop",
            Self::ForAwait => "for-await pull loop",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ProducerKind {
    /// Proven `async function*`, `AsyncGenerator`, `AsyncIterator`, or `.return()`-cancelled iterator.
    AsyncGeneratorFifo,
    /// Directly interruptible non-generator source (e.g., `ReadableStreamDefaultReader.cancel()`).
    Interruptible,
    /// Opaque / unmodeled external iterator or custom wake source.
    Opaque,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ContestantKind {
    IteratorPull,
    DisconnectWake,
    IndependentError,
    ExternalTimeout,
    OpaqueContestant,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum EventRole {
    Trigger,
    Queue,
    Wait,
    Race,
    Unwind,
    Release,
    Closed,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WakeSpan {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub excerpt: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WakeEventIr {
    pub id: String,
    pub label: String,
    pub role: EventRole,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WakeClauseIr {
    pub id: String,
    pub prerequisites: Vec<String>,
    pub target: String,
    pub label: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WakeContestant {
    pub name: String,
    pub kind: ContestantKind,
    pub rejects: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WakeDisconnectTrigger {
    pub kind: String,
    pub handler_name: String,
    pub calls_return_or_cancel: bool,
    pub resolves_race_contestant: Option<String>,
    pub resolves_before_cancel: bool,
    pub wakes_drain_only: bool,
    pub has_idempotency_latch: bool,
    pub site: WakeSpan,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WakeFinallyRelease {
    pub target_name: String,
    pub hold_context_path: Option<String>,
    pub hold_context_site: Option<WakeSpan>,
    pub hold_count: usize,
    pub extra_unreleased_holds: Vec<String>,
    pub one_shot: bool,
    pub wake_modes: Vec<String>,
    pub site: WakeSpan,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WakeSiteIr {
    pub key: String,
    pub file_path: String,
    pub source_digest: String,
    pub function_name: String,
    pub pull_kind: PullKind,
    pub producer_kind: ProducerKind,
    pub producer_site: Option<WakeSpan>,
    pub loop_site: WakeSpan,
    pub race_site: Option<WakeSpan>,
    pub contestants: Vec<WakeContestant>,
    pub disconnect_triggers: Vec<WakeDisconnectTrigger>,
    pub finally_release: WakeFinallyRelease,
    pub checks_cancelled_before_first_pull: bool,
    pub checks_cancelled_after_race: bool,
    pub sink_modes: Vec<String>,
    pub events: Vec<WakeEventIr>,
    pub clauses: Vec<WakeClauseIr>,
    pub unknown_reason: Option<String>,
}

#[derive(Debug, Clone)]
struct HoldContextInfo {
    path: String,
    site: WakeSpan,
    one_shot: bool,
    wake_modes: Vec<String>,
}

#[derive(Debug, Clone)]
struct HoldWiringInfo {
    extra_unreleased_holds: Vec<String>,
    hold_count: usize,
}

#[derive(Debug, Clone)]
struct ProducerFactoryInfo {
    kind: ProducerKind,
    site: WakeSpan,
}

#[derive(Debug, Default)]
struct ProgramWakeContext {
    hold_context: Option<HoldContextInfo>,
    hold_wirings: BTreeMap<String, HoldWiringInfo>,
    producer_factories: Vec<ProducerFactoryInfo>,
}

/// Extracts all streaming async-iterator pump loops with cancellation hooks and `finally` releases.
pub fn extract_program(program: &Program) -> Vec<WakeSiteIr> {
    let mut parsed_files: Vec<(&str, &str)> = Vec::new();
    for file in &program.files {
        if file.kind != FileKind::Source || !file.parsed || is_non_prod_path(file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        if !looks_like_wake_candidate(text) {
            continue;
        }
        parsed_files.push((file.path.as_str(), text));
    }

    let mut ctx = ProgramWakeContext::default();
    for &(path, text) in &parsed_files {
        collect_workspace_context(path, text, &mut ctx);
    }

    let mut sites = Vec::new();
    for &(path, text) in &parsed_files {
        extract_file_sites(path, text, &ctx, &mut sites);
    }
    sites.sort_by(|a, b| {
        a.file_path.cmp(&b.file_path).then_with(|| a.loop_site.line.cmp(&b.loop_site.line)).then_with(|| a.key.cmp(&b.key))
    });
    sites
}

fn is_non_prod_path(path: &str) -> bool {
    path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn looks_like_wake_candidate(text: &str) -> bool {
    text.contains("finally")
        || text.contains("trackPending")
        || text.contains("pendingCount")
        || text.contains("createProducer")
        || text.contains("async function*")
        || text.contains("Promise.race")
        || text.contains(".next(")
        || text.contains("for await")
}

fn make_span(path: &str, text: &str, lines: &LineIndex<'_>, span: Span) -> WakeSpan {
    let loc = lines.span(span.start, span.end);
    let raw = text.get(span.start as usize..span.end as usize).unwrap_or("");
    let excerpt = compact_excerpt(raw, 120);
    WakeSpan { path: path.to_owned(), line: loc.line, column: loc.column, excerpt }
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
// Pass 1: Workspace context (hold contexts, hold wirings, producer factories)
// ---------------------------------------------------------------------------

fn collect_workspace_context(path: &str, text: &str, ctx: &mut ProgramWakeContext) {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return;
    }
    let lines = LineIndex::new(text);

    for stmt in &parsed.program.body {
        inspect_top_stmt_for_context(stmt, path, text, &lines, ctx);
    }
}

fn inspect_top_stmt_for_context(stmt: &Statement<'_>, path: &str, text: &str, lines: &LineIndex<'_>, ctx: &mut ProgramWakeContext) {
    match stmt {
        Statement::FunctionDeclaration(f) => {
            if let Some(body) = &f.body {
                check_hold_context_fn(&body.statements, f.span, path, text, lines, ctx);
                check_hold_wiring_fn(&body.statements, text, ctx);
                check_producer_factory_stmts(&body.statements, f.span, path, text, lines, ctx);
            }
        }
        Statement::ExportDeclaration(e) => {
            inspect_decl_for_context(&e.declaration, path, text, lines, ctx);
        }
        Statement::ExportDefaultDeclaration(e) => {
            if let oxc_ast::ast::ExportDefaultDeclarationKind::FunctionDeclaration(f) = &e.declaration
                && let Some(body) = &f.body
            {
                check_hold_context_fn(&body.statements, f.span, path, text, lines, ctx);
                check_hold_wiring_fn(&body.statements, text, ctx);
                check_producer_factory_stmts(&body.statements, f.span, path, text, lines, ctx);
            }
        }
        Statement::VariableDeclaration(vd) => inspect_var_decl_for_context(vd, path, text, lines, ctx),
        _ => {}
    }
}

fn inspect_decl_for_context(
    decl: &oxc_ast::ast::Declaration<'_>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    ctx: &mut ProgramWakeContext,
) {
    match decl {
        oxc_ast::ast::Declaration::FunctionDeclaration(f) => {
            if let Some(body) = &f.body {
                check_hold_context_fn(&body.statements, f.span, path, text, lines, ctx);
                check_hold_wiring_fn(&body.statements, text, ctx);
                check_producer_factory_stmts(&body.statements, f.span, path, text, lines, ctx);
            }
        }
        oxc_ast::ast::Declaration::VariableDeclaration(vd) => inspect_var_decl_for_context(vd, path, text, lines, ctx),
        _ => {}
    }
}

fn inspect_var_decl_for_context(vd: &VariableDeclaration<'_>, path: &str, text: &str, lines: &LineIndex<'_>, ctx: &mut ProgramWakeContext) {
    for decl in &vd.declarations {
        let Some(init) = &decl.init else { continue };
        match init.get_inner_expression() {
            Expression::ArrowFunctionExpression(arrow) => {
                if let ArrowFunctionBody::FunctionBody(body) = &arrow.body {
                    check_hold_context_fn(&body.statements, arrow.span, path, text, lines, ctx);
                    check_hold_wiring_fn(&body.statements, text, ctx);
                    check_producer_factory_stmts(&body.statements, arrow.span, path, text, lines, ctx);
                }
            }
            Expression::FunctionExpression(f) => {
                if let Some(body) = &f.body {
                    check_hold_context_fn(&body.statements, f.span, path, text, lines, ctx);
                    check_hold_wiring_fn(&body.statements, text, ctx);
                    check_producer_factory_stmts(&body.statements, f.span, path, text, lines, ctx);
                }
            }
            Expression::ObjectExpression(obj) => {
                for prop in &obj.properties {
                    match prop {
                        ObjectPropertyKind::ObjectProperty(p)
                            if key_name(&p.key).is_some_and(|k| k.contains("Producer") || k == "createProducer") =>
                        {
                            check_producer_factory_expr(&p.value, p.span, path, text, lines, ctx);
                        }
                        ObjectPropertyKind::MethodProperty(m)
                            if key_name(&m.key).is_some_and(|k| k.contains("Producer") || k == "createProducer") =>
                        {
                            if let Some(body) = &m.value.body {
                                check_producer_factory_stmts(&body.statements, m.span, path, text, lines, ctx);
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
}

fn check_hold_context_fn(stmts: &[Statement<'_>], span: Span, path: &str, text: &str, lines: &LineIndex<'_>, ctx: &mut ProgramWakeContext) {
    let body_src = slice_text(text, span);
    let has_counter = (body_src.contains("pendingCount") || body_src.contains("holdCount") || body_src.contains("pendingHolds"))
        && (body_src.contains("trackPending") || body_src.contains("acquireHold") || body_src.contains("fireClose"));
    if !has_counter {
        return;
    }
    let _ = stmts;
    let one_shot = body_src.contains("if (released) return") || body_src.contains("released = true");
    let mut wake_modes = Vec::new();
    if body_src.contains("onClose") {
        wake_modes.push("onClose".to_owned());
    }
    if body_src.contains("closeController") || (body_src.contains("AbortController") && body_src.contains("signal")) {
        wake_modes.push("closeSignal".to_owned());
    }
    if wake_modes.is_empty() {
        wake_modes.push("onClose".to_owned());
    }
    ctx.hold_context = Some(HoldContextInfo { path: path.to_owned(), site: make_span(path, text, lines, span), one_shot, wake_modes });
}

fn check_hold_wiring_fn(stmts: &[Statement<'_>], text: &str, ctx: &mut ProgramWakeContext) {
    let mut acquired: Vec<String> = Vec::new();
    let mut called_direct: BTreeSet<String> = BTreeSet::new();
    let mut wired_to_callee: Vec<(String, String)> = Vec::new(); // (callee_name, passed_release_var)

    for stmt in stmts {
        collect_hold_wiring_stmt(stmt, text, &mut acquired, &mut called_direct, &mut wired_to_callee);
    }
    if acquired.is_empty() || wired_to_callee.is_empty() {
        return;
    }
    for (callee, release_var) in wired_to_callee {
        let extra: Vec<String> =
            acquired.iter().filter(|h| h.as_str() != release_var.as_str() && !called_direct.contains(h.as_str())).cloned().collect();
        let hold_count = 1 + extra.len();
        ctx.hold_wirings.insert(callee, HoldWiringInfo { extra_unreleased_holds: extra, hold_count });
    }
}

fn collect_hold_wiring_stmt(
    stmt: &Statement<'_>,
    text: &str,
    acquired: &mut Vec<String>,
    called_direct: &mut BTreeSet<String>,
    wired: &mut Vec<(String, String)>,
) {
    match stmt {
        Statement::VariableDeclaration(vd) => {
            for decl in &vd.declarations {
                let Some(init) = &decl.init else { continue };
                if let BindingPattern::BindingIdentifier(id) = &decl.id
                    && let Expression::CallExpression(call) = init.get_inner_expression()
                    && callee_name(&call.callee).is_some_and(|n| n == "trackPending" || n == "acquireHold")
                {
                    acquired.push(id.name.as_str().to_owned());
                }
                collect_hold_wiring_expr(init, text, acquired, called_direct, wired);
            }
        }
        Statement::ExpressionStatement(e) => collect_hold_wiring_expr(&e.expression, text, acquired, called_direct, wired),
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                collect_hold_wiring_expr(arg, text, acquired, called_direct, wired);
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                collect_hold_wiring_stmt(s, text, acquired, called_direct, wired);
            }
        }
        Statement::IfStatement(i) => {
            collect_hold_wiring_stmt(&i.consequent, text, acquired, called_direct, wired);
            if let Some(alt) = &i.alternate {
                collect_hold_wiring_stmt(alt, text, acquired, called_direct, wired);
            }
        }
        Statement::TryStatement(t) => {
            for s in &t.block.body {
                collect_hold_wiring_stmt(s, text, acquired, called_direct, wired);
            }
            if let Some(f) = &t.finalizer {
                for s in &f.body {
                    collect_hold_wiring_stmt(s, text, acquired, called_direct, wired);
                }
            }
        }
        _ => {}
    }
}

fn collect_hold_wiring_expr(
    expr: &Expression<'_>,
    text: &str,
    acquired: &mut Vec<String>,
    called_direct: &mut BTreeSet<String>,
    wired: &mut Vec<(String, String)>,
) {
    match expr.get_inner_expression() {
        Expression::CallExpression(call) => {
            if let Expression::Identifier(id) = call.callee.get_inner_expression() {
                called_direct.insert(id.name.as_str().to_owned());
            }
            if let Some(callee) = callee_name(&call.callee) {
                for arg in &call.arguments {
                    if let Some(ae) = arg.as_expression() {
                        if let Expression::ObjectExpression(obj) = ae.get_inner_expression() {
                            for prop in &obj.properties {
                                if let ObjectPropertyKind::ObjectProperty(p) = prop
                                    && key_name(&p.key).is_some_and(|k| RELEASE_NAMES.contains(&k))
                                    && let Some(ident) = ident_referenced_in_expr(&p.value, acquired)
                                {
                                    wired.push((callee.to_owned(), ident));
                                }
                            }
                        } else if let Expression::Identifier(id) = ae.get_inner_expression()
                            && acquired.iter().any(|h| h == id.name.as_str())
                        {
                            wired.push((callee.to_owned(), id.name.as_str().to_owned()));
                        }
                        collect_hold_wiring_expr(ae, text, acquired, called_direct, wired);
                    }
                }
            }
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop {
                    collect_hold_wiring_expr(&p.value, text, acquired, called_direct, wired);
                }
            }
        }
        Expression::AwaitExpression(a) => collect_hold_wiring_expr(&a.argument, text, acquired, called_direct, wired),
        Expression::ArrowFunctionExpression(arrow) => match &arrow.body {
            ArrowFunctionBody::FunctionBody(b) => {
                for s in &b.statements {
                    collect_hold_wiring_stmt(s, text, acquired, called_direct, wired);
                }
            }
            other => {
                if let Some(e) = other.as_expression() {
                    collect_hold_wiring_expr(e, text, acquired, called_direct, wired);
                }
            }
        },
        _ => {}
    }
}

fn ident_referenced_in_expr(expr: &Expression<'_>, names: &[String]) -> Option<String> {
    match expr.get_inner_expression() {
        Expression::Identifier(id) if names.iter().any(|n| n == id.name.as_str()) => Some(id.name.as_str().to_owned()),
        Expression::ArrowFunctionExpression(arrow) => match &arrow.body {
            ArrowFunctionBody::FunctionBody(b) => b.statements.iter().find_map(|s| ident_referenced_in_stmt(s, names)),
            other => other.as_expression().and_then(|e| ident_referenced_in_expr(e, names)),
        },
        _ => None,
    }
}

fn ident_referenced_in_stmt(stmt: &Statement<'_>, names: &[String]) -> Option<String> {
    match stmt {
        Statement::ExpressionStatement(e) => {
            if let Expression::CallExpression(call) = e.expression.get_inner_expression()
                && let Expression::Identifier(id) = call.callee.get_inner_expression()
                && names.iter().any(|n| n == id.name.as_str())
            {
                return Some(id.name.as_str().to_owned());
            }
            None
        }
        Statement::BlockStatement(b) => b.body.iter().find_map(|s| ident_referenced_in_stmt(s, names)),
        _ => None,
    }
}

fn check_producer_factory_stmts(
    stmts: &[Statement<'_>],
    span: Span,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    ctx: &mut ProgramWakeContext,
) {
    let src = slice_text(text, span);
    if !src.contains("cancel") {
        return;
    }
    if src.contains("Promise.race") || src.contains("createPushReadable") {
        return;
    }
    let _ = stmts;
    if src.contains("async function*") && src.contains(".return(") {
        ctx.producer_factories
            .push(ProducerFactoryInfo { kind: ProducerKind::AsyncGeneratorFifo, site: make_span(path, text, lines, span) });
    } else if (src.contains("getReader(") && src.contains(".cancel("))
        || (src.contains("return {") && src.contains("next(") && !src.contains("async function*") && !src.contains(".return("))
    {
        ctx.producer_factories.push(ProducerFactoryInfo { kind: ProducerKind::Interruptible, site: make_span(path, text, lines, span) });
    }
}

fn check_producer_factory_expr(
    expr: &Expression<'_>,
    span: Span,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    ctx: &mut ProgramWakeContext,
) {
    match expr.get_inner_expression() {
        Expression::ArrowFunctionExpression(arrow) => {
            if let ArrowFunctionBody::FunctionBody(b) = &arrow.body {
                check_producer_factory_stmts(&b.statements, span, path, text, lines, ctx);
            }
        }
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                check_producer_factory_stmts(&body.statements, span, path, text, lines, ctx);
            }
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Pass 2: Streaming pump loop extraction
// ---------------------------------------------------------------------------

fn extract_file_sites(path: &str, text: &str, ctx: &ProgramWakeContext, out: &mut Vec<WakeSiteIr>) {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return;
    }
    let lines = LineIndex::new(text);
    let source_digest = format!("xxh3:{:016x}", xxhash_rust::xxh3::xxh3_64(text.as_bytes()));

    let mut owner_fns: Vec<OwnerFn<'_>> = Vec::new();
    for stmt in &parsed.program.body {
        collect_owner_fns(stmt, &mut owner_fns);
    }

    for owner in owner_fns {
        if let Some(site) = analyze_owner_fn(&owner, path, text, &lines, &source_digest, ctx) {
            out.push(site);
        }
    }
}

struct OwnerFn<'a> {
    name: String,
    span: Span,
    stmts: &'a [Statement<'a>],
}

fn collect_owner_fns<'a>(stmt: &'a Statement<'a>, out: &mut Vec<OwnerFn<'a>>) {
    match stmt {
        Statement::FunctionDeclaration(f) => push_fn(f, None, out),
        Statement::ExportDeclaration(e) => {
            collect_owner_decl(&e.declaration, out);
        }
        Statement::ExportDefaultDeclaration(e) => {
            if let oxc_ast::ast::ExportDefaultDeclarationKind::FunctionDeclaration(f) = &e.declaration {
                push_fn(f, Some("default"), out);
            }
        }
        Statement::VariableDeclaration(vd) => collect_owner_var_decl(vd, out),
        Statement::ClassDeclaration(c) => {
            for elem in &c.body.body {
                if let oxc_ast::ast::ClassElement::MethodDefinition(m) = elem
                    && let Some(body) = &m.value.body
                {
                    let method_name = key_name(&m.key).unwrap_or("method");
                    let class_name = c.id.as_ref().map_or("Class", |id| id.name.as_str());
                    out.push(OwnerFn { name: format!("{class_name}.{method_name}"), span: m.span, stmts: &body.statements });
                }
            }
        }
        _ => {}
    }
}

fn collect_owner_decl<'a>(decl: &'a oxc_ast::ast::Declaration<'a>, out: &mut Vec<OwnerFn<'a>>) {
    match decl {
        oxc_ast::ast::Declaration::FunctionDeclaration(f) => push_fn(f, None, out),
        oxc_ast::ast::Declaration::VariableDeclaration(vd) => collect_owner_var_decl(vd, out),
        oxc_ast::ast::Declaration::ClassDeclaration(c) => {
            for elem in &c.body.body {
                if let oxc_ast::ast::ClassElement::MethodDefinition(m) = elem
                    && let Some(body) = &m.value.body
                {
                    let method_name = key_name(&m.key).unwrap_or("method");
                    let class_name = c.id.as_ref().map_or("Class", |id| id.name.as_str());
                    out.push(OwnerFn { name: format!("{class_name}.{method_name}"), span: m.span, stmts: &body.statements });
                }
            }
        }
        _ => {}
    }
}

fn collect_owner_var_decl<'a>(vd: &'a VariableDeclaration<'a>, out: &mut Vec<OwnerFn<'a>>) {
    for decl in &vd.declarations {
        let Some(init) = &decl.init else { continue };
        let name = match &decl.id {
            BindingPattern::BindingIdentifier(id) => id.name.as_str().to_owned(),
            _ => continue,
        };
        match init.get_inner_expression() {
            Expression::ArrowFunctionExpression(arrow) => {
                if let ArrowFunctionBody::FunctionBody(b) = &arrow.body {
                    out.push(OwnerFn { name, span: arrow.span, stmts: &b.statements });
                }
            }
            Expression::FunctionExpression(f) => {
                if let Some(body) = &f.body {
                    out.push(OwnerFn { name, span: f.span, stmts: &body.statements });
                }
            }
            _ => {}
        }
    }
}

fn push_fn<'a>(f: &'a Function<'a>, fallback: Option<&str>, out: &mut Vec<OwnerFn<'a>>) {
    let Some(body) = &f.body else { return };
    let name = f.id.as_ref().map(|id| id.name.as_str()).or(fallback).unwrap_or("anonymous").to_owned();
    out.push(OwnerFn { name, span: f.span, stmts: &body.statements });
}

// ---------------------------------------------------------------------------
// Per-owner-function semantic & dataflow summary
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Default)]
struct LocalFnSummary {
    calls_local: Vec<(String, u32)>,
    calls_iter_return: bool,
    calls_producer_cancel: bool,
    resolves_vars: Vec<(String, u32)>, // (resolver_var_name, byte_offset)
    first_return_or_cancel_offset: Option<u32>,
    aborts_receivers: BTreeSet<String>,
    has_idempotency_latch: bool,
    calls_iter_next: bool,
    calls_reader_read: bool,
    calls_reader_cancel: bool,
}

#[derive(Debug, Clone)]
enum VarOrigin {
    /// `new Promise((resolve, reject) => ...)` with optional captured resolver/rejector var names.
    PromiseNew { abort_wired: bool, timeout_wired: bool, rejects: bool },
    /// `Promise.withResolvers()`
    WithResolvers,
    /// `iter.next()` / `producer.next()`
    IterNext,
    /// `reader.read()`
    ReaderRead,
    /// `stream.getReader()`
    StreamReader,
    /// `setTimeout` / `AbortSignal.timeout` / `delay`
    Timeout,
    /// `responseAbort.errorPromise` or similar external error promise
    ErrorPromise { receiver: String, rejects: bool },
    /// Custom interruptible source where `cancel()` resolves/rejects `next()`'s deferred
    InterruptibleSource,
    /// Opaque external iterator
    OpaqueSource,
}

#[derive(Debug, Clone)]
struct RawTrigger {
    kind: String,
    handler_name: String,
    inline_summary: Option<LocalFnSummary>,
    site_span: Span,
}

#[derive(Debug, Clone)]
struct FoundPumpLoop {
    pull_kind: PullKind,
    loop_span: Span,
    race_span: Option<Span>,
    raw_contestants: Vec<RawContestant>,
    finally_span: Span,
    finally_calls: Vec<(String, Span)>,
    checks_cancelled_before_first_pull: bool,
    checks_cancelled_after_race: bool,
    pulls_from_reader: bool,
    iter_var_names: Vec<String>,
}

#[derive(Debug, Clone)]
struct RawContestant {
    display: String,
    var_name: Option<String>,
    receiver_name: Option<String>,
    is_spread_pending: bool,
    is_direct_next: bool,
    is_direct_read: bool,
    is_inline_abort_promise: bool,
    is_inline_timeout: bool,
    rejects: bool,
}

#[derive(Default)]
struct ScopeFacts {
    var_origins: BTreeMap<String, VarOrigin>,
    /// Maps a captured resolver variable (e.g. `resolveCancelled`) -> `(promise_var_name, is_reject, is_drain_only)`.
    resolver_to_promise: BTreeMap<String, (String, bool, bool)>,
    /// Local helper functions in this owner function.
    local_fns: BTreeMap<String, LocalFnSummary>,
    /// Disconnect triggers registered in this owner function.
    triggers: Vec<RawTrigger>,
    /// Sink modes detected (e.g. `node`, `web`).
    sink_modes: BTreeSet<String>,
    /// Whether this owner function explicitly constructs or types an `AsyncGenerator` / `AsyncIterator`.
    has_async_gen_evidence: bool,
    /// Whether this owner function uses `getReader()` / `ReadableStreamDefaultReader`.
    has_reader_evidence: bool,
    /// Whether this owner function calls `createProducer`.
    calls_create_producer: bool,
    /// Whether this owner function has an opaque external iterator annotation/name.
    has_opaque_iterator: bool,
    /// Pending holds acquired directly inside this owner function.
    local_holds_acquired: Vec<String>,
    local_holds_released: BTreeSet<String>,
    /// Found `try { loop } finally { release }` pumps.
    pumps: Vec<FoundPumpLoop>,
}

fn analyze_owner_fn(
    owner: &OwnerFn<'_>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    source_digest: &str,
    ctx: &ProgramWakeContext,
) -> Option<WakeSiteIr> {
    let fn_src = slice_text(text, owner.span);
    if !fn_src.contains("finally") {
        return None;
    }

    let mut facts = ScopeFacts::default();
    if fn_src.contains("AsyncGenerator") || fn_src.contains("AsyncIterator") || fn_src.contains("async function*") {
        facts.has_async_gen_evidence = true;
    }
    if fn_src.contains("ReadableStreamDefaultReader") || fn_src.contains("getReader(") {
        facts.has_reader_evidence = true;
    }
    if fn_src.contains("createPushReadableStream") || fn_src.contains("new ReadableStream") {
        facts.sink_modes.insert("web".to_owned());
    }
    if fn_src.contains("createPushReadable(") || fn_src.contains("new Readable(") || fn_src.contains("useNodeStream") {
        facts.sink_modes.insert("node".to_owned());
    }

    scan_owner_stmts(owner.stmts, text, false, &mut facts);

    // Pick the primary pump loop (prefer PromiseRace > DirectNext > ForAwait).
    facts.pumps.sort_by_key(|p| match p.pull_kind {
        PullKind::PromiseRace => 0,
        PullKind::DirectNext => 1,
        PullKind::ForAwait => 2,
    });
    let pump = facts.pumps.first()?.clone();

    // Must have a meaningful release/cleanup call in `finally`.
    let (release_name, release_span) = pick_finally_release(&pump.finally_calls)?;

    // Must have at least one disconnect/cancel trigger OR an explicit abort/cancel/timeout race contestant.
    let has_explicit_race_cancel = pump.raw_contestants.iter().any(|c| {
        c.is_inline_abort_promise
            || c.is_inline_timeout
            || c.var_name.as_deref().is_some_and(|v| {
                matches!(facts.var_origins.get(v), Some(VarOrigin::PromiseNew { abort_wired: true, .. } | VarOrigin::Timeout))
            })
    });
    if facts.triggers.is_empty() && !has_explicit_race_cancel {
        return None;
    }

    // Resolve transitive effects for every disconnect trigger.
    let mut resolved_promises_by_disconnect: BTreeSet<String> = BTreeSet::new();
    let mut aborted_receivers_by_disconnect: BTreeSet<String> = BTreeSet::new();
    let mut disconnect_triggers: Vec<WakeDisconnectTrigger> = Vec::new();
    let mut any_trigger_calls_iter_return = false;
    let mut any_trigger_calls_reader_cancel = false;

    for trig in &facts.triggers {
        let eff = expand_trigger_effects(trig, &facts);
        if eff.calls_iter_return {
            any_trigger_calls_iter_return = true;
        }
        if eff.calls_reader_cancel {
            any_trigger_calls_reader_cancel = true;
        }
        for r in &eff.aborts_receivers {
            aborted_receivers_by_disconnect.insert(r.clone());
        }

        // Check whether any resolved deferred belongs to a race contestant vs drain-only.
        let mut resolves_race: Option<String> = None;
        let mut resolves_before_cancel = false;
        let mut wakes_drain_only = false;

        for (res_var, offset) in &eff.resolves_vars {
            if let Some((promise_name, _is_reject, is_drain)) = facts.resolver_to_promise.get(res_var) {
                if *is_drain {
                    wakes_drain_only = true;
                } else {
                    resolved_promises_by_disconnect.insert(promise_name.clone());
                    if pump_references_promise(&pump, promise_name) {
                        resolves_race = Some(promise_name.clone());
                        resolves_before_cancel = eff.first_return_or_cancel_offset.is_none_or(|c_off| *offset < c_off);
                    }
                }
            }
        }

        // Also check if the trigger directly aborts a receiver whose promise is raced.
        if resolves_race.is_none() {
            for rc in &pump.raw_contestants {
                if let Some(recv) = &rc.receiver_name
                    && eff.aborts_receivers.contains(recv)
                {
                    resolves_race = Some(rc.display.clone());
                    resolves_before_cancel = true;
                }
            }
        }

        disconnect_triggers.push(WakeDisconnectTrigger {
            kind: trig.kind.clone(),
            handler_name: trig.handler_name.clone(),
            calls_return_or_cancel: eff.calls_iter_return || eff.calls_producer_cancel,
            resolves_race_contestant: resolves_race,
            resolves_before_cancel,
            wakes_drain_only,
            has_idempotency_latch: eff.has_idempotency_latch,
            site: make_span(path, text, lines, trig.site_span),
        });
    }

    // If a race contestant itself registers `abortSignal.addEventListener('abort', ...)` inline,
    // make sure an `abort` trigger is recorded even if no separate listener was registered.
    if disconnect_triggers.is_empty() && has_explicit_race_cancel {
        let kind = if pump.raw_contestants.iter().any(|c| c.is_inline_timeout) { "timeout" } else { "abort" };
        disconnect_triggers.push(WakeDisconnectTrigger {
            kind: kind.to_owned(),
            handler_name: "inline-race-contestant".to_owned(),
            calls_return_or_cancel: false,
            resolves_race_contestant: pump.raw_contestants.iter().find(|c| c.is_inline_abort_promise).map(|c| c.display.clone()),
            resolves_before_cancel: true,
            wakes_drain_only: false,
            has_idempotency_latch: true,
            site: make_span(path, text, lines, pump.race_span.unwrap_or(pump.loop_span)),
        });
    }

    // Classify race contestants.
    let mut contestants: Vec<WakeContestant> = Vec::new();
    let mut has_external_timeout = false;
    let mut has_opaque_contestant = false;
    for rc in &pump.raw_contestants {
        let (kind, rejects) = classify_contestant(rc, &facts, &resolved_promises_by_disconnect, &aborted_receivers_by_disconnect);
        if kind == ContestantKind::ExternalTimeout {
            has_external_timeout = true;
        }
        if kind == ContestantKind::OpaqueContestant {
            has_opaque_contestant = true;
        }
        contestants.push(WakeContestant { name: rc.display.clone(), kind, rejects });
    }

    // Determine producer kind.
    let (producer_kind, producer_site) =
        determine_producer_kind(&facts, &pump, any_trigger_calls_iter_return, any_trigger_calls_reader_cancel, ctx);

    // Link hold context & hold wiring.
    let wiring = ctx.hold_wirings.get(&owner.name);
    let mut extra_unreleased_holds: Vec<String> = wiring.map_or_else(Vec::new, |w| w.extra_unreleased_holds.clone());
    if extra_unreleased_holds.is_empty() && facts.local_holds_acquired.len() > 1 {
        for h in &facts.local_holds_acquired {
            if h != &release_name && !facts.local_holds_released.contains(h) {
                extra_unreleased_holds.push(h.clone());
            }
        }
    }
    let hold_count = wiring.map_or(1 + extra_unreleased_holds.len(), |w| w.hold_count);
    let (hold_context_path, hold_context_site, one_shot, wake_modes) = match &ctx.hold_context {
        Some(hc) => (Some(hc.path.clone()), Some(hc.site.clone()), hc.one_shot, hc.wake_modes.clone()),
        None => (None, None, true, vec!["onClose".to_owned()]),
    };

    let finally_release = WakeFinallyRelease {
        target_name: release_name,
        hold_context_path,
        hold_context_site,
        hold_count,
        extra_unreleased_holds: extra_unreleased_holds.clone(),
        one_shot,
        wake_modes,
        site: make_span(path, text, lines, release_span),
    };

    // Determine if an explicit `unknown_reason` applies.
    let mut unknown_reason = None;
    if has_external_timeout {
        unknown_reason = Some(
            "Promise.race includes an unmanaged external timer/timeout contestant; bounded wait depends on timer deadline rather than disconnect wake"
                .to_owned(),
        );
    } else if producer_kind == ProducerKind::Opaque {
        unknown_reason = Some(
            "iterator source is opaque (not a proven async generator or interruptible reader); cannot prove FIFO .return() queueing or absence of internal cancel wake"
                .to_owned(),
        );
    } else if has_opaque_contestant {
        unknown_reason =
            Some("Promise.race includes an opaque external promise contestant whose wake trigger is outside analyzed scope".to_owned());
    } else if !extra_unreleased_holds.is_empty() {
        unknown_reason = Some(format!(
            "additional pending hold ({}) is tracked outside this pump loop's finally block; full context close requires all holds to release",
            extra_unreleased_holds.join(", ")
        ));
    }

    let mut sink_modes: Vec<String> = facts.sink_modes.into_iter().collect();
    if sink_modes.is_empty() {
        sink_modes.push("stream".to_owned());
    }

    let (events, clauses) =
        build_horn_ir(producer_kind, &contestants, &disconnect_triggers, &finally_release, pump.checks_cancelled_before_first_pull);

    let key = format!("{path}::{}", owner.name);
    Some(WakeSiteIr {
        key,
        file_path: path.to_owned(),
        source_digest: source_digest.to_owned(),
        function_name: owner.name.clone(),
        pull_kind: pump.pull_kind,
        producer_kind,
        producer_site,
        loop_site: make_span(path, text, lines, pump.loop_span),
        race_site: pump.race_span.map(|s| make_span(path, text, lines, s)),
        contestants,
        disconnect_triggers,
        finally_release,
        checks_cancelled_before_first_pull: pump.checks_cancelled_before_first_pull,
        checks_cancelled_after_race: pump.checks_cancelled_after_race,
        sink_modes,
        events,
        clauses,
        unknown_reason,
    })
}

fn scan_owner_stmts(stmts: &[Statement<'_>], text: &str, inside_emit_helper: bool, facts: &mut ScopeFacts) {
    let mut saw_pre_pull_cancel_guard = false;
    for stmt in stmts {
        if is_early_cancel_guard(stmt, text) {
            saw_pre_pull_cancel_guard = true;
        }
        scan_owner_stmt(stmt, text, inside_emit_helper, saw_pre_pull_cancel_guard, facts);
    }
}

fn is_early_cancel_guard(stmt: &Statement<'_>, text: &str) -> bool {
    let Statement::IfStatement(i) = stmt else { return false };
    let cond = slice_text(text, i.test.span());
    let cancels = cond.contains("cancelled") || cond.contains("canceled") || cond.contains(".aborted") || cond.contains("stopped");
    let returns_or_breaks = matches!(&i.consequent, Statement::ReturnStatement(_) | Statement::BreakStatement(_))
        || matches!(&i.consequent, Statement::BlockStatement(b) if b.body.iter().any(|s| matches!(s, Statement::ReturnStatement(_) | Statement::BreakStatement(_))));
    cancels && returns_or_breaks
}

fn scan_owner_stmt(stmt: &Statement<'_>, text: &str, inside_emit_helper: bool, pre_pull_guard: bool, facts: &mut ScopeFacts) {
    match stmt {
        Statement::VariableDeclaration(vd) => {
            for decl in &vd.declarations {
                if let BindingPattern::BindingIdentifier(_) = &decl.id
                    && let Some(type_ann) = &decl.type_annotation
                {
                    let ann = slice_text(text, type_ann.span);
                    if ann.contains("AsyncGenerator") || ann.contains("AsyncIterator") {
                        facts.has_async_gen_evidence = true;
                    }
                    if ann.contains("ReadableStreamDefaultReader") {
                        facts.has_reader_evidence = true;
                    }
                }
                let Some(init) = &decl.init else { continue };
                handle_var_init(&decl.id, init, text, inside_emit_helper, facts);
                let is_named_promise = matches!(
                    (&decl.id, init.get_inner_expression()),
                    (BindingPattern::BindingIdentifier(_), Expression::NewExpression(ne)) if is_ident(&ne.callee, "Promise")
                );
                if !is_named_promise {
                    scan_owner_expr(init, text, inside_emit_helper, facts);
                }
            }
        }
        Statement::FunctionDeclaration(f) => {
            if let Some(id) = &f.id
                && let Some(body) = &f.body
            {
                let name = id.name.as_str().to_owned();
                let is_emit = name.to_ascii_lowercase().contains("emit") || name.to_ascii_lowercase().contains("write");
                if is_emit {
                    scan_owner_stmts(&body.statements, text, true, facts);
                } else {
                    let summary = summarize_local_fn(&body.statements, text, facts);
                    facts.local_fns.insert(name, summary);
                }
            }
        }
        Statement::TryStatement(t) => {
            if let Some(pump) = extract_pump_from_try(t, text, pre_pull_guard, facts) {
                facts.pumps.push(pump);
            }
            scan_owner_stmts(&t.block.body, text, inside_emit_helper, facts);
            if let Some(h) = &t.handler {
                scan_owner_stmts(&h.body.body, text, inside_emit_helper, facts);
            }
            if let Some(f) = &t.finalizer {
                scan_owner_stmts(&f.body, text, inside_emit_helper, facts);
            }
        }
        Statement::ExpressionStatement(e) => scan_owner_expr(&e.expression, text, inside_emit_helper, facts),
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                // Check returned object `{ stream, cancel }` for disconnect triggers.
                if let Expression::ObjectExpression(obj) = arg.get_inner_expression() {
                    for prop in &obj.properties {
                        match prop {
                            ObjectPropertyKind::ObjectProperty(p)
                                if key_name(&p.key).is_some_and(|k| matches!(k, "cancel" | "destroy" | "abort" | "stop" | "dispose")) =>
                            {
                                let k = key_name(&p.key).unwrap_or("cancel");
                                record_trigger_from_expr(k, &p.value, p.span, text, facts);
                            }
                            ObjectPropertyKind::MethodProperty(m)
                                if key_name(&m.key).is_some_and(|k| matches!(k, "cancel" | "destroy" | "abort" | "stop" | "dispose")) =>
                            {
                                let k = key_name(&m.key).unwrap_or("cancel");
                                let summary =
                                    m.value.body.as_ref().map(|b| summarize_local_fn(&b.statements, text, facts)).unwrap_or_default();
                                facts.triggers.push(RawTrigger {
                                    kind: k.to_owned(),
                                    handler_name: format!("inline-{k}"),
                                    inline_summary: Some(summary),
                                    site_span: m.span,
                                });
                            }
                            _ => {}
                        }
                    }
                }
                scan_owner_expr(arg, text, inside_emit_helper, facts);
            }
        }
        Statement::BlockStatement(b) => scan_owner_stmts(&b.body, text, inside_emit_helper, facts),
        Statement::IfStatement(i) => {
            scan_owner_expr(&i.test, text, inside_emit_helper, facts);
            scan_owner_stmt(&i.consequent, text, inside_emit_helper, pre_pull_guard, facts);
            if let Some(alt) = &i.alternate {
                scan_owner_stmt(alt, text, inside_emit_helper, pre_pull_guard, facts);
            }
        }
        Statement::WhileStatement(w) => scan_owner_stmt(&w.body, text, inside_emit_helper, pre_pull_guard, facts),
        Statement::DoWhileStatement(w) => scan_owner_stmt(&w.body, text, inside_emit_helper, pre_pull_guard, facts),
        Statement::ForStatement(f) => scan_owner_stmt(&f.body, text, inside_emit_helper, pre_pull_guard, facts),
        Statement::ForOfStatement(f) => scan_owner_stmt(&f.body, text, inside_emit_helper, pre_pull_guard, facts),
        _ => {}
    }
}

fn handle_var_init(pat: &BindingPattern<'_>, init: &Expression<'_>, text: &str, inside_emit_helper: bool, facts: &mut ScopeFacts) {
    // Handle `const { promise, resolve, reject } = Promise.withResolvers()`
    if let BindingPattern::ObjectPattern(obj) = pat
        && let Expression::CallExpression(call) = init.get_inner_expression()
        && is_member_call(call, "Promise", "withResolvers")
    {
        let mut promise_name = None;
        let mut resolve_name = None;
        let mut reject_name = None;
        for prop in &obj.properties {
            let k = key_name(&prop.key);
            let local = match &prop.value {
                BindingPattern::BindingIdentifier(id) => Some(id.name.as_str().to_owned()),
                _ => None,
            };
            match (k, local) {
                (Some("promise"), Some(v)) => promise_name = Some(v),
                (Some("resolve"), Some(v)) => resolve_name = Some(v),
                (Some("reject"), Some(v)) => reject_name = Some(v),
                _ => {}
            }
        }
        if let Some(pname) = promise_name {
            facts.var_origins.insert(pname.clone(), VarOrigin::WithResolvers);
            if let Some(r) = resolve_name {
                facts.resolver_to_promise.insert(r, (pname.clone(), false, inside_emit_helper));
            }
            if let Some(r) = reject_name {
                facts.resolver_to_promise.insert(r, (pname, true, inside_emit_helper));
            }
        }
        return;
    }

    let BindingPattern::BindingIdentifier(id) = pat else { return };
    let var_name = id.name.as_str().to_owned();
    let inner = init.get_inner_expression();

    match inner {
        Expression::ArrowFunctionExpression(arrow) => {
            let is_emit = var_name.to_ascii_lowercase().contains("emit") || var_name.to_ascii_lowercase().contains("write");
            match &arrow.body {
                ArrowFunctionBody::FunctionBody(b) => {
                    if is_emit {
                        scan_owner_stmts(&b.statements, text, true, facts);
                    } else {
                        let summary = summarize_local_fn(&b.statements, text, facts);
                        facts.local_fns.insert(var_name, summary);
                    }
                }
                other => {
                    if let Some(e) = other.as_expression() {
                        if is_emit {
                            scan_owner_expr(e, text, true, facts);
                        } else {
                            let mut sum = LocalFnSummary::default();
                            summarize_expr(e, text, facts, &mut sum);
                            facts.local_fns.insert(var_name, sum);
                        }
                    }
                }
            }
        }
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                if f.generator && f.r#async {
                    facts.has_async_gen_evidence = true;
                }
                let summary = summarize_local_fn(&body.statements, text, facts);
                facts.local_fns.insert(var_name, summary);
            }
        }
        Expression::NewExpression(ne) => {
            if is_ident(&ne.callee, "Promise") {
                analyze_new_promise(Some(&var_name), ne, text, inside_emit_helper, facts);
            }
        }
        Expression::CallExpression(call) => {
            let cname = callee_name(&call.callee).unwrap_or("");
            if cname == "trackPending" || cname == "acquireHold" {
                facts.local_holds_acquired.push(var_name);
            } else if cname == "getReader" {
                facts.has_reader_evidence = true;
                facts.var_origins.insert(var_name, VarOrigin::StreamReader);
            } else if cname == "next" {
                facts.var_origins.insert(var_name, VarOrigin::IterNext);
            } else if cname == "read" {
                facts.var_origins.insert(var_name, VarOrigin::ReaderRead);
            } else if TIMEOUT_NAMES.contains(&cname) {
                facts.var_origins.insert(var_name, VarOrigin::Timeout);
            } else if cname == "createProducer" {
                facts.calls_create_producer = true;
            } else if let Expression::FunctionExpression(f) = call.callee.get_inner_expression()
                && f.generator
                && f.r#async
            {
                facts.has_async_gen_evidence = true;
            } else if cname.to_ascii_lowercase().contains("opaque") || cname.to_ascii_lowercase().contains("external") {
                facts.has_opaque_iterator = true;
                facts.var_origins.insert(var_name, VarOrigin::OpaqueSource);
            }
        }
        Expression::StaticMemberExpression(m) => {
            let prop = m.property.name.as_str();
            if prop.to_ascii_lowercase().contains("error") || prop.to_ascii_lowercase().contains("reject") {
                let recv = expr_root_ident(&m.object).unwrap_or_default();
                facts.var_origins.insert(var_name, VarOrigin::ErrorPromise { receiver: recv, rejects: true });
            }
        }
        Expression::ObjectExpression(obj) => {
            // Check inline interruptible source `{ next() { ... }, cancel() { ... } }`.
            let src = slice_text(text, obj.span);
            if src.contains("next") && src.contains("cancel") && !src.contains(".return(") && src.contains("Promise") {
                facts.var_origins.insert(var_name, VarOrigin::InterruptibleSource);
            }
        }
        _ => {}
    }
}

fn analyze_new_promise(
    promise_var: Option<&str>,
    ne: &oxc_ast::ast::NewExpression<'_>,
    text: &str,
    inside_emit_helper: bool,
    facts: &mut ScopeFacts,
) {
    let Some(first_arg) = ne.arguments.first().and_then(Argument::as_expression) else { return };
    let (params, body_stmts, body_expr, body_span) = match first_arg.get_inner_expression() {
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(b) => (&a.params.items, Some(b.statements.as_slice()), None, b.span),
            other => (&a.params.items, None, other.as_expression(), a.body.span()),
        },
        Expression::FunctionExpression(f) => {
            let Some(b) = &f.body else { return };
            (&f.params.items, Some(b.statements.as_slice()), None, b.span)
        }
        _ => return,
    };

    let resolve_param = params.first().and_then(param_ident_name);
    let reject_param = params.get(1).and_then(param_ident_name);

    let body_src = slice_text(text, body_span);
    let abort_wired = body_src.contains("addEventListener") && body_src.contains("abort");
    let timeout_wired = body_src.contains("setTimeout");
    let rejects = reject_param.as_deref().is_some_and(|r| body_src.contains(r));

    let pname = promise_var.unwrap_or("__anon_promise").to_owned();
    if let Some(pv) = promise_var {
        facts.var_origins.insert(pv.to_owned(), VarOrigin::PromiseNew { abort_wired, timeout_wired, rejects });
    }

    // Find captured resolver assignments (`resolveCancelled = resolve`, `drainResolve = resolve`).
    if let Some(stmts) = body_stmts {
        for stmt in stmts {
            find_captured_resolvers_in_stmt(stmt, resolve_param.as_deref(), reject_param.as_deref(), &pname, inside_emit_helper, facts);
        }
    }
    if let Some(expr) = body_expr {
        find_captured_resolvers_in_expr(expr, resolve_param.as_deref(), reject_param.as_deref(), &pname, inside_emit_helper, facts);
    }
}

fn find_captured_resolvers_in_stmt(
    stmt: &Statement<'_>,
    resolve_param: Option<&str>,
    reject_param: Option<&str>,
    promise_name: &str,
    inside_emit_helper: bool,
    facts: &mut ScopeFacts,
) {
    match stmt {
        Statement::ExpressionStatement(e) => {
            find_captured_resolvers_in_expr(&e.expression, resolve_param, reject_param, promise_name, inside_emit_helper, facts);
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                find_captured_resolvers_in_stmt(s, resolve_param, reject_param, promise_name, inside_emit_helper, facts);
            }
        }
        _ => {}
    }
}

fn find_captured_resolvers_in_expr(
    expr: &Expression<'_>,
    resolve_param: Option<&str>,
    reject_param: Option<&str>,
    promise_name: &str,
    inside_emit_helper: bool,
    facts: &mut ScopeFacts,
) {
    if let Expression::AssignmentExpression(assign) = expr.get_inner_expression()
        && let AssignmentTarget::AssignmentTargetIdentifier(lhs) = &assign.left
        && let Expression::Identifier(rhs) = assign.right.get_inner_expression()
    {
        let rhs_name = rhs.name.as_str();
        let is_resolve = resolve_param == Some(rhs_name);
        let is_reject = reject_param == Some(rhs_name);
        if is_resolve || is_reject {
            let lhs_name = lhs.name.as_str().to_owned();
            let is_drain = inside_emit_helper || lhs_name.to_ascii_lowercase().contains("drain");
            if promise_name != "__anon_promise" || !facts.resolver_to_promise.contains_key(&lhs_name) {
                facts.resolver_to_promise.insert(lhs_name, (promise_name.to_owned(), is_reject, is_drain));
            }
        }
    }
}

fn scan_owner_expr(expr: &Expression<'_>, text: &str, inside_emit_helper: bool, facts: &mut ScopeFacts) {
    match expr.get_inner_expression() {
        Expression::UnaryExpression(u) => scan_owner_expr(&u.argument, text, inside_emit_helper, facts),
        Expression::AwaitExpression(a) => scan_owner_expr(&a.argument, text, inside_emit_helper, facts),
        Expression::ConditionalExpression(c) => {
            scan_owner_expr(&c.consequent, text, inside_emit_helper, facts);
            scan_owner_expr(&c.alternate, text, inside_emit_helper, facts);
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop {
                    scan_owner_expr(&p.value, text, inside_emit_helper, facts);
                }
            }
        }
        Expression::NewExpression(ne) => {
            if is_ident(&ne.callee, "Promise") {
                analyze_new_promise(None, ne, text, inside_emit_helper, facts);
            } else if is_ident(&ne.callee, "ReadableStream") || is_ident(&ne.callee, "Readable") {
                let trig_kind = if is_ident(&ne.callee, "Readable") { "destroy" } else { "cancel" };
                if let Some(arg) = ne.arguments.first().and_then(Argument::as_expression)
                    && let Expression::ObjectExpression(obj) = arg.get_inner_expression()
                {
                    for prop in &obj.properties {
                        match prop {
                            ObjectPropertyKind::ObjectProperty(p) if key_name(&p.key).is_some_and(|k| k == "cancel" || k == "destroy") => {
                                record_trigger_from_expr(trig_kind, &p.value, p.span, text, facts);
                            }
                            ObjectPropertyKind::MethodProperty(m) if key_name(&m.key).is_some_and(|k| k == "cancel" || k == "destroy") => {
                                let summary =
                                    m.value.body.as_ref().map(|b| summarize_local_fn(&b.statements, text, facts)).unwrap_or_default();
                                facts.triggers.push(RawTrigger {
                                    kind: trig_kind.to_owned(),
                                    handler_name: format!("inline-{trig_kind}"),
                                    inline_summary: Some(summary),
                                    site_span: m.span,
                                });
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
        Expression::CallExpression(call) => {
            if let Expression::Identifier(id) = call.callee.get_inner_expression() {
                facts.local_holds_released.insert(id.name.as_str().to_owned());
            }
            if let Some(cname) = callee_name(&call.callee) {
                if cname == "createProducer" {
                    facts.calls_create_producer = true;
                }
                // `abortSignal.addEventListener('abort', handler, ...)`
                if cname == "addEventListener"
                    && call.arguments.len() >= 2
                    && is_string_arg(&call.arguments[0], "abort")
                    && let Some(handler) = call.arguments[1].as_expression()
                {
                    record_trigger_from_expr("abort", handler, call.span, text, facts);
                }
                // `sink.on('close', handler)` / `req.on('close', handler)` / `req.once('close', handler)`
                if (cname == "on" || cname == "once")
                    && call.arguments.len() >= 2
                    && (is_string_arg(&call.arguments[0], "close") || is_string_arg(&call.arguments[0], "aborted"))
                    && let Some(handler) = call.arguments[1].as_expression()
                {
                    record_trigger_from_expr("abort", handler, call.span, text, facts);
                }
                // `createPushReadable(onConsumerGone, wakeDrain)` / `createPushReadableStream(onConsumerGone, wakeDrain)`
                if (cname == "createPushReadable" || cname == "createPushReadableStream")
                    && let Some(handler) = call.arguments.first().and_then(Argument::as_expression)
                {
                    record_trigger_from_expr("cancel", handler, call.span, text, facts);
                }
            }
            // Descend into IIFEs `(async () => { ... })()` and wrapper callbacks like `restoreContext(ctx, async () => { ... })`.
            match call.callee.get_inner_expression() {
                Expression::ArrowFunctionExpression(a) => match &a.body {
                    ArrowFunctionBody::FunctionBody(b) => scan_owner_stmts(&b.statements, text, inside_emit_helper, facts),
                    other => {
                        if let Some(e) = other.as_expression() {
                            scan_owner_expr(e, text, inside_emit_helper, facts);
                        }
                    }
                },
                Expression::FunctionExpression(f) => {
                    if let Some(body) = &f.body {
                        scan_owner_stmts(&body.statements, text, inside_emit_helper, facts);
                    }
                }
                _ => {}
            }
            for arg in &call.arguments {
                if let Some(ae) = arg.as_expression() {
                    match ae.get_inner_expression() {
                        Expression::ArrowFunctionExpression(a) => {
                            let callee = callee_name(&call.callee).unwrap_or("");
                            if callee != "addEventListener" && callee != "on" && callee != "once" {
                                match &a.body {
                                    ArrowFunctionBody::FunctionBody(b) => scan_owner_stmts(&b.statements, text, inside_emit_helper, facts),
                                    other => {
                                        if let Some(e) = other.as_expression() {
                                            scan_owner_expr(e, text, inside_emit_helper, facts);
                                        }
                                    }
                                }
                            }
                        }
                        Expression::FunctionExpression(f) => {
                            let callee = callee_name(&call.callee).unwrap_or("");
                            if callee != "addEventListener"
                                && callee != "on"
                                && callee != "once"
                                && let Some(body) = &f.body
                            {
                                scan_owner_stmts(&body.statements, text, inside_emit_helper, facts);
                            }
                        }
                        _ => scan_owner_expr(ae, text, inside_emit_helper, facts),
                    }
                }
            }
        }
        _ => {}
    }
}

fn record_trigger_from_expr(kind: &str, expr: &Expression<'_>, span: Span, text: &str, facts: &mut ScopeFacts) {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => {
            facts.triggers.push(RawTrigger {
                kind: kind.to_owned(),
                handler_name: id.name.as_str().to_owned(),
                inline_summary: None,
                site_span: span,
            });
        }
        Expression::ArrowFunctionExpression(a) => {
            let summary = match &a.body {
                ArrowFunctionBody::FunctionBody(b) => summarize_local_fn(&b.statements, text, facts),
                other => {
                    let mut sum = LocalFnSummary::default();
                    if let Some(e) = other.as_expression() {
                        summarize_expr(e, text, facts, &mut sum);
                    }
                    sum
                }
            };
            facts.triggers.push(RawTrigger {
                kind: kind.to_owned(),
                handler_name: format!("inline-{kind}"),
                inline_summary: Some(summary),
                site_span: span,
            });
        }
        Expression::FunctionExpression(f) => {
            let summary = f.body.as_ref().map(|b| summarize_local_fn(&b.statements, text, facts)).unwrap_or_default();
            facts.triggers.push(RawTrigger {
                kind: kind.to_owned(),
                handler_name: f.id.as_ref().map_or_else(|| format!("inline-{kind}"), |id| id.name.as_str().to_owned()),
                inline_summary: Some(summary),
                site_span: span,
            });
        }
        _ => {}
    }
}

fn summarize_local_fn(stmts: &[Statement<'_>], text: &str, facts: &ScopeFacts) -> LocalFnSummary {
    let mut sum = LocalFnSummary::default();
    for stmt in stmts {
        summarize_stmt(stmt, text, facts, &mut sum);
    }
    sum
}

fn summarize_stmt(stmt: &Statement<'_>, text: &str, facts: &ScopeFacts, sum: &mut LocalFnSummary) {
    match stmt {
        Statement::IfStatement(i) => {
            let cond = slice_text(text, i.test.span());
            if (cond.contains("cancelled") || cond.contains("canceled") || cond.contains("Stopped") || cond.contains("stopped"))
                && matches!(&i.consequent, Statement::ReturnStatement(_))
            {
                sum.has_idempotency_latch = true;
            }
            summarize_expr(&i.test, text, facts, sum);
            summarize_stmt(&i.consequent, text, facts, sum);
            if let Some(alt) = &i.alternate {
                summarize_stmt(alt, text, facts, sum);
            }
        }
        Statement::ExpressionStatement(e) => summarize_expr(&e.expression, text, facts, sum),
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                summarize_expr(arg, text, facts, sum);
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                summarize_stmt(s, text, facts, sum);
            }
        }
        Statement::ForOfStatement(f) => summarize_stmt(&f.body, text, facts, sum),
        Statement::ForStatement(f) => summarize_stmt(&f.body, text, facts, sum),
        Statement::WhileStatement(w) => summarize_stmt(&w.body, text, facts, sum),
        Statement::TryStatement(t) => {
            for s in &t.block.body {
                summarize_stmt(s, text, facts, sum);
            }
            if let Some(h) = &t.handler {
                for s in &h.body.body {
                    summarize_stmt(s, text, facts, sum);
                }
            }
            if let Some(f) = &t.finalizer {
                for s in &f.body {
                    summarize_stmt(s, text, facts, sum);
                }
            }
        }
        Statement::VariableDeclaration(vd) => {
            // Handle `const r = drainResolve; drainResolve = null; r?.()`
            let mut aliases: Vec<(String, String)> = Vec::new();
            for decl in &vd.declarations {
                if let BindingPattern::BindingIdentifier(id) = &decl.id
                    && let Some(init) = &decl.init
                {
                    if let Expression::Identifier(rhs) = init.get_inner_expression()
                        && facts.resolver_to_promise.contains_key(rhs.name.as_str())
                    {
                        aliases.push((id.name.as_str().to_owned(), rhs.name.as_str().to_owned()));
                    }
                    summarize_expr(init, text, facts, sum);
                }
            }
            for (_alias, orig) in aliases {
                sum.resolves_vars.push((orig, vd.span.start));
            }
        }
        _ => {}
    }
}

fn summarize_expr(expr: &Expression<'_>, text: &str, facts: &ScopeFacts, sum: &mut LocalFnSummary) {
    match expr.get_inner_expression() {
        Expression::ChainExpression(c) => {
            if let oxc_ast::ast::ChainElement::CallExpression(call) = &c.expression {
                summarize_call(call, text, facts, sum);
            }
        }
        Expression::CallExpression(call) => summarize_call(call, text, facts, sum),
        Expression::AwaitExpression(a) => summarize_expr(&a.argument, text, facts, sum),
        Expression::AssignmentExpression(a) => summarize_expr(&a.right, text, facts, sum),
        Expression::UnaryExpression(u) => summarize_expr(&u.argument, text, facts, sum),
        Expression::LogicalExpression(l) => {
            summarize_expr(&l.left, text, facts, sum);
            summarize_expr(&l.right, text, facts, sum);
        }
        Expression::ConditionalExpression(c) => {
            summarize_expr(&c.consequent, text, facts, sum);
            summarize_expr(&c.alternate, text, facts, sum);
        }
        _ => {}
    }
}

fn summarize_call(call: &CallExpression<'_>, text: &str, facts: &ScopeFacts, sum: &mut LocalFnSummary) {
    match call.callee.get_inner_expression() {
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            if facts.resolver_to_promise.contains_key(name) {
                sum.resolves_vars.push((name.to_owned(), call.span.start));
            } else {
                sum.calls_local.push((name.to_owned(), call.span.start));
            }
        }
        Expression::StaticMemberExpression(m) => {
            let prop = m.property.name.as_str();
            let recv = expr_root_ident(&m.object).unwrap_or_default();
            if prop == "return" {
                sum.calls_iter_return = true;
                sum.first_return_or_cancel_offset.get_or_insert(call.span.start);
            } else if prop == "cancel" {
                sum.calls_producer_cancel = true;
                sum.first_return_or_cancel_offset.get_or_insert(call.span.start);
                if matches!(facts.var_origins.get(&recv), Some(VarOrigin::StreamReader | VarOrigin::InterruptibleSource))
                    || recv.to_ascii_lowercase().contains("reader")
                {
                    sum.calls_reader_cancel = true;
                }
            } else if prop == "abort" {
                sum.aborts_receivers.insert(recv);
            } else if prop == "next" {
                sum.calls_iter_next = true;
            } else if prop == "read" {
                sum.calls_reader_read = true;
            }
            summarize_expr(&m.object, text, facts, sum);
        }
        _ => {}
    }
    for arg in &call.arguments {
        if let Some(ae) = arg.as_expression() {
            summarize_expr(ae, text, facts, sum);
        }
    }
}

fn expand_trigger_effects(trig: &RawTrigger, facts: &ScopeFacts) -> LocalFnSummary {
    let mut out = trig.inline_summary.clone().unwrap_or_default();
    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut queue: Vec<(String, Option<u32>)> = Vec::new();
    if trig.inline_summary.is_none() {
        queue.push((trig.handler_name.clone(), None));
    } else {
        for (callee, off) in &out.calls_local {
            queue.push((callee.clone(), Some(*off)));
        }
    }

    while let Some((name, call_site_off)) = queue.pop() {
        if !visited.insert(name.clone()) {
            continue;
        }
        let Some(sub) = facts.local_fns.get(&name) else { continue };
        out.calls_iter_return |= sub.calls_iter_return;
        out.calls_producer_cancel |= sub.calls_producer_cancel;
        out.calls_reader_cancel |= sub.calls_reader_cancel;
        out.has_idempotency_latch |= sub.has_idempotency_latch;
        if let Some(sub_off) = sub.first_return_or_cancel_offset {
            let eff_off = call_site_off.unwrap_or(sub_off);
            out.first_return_or_cancel_offset = Some(out.first_return_or_cancel_offset.map_or(eff_off, |cur| cur.min(eff_off)));
        }
        for (res_var, sub_off) in &sub.resolves_vars {
            out.resolves_vars.push((res_var.clone(), call_site_off.unwrap_or(*sub_off)));
        }
        out.aborts_receivers.extend(sub.aborts_receivers.iter().cloned());
        for (next, next_off) in &sub.calls_local {
            if !visited.contains(next) {
                queue.push((next.clone(), Some(call_site_off.unwrap_or(*next_off))));
            }
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Pump loop extraction from `try { ... } finally { ... }`
// ---------------------------------------------------------------------------

fn extract_pump_from_try(try_stmt: &TryStatement<'_>, text: &str, pre_pull_guard: bool, facts: &ScopeFacts) -> Option<FoundPumpLoop> {
    let finalizer = try_stmt.finalizer.as_ref()?;
    let mut finally_calls: Vec<(String, Span)> = Vec::new();
    collect_finally_calls(&finalizer.body, &mut finally_calls);
    if finally_calls.is_empty() {
        return None;
    }

    let mut found: Option<FoundPumpLoop> = None;
    let mut local_pre_guard = pre_pull_guard;
    find_pump_in_stmts(&try_stmt.block.body, text, &mut local_pre_guard, facts, &mut found);
    let mut pump = found?;
    pump.finally_span = finalizer.span;
    pump.finally_calls = finally_calls;
    Some(pump)
}

fn collect_finally_calls(stmts: &[Statement<'_>], out: &mut Vec<(String, Span)>) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(e) => collect_finally_calls_expr(&e.expression, out),
            Statement::IfStatement(i) => {
                collect_finally_calls_stmt(&i.consequent, out);
                if let Some(alt) = &i.alternate {
                    collect_finally_calls_stmt(alt, out);
                }
            }
            Statement::BlockStatement(b) => collect_finally_calls(&b.body, out),
            Statement::TryStatement(t) => collect_finally_calls(&t.block.body, out),
            _ => {}
        }
    }
}

fn collect_finally_calls_stmt(stmt: &Statement<'_>, out: &mut Vec<(String, Span)>) {
    match stmt {
        Statement::BlockStatement(b) => collect_finally_calls(&b.body, out),
        Statement::ExpressionStatement(e) => collect_finally_calls_expr(&e.expression, out),
        _ => {}
    }
}

fn collect_finally_calls_expr(expr: &Expression<'_>, out: &mut Vec<(String, Span)>) {
    match expr.get_inner_expression() {
        Expression::AwaitExpression(a) => collect_finally_calls_expr(&a.argument, out),
        Expression::ChainExpression(c) => {
            if let oxc_ast::ast::ChainElement::CallExpression(call) = &c.expression
                && let Some(name) = callee_name(&call.callee)
            {
                out.push((name.to_owned(), call.span));
            }
        }
        Expression::CallExpression(call) => {
            if let Some(name) = callee_name(&call.callee) {
                out.push((name.to_owned(), call.span));
            }
        }
        _ => {}
    }
}

fn pick_finally_release(calls: &[(String, Span)]) -> Option<(String, Span)> {
    // Prefer explicit lifecycle hold releases (`onComplete`, `release`, `releaseHold`, `markComplete`)
    // over auxiliary cleanup like `removeEventListener` or `sink.close`.
    for preferred in ["onComplete", "releaseHold", "releasePending", "release", "markComplete", "complete", "done", "finish", "unlock"] {
        if let Some((name, span)) = calls.iter().find(|(n, _)| n == preferred) {
            return Some((name.clone(), *span));
        }
    }
    calls.iter().find(|(n, _)| RELEASE_NAMES.contains(&n.as_str())).map(|(n, s)| (n.clone(), *s))
}

fn find_pump_in_stmts(stmts: &[Statement<'_>], text: &str, pre_guard: &mut bool, facts: &ScopeFacts, out: &mut Option<FoundPumpLoop>) {
    for stmt in stmts {
        if out.is_some() {
            return;
        }
        if is_early_cancel_guard(stmt, text) {
            *pre_guard = true;
        }
        match stmt {
            Statement::WhileStatement(w) => {
                if let Some(pump) = analyze_loop_body(&w.body, w.span, text, *pre_guard, facts) {
                    *out = Some(pump);
                    return;
                }
            }
            Statement::DoWhileStatement(w) => {
                if let Some(pump) = analyze_loop_body(&w.body, w.span, text, *pre_guard, facts) {
                    *out = Some(pump);
                    return;
                }
            }
            Statement::ForStatement(f) => {
                if let Some(pump) = analyze_loop_body(&f.body, f.span, text, *pre_guard, facts) {
                    *out = Some(pump);
                    return;
                }
            }
            Statement::ForOfStatement(f) if f.r#await => {
                let iter_var = expr_root_ident(&f.right).into_iter().collect::<Vec<_>>();
                let rhs_src = slice_text(text, f.right.span()).trim().to_owned();
                let checks_after = body_checks_cancelled(&f.body, text);
                *out = Some(FoundPumpLoop {
                    pull_kind: PullKind::ForAwait,
                    loop_span: f.span,
                    race_span: None,
                    raw_contestants: vec![RawContestant {
                        display: rhs_src,
                        var_name: expr_root_ident(&f.right),
                        receiver_name: None,
                        is_spread_pending: false,
                        is_direct_next: true,
                        is_direct_read: false,
                        is_inline_abort_promise: false,
                        is_inline_timeout: false,
                        rejects: false,
                    }],
                    finally_span: f.span,
                    finally_calls: Vec::new(),
                    checks_cancelled_before_first_pull: *pre_guard,
                    checks_cancelled_after_race: checks_after,
                    pulls_from_reader: false,
                    iter_var_names: iter_var,
                });
                return;
            }
            Statement::BlockStatement(b) => find_pump_in_stmts(&b.body, text, pre_guard, facts, out),
            Statement::IfStatement(i) => {
                find_pump_in_stmt(&i.consequent, text, pre_guard, facts, out);
                if out.is_none()
                    && let Some(alt) = &i.alternate
                {
                    find_pump_in_stmt(alt, text, pre_guard, facts, out);
                }
            }
            Statement::ExpressionStatement(e) => find_pump_in_expr(&e.expression, text, pre_guard, facts, out),
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    find_pump_in_expr(arg, text, pre_guard, facts, out);
                }
            }
            _ => {}
        }
    }
}

fn find_pump_in_stmt(stmt: &Statement<'_>, text: &str, pre_guard: &mut bool, facts: &ScopeFacts, out: &mut Option<FoundPumpLoop>) {
    match stmt {
        Statement::BlockStatement(b) => find_pump_in_stmts(&b.body, text, pre_guard, facts, out),
        _ => find_pump_in_stmts(std::slice::from_ref(stmt), text, pre_guard, facts, out),
    }
}

fn find_pump_in_expr(expr: &Expression<'_>, text: &str, pre_guard: &mut bool, facts: &ScopeFacts, out: &mut Option<FoundPumpLoop>) {
    match expr.get_inner_expression() {
        Expression::AwaitExpression(a) => find_pump_in_expr(&a.argument, text, pre_guard, facts, out),
        Expression::CallExpression(call) => {
            for arg in &call.arguments {
                if let Some(ae) = arg.as_expression() {
                    match ae.get_inner_expression() {
                        Expression::ArrowFunctionExpression(a) => {
                            if let ArrowFunctionBody::FunctionBody(b) = &a.body {
                                find_pump_in_stmts(&b.statements, text, pre_guard, facts, out);
                            }
                        }
                        Expression::FunctionExpression(f) => {
                            if let Some(body) = &f.body {
                                find_pump_in_stmts(&body.statements, text, pre_guard, facts, out);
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

fn analyze_loop_body(body: &Statement<'_>, loop_span: Span, text: &str, pre_pull_guard: bool, facts: &ScopeFacts) -> Option<FoundPumpLoop> {
    let mut race_hit: Option<(Span, Vec<RawContestant>)> = None;
    let mut direct_pull: Option<(Span, RawContestant, bool)> = None;
    let mut iter_vars: Vec<String> = Vec::new();

    scan_loop_body_stmt(body, text, facts, &mut race_hit, &mut direct_pull, &mut iter_vars);

    let checks_after = body_checks_cancelled(body, text);

    if let Some((race_span, contestants)) = race_hit {
        let pulls_from_reader = contestants.iter().any(|c| c.is_direct_read)
            || iter_vars.iter().any(|v| matches!(facts.var_origins.get(v), Some(VarOrigin::StreamReader)));
        let has_pull = contestants.iter().any(|c| c.is_direct_next || c.is_direct_read || c.is_spread_pending);
        if !has_pull {
            return None;
        }
        return Some(FoundPumpLoop {
            pull_kind: PullKind::PromiseRace,
            loop_span,
            race_span: Some(race_span),
            raw_contestants: contestants,
            finally_span: loop_span,
            finally_calls: Vec::new(),
            checks_cancelled_before_first_pull: pre_pull_guard,
            checks_cancelled_after_race: checks_after,
            pulls_from_reader,
            iter_var_names: iter_vars,
        });
    }

    if let Some((pull_span, contestant, is_reader)) = direct_pull {
        return Some(FoundPumpLoop {
            pull_kind: PullKind::DirectNext,
            loop_span,
            race_span: Some(pull_span),
            raw_contestants: vec![contestant],
            finally_span: loop_span,
            finally_calls: Vec::new(),
            checks_cancelled_before_first_pull: pre_pull_guard,
            checks_cancelled_after_race: checks_after,
            pulls_from_reader: is_reader,
            iter_var_names: iter_vars,
        });
    }

    None
}

fn scan_loop_body_stmt(
    stmt: &Statement<'_>,
    text: &str,
    facts: &ScopeFacts,
    race_hit: &mut Option<(Span, Vec<RawContestant>)>,
    direct_pull: &mut Option<(Span, RawContestant, bool)>,
    iter_vars: &mut Vec<String>,
) {
    match stmt {
        Statement::BlockStatement(b) => {
            for s in &b.body {
                scan_loop_body_stmt(s, text, facts, race_hit, direct_pull, iter_vars);
            }
        }
        Statement::VariableDeclaration(vd) => {
            for decl in &vd.declarations {
                if let Some(init) = &decl.init {
                    scan_loop_body_expr(init, text, facts, race_hit, direct_pull, iter_vars);
                }
            }
        }
        Statement::ExpressionStatement(e) => scan_loop_body_expr(&e.expression, text, facts, race_hit, direct_pull, iter_vars),
        Statement::IfStatement(i) => {
            scan_loop_body_stmt(&i.consequent, text, facts, race_hit, direct_pull, iter_vars);
            if let Some(alt) = &i.alternate {
                scan_loop_body_stmt(alt, text, facts, race_hit, direct_pull, iter_vars);
            }
        }
        Statement::TryStatement(t) => {
            for s in &t.block.body {
                scan_loop_body_stmt(s, text, facts, race_hit, direct_pull, iter_vars);
            }
        }
        _ => {}
    }
}

fn scan_loop_body_expr(
    expr: &Expression<'_>,
    text: &str,
    facts: &ScopeFacts,
    race_hit: &mut Option<(Span, Vec<RawContestant>)>,
    direct_pull: &mut Option<(Span, RawContestant, bool)>,
    iter_vars: &mut Vec<String>,
) {
    match expr.get_inner_expression() {
        Expression::AwaitExpression(a) => {
            if let Expression::CallExpression(call) = a.argument.get_inner_expression() {
                if is_member_call(call, "Promise", "race")
                    && let Some(arg) = call.arguments.first().and_then(Argument::as_expression)
                    && let Expression::ArrayExpression(arr) = arg.get_inner_expression()
                {
                    let mut contestants = Vec::new();
                    for elem in &arr.elements {
                        if let Some(rc) = extract_race_element(elem, text, facts, iter_vars) {
                            contestants.push(rc);
                        }
                    }
                    *race_hit = Some((call.span, contestants));
                    return;
                }
                if let Some(cname) = callee_name(&call.callee) {
                    if cname == "next" {
                        let recv = match call.callee.get_inner_expression() {
                            Expression::StaticMemberExpression(m) => expr_root_ident(&m.object),
                            _ => None,
                        };
                        if let Some(r) = &recv {
                            iter_vars.push(r.clone());
                        }
                        *direct_pull = Some((
                            call.span,
                            RawContestant {
                                display: compact_excerpt(slice_text(text, call.span), 60),
                                var_name: recv,
                                receiver_name: None,
                                is_spread_pending: false,
                                is_direct_next: true,
                                is_direct_read: false,
                                is_inline_abort_promise: false,
                                is_inline_timeout: false,
                                rejects: false,
                            },
                            false,
                        ));
                    } else if cname == "read" {
                        let recv = match call.callee.get_inner_expression() {
                            Expression::StaticMemberExpression(m) => expr_root_ident(&m.object),
                            _ => None,
                        };
                        if let Some(r) = &recv {
                            iter_vars.push(r.clone());
                        }
                        *direct_pull = Some((
                            call.span,
                            RawContestant {
                                display: compact_excerpt(slice_text(text, call.span), 60),
                                var_name: recv,
                                receiver_name: None,
                                is_spread_pending: false,
                                is_direct_next: false,
                                is_direct_read: true,
                                is_inline_abort_promise: false,
                                is_inline_timeout: false,
                                rejects: false,
                            },
                            true,
                        ));
                    }
                }
            }
        }
        Expression::AssignmentExpression(a) => scan_loop_body_expr(&a.right, text, facts, race_hit, direct_pull, iter_vars),
        _ => {}
    }
}

fn extract_race_element(
    elem: &ArrayExpressionElement<'_>,
    text: &str,
    facts: &ScopeFacts,
    iter_vars: &mut Vec<String>,
) -> Option<RawContestant> {
    match elem {
        ArrayExpressionElement::SpreadElement(sp) => {
            let display = compact_excerpt(slice_text(text, sp.span), 60);
            let is_pending =
                display.contains("pending") || display.contains(".next") || display.contains("pull") || display.contains("active");
            Some(RawContestant {
                display,
                var_name: expr_root_ident(&sp.argument),
                receiver_name: None,
                is_spread_pending: is_pending,
                is_direct_next: false,
                is_direct_read: false,
                is_inline_abort_promise: false,
                is_inline_timeout: false,
                rejects: false,
            })
        }
        ArrayExpressionElement::Elision(_) => None,
        _ => {
            let expr = elem.as_expression()?;
            let inner = expr.get_inner_expression();
            let display = compact_excerpt(slice_text(text, expr.span()), 60);
            match inner {
                Expression::Identifier(id) => {
                    let name = id.name.as_str().to_owned();
                    let is_next = matches!(facts.var_origins.get(&name), Some(VarOrigin::IterNext))
                        || name.to_ascii_lowercase().contains("next")
                        || name.to_ascii_lowercase().contains("pull")
                        || name.to_ascii_lowercase().contains("pending");
                    let is_read = matches!(facts.var_origins.get(&name), Some(VarOrigin::ReaderRead));
                    Some(RawContestant {
                        display,
                        var_name: Some(name),
                        receiver_name: None,
                        is_spread_pending: false,
                        is_direct_next: is_next,
                        is_direct_read: is_read,
                        is_inline_abort_promise: false,
                        is_inline_timeout: false,
                        rejects: false,
                    })
                }
                Expression::CallExpression(call) => {
                    let cname = callee_name(&call.callee).unwrap_or("");
                    let is_next = cname == "next" || (cname == "then" && slice_text(text, call.callee.span()).contains(".next("));
                    let is_read = cname == "read" || (cname == "then" && slice_text(text, call.callee.span()).contains(".read("));
                    if (is_next || is_read)
                        && let Some(r) = expr_root_ident(&call.callee)
                    {
                        iter_vars.push(r);
                    }
                    let is_timeout = TIMEOUT_NAMES.contains(&cname);
                    Some(RawContestant {
                        display,
                        var_name: expr_root_ident(&call.callee),
                        receiver_name: None,
                        is_spread_pending: false,
                        is_direct_next: is_next,
                        is_direct_read: is_read,
                        is_inline_abort_promise: false,
                        is_inline_timeout: is_timeout,
                        rejects: false,
                    })
                }
                Expression::NewExpression(ne) if is_ident(&ne.callee, "Promise") => {
                    let src = slice_text(text, ne.span);
                    let is_abort = src.contains("addEventListener") && src.contains("abort");
                    let is_timeout = src.contains("setTimeout");
                    let rejects = src.contains("reject");
                    Some(RawContestant {
                        display,
                        var_name: None,
                        receiver_name: None,
                        is_spread_pending: false,
                        is_direct_next: false,
                        is_direct_read: false,
                        is_inline_abort_promise: is_abort,
                        is_inline_timeout: is_timeout,
                        rejects,
                    })
                }
                Expression::StaticMemberExpression(m) => {
                    let recv = expr_root_ident(&m.object);
                    let prop = m.property.name.as_str();
                    let is_pending = prop == "pending";
                    let rejects = prop.to_ascii_lowercase().contains("error") || prop.to_ascii_lowercase().contains("reject");
                    Some(RawContestant {
                        display,
                        var_name: None,
                        receiver_name: recv,
                        is_spread_pending: is_pending,
                        is_direct_next: false,
                        is_direct_read: false,
                        is_inline_abort_promise: false,
                        is_inline_timeout: false,
                        rejects,
                    })
                }
                _ => Some(RawContestant {
                    display,
                    var_name: None,
                    receiver_name: None,
                    is_spread_pending: false,
                    is_direct_next: false,
                    is_direct_read: false,
                    is_inline_abort_promise: false,
                    is_inline_timeout: false,
                    rejects: false,
                }),
            }
        }
    }
}

fn body_checks_cancelled(body: &Statement<'_>, text: &str) -> bool {
    let src = slice_text(text, body.span());
    (src.contains("cancelled") || src.contains("canceled") || src.contains(".aborted") || src.contains("'cancelled'"))
        && (src.contains("return") || src.contains("break"))
}

fn pump_references_promise(pump: &FoundPumpLoop, promise_name: &str) -> bool {
    pump.raw_contestants.iter().any(|c| c.var_name.as_deref() == Some(promise_name) || c.display == promise_name)
}

fn classify_contestant(
    rc: &RawContestant,
    facts: &ScopeFacts,
    resolved_by_disconnect: &BTreeSet<String>,
    aborted_by_disconnect: &BTreeSet<String>,
) -> (ContestantKind, bool) {
    if rc.is_inline_timeout {
        return (ContestantKind::ExternalTimeout, false);
    }
    if rc.is_inline_abort_promise {
        return (ContestantKind::DisconnectWake, rc.rejects);
    }
    if rc.is_direct_next || rc.is_direct_read || rc.is_spread_pending {
        return (ContestantKind::IteratorPull, false);
    }
    if let Some(var) = &rc.var_name {
        if resolved_by_disconnect.contains(var) {
            let rejects = matches!(facts.var_origins.get(var), Some(VarOrigin::PromiseNew { rejects: true, .. }));
            return (ContestantKind::DisconnectWake, rejects);
        }
        if let Some(origin) = facts.var_origins.get(var) {
            return match origin {
                VarOrigin::PromiseNew { abort_wired: true, rejects, .. } => (ContestantKind::DisconnectWake, *rejects),
                VarOrigin::PromiseNew { timeout_wired: true, .. } | VarOrigin::Timeout => (ContestantKind::ExternalTimeout, false),
                VarOrigin::ErrorPromise { receiver, rejects } => {
                    if aborted_by_disconnect.contains(receiver) {
                        (ContestantKind::DisconnectWake, *rejects)
                    } else {
                        (ContestantKind::IndependentError, *rejects)
                    }
                }
                VarOrigin::IterNext | VarOrigin::ReaderRead => (ContestantKind::IteratorPull, false),
                VarOrigin::PromiseNew { rejects, .. } => (ContestantKind::IndependentError, *rejects),
                VarOrigin::WithResolvers => (ContestantKind::IndependentError, false),
                VarOrigin::StreamReader | VarOrigin::InterruptibleSource | VarOrigin::OpaqueSource => {
                    (ContestantKind::OpaqueContestant, false)
                }
            };
        }
        let lower = var.to_ascii_lowercase();
        if lower.contains("timeout") || lower.contains("timer") || lower.contains("delay") {
            return (ContestantKind::ExternalTimeout, false);
        }
        if lower.contains("error") || lower.contains("reject") || lower.contains("abort") {
            return (ContestantKind::IndependentError, true);
        }
    }
    if let Some(recv) = &rc.receiver_name {
        if aborted_by_disconnect.contains(recv) {
            return (ContestantKind::DisconnectWake, rc.rejects);
        }
        if rc.rejects || rc.display.to_ascii_lowercase().contains("abort") || rc.display.to_ascii_lowercase().contains("error") {
            return (ContestantKind::IndependentError, true);
        }
    }
    (ContestantKind::OpaqueContestant, rc.rejects)
}

fn determine_producer_kind(
    facts: &ScopeFacts,
    pump: &FoundPumpLoop,
    any_trigger_calls_return: bool,
    any_trigger_calls_reader_cancel: bool,
    ctx: &ProgramWakeContext,
) -> (ProducerKind, Option<WakeSpan>) {
    // Direct `ReadableStreamDefaultReader` or inline interruptible source.
    if pump.pulls_from_reader
        || any_trigger_calls_reader_cancel
        || (facts.has_reader_evidence && !facts.has_async_gen_evidence)
        || pump
            .iter_var_names
            .iter()
            .any(|v| matches!(facts.var_origins.get(v), Some(VarOrigin::StreamReader | VarOrigin::InterruptibleSource)))
    {
        return (ProducerKind::Interruptible, None);
    }

    if facts.has_opaque_iterator || pump.iter_var_names.iter().any(|v| matches!(facts.var_origins.get(v), Some(VarOrigin::OpaqueSource))) {
        return (ProducerKind::Opaque, None);
    }

    // Linked workspace producer factory (e.g. `async-generator.ts`).
    if facts.calls_create_producer {
        if let Some(pf) = ctx.producer_factories.iter().find(|p| p.kind == ProducerKind::AsyncGeneratorFifo) {
            return (ProducerKind::AsyncGeneratorFifo, Some(pf.site.clone()));
        }
        if let Some(pf) = ctx.producer_factories.iter().find(|p| p.kind == ProducerKind::Interruptible) {
            return (ProducerKind::Interruptible, Some(pf.site.clone()));
        }
    }

    if facts.has_async_gen_evidence || any_trigger_calls_return {
        return (ProducerKind::AsyncGeneratorFifo, None);
    }

    (ProducerKind::Opaque, None)
}

// ---------------------------------------------------------------------------
// Horn-clause IR construction from extracted facts
// ---------------------------------------------------------------------------

fn build_horn_ir(
    producer_kind: ProducerKind,
    contestants: &[WakeContestant],
    triggers: &[WakeDisconnectTrigger],
    finally_release: &WakeFinallyRelease,
    checks_before_first_pull: bool,
) -> (Vec<WakeEventIr>, Vec<WakeClauseIr>) {
    let mut events = Vec::new();
    let mut clauses = Vec::new();
    let mut seen_events: BTreeSet<String> = BTreeSet::new();

    let mut add_event = |id: &str, label: &str, role: EventRole| {
        if seen_events.insert(id.to_owned()) {
            events.push(WakeEventIr { id: id.to_owned(), label: label.to_owned(), role });
        }
    };

    // External triggers
    let mut trigger_kinds: Vec<String> = triggers.iter().map(|t| t.kind.clone()).collect();
    trigger_kinds.sort();
    trigger_kinds.dedup();
    if trigger_kinds.is_empty() {
        trigger_kinds.push("cancel".to_owned());
    }
    for tk in &trigger_kinds {
        add_event(tk, &format!("client disconnect ({tk})"), EventRole::Trigger);
    }
    add_event("update", "producer emits next data event", EventRole::Trigger);
    add_event("disconnect", "disconnect handler runs", EventRole::Trigger);

    for tk in &trigger_kinds {
        clauses.push(WakeClauseIr {
            id: format!("trig-{tk}"),
            prerequisites: vec![tk.clone()],
            target: "disconnect".to_owned(),
            label: format!("{tk} invokes disconnect handler"),
        });
    }

    if triggers.iter().any(|t| t.calls_return_or_cancel) {
        add_event("iter_return_queued", "iterator.return() / producer.cancel() queued (FIFO)", EventRole::Queue);
        clauses.push(WakeClauseIr {
            id: "queue-return".to_owned(),
            prerequisites: vec!["disconnect".to_owned()],
            target: "iter_return_queued".to_owned(),
            label: "disconnect queues iterator.return() behind active pull".to_owned(),
        });
    }

    if triggers.iter().any(|t| t.wakes_drain_only) {
        add_event("drain_woken", "backpressure drain promise woken (does not wake pull race)", EventRole::Queue);
        clauses.push(WakeClauseIr {
            id: "wake-drain".to_owned(),
            prerequisites: vec!["disconnect".to_owned()],
            target: "drain_woken".to_owned(),
            label: "disconnect wakes emit backpressure drain".to_owned(),
        });
    }

    // Producer pull chain
    add_event("next_update", "upstream generator awaits next update or close", EventRole::Wait);
    clauses.push(WakeClauseIr {
        id: "update-wakes-gen".to_owned(),
        prerequisites: vec!["update".to_owned()],
        target: "next_update".to_owned(),
        label: "data update settles upstream await".to_owned(),
    });
    clauses.push(WakeClauseIr {
        id: "closed-wakes-gen".to_owned(),
        prerequisites: vec!["closed".to_owned()],
        target: "next_update".to_owned(),
        label: "onClose / close signal wakes idle upstream generator".to_owned(),
    });

    let pull_settled_event = match producer_kind {
        ProducerKind::AsyncGeneratorFifo => {
            add_event("inner_next", "inner async generator .next() settles", EventRole::Wait);
            add_event("wrapped_next", "wrapped producer .next() settles", EventRole::Wait);
            clauses.push(WakeClauseIr {
                id: "next-inner".to_owned(),
                prerequisites: vec!["next_update".to_owned()],
                target: "inner_next".to_owned(),
                label: "upstream await settles inner .next()".to_owned(),
            });
            clauses.push(WakeClauseIr {
                id: "next-wrapped".to_owned(),
                prerequisites: vec!["inner_next".to_owned()],
                target: "wrapped_next".to_owned(),
                label: "inner .next() settles wrapped .next()".to_owned(),
            });
            if triggers.iter().any(|t| t.calls_return_or_cancel) {
                add_event("return_settled", "queued .return() serviced after pending .next()", EventRole::Queue);
                clauses.push(WakeClauseIr {
                    id: "fifo-return".to_owned(),
                    prerequisites: vec!["wrapped_next".to_owned(), "iter_return_queued".to_owned()],
                    target: "return_settled".to_owned(),
                    label: "ECMAScript AsyncGenerator FIFO services return() after pending next()".to_owned(),
                });
            }
            "wrapped_next"
        }
        ProducerKind::Interruptible => {
            add_event("pull_settled", "interruptible reader pull settles", EventRole::Wait);
            clauses.push(WakeClauseIr {
                id: "interrupt-pull".to_owned(),
                prerequisites: vec!["disconnect".to_owned()],
                target: "pull_settled".to_owned(),
                label: "reader.cancel() directly interrupts pending read()".to_owned(),
            });
            clauses.push(WakeClauseIr {
                id: "update-pull".to_owned(),
                prerequisites: vec!["next_update".to_owned()],
                target: "pull_settled".to_owned(),
                label: "data update settles reader pull".to_owned(),
            });
            "pull_settled"
        }
        ProducerKind::Opaque => {
            add_event("pull_settled", "opaque iterator pull settles", EventRole::Wait);
            clauses.push(WakeClauseIr {
                id: "update-opaque-pull".to_owned(),
                prerequisites: vec!["next_update".to_owned()],
                target: "pull_settled".to_owned(),
                label: "data update settles iterator pull".to_owned(),
            });
            "pull_settled"
        }
    };

    // Race winner & loop exit
    add_event("race_winner", "Promise.race / pull await settles", EventRole::Race);
    clauses.push(WakeClauseIr {
        id: "pull-wins-race".to_owned(),
        prerequisites: vec![pull_settled_event.to_owned()],
        target: "race_winner".to_owned(),
        label: "iterator pull settles loop await".to_owned(),
    });

    if contestants.iter().any(|c| c.kind == ContestantKind::DisconnectWake) || triggers.iter().any(|t| t.resolves_race_contestant.is_some())
    {
        add_event("cancelled_promise", "cancellation promise settles on disconnect", EventRole::Race);
        clauses.push(WakeClauseIr {
            id: "disconnect-resolves-cancel".to_owned(),
            prerequisites: vec!["disconnect".to_owned()],
            target: "cancelled_promise".to_owned(),
            label: "disconnect settles raced cancellation promise".to_owned(),
        });
        clauses.push(WakeClauseIr {
            id: "cancel-wins-race".to_owned(),
            prerequisites: vec!["cancelled_promise".to_owned()],
            target: "race_winner".to_owned(),
            label: "cancellation promise wins Promise.race".to_owned(),
        });
    }

    if contestants.iter().any(|c| c.kind == ContestantKind::IndependentError) {
        add_event("response_abort", "independent response-wide abort/error fires", EventRole::Trigger);
        clauses.push(WakeClauseIr {
            id: "error-wins-race".to_owned(),
            prerequisites: vec!["response_abort".to_owned()],
            target: "race_winner".to_owned(),
            label: "independent rejecting error contestant wins Promise.race".to_owned(),
        });
    }

    if contestants.iter().any(|c| c.kind == ContestantKind::ExternalTimeout) {
        add_event("external_timeout", "unmanaged timer deadline expires", EventRole::Trigger);
        clauses.push(WakeClauseIr {
            id: "timeout-wins-race".to_owned(),
            prerequisites: vec!["external_timeout".to_owned()],
            target: "race_winner".to_owned(),
            label: "external timeout wins Promise.race".to_owned(),
        });
    }

    add_event("loop_exit", "pump loop exits", EventRole::Unwind);
    clauses.push(WakeClauseIr {
        id: "race-exits-loop".to_owned(),
        prerequisites: vec!["race_winner".to_owned()],
        target: "loop_exit".to_owned(),
        label: "settled pull or cancel winner exits pump loop".to_owned(),
    });

    if checks_before_first_pull {
        add_event("disconnect_before_pull", "already cancelled before first pull starts", EventRole::Trigger);
        clauses.push(WakeClauseIr {
            id: "pre-pull-exit".to_owned(),
            prerequisites: vec!["disconnect_before_pull".to_owned()],
            target: "loop_exit".to_owned(),
            label: "pre-pull cancellation guard skips loop without awaiting .next()".to_owned(),
        });
    }

    add_event("finally_block", "finally block runs", EventRole::Unwind);
    clauses.push(WakeClauseIr {
        id: "exit-to-finally".to_owned(),
        prerequisites: vec!["loop_exit".to_owned()],
        target: "finally_block".to_owned(),
        label: "loop unwinds into finally block".to_owned(),
    });

    add_event("release", &format!("{}() releases stream pending hold", finally_release.target_name), EventRole::Release);
    clauses.push(WakeClauseIr {
        id: "finally-releases-hold".to_owned(),
        prerequisites: vec!["finally_block".to_owned()],
        target: "release".to_owned(),
        label: format!("finally calls {}()", finally_release.target_name),
    });

    add_event("closed", "pending holds reach 0; onClose / close signal fires", EventRole::Closed);
    let mut closed_prereqs = vec!["release".to_owned()];
    for extra in &finally_release.extra_unreleased_holds {
        let hold_id = format!("hold_{extra}");
        add_event(&hold_id, &format!("sibling hold `{extra}` releases"), EventRole::Release);
        closed_prereqs.push(hold_id);
    }
    clauses.push(WakeClauseIr {
        id: "holds-zero-closed".to_owned(),
        prerequisites: closed_prereqs,
        target: "closed".to_owned(),
        label: "all pending holds released -> close fires".to_owned(),
    });

    (events, clauses)
}

// ---------------------------------------------------------------------------
// Small AST helpers
// ---------------------------------------------------------------------------

fn is_ident(expr: &Expression<'_>, name: &str) -> bool {
    matches!(expr.get_inner_expression(), Expression::Identifier(id) if id.name.as_str() == name)
}

fn is_member_call(call: &CallExpression<'_>, obj: &str, prop: &str) -> bool {
    matches!(
        call.callee.get_inner_expression(),
        Expression::StaticMemberExpression(m) if is_ident(&m.object, obj) && m.property.name.as_str() == prop
    )
}

fn is_string_arg(arg: &Argument<'_>, expected: &str) -> bool {
    arg.as_expression()
        .is_some_and(|e| matches!(e.get_inner_expression(), Expression::StringLiteral(s) if s.value.as_str() == Some(expected)))
}

fn expr_root_ident(expr: &Expression<'_>) -> Option<String> {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => Some(id.name.as_str().to_owned()),
        Expression::StaticMemberExpression(m) => expr_root_ident(&m.object),
        Expression::ComputedMemberExpression(m) => expr_root_ident(&m.object),
        Expression::CallExpression(c) => expr_root_ident(&c.callee),
        _ => None,
    }
}

fn param_ident_name(param: &oxc_ast::ast::FormalParameter<'_>) -> Option<String> {
    match &param.pattern {
        BindingPattern::BindingIdentifier(id) => Some(id.name.as_str().to_owned()),
        _ => None,
    }
}
