//! Semantic AST rewrite synthesis for S7:RepairAsync (+ N06 + N15).
//!
//! All Oxc AST / scope / semantic inspection and byte-span edit synthesis for async and promise
//! rules lives here, keeping `src/plan/` completely free of `oxc_*` / `tsrs_*`.

use super::{
    FileRewriteCx, RewriteCandidate, TextReplacement, fresh_ident, header_insert_offset, line_indent, line_start, newline,
    statement_deletion_bounds, valid_after_edits,
};
use crate::model::{FileId, RepoPath};
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentTarget, BindingPattern, CallExpression, Expression, FormalParameters,
    ImportDeclarationSpecifier, ImportOrExportKind, MethodDefinitionKind, ObjectMethodKind, Program as AstProgram, SimpleAssignmentTarget,
    Statement, TSType, TSTypeName, UnaryOperator, VariableDeclarationKind,
};
use oxc_semantic::{NodeId, Semantic, SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, Span};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// Enclosing function intent passed from `src/plan/async_fix.rs` (plain data only).
#[derive(Clone, Debug, Default)]
pub struct FloatingContext {
    pub is_async: bool,
    pub is_event_or_void_handler: bool,
    pub is_test: bool,
    pub is_component_or_hook: bool,
    pub is_constructor: bool,
    pub returns_explicit_void: bool,
    pub logs_errors: bool,
    pub can_upgrade_to_async: bool,
    /// Closed async caller call sites `(file, call_start, call_end)` to `await` if this function becomes `async`.
    pub async_caller_sites: Vec<(FileId, u32, u32)>,
}

/// Per-function metadata used for N06 transitive sync-ification.
#[derive(Clone, Debug)]
pub struct SyncifyTarget {
    pub closed: bool,
    pub is_public_api: bool,
}

/// One call site targeting a function being sync-ified.
#[derive(Clone, Debug)]
pub struct CallerSite {
    pub file: FileId,
    pub call_span: (u32, u32),
    pub caller_fn_span: (u32, u32),
    pub caller_closed: bool,
    pub caller_is_async: bool,
    pub caller_is_public_api: bool,
}

/// Summary-backed conflict info for `sequential-await` and `delayed-rejection`.
#[derive(Clone, Debug, Default)]
pub struct SequentialConflict {
    /// Call spans whose resolved summary writes outer state or mutates a shared argument.
    pub mutating_call_spans: BTreeSet<(u32, u32)>,
}

/// Summary-backed loop safety info for `await-in-loop`.
#[derive(Clone, Debug, Default)]
pub struct LoopSafetyInfo {
    pub has_outer_write_call: bool,
    pub has_io_call: bool,
}

/// One call site inside an async function proved by `Program.summaries` to mutate an argument or receiver.
#[derive(Clone, Debug)]
pub struct MutatingCallSite {
    pub call_span: (u32, u32),
    /// `(arg_index, mutated_field_paths)`; an empty path means the object itself is mutated.
    pub mutated_args: Vec<(usize, Vec<String>)>,
    pub mutates_this: bool,
}

/// Parse one source file and build Oxc `Semantic` WITH nodes enabled (required for `semantic.nodes()`).
fn with_nodes_semantic<R>(path: &RepoPath, text: &str, f: impl for<'a> FnOnce(&AstProgram<'a>, &Semantic<'a>) -> R) -> Option<R> {
    let allocator = Allocator::default();
    let parsed = crate::front::parse(&allocator, path, text);
    if !parsed.diagnostics.is_empty() {
        return None;
    }
    let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
    Some(f(&parsed.program, &semantic))
}

fn is_ts_file(path: &RepoPath) -> bool {
    matches!(path.as_str().rsplit_once('.').map(|(_, ext)| ext), Some("ts" | "tsx" | "mts" | "cts"))
}

fn catch_err_param(path: &RepoPath) -> &'static str {
    if is_ts_file(path) { "(err: unknown)" } else { "(err)" }
}

fn validate_single_file(cx: &FileRewriteCx, edits: &[TextReplacement]) -> bool {
    if edits.is_empty() || !edits.iter().all(|e| e.file == cx.file) {
        return false;
    }
    let raw: Vec<(u32, u32, &str)> = edits.iter().map(|e| (e.start, e.end, e.text.as_str())).collect();
    valid_after_edits(cx.path, cx.text, &raw)
}

fn validate_multi_file(files: &BTreeMap<FileId, (&RepoPath, &str)>, edits: &[TextReplacement]) -> bool {
    if edits.is_empty() {
        return false;
    }
    let mut by_file: BTreeMap<FileId, Vec<(u32, u32, &str)>> = BTreeMap::new();
    for e in edits {
        by_file.entry(e.file).or_default().push((e.start, e.end, e.text.as_str()));
    }
    by_file.into_iter().all(|(fid, raw)| {
        let Some(&(path, text)) = files.get(&fid) else {
            return false;
        };
        valid_after_edits(path, text, &raw)
    })
}

fn make_candidate(
    cx: &FileRewriteCx,
    strategy: &'static str,
    step: String,
    edits: Vec<TextReplacement>,
    text: Option<String>,
    cascading: bool,
) -> Option<RewriteCandidate> {
    validate_single_file(cx, &edits).then_some(RewriteCandidate { strategy, step, edits, text, cascading })
}

fn innermost_node(semantic: &Semantic, target: (u32, u32)) -> Option<NodeId> {
    let mut best: Option<(NodeId, u32, u32)> = None;
    for node in semantic.nodes().iter() {
        let sp = node.kind().span();
        if sp.start <= target.0 && target.1 <= sp.end {
            let len = sp.end.saturating_sub(sp.start);
            let replace = match best {
                None => true,
                Some((_, best_len, best_start)) => len < best_len || (len == best_len && sp.start >= best_start),
            };
            if replace {
                best = Some((node.id(), len, sp.start));
            }
        }
    }
    best.map(|(id, _, _)| id)
}

fn is_fn_kind(kind: &AstKind) -> bool {
    matches!(kind, AstKind::Function(_) | AstKind::ArrowFunctionExpression(_))
}

fn enclosing_fn_node(semantic: &Semantic, node: NodeId) -> Option<NodeId> {
    semantic.nodes().ancestor_ids(node).find(|&id| is_fn_kind(&semantic.nodes().kind(id)))
}

fn fn_is_async(semantic: &Semantic, fn_node: NodeId) -> bool {
    match semantic.nodes().kind(fn_node) {
        AstKind::Function(f) => f.r#async,
        AstKind::ArrowFunctionExpression(f) => f.r#async,
        _ => false,
    }
}

fn fn_is_generator(semantic: &Semantic, fn_node: NodeId) -> bool {
    matches!(semantic.nodes().kind(fn_node), AstKind::Function(f) if f.generator)
}

fn fn_cannot_be_async(semantic: &Semantic, fn_node: NodeId) -> bool {
    if fn_is_generator(semantic, fn_node) {
        return true;
    }
    match semantic.nodes().parent_kind(fn_node) {
        AstKind::MethodDefinition(m) => {
            matches!(m.kind, MethodDefinitionKind::Constructor | MethodDefinitionKind::Get | MethodDefinitionKind::Set)
        }
        AstKind::ObjectMethodProperty(m) => matches!(m.kind, ObjectMethodKind::Get | ObjectMethodKind::Set),
        _ => false,
    }
}

/// Byte offset where `async ` should be inserted to make `fn_node` async.
fn async_insert_offset(semantic: &Semantic, text: &str, fn_node: NodeId) -> Option<u32> {
    if fn_is_async(semantic, fn_node) || fn_cannot_be_async(semantic, fn_node) {
        return None;
    }
    let parent = semantic.nodes().parent_kind(fn_node);
    match parent {
        AstKind::MethodDefinition(m) => {
            let key_start = m.key.span().start as usize;
            let insert_at = computed_bracket_start(text, m.span.start as usize, key_start).unwrap_or(key_start);
            Some(insert_at as u32)
        }
        AstKind::ObjectMethodProperty(m) => {
            let key_start = m.key.span().start as usize;
            let insert_at = computed_bracket_start(text, m.span.start as usize, key_start).unwrap_or(key_start);
            Some(insert_at as u32)
        }
        _ => Some(semantic.nodes().kind(fn_node).span().start),
    }
}

fn computed_bracket_start(text: &str, outer_start: usize, key_start: usize) -> Option<usize> {
    let prefix = text.get(outer_start..key_start)?.trim_end();
    prefix.ends_with('[').then(|| outer_start + prefix.len() - 1)
}

/// Find the exact byte range of `async ` (including trailing horizontal spaces) on an `async` function.
fn async_keyword_range(semantic: &Semantic, text: &str, fn_node: NodeId) -> Option<(u32, u32)> {
    if !fn_is_async(semantic, fn_node) {
        return None;
    }
    let (search_start, search_end) = match semantic.nodes().parent_kind(fn_node) {
        AstKind::MethodDefinition(m) => (m.span.start as usize, m.key.span().start as usize),
        AstKind::ObjectMethodProperty(m) => (m.span.start as usize, m.key.span().start as usize),
        _ => {
            let sp = semantic.nodes().kind(fn_node).span();
            let params_start = match semantic.nodes().kind(fn_node) {
                AstKind::Function(f) => f.params.span.start as usize,
                AstKind::ArrowFunctionExpression(f) => f.params.span.start as usize,
                _ => sp.end as usize,
            };
            (sp.start as usize, params_start.min(text.len()))
        }
    };
    let slice = text.get(search_start..search_end)?;
    let bytes = slice.as_bytes();
    let is_id = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'$';
    let mut i = 0;
    while i < bytes.len() {
        if slice[i..].starts_with("//") {
            i += slice[i..].find('\n').map_or(bytes.len() - i, |n| n + 1);
            continue;
        }
        if slice[i..].starts_with("/*") {
            i += slice[i..].find("*/").map_or(bytes.len() - i, |n| n + 2);
            continue;
        }
        if slice[i..].starts_with("async") {
            let left_ok = i == 0 || !is_id(bytes[i - 1]);
            let after = i + 5;
            let right_ok = after < bytes.len() && !is_id(bytes[after]);
            if left_ok && right_ok {
                let mut end = after;
                while end < bytes.len() && matches!(bytes[end], b' ' | b'\t') {
                    end += 1;
                }
                return Some(((search_start + i) as u32, (search_start + end) as u32));
            }
        }
        i += 1;
    }
    None
}

/// If `fn_node` has an explicit `: Promise<T>` return type annotation, return `(promise_span, inner_type_text)`.
fn promise_return_unwrap<'a>(semantic: &'a Semantic<'a>, text: &'a str, fn_node: NodeId) -> Option<(Span, &'a str)> {
    let ret = match semantic.nodes().kind(fn_node) {
        AstKind::Function(f) => f.return_type.as_ref()?,
        AstKind::ArrowFunctionExpression(f) => f.return_type.as_ref()?,
        _ => return None,
    };
    let TSType::TSTypeReference(tr) = &ret.type_annotation else {
        return None;
    };
    let TSTypeName::IdentifierReference(id) = &tr.type_name else {
        return None;
    };
    if id.name != "Promise" {
        return None;
    }
    let args = tr.type_arguments.as_ref()?;
    if args.params.len() != 1 {
        return None;
    }
    let inner = args.params[0].span();
    Some((tr.span, inner.source_text(text)))
}

/// If `fn_node` has an explicit non-Promise return type annotation `: T`, return `(type_span, T)` to wrap in `Promise<T>`.
fn sync_return_wrap<'a>(semantic: &'a Semantic<'a>, text: &'a str, fn_node: NodeId) -> Option<(Span, &'a str)> {
    let ret = match semantic.nodes().kind(fn_node) {
        AstKind::Function(f) => f.return_type.as_ref()?,
        AstKind::ArrowFunctionExpression(f) => f.return_type.as_ref()?,
        _ => return None,
    };
    if let TSType::TSTypeReference(tr) = &ret.type_annotation
        && let TSTypeName::IdentifierReference(id) = &tr.type_name
        && id.name == "Promise"
    {
        return None;
    }
    let sp = ret.type_annotation.span();
    Some((sp, sp.source_text(text)))
}

/// Whether `expr` needs parentheses when placed as the argument to `await <expr>`.
fn needs_parens_for_await(expr: &Expression) -> bool {
    matches!(
        expr,
        Expression::SequenceExpression(_)
            | Expression::AssignmentExpression(_)
            | Expression::ConditionalExpression(_)
            | Expression::LogicalExpression(_)
            | Expression::BinaryExpression(_)
            | Expression::YieldExpression(_)
            | Expression::ArrowFunctionExpression(_)
    )
}

/// Whether `expr` needs parentheses when attaching `.catch(...)` directly after it.
fn needs_parens_for_member(expr: &Expression) -> bool {
    !matches!(
        expr,
        Expression::Identifier(_)
            | Expression::CallExpression(_)
            | Expression::StaticMemberExpression(_)
            | Expression::ComputedMemberExpression(_)
            | Expression::ChainExpression(_)
            | Expression::ParenthesizedExpression(_)
            | Expression::ThisExpression(_)
            | Expression::ArrayExpression(_)
    )
}

/// Whether stripping `await` from `(await inner)` can also safely drop the surrounding parens.
fn can_drop_parens_around_inner(inner: &Expression) -> bool {
    matches!(
        inner,
        Expression::Identifier(_)
            | Expression::CallExpression(_)
            | Expression::StaticMemberExpression(_)
            | Expression::ComputedMemberExpression(_)
            | Expression::ChainExpression(_)
            | Expression::ThisExpression(_)
            | Expression::NumericLiteral(_)
            | Expression::StringLiteral(_)
            | Expression::BooleanLiteral(_)
            | Expression::NullLiteral(_)
            | Expression::TemplateLiteral(_)
            | Expression::ArrayExpression(_)
            | Expression::NewExpression(_)
    )
}

/// Format `await <expr>` with minimal necessary parentheses.
fn format_await(text: &str, expr: &Expression) -> String {
    let raw = expr.span().source_text(text);
    if needs_parens_for_await(expr) { format!("await ({raw})") } else { format!("await {raw}") }
}

/// Format `void <expr>.catch((err: unknown) => { console.error(err) })`.
fn format_void_catch(path: &RepoPath, text: &str, expr: &Expression) -> String {
    let raw = expr.span().source_text(text);
    let is_ts = matches!(path.as_str().rsplit_once('.').map(|(_, ext)| ext), Some("ts" | "tsx" | "mts" | "cts"));
    let handler = if is_ts {
        "(err: unknown) => { console.error(err) }"
    } else {
        // In JS/MJS, avoid untyped `err => ...` which violates `unchecked-rejection-parameter`.
        "console.error"
    };
    if needs_parens_for_member(expr) { format!("void ({raw}).catch({handler})") } else { format!("void {raw}.catch({handler})") }
}

/// Compute replacement to strip `await ` from `await_node`, dropping outer parens when safe.
fn strip_await_replacement(file: FileId, semantic: &Semantic, text: &str, await_node: NodeId) -> Option<TextReplacement> {
    let AstKind::AwaitExpression(aw) = semantic.nodes().kind(await_node) else {
        return None;
    };
    let inner = &aw.argument;
    let inner_text = inner.span().source_text(text);
    let parent_id = semantic.nodes().parent_id(await_node);
    if let AstKind::ParenthesizedExpression(paren) = semantic.nodes().kind(parent_id)
        && can_drop_parens_around_inner(inner)
    {
        let grand = semantic.nodes().parent_kind(parent_id);
        let obj_in_stmt = matches!(inner, Expression::ObjectExpression(_)) && matches!(grand, AstKind::ExpressionStatement(_));
        if !obj_in_stmt {
            return Some(TextReplacement { file, start: paren.span.start, end: paren.span.end, text: inner_text.to_string() });
        }
    }
    let need_parens = match semantic.nodes().kind(parent_id) {
        AstKind::UnaryExpression(_) => needs_parens_for_await(inner),
        AstKind::StaticMemberExpression(m) if m.object.span() == aw.span => needs_parens_for_member(inner),
        AstKind::ComputedMemberExpression(m) if m.object.span() == aw.span => needs_parens_for_member(inner),
        AstKind::CallExpression(c) if c.callee.span() == aw.span => needs_parens_for_member(inner),
        _ => false,
    };
    let replacement = if need_parens { format!("({inner_text})") } else { inner_text.to_string() };
    Some(TextReplacement { file, start: aw.span.start, end: aw.span.end, text: replacement })
}

/// Collect all `AwaitExpression` `NodeId`s directly belonging to `fn_node` (excluding nested functions).
fn own_awaits(semantic: &Semantic, fn_node: NodeId) -> Vec<NodeId> {
    let fn_span = semantic.nodes().kind(fn_node).span();
    semantic
        .nodes()
        .iter()
        .filter(|n| {
            matches!(n.kind(), AstKind::AwaitExpression(_))
                && fn_span.contains_inclusive(n.kind().span())
                && enclosing_fn_node(semantic, n.id()) == Some(fn_node)
        })
        .map(|n| n.id())
        .collect()
}

/// Check if `stmt_span` is the final statement in `fn_node`'s body.
fn is_tail_statement(semantic: &Semantic, fn_node: NodeId, stmt_span: Span) -> bool {
    let stmts: Option<&[Statement]> = match semantic.nodes().kind(fn_node) {
        AstKind::Function(f) => f.body.as_ref().map(|b| b.statements.as_slice()),
        AstKind::ArrowFunctionExpression(f) => match &f.body {
            ArrowFunctionBody::FunctionBody(b) => Some(b.statements.as_slice()),
            _ => None,
        },
        _ => None,
    };
    stmts.and_then(|s| s.last()).is_some_and(|last| last.span() == stmt_span)
}

/// Check if `fn_node` is inside an event listener, timer, cleanup, or React effect call.
fn in_fire_and_forget_callback(semantic: &Semantic, fn_node: NodeId) -> bool {
    let Some(call_id) = semantic.nodes().ancestor_ids(fn_node).find(|&id| matches!(semantic.nodes().kind(id), AstKind::CallExpression(_)))
    else {
        return false;
    };
    let AstKind::CallExpression(call) = semantic.nodes().kind(call_id) else {
        return false;
    };
    let fn_span = semantic.nodes().kind(fn_node).span();
    let is_arg = call.arguments.iter().any(|a| a.span().contains_inclusive(fn_span));
    if !is_arg {
        return false;
    }
    let name = match call.callee.get_inner_expression() {
        Expression::Identifier(id) => Some(id.name.as_str()),
        Expression::StaticMemberExpression(m) => Some(m.property.name.as_str()),
        _ => None,
    };
    matches!(
        name,
        Some(
            "addEventListener"
                | "on"
                | "once"
                | "setTimeout"
                | "setInterval"
                | "queueMicrotask"
                | "requestAnimationFrame"
                | "useEffect"
                | "useLayoutEffect"
                | "onMounted"
                | "onUnmounted"
                | "subscribe"
        )
    )
}

/// True when `fn_node` is in a syntactic context where `async-without-await` is suppressed (object method, callback, etc.).
fn is_async_in_context(semantic: &Semantic, fn_node: NodeId) -> bool {
    let parent = match semantic.nodes().parent_kind(fn_node) {
        AstKind::ParenthesizedExpression(_) => semantic
            .nodes()
            .ancestor_ids(fn_node)
            .map(|id| semantic.nodes().kind(id))
            .find(|k| !matches!(k, AstKind::ParenthesizedExpression(_))),
        k => Some(k),
    };
    match parent {
        Some(AstKind::ObjectMethodProperty(_) | AstKind::ObjectProperty(_)) => true,
        Some(AstKind::MethodDefinition(_)) => semantic
            .nodes()
            .ancestor_ids(fn_node)
            .any(|id| matches!(semantic.nodes().kind(id), AstKind::Class(c) if !c.implements.is_empty())),
        Some(AstKind::CallExpression(call)) => {
            let sp = semantic.nodes().kind(fn_node).span();
            call.arguments.iter().any(|a| a.as_expression().is_some_and(|e| e.get_inner_expression().span() == sp))
        }
        Some(AstKind::NewExpression(call)) => {
            let sp = semantic.nodes().kind(fn_node).span();
            call.arguments.iter().any(|a| a.as_expression().is_some_and(|e| e.get_inner_expression().span() == sp))
        }
        _ => false,
    }
}

// ============================================================================
// 1. floating-promise (P1 — Multi-Variant Tournament)
// ============================================================================

pub fn fix_floating_promise(
    cx: &FileRewriteCx,
    span: (u32, u32),
    fctx: &FloatingContext,
    extra_files: &BTreeMap<FileId, (&RepoPath, &str)>,
) -> Vec<RewriteCandidate> {
    with_nodes_semantic(cx.path, cx.text, |_, semantic| {
        let mut out = Vec::new();
        let Some(node) = innermost_node(semantic, span) else {
            return out;
        };
        let stmt_id = std::iter::once(node)
            .chain(semantic.nodes().ancestor_ids(node))
            .find(|&id| matches!(semantic.nodes().kind(id), AstKind::ExpressionStatement(_)));
        let Some(stmt_id) = stmt_id else {
            return out;
        };
        let AstKind::ExpressionStatement(stmt) = semantic.nodes().kind(stmt_id) else {
            return out;
        };
        let expr = &stmt.expression;
        let expr_span = expr.span();
        let is_array = matches!(expr.get_inner_expression(), Expression::ArrayExpression(_));
        let await_text =
            if is_array { format!("await Promise.all({})", expr_span.source_text(cx.text)) } else { format_await(cx.text, expr) };
        let fn_node = enclosing_fn_node(semantic, stmt_id);
        let is_tail = fn_node.is_some_and(|f| is_tail_statement(semantic, f, stmt.span));
        let in_async = fn_node.is_some_and(|f| fn_is_async(semantic, f)) || fctx.is_async;
        let in_ff_cb = fn_node.is_some_and(|f| in_fire_and_forget_callback(semantic, f));
        let fire_and_forget_evidenced = fctx.is_event_or_void_handler || fctx.returns_explicit_void || fctx.logs_errors || in_ff_cb;

        if let Some(fn_node) = fn_node {
            if in_async {
                // Variant 1: `await <expr>` (or `await Promise.all(<array>)`)
                let edit = TextReplacement { file: cx.file, start: expr_span.start, end: expr_span.end, text: await_text.clone() };
                if let Some(c) = make_candidate(
                    cx,
                    "floating-promise-await",
                    format!("await the floating promise at {}:{}", cx.path, line_num(cx.text, expr_span.start)),
                    vec![edit],
                    None,
                    false,
                ) {
                    out.push(c);
                }

                // Variant 2: `return <expr>` when tail statement and function is not void/event/constructor
                if is_tail && !fctx.returns_explicit_void && !fctx.is_event_or_void_handler && !fctx.is_constructor && !is_array {
                    let ret_text = format!("return {}", expr_span.source_text(cx.text));
                    let edit = TextReplacement { file: cx.file, start: expr_span.start, end: expr_span.end, text: ret_text };
                    if let Some(c) = make_candidate(
                        cx,
                        "floating-promise-return",
                        format!("return the tail promise at {}:{}", cx.path, line_num(cx.text, expr_span.start)),
                        vec![edit],
                        None,
                        false,
                    ) {
                        out.push(c);
                    }
                }

                // Variant 3: explicit rejection handler ONLY when fire-and-forget intent is evidenced
                if fire_and_forget_evidenced && !is_array {
                    let catch_text = format_void_catch(cx.path, cx.text, expr);
                    let edit = TextReplacement { file: cx.file, start: expr_span.start, end: expr_span.end, text: catch_text };
                    if let Some(c) = make_candidate(
                        cx,
                        "floating-promise-catch",
                        format!(
                            "handle fire-and-forget rejection with `.catch(...)` at {}:{}",
                            cx.path,
                            line_num(cx.text, expr_span.start)
                        ),
                        vec![edit],
                        None,
                        false,
                    ) {
                        out.push(c);
                    }
                }
            } else {
                // Enclosing function is synchronous
                // Variant 1: `return <expr>` when tail statement and return can propagate
                if is_tail
                    && !fctx.returns_explicit_void
                    && !fctx.is_event_or_void_handler
                    && !fctx.is_constructor
                    && !fctx.is_component_or_hook
                    && !in_ff_cb
                    && !is_array
                {
                    let ret_text = format!("return {}", expr_span.source_text(cx.text));
                    let edit = TextReplacement { file: cx.file, start: expr_span.start, end: expr_span.end, text: ret_text };
                    if let Some(c) = make_candidate(
                        cx,
                        "floating-promise-return",
                        format!("return the promise from the enclosing function at {}:{}", cx.path, line_num(cx.text, expr_span.start)),
                        vec![edit],
                        None,
                        false,
                    ) {
                        out.push(c);
                    }
                }

                // Variant 2: Upgrade closed (or test) enclosing function to `async` + `await <expr>`
                let can_upgrade = (fctx.can_upgrade_to_async || fctx.is_test)
                    && !fctx.is_component_or_hook
                    && !fctx.is_constructor
                    && !fctx.is_event_or_void_handler
                    && !in_ff_cb;
                if can_upgrade && let Some(async_at) = async_insert_offset(semantic, cx.text, fn_node) {
                    let mut edits = vec![
                        TextReplacement { file: cx.file, start: async_at, end: async_at, text: "async ".to_string() },
                        TextReplacement { file: cx.file, start: expr_span.start, end: expr_span.end, text: await_text.clone() },
                    ];
                    if let Some((ret_sp, ret_ty)) = sync_return_wrap(semantic, cx.text, fn_node) {
                        edits.push(TextReplacement {
                            file: cx.file,
                            start: ret_sp.start,
                            end: ret_sp.end,
                            text: format!("Promise<{ret_ty}>"),
                        });
                    }
                    // Also await unawaited closed async callers so upgrading doesn't create a new floating-promise.
                    let mut all_files = extra_files.clone();
                    all_files.insert(cx.file, (cx.path, cx.text));
                    for &(cfile, cstart, cend) in &fctx.async_caller_sites {
                        let Some(&(cpath, ctext)) = all_files.get(&cfile) else { continue };
                        if let Some(Some(caller_edit)) = with_nodes_semantic(cpath, ctext, |_, csem| {
                            let cnode = innermost_node(csem, (cstart, cend))?;
                            let parent = csem.nodes().parent_kind(cnode);
                            if matches!(parent, AstKind::AwaitExpression(_) | AstKind::ReturnStatement(_)) {
                                return None;
                            }
                            let cspan = csem.nodes().kind(cnode).span();
                            Some(TextReplacement { file: cfile, start: cspan.start, end: cspan.start, text: "await ".to_string() })
                        }) {
                            edits.push(caller_edit);
                        }
                    }
                    if validate_multi_file(&all_files, &edits) {
                        out.push(RewriteCandidate {
                            strategy: "floating-promise-upgrade-async",
                            step: format!(
                                "make the enclosing function `async` and await the promise at {}:{}",
                                cx.path,
                                line_num(cx.text, expr_span.start)
                            ),
                            edits,
                            text: None,
                            cascading: false,
                        });
                    }
                }

                // Variant 3: explicit rejection handler `void <expr>.catch(...)`
                if !is_array {
                    let catch_text = format_void_catch(cx.path, cx.text, expr);
                    let edit = TextReplacement { file: cx.file, start: expr_span.start, end: expr_span.end, text: catch_text };
                    if let Some(c) = make_candidate(
                        cx,
                        "floating-promise-catch",
                        format!("attach `.catch(...)` to handle rejections at {}:{}", cx.path, line_num(cx.text, expr_span.start)),
                        vec![edit],
                        None,
                        false,
                    ) {
                        out.push(c);
                    }
                }
            }
        } else if !is_array {
            // Top-level module statement: attach explicit rejection handler
            let catch_text = format_void_catch(cx.path, cx.text, expr);
            let edit = TextReplacement { file: cx.file, start: expr_span.start, end: expr_span.end, text: catch_text };
            if let Some(c) = make_candidate(
                cx,
                "floating-promise-catch",
                format!("attach `.catch(...)` to top-level promise at {}:{}", cx.path, line_num(cx.text, expr_span.start)),
                vec![edit],
                None,
                false,
            ) {
                out.push(c);
            }
        }
        out
    })
    .unwrap_or_default()
}

// ============================================================================
// 2. async-without-await (P3) + N06: transitive-sync-cascade
// ============================================================================

/// Check whether `fn_node` directly returns a Promise expression (via `oracle_types` or obvious `Promise.*` / `new Promise`).
fn function_returns_promise_directly(cx: &FileRewriteCx, semantic: &Semantic, fn_node: NodeId) -> bool {
    let fn_span = semantic.nodes().kind(fn_node).span();
    let is_promise_expr = |e: &Expression| -> bool {
        let inner = e.get_inner_expression();
        let sp = inner.span();
        if let Some(ot) = cx.facts.oracle_types.get(&(sp.start, sp.end))
            && ot.declared.is_some_and(|(tag, _)| tag == crate::model::TyTag::Promise)
        {
            return true;
        }
        match inner {
            Expression::NewExpression(n) => matches!(n.callee.get_inner_expression(), Expression::Identifier(id) if id.name == "Promise"),
            Expression::CallExpression(c) => match c.callee.get_inner_expression() {
                Expression::StaticMemberExpression(m) => {
                    matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name == "Promise")
                        || matches!(m.property.name.as_str(), "then" | "catch" | "finally")
                }
                _ => false,
            },
            _ => false,
        }
    };
    if let AstKind::ArrowFunctionExpression(arrow) = semantic.nodes().kind(fn_node)
        && let Some(expr) = arrow.body.as_expression()
    {
        return is_promise_expr(expr);
    }
    semantic.nodes().iter().any(|n| {
        if let AstKind::ReturnStatement(ret) = n.kind()
            && fn_span.contains_inclusive(ret.span)
            && enclosing_fn_node(semantic, n.id()) == Some(fn_node)
        {
            return ret.argument.as_ref().is_some_and(is_promise_expr);
        }
        false
    })
}

/// Check if a call at `call_span` is immediately chained with `.then`, `.catch`, or `.finally`.
fn call_chains_promise_method(semantic: &Semantic, call_span: (u32, u32)) -> bool {
    let Some(node) = innermost_node(semantic, call_span) else {
        return false;
    };
    let mut anc = semantic
        .nodes()
        .ancestor_ids(node)
        .filter(|&id| !matches!(semantic.nodes().kind(id), AstKind::ParenthesizedExpression(_) | AstKind::ChainExpression(_)));
    if let Some(parent_id) = anc.next()
        && let AstKind::StaticMemberExpression(m) = semantic.nodes().kind(parent_id)
        && matches!(m.property.name.as_str(), "then" | "catch" | "finally")
    {
        return true;
    }
    false
}

/// Find the enclosing `AwaitExpression` directly wrapping `call_span`, if any.
fn call_enclosing_await(semantic: &Semantic, call_span: (u32, u32)) -> Option<NodeId> {
    let node = innermost_node(semantic, call_span)?;
    let call_node = std::iter::once(node)
        .chain(semantic.nodes().ancestor_ids(node))
        .find(|&id| matches!(semantic.nodes().kind(id), AstKind::CallExpression(_)))?;
    for id in semantic.nodes().ancestor_ids(call_node) {
        match semantic.nodes().kind(id) {
            AstKind::ParenthesizedExpression(_) | AstKind::ChainExpression(_) => continue,
            AstKind::AwaitExpression(_) => return Some(id),
            _ => return None,
        }
    }
    None
}

fn find_fn_by_span(semantic: &Semantic, fn_span: (u32, u32)) -> Option<NodeId> {
    semantic
        .nodes()
        .iter()
        .find(|n| is_fn_kind(&n.kind()) && n.kind().span().start == fn_span.0 && n.kind().span().end == fn_span.1)
        .map(|n| n.id())
        .or_else(|| {
            // Fallback: find closest containing function whose span matches closely
            semantic
                .nodes()
                .iter()
                .filter(|n| is_fn_kind(&n.kind()) && n.kind().span().start <= fn_span.0 && fn_span.1 <= n.kind().span().end)
                .min_by_key(|n| n.kind().span().end.saturating_sub(n.kind().span().start))
                .map(|n| n.id())
        })
}

fn lookup_target_key(targets: &BTreeMap<(FileId, u32, u32), SyncifyTarget>, file: FileId, span: (u32, u32)) -> Option<(FileId, u32, u32)> {
    let exact = (file, span.0, span.1);
    if targets.contains_key(&exact) {
        return Some(exact);
    }
    targets
        .keys()
        .copied()
        .filter(|&(f, s, e)| f == file && ((s <= span.0 && span.1 <= e) || (span.0 <= s && e <= span.1)))
        .min_by_key(|&(_, s, e)| s.abs_diff(span.0) + e.abs_diff(span.1))
}

/// Function identity key `(file, span_start, span_end)` used across sync-ification cascades.
pub type FnKey = (FileId, u32, u32);

/// Already-stripped `await` spans per function key during cascading rewrites.
pub type StrippedAwaits = BTreeMap<FnKey, BTreeSet<(u32, u32)>>;

/// Synthesize `async-without-await` + N06 transitive sync-ification cascade across closed callers.
pub fn fix_async_without_await_cascade(
    root_key: FnKey,
    files: &BTreeMap<FileId, FileRewriteCx>,
    targets: &BTreeMap<FnKey, SyncifyTarget>,
    callers_of: &BTreeMap<FnKey, Vec<CallerSite>>,
    extra_stripped_awaits: &StrippedAwaits,
    initial_edits: Vec<TextReplacement>,
) -> Vec<RewriteCandidate> {
    let Some(root_key) = lookup_target_key(targets, root_key.0, (root_key.1, root_key.2)) else {
        return Vec::new();
    };
    let Some(root_target) = targets.get(&root_key) else {
        return Vec::new();
    };
    if root_target.is_public_api {
        return Vec::new();
    }
    let Some(root_cx) = files.get(&root_key.0) else {
        return Vec::new();
    };

    // First check if root returns a Promise directly (then stripping `async` keeps return type `Promise<T>` and needs no caller cascade).
    let root_returns_promise = with_nodes_semantic(root_cx.path, root_cx.text, |_, sem| {
        let fnode = find_fn_by_span(sem, (root_key.1, root_key.2))?;
        Some(function_returns_promise_directly(root_cx, sem, fnode))
    })
    .flatten()
    .unwrap_or(false);

    if root_returns_promise {
        let edits = with_nodes_semantic(root_cx.path, root_cx.text, |_, sem| {
            let fnode = find_fn_by_span(sem, (root_key.1, root_key.2))?;
            let (s, e) = async_keyword_range(sem, root_cx.text, fnode)?;
            Some(vec![TextReplacement { file: root_key.0, start: s, end: e, text: String::new() }])
        })
        .flatten()
        .unwrap_or_default();
        if let Some(c) = make_candidate(
            root_cx,
            "async-without-await-strip-forwarding",
            format!("remove redundant `async` on promise-returning function at {}:{}", root_cx.path, line_num(root_cx.text, root_key.1)),
            edits,
            None,
            true,
        ) {
            return vec![c];
        }
        return Vec::new();
    }

    // BFS fixed-point cascade: sync-ify `root_key`, strip `await` at callers, and transitively sync-ify
    // closed callers whose last `await` was stripped.
    let mut syncified: BTreeSet<(FileId, u32, u32)> = BTreeSet::new();
    let mut queue: VecDeque<(FileId, u32, u32)> = VecDeque::new();
    let mut stripped_awaits: BTreeMap<(FileId, u32, u32), BTreeSet<(u32, u32)>> = extra_stripped_awaits.clone();
    let mut edits: Vec<TextReplacement> = Vec::new();
    let mut seen_edit_spans: BTreeSet<(FileId, u32, u32)> = BTreeSet::new();
    for e in initial_edits {
        if seen_edit_spans.insert((e.file, e.start, e.end)) {
            edits.push(e);
        }
    }

    queue.push_back(root_key);

    while let Some(cur) = queue.pop_front() {
        if !syncified.insert(cur) {
            continue;
        }
        let Some(cur_cx) = files.get(&cur.0) else {
            return Vec::new();
        };
        let cur_callers = callers_of.get(&cur).map_or(&[][..], Vec::as_slice);

        // Verify no caller chains `.then`/`.catch`/`.finally` on this function's return value.
        for site in cur_callers {
            let Some(site_cx) = files.get(&site.file) else {
                return Vec::new();
            };
            let chained =
                with_nodes_semantic(site_cx.path, site_cx.text, |_, sem| call_chains_promise_method(sem, site.call_span)).unwrap_or(false);
            if chained {
                return Vec::new();
            }
        }

        // Strip `async ` and unwrap `: Promise<T>` -> `: T` on `cur`.
        let fn_edits = with_nodes_semantic(cur_cx.path, cur_cx.text, |_, sem| {
            let fnode = find_fn_by_span(sem, (cur.1, cur.2))?;
            let (as_s, as_e) = async_keyword_range(sem, cur_cx.text, fnode)?;
            let mut local = vec![TextReplacement { file: cur.0, start: as_s, end: as_e, text: String::new() }];
            if let Some((ret_sp, inner_ty)) = promise_return_unwrap(sem, cur_cx.text, fnode) {
                local.push(TextReplacement { file: cur.0, start: ret_sp.start, end: ret_sp.end, text: inner_ty.to_string() });
            }
            Some(local)
        })
        .flatten();
        let Some(fn_edits) = fn_edits else {
            return Vec::new();
        };
        for e in fn_edits {
            if seen_edit_spans.insert((e.file, e.start, e.end)) {
                edits.push(e);
            }
        }

        // Strip `await ` at every caller awaiting `cur`, and check if any closed caller now has 0 awaits left.
        let mut affected_callers: BTreeSet<(FileId, u32, u32, bool, bool)> = BTreeSet::new();
        for site in cur_callers {
            let Some(site_cx) = files.get(&site.file) else {
                continue;
            };
            let stripped = with_nodes_semantic(site_cx.path, site_cx.text, |_, sem| {
                let aw_id = call_enclosing_await(sem, site.call_span)?;
                let aw_sp = sem.nodes().kind(aw_id).span();
                let rep = strip_await_replacement(site.file, sem, site_cx.text, aw_id)?;
                Some(((aw_sp.start, aw_sp.end), rep))
            })
            .flatten();
            if let Some((aw_span, rep)) = stripped {
                if seen_edit_spans.insert((rep.file, rep.start, rep.end)) {
                    edits.push(rep);
                }
                let caller_key = (site.file, site.caller_fn_span.0, site.caller_fn_span.1);
                stripped_awaits.entry(caller_key).or_default().insert(aw_span);
                if site.caller_is_async {
                    affected_callers.insert((
                        site.file,
                        site.caller_fn_span.0,
                        site.caller_fn_span.1,
                        site.caller_closed,
                        site.caller_is_public_api,
                    ));
                }
            }
        }

        // Transitively cascade to any caller whose remaining awaits dropped to 0.
        for (cfile, cstart, cend, cclosed, cpublic) in affected_callers {
            let ckey = (cfile, cstart, cend);
            if syncified.contains(&ckey) {
                continue;
            }
            let Some(ccx) = files.get(&cfile) else { continue };
            let stripped_set = stripped_awaits.get(&ckey);
            let status = with_nodes_semantic(ccx.path, ccx.text, |_, sem| {
                let fnode = find_fn_by_span(sem, (cstart, cend))?;
                let awaits = own_awaits(sem, fnode);
                let remaining = awaits
                    .iter()
                    .filter(|&&id| {
                        let sp = sem.nodes().kind(id).span();
                        stripped_set.is_none_or(|s| !s.contains(&(sp.start, sp.end)))
                    })
                    .count();
                let in_ctx = is_async_in_context(sem, fnode);
                let returns_prom = function_returns_promise_directly(ccx, sem, fnode);
                Some((remaining, in_ctx, returns_prom))
            })
            .flatten();
            let Some((remaining, in_ctx, returns_prom)) = status else {
                continue;
            };
            if remaining == 0 && !returns_prom {
                if cclosed && !cpublic {
                    queue.push_back(ckey);
                } else if !in_ctx {
                    // An open caller would trigger a new `async-without-await` regression if we sync-ify `cur`.
                    return Vec::new();
                }
            }
        }
    }

    let file_views: BTreeMap<FileId, (&RepoPath, &str)> = files.iter().map(|(&id, c)| (id, (c.path, c.text))).collect();
    if !validate_multi_file(&file_views, &edits) {
        return Vec::new();
    }
    let cascaded = syncified.len();
    let step = if cascaded > 1 {
        format!(
            "remove redundant `async` at {}:{} and transitively sync-ify {} functions across callers",
            root_cx.path,
            line_num(root_cx.text, root_key.1),
            cascaded
        )
    } else {
        format!("remove redundant `async` at {}:{}", root_cx.path, line_num(root_cx.text, root_key.1))
    };
    vec![RewriteCandidate {
        strategy: if cascaded > 1 { "transitive-sync-cascade" } else { "async-without-await-strip" },
        step,
        edits,
        text: None,
        cascading: true,
    }]
}

// ============================================================================
// 3. misused-promise (P1) & 4. dropped-callback-promise (P2)
// ============================================================================

/// Wrap a promise-returning callback expression into a void-returning error-handled callback.
fn wrap_void_callback(
    cx: &FileRewriteCx,
    semantic: &Semantic,
    arg_expr: &Expression,
    callee_param_count: Option<usize>,
) -> Option<TextReplacement> {
    let expr = arg_expr.get_inner_expression();
    let sp = expr.span();
    let err = catch_err_param(cx.path);

    match expr {
        Expression::ArrowFunctionExpression(arrow) => {
            let params_text = arrow.params.span.source_text(cx.text);
            let body_inner = match &arrow.body {
                ArrowFunctionBody::FunctionBody(b) => {
                    // Single statement `await x;` or `return await x;` or `return x;`
                    if arrow.r#async {
                        if let Some(single) = single_awaited_or_returned_expr(&b.statements) {
                            let wrapped = format_void_catch(cx.path, cx.text, single);
                            return Some(TextReplacement {
                                file: cx.file,
                                start: sp.start,
                                end: sp.end,
                                text: format!("{params_text} => {{ {wrapped} }}"),
                            });
                        }
                        if own_awaits(semantic, arrow.node_id.get()).is_empty()
                            && !function_returns_promise_directly(cx, semantic, arrow.node_id.get())
                        {
                            // Async arrow with no await and no promise return: just drop `async`
                            let (as_s, as_e) = async_keyword_range(semantic, cx.text, arrow.node_id.get())?;
                            return Some(TextReplacement { file: cx.file, start: as_s, end: as_e, text: String::new() });
                        }
                        let body_src = b.span.source_text(cx.text);
                        format!("{params_text} => {{ void (async () => {body_src})().catch({err} => {{ console.error(err) }}) }}")
                    } else if let [Statement::ReturnStatement(r)] = b.statements.as_slice()
                        && let Some(arg) = &r.argument
                    {
                        let wrapped = format_void_catch(cx.path, cx.text, arg);
                        format!("{params_text} => {{ {wrapped} }}")
                    } else {
                        return None;
                    }
                }
                other => {
                    let e = other.as_expression()?;
                    let target = match e.get_inner_expression() {
                        Expression::AwaitExpression(aw) => &aw.argument,
                        other => other,
                    };
                    let wrapped = format_void_catch(cx.path, cx.text, target);
                    format!("{params_text} => {{ {wrapped} }}")
                }
            };
            Some(TextReplacement { file: cx.file, start: sp.start, end: sp.end, text: body_inner })
        }
        Expression::FunctionExpression(func) => {
            let params_text = func.params.span.source_text(cx.text);
            let body = func.body.as_ref()?;
            let replaced = if func.r#async {
                if let Some(single) = single_awaited_or_returned_expr(&body.statements) {
                    let wrapped = format_void_catch(cx.path, cx.text, single);
                    format!("{params_text} => {{ {wrapped} }}")
                } else {
                    let body_src = body.span.source_text(cx.text);
                    format!("{params_text} => {{ void (async () => {body_src})().catch({err} => {{ console.error(err) }}) }}")
                }
            } else if let [Statement::ReturnStatement(r)] = body.statements.as_slice()
                && let Some(arg) = &r.argument
            {
                let wrapped = format_void_catch(cx.path, cx.text, arg);
                format!("{params_text} => {{ {wrapped} }}")
            } else {
                return None;
            };
            Some(TextReplacement { file: cx.file, start: sp.start, end: sp.end, text: replaced })
        }
        Expression::Identifier(id) => {
            let fn_name = id.name.as_str();
            let count = callee_param_count.unwrap_or(0);
            let replaced = if count == 0 {
                format!("() => {{ void {fn_name}().catch({err} => {{ console.error(err) }}) }}")
            } else {
                let names: Vec<String> = (0..count).map(|i| format!("arg{i}")).collect();
                let list = names.join(", ");
                format!("({list}) => {{ void {fn_name}({list}).catch({err} => {{ console.error(err) }}) }}")
            };
            Some(TextReplacement { file: cx.file, start: sp.start, end: sp.end, text: replaced })
        }
        Expression::StaticMemberExpression(_) | Expression::ComputedMemberExpression(_) => {
            let raw = sp.source_text(cx.text);
            let count = callee_param_count.unwrap_or(0);
            let replaced = if count == 0 {
                format!("() => {{ void {raw}().catch({err} => {{ console.error(err) }}) }}")
            } else {
                let names: Vec<String> = (0..count).map(|i| format!("arg{i}")).collect();
                let list = names.join(", ");
                format!("({list}) => {{ void {raw}({list}).catch({err} => {{ console.error(err) }}) }}")
            };
            Some(TextReplacement { file: cx.file, start: sp.start, end: sp.end, text: replaced })
        }
        _ => None,
    }
}

fn single_awaited_or_returned_expr<'a>(stmts: &'a [Statement<'a>]) -> Option<&'a Expression<'a>> {
    match stmts {
        [Statement::ExpressionStatement(s)] => match s.expression.get_inner_expression() {
            Expression::AwaitExpression(aw) => Some(&aw.argument),
            _ => None,
        },
        [Statement::ReturnStatement(r)] => r.argument.as_ref().map(|arg| match arg.get_inner_expression() {
            Expression::AwaitExpression(aw) => &aw.argument,
            other => other,
        }),
        _ => None,
    }
}

/// Convert `arr.forEach(async (x) => { body })` in statement position inside an `async` function.
fn foreach_async_rewrites(cx: &FileRewriteCx, semantic: &Semantic, call: &CallExpression, call_node: NodeId) -> Vec<RewriteCandidate> {
    let mut out = Vec::new();
    let Expression::StaticMemberExpression(member) = call.callee.get_inner_expression() else {
        return out;
    };
    if member.property.name != "forEach" || call.arguments.len() != 1 {
        return out;
    }
    let Some(fn_node) = enclosing_fn_node(semantic, call_node) else {
        return out;
    };
    if !fn_is_async(semantic, fn_node) {
        return out;
    }
    let parent_id = semantic.nodes().parent_id(call_node);
    let AstKind::ExpressionStatement(stmt) = semantic.nodes().kind(parent_id) else {
        return out;
    };
    let Some(cb_expr) = call.arguments[0].as_expression().map(Expression::get_inner_expression) else {
        return out;
    };
    let arr_text = member.object.span().source_text(cx.text);
    let cb_text = cb_expr.span().source_text(cx.text);

    // Variant A: `await Promise.all(arr.map(cb))`
    let promise_all = format!("await Promise.all({arr_text}.map({cb_text}))");
    if let Some(c) = make_candidate(
        cx,
        "misused-promise-foreach-promise-all",
        format!("replace `forEach(async ...)` with `await Promise.all(...map(...))` at {}:{}", cx.path, line_num(cx.text, call.span.start)),
        vec![TextReplacement { file: cx.file, start: call.span.start, end: call.span.end, text: promise_all }],
        None,
        false,
    ) {
        out.push(c);
    }

    // Variant B: `for (const x of arr) { body }` (when 1 parameter and no return-with-value)
    if let Expression::ArrowFunctionExpression(arrow) = cb_expr
        && arrow.r#async
        && arrow.params.items.len() == 1
        && arrow.params.rest.is_none()
    {
        let param_src = arrow.params.items[0].pattern.span().source_text(cx.text);
        let for_of = match &arrow.body {
            ArrowFunctionBody::FunctionBody(b) => {
                let has_val_return = semantic.nodes().iter().any(|n| {
                    matches!(n.kind(), AstKind::ReturnStatement(r) if r.argument.is_some()
                        && b.span.contains_inclusive(r.span)
                        && enclosing_fn_node(semantic, n.id()) == Some(arrow.node_id.get()))
                });
                if has_val_return {
                    String::new()
                } else {
                    let body_src = b.span.source_text(cx.text);
                    format!("for (const {param_src} of {arr_text}) {body_src}")
                }
            }
            other => {
                if let Some(e) = other.as_expression() {
                    let stmt_body = e.span().source_text(cx.text);
                    format!(
                        "for (const {param_src} of {arr_text}) {{\n{}  {stmt_body};\n{}}}",
                        line_indent(cx.text, stmt.span.start as usize),
                        line_indent(cx.text, stmt.span.start as usize)
                    )
                } else {
                    String::new()
                }
            }
        };
        if !for_of.is_empty()
            && let Some(c) = make_candidate(
                cx,
                "misused-promise-foreach-for-of",
                format!("convert `forEach(async ...)` into `for..of` loop at {}:{}", cx.path, line_num(cx.text, call.span.start)),
                vec![TextReplacement { file: cx.file, start: stmt.span.start, end: stmt.span.end, text: for_of }],
                None,
                false,
            )
        {
            out.push(c);
        }
    }
    out
}

pub fn fix_misused_promise(
    cx: &FileRewriteCx,
    span: (u32, u32),
    fctx: &FloatingContext,
    extra_files: &BTreeMap<FileId, (&RepoPath, &str)>,
    callee_param_counts: &BTreeMap<(u32, u32), usize>,
) -> Vec<RewriteCandidate> {
    with_nodes_semantic(cx.path, cx.text, |_, semantic| {
        let mut out = Vec::new();
        let Some(node) = innermost_node(semantic, span) else {
            return out;
        };

        // Case 1: Void-expecting callback (passed as call arg or JSX event prop like `onClick={async () => ...}`)
        // Check if finding is on a callback argument of a CallExpression (including `forEach`)
        if let Some((call_id, call, arg_idx)) = find_enclosing_call_arg(semantic, node, span) {
            out.extend(foreach_async_rewrites(cx, semantic, call, call_id));
            if let Some(arg_expr) = call.arguments[arg_idx].as_expression() {
                let sp = arg_expr.get_inner_expression().span();
                let pcount = callee_param_counts.get(&(sp.start, sp.end)).copied();
                if let Some(rep) = wrap_void_callback(cx, semantic, arg_expr, pcount)
                    && let Some(c) = make_candidate(
                        cx,
                        "misused-promise-void-callback",
                        format!("wrap async callback in void error handler at {}:{}", cx.path, line_num(cx.text, sp.start)),
                        vec![rep],
                        None,
                        false,
                    )
                {
                    out.push(c);
                }
            }
            if !out.is_empty() {
                return out;
            }
        }

        // Check JSX attribute `onClick={async () => ...}` or `onClick={handleClick}`
        if let Some(jsx_expr) = find_enclosing_jsx_callback(semantic, node) {
            let sp = jsx_expr.get_inner_expression().span();
            let pcount = callee_param_counts.get(&(sp.start, sp.end)).copied();
            if let Some(rep) = wrap_void_callback(cx, semantic, jsx_expr, pcount)
                && let Some(c) = make_candidate(
                    cx,
                    "misused-promise-jsx-handler",
                    format!("wrap async JSX handler in void error handler at {}:{}", cx.path, line_num(cx.text, sp.start)),
                    vec![rep],
                    None,
                    false,
                )
            {
                out.push(c);
                return out;
            }
        }

        // Case 2: Promise in boolean condition (`if (p)`, `p ? a : b`, `!p`, `p && x`, `while (p)`)
        let cond_expr = find_condition_expr_at(semantic, node, span);
        if let Some(expr) = cond_expr {
            let expr_span = expr.span();
            let await_text = format_await(cx.text, expr);
            let fn_node = enclosing_fn_node(semantic, node);
            let in_async = fn_node.is_some_and(|f| fn_is_async(semantic, f)) || fctx.is_async;
            if in_async {
                let edit = TextReplacement { file: cx.file, start: expr_span.start, end: expr_span.end, text: await_text };
                if let Some(c) = make_candidate(
                    cx,
                    "misused-promise-await-condition",
                    format!("await the promise before testing its truthiness at {}:{}", cx.path, line_num(cx.text, expr_span.start)),
                    vec![edit],
                    None,
                    false,
                ) {
                    out.push(c);
                }
            } else if let Some(fn_node) = fn_node
                && (fctx.can_upgrade_to_async || fctx.is_test)
                && !fctx.is_component_or_hook
                && !fctx.is_constructor
                && let Some(async_at) = async_insert_offset(semantic, cx.text, fn_node)
            {
                let mut edits = vec![
                    TextReplacement { file: cx.file, start: async_at, end: async_at, text: "async ".to_string() },
                    TextReplacement { file: cx.file, start: expr_span.start, end: expr_span.end, text: await_text },
                ];
                if let Some((ret_sp, ret_ty)) = sync_return_wrap(semantic, cx.text, fn_node) {
                    edits.push(TextReplacement { file: cx.file, start: ret_sp.start, end: ret_sp.end, text: format!("Promise<{ret_ty}>") });
                }
                let mut all_files = extra_files.clone();
                all_files.insert(cx.file, (cx.path, cx.text));
                if validate_multi_file(&all_files, &edits) {
                    out.push(RewriteCandidate {
                        strategy: "misused-promise-upgrade-async",
                        step: format!(
                            "make enclosing function `async` and await promise in condition at {}:{}",
                            cx.path,
                            line_num(cx.text, expr_span.start)
                        ),
                        edits,
                        text: None,
                        cascading: false,
                    });
                }
            }
        }
        out
    })
    .unwrap_or_default()
}

fn find_enclosing_call_arg<'a>(
    semantic: &'a Semantic<'a>,
    node: NodeId,
    span: (u32, u32),
) -> Option<(NodeId, &'a CallExpression<'a>, usize)> {
    for id in std::iter::once(node).chain(semantic.nodes().ancestor_ids(node)) {
        if let AstKind::CallExpression(call) = semantic.nodes().kind(id) {
            for (idx, arg) in call.arguments.iter().enumerate() {
                let Some(e) = arg.as_expression() else { continue };
                let inner = e.get_inner_expression();
                let sp = inner.span();
                if sp.start <= span.0 && span.1 <= sp.end {
                    let is_cb = matches!(
                        inner,
                        Expression::ArrowFunctionExpression(_)
                            | Expression::FunctionExpression(_)
                            | Expression::Identifier(_)
                            | Expression::StaticMemberExpression(_)
                            | Expression::ComputedMemberExpression(_)
                    );
                    if is_cb && !is_boolean_context(semantic, node, id) {
                        return Some((id, call, idx));
                    }
                }
            }
        }
    }
    None
}

fn is_boolean_context(semantic: &Semantic, node: NodeId, stop_at: NodeId) -> bool {
    for id in std::iter::once(node).chain(semantic.nodes().ancestor_ids(node)) {
        if id == stop_at {
            break;
        }
        match semantic.nodes().kind(id) {
            AstKind::IfStatement(_)
            | AstKind::WhileStatement(_)
            | AstKind::DoWhileStatement(_)
            | AstKind::ConditionalExpression(_)
            | AstKind::LogicalExpression(_) => return true,
            AstKind::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => return true,
            _ => {}
        }
    }
    false
}

fn find_enclosing_jsx_callback<'a>(semantic: &'a Semantic<'a>, node: NodeId) -> Option<&'a Expression<'a>> {
    for id in std::iter::once(node).chain(semantic.nodes().ancestor_ids(node)) {
        if let AstKind::JSXExpressionContainer(c) = semantic.nodes().kind(id) {
            return c.expression.as_expression();
        }
    }
    None
}

fn find_condition_expr_at<'a>(semantic: &'a Semantic<'a>, node: NodeId, span: (u32, u32)) -> Option<&'a Expression<'a>> {
    for id in std::iter::once(node).chain(semantic.nodes().ancestor_ids(node)) {
        match semantic.nodes().kind(id) {
            AstKind::IfStatement(s) if s.test.span().start <= span.0 && span.1 <= s.test.span().end => {
                if s.test.span().start == span.0 && s.test.span().end == span.1 {
                    return Some(&s.test);
                }
            }
            AstKind::WhileStatement(s) if s.test.span().start == span.0 && s.test.span().end == span.1 => return Some(&s.test),
            AstKind::DoWhileStatement(s) if s.test.span().start == span.0 && s.test.span().end == span.1 => return Some(&s.test),
            AstKind::ConditionalExpression(c) if c.test.span().start == span.0 && c.test.span().end == span.1 => return Some(&c.test),
            AstKind::LogicalExpression(l) => {
                if l.left.span().start == span.0 && l.left.span().end == span.1 {
                    return Some(&l.left);
                }
                if l.right.span().start == span.0 && l.right.span().end == span.1 {
                    return Some(&l.right);
                }
            }
            AstKind::UnaryExpression(u)
                if u.operator == UnaryOperator::LogicalNot && u.argument.span().start == span.0 && u.argument.span().end == span.1 =>
            {
                return Some(&u.argument);
            }
            _ => {}
        }
    }
    // Fallback: if `node` itself is an expression inside a boolean test
    if is_boolean_context(semantic, node, NodeId::from_usize(0)) {
        for id in std::iter::once(node).chain(semantic.nodes().ancestor_ids(node)) {
            if let Some(e) = as_expr_ref(semantic.nodes().kind(id))
                && e.span().start == span.0
                && e.span().end == span.1
            {
                return Some(e);
            }
        }
    }
    None
}

fn as_expr_ref<'a>(kind: AstKind<'a>) -> Option<&'a Expression<'a>> {
    match kind {
        AstKind::IdentifierReference(_) => None,
        AstKind::CallExpression(_) => None,
        AstKind::ExpressionStatement(s) => Some(&s.expression),
        AstKind::UnaryExpression(u) => Some(&u.argument),
        _ => None,
    }
}

pub fn fix_dropped_callback_promise(
    cx: &FileRewriteCx,
    span: (u32, u32),
    callee_param_counts: &BTreeMap<(u32, u32), usize>,
) -> Vec<RewriteCandidate> {
    with_nodes_semantic(cx.path, cx.text, |_, semantic| {
        let mut out = Vec::new();
        let Some(node) = innermost_node(semantic, span) else {
            return out;
        };
        let call_id = std::iter::once(node)
            .chain(semantic.nodes().ancestor_ids(node))
            .find(|&id| matches!(semantic.nodes().kind(id), AstKind::CallExpression(_)));
        let Some(call_id) = call_id else {
            return out;
        };
        let AstKind::CallExpression(call) = semantic.nodes().kind(call_id) else {
            return out;
        };
        out.extend(foreach_async_rewrites(cx, semantic, call, call_id));

        // Find the callback argument (prefer inline async/promise arrow, else function reference)
        let cb_arg = call
            .arguments
            .iter()
            .filter_map(Argument::as_expression)
            .find(|e| match e.get_inner_expression() {
                Expression::ArrowFunctionExpression(f) => f.r#async || f.body.as_expression().is_some(),
                Expression::FunctionExpression(f) => f.r#async,
                _ => false,
            })
            .or_else(|| {
                call.arguments.iter().rev().filter_map(Argument::as_expression).find(|e| {
                    matches!(
                        e.get_inner_expression(),
                        Expression::Identifier(_) | Expression::StaticMemberExpression(_) | Expression::ComputedMemberExpression(_)
                    )
                })
            });
        let Some(cb_arg) = cb_arg else {
            return out;
        };
        let sp = cb_arg.get_inner_expression().span();
        let pcount = callee_param_counts.get(&(sp.start, sp.end)).copied();
        if let Some(rep) = wrap_void_callback(cx, semantic, cb_arg, pcount)
            && let Some(c) = make_candidate(
                cx,
                "dropped-callback-promise-wrap",
                format!("catch callback promise rejections in void wrapper at {}:{}", cx.path, line_num(cx.text, sp.start)),
                vec![rep],
                None,
                false,
            )
        {
            out.push(c);
        }
        out
    })
    .unwrap_or_default()
}

// ============================================================================
// 5. await-in-loop (P3)
// ============================================================================

pub fn fix_await_in_loop(cx: &FileRewriteCx, span: (u32, u32), info: &LoopSafetyInfo) -> Vec<RewriteCandidate> {
    if info.has_outer_write_call {
        return Vec::new();
    }
    with_nodes_semantic(cx.path, cx.text, |_, semantic| {
        let mut out = Vec::new();
        let Some(node) = innermost_node(semantic, span) else {
            return out;
        };
        let loop_id = semantic.nodes().ancestor_ids(node).find(|&id| matches!(semantic.nodes().kind(id), AstKind::ForOfStatement(_)));
        let Some(loop_id) = loop_id else {
            return out;
        };
        let AstKind::ForOfStatement(loop_) = semantic.nodes().kind(loop_id) else {
            return out;
        };
        if loop_.r#await {
            return out;
        }
        let body_span = loop_.body.span();

        // Check for break/continue/return directly targeting this loop or writes to outer locals
        let scoping = semantic.scoping();
        let writes_outer = |id: &oxc_ast::ast::IdentifierReference| {
            id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()).is_some_and(|s| {
                !loop_.span.contains_inclusive(scoping.symbol_span(s))
            })
        };
        let has_control_or_outer_write = semantic.nodes().iter().any(|n| {
            if !body_span.contains_inclusive(n.kind().span()) {
                return false;
            }
            match n.kind() {
                AstKind::BreakStatement(_) | AstKind::ContinueStatement(_) | AstKind::ReturnStatement(_) => {
                    !semantic.nodes().ancestor_ids(n.id()).take_while(|&id| id != loop_id).any(|id| is_fn_kind(&semantic.nodes().kind(id)))
                }
                AstKind::AssignmentExpression(a) => matches!(&a.left, AssignmentTarget::AssignmentTargetIdentifier(id) if writes_outer(id)),
                AstKind::UpdateExpression(u) => matches!(&u.argument, SimpleAssignmentTarget::AssignmentTargetIdentifier(id) if writes_outer(id)),
                _ => false,
            }
        });
        if has_control_or_outer_write {
            return out;
        }

        // Extract loop variable pattern `const x` -> `x`
        let binding_text = match &loop_.left {
            oxc_ast::ast::ForStatementLeft::VariableDeclaration(v) if v.declarations.len() == 1 => {
                v.declarations[0].id.span().source_text(cx.text)
            }
            _ => return out,
        };
        let iter_text = loop_.right.span().source_text(cx.text);
        let iter_expr = if needs_parens_for_member(&loop_.right) { format!("({iter_text})") } else { iter_text.to_string() };
        let indent = line_indent(cx.text, loop_.span.start as usize);
        let nl = newline(cx.text);

        // Check Pattern A: preceding `const res = []` + loop body pushes into `res`
        if let Some((prev_stmt, res_name, push_val_expr, prefix_stmts_src)) =
            detect_result_push_loop(semantic, cx.text, loop_id, loop_, &loop_.body)
        {
            let map_cb = if prefix_stmts_src.is_empty() {
                match push_val_expr.get_inner_expression() {
                    Expression::AwaitExpression(aw) => {
                        format!("async ({binding_text}) => {}", aw.argument.span().source_text(cx.text))
                    }
                    _ => format!("async ({binding_text}) => {}", push_val_expr.span().source_text(cx.text)),
                }
            } else {
                format!(
                    "async ({binding_text}) => {{{nl}{prefix_stmts_src}{indent}  return {};{nl}{indent}}}",
                    push_val_expr.span().source_text(cx.text)
                )
            };
            let decl_prefix = match prev_stmt {
                Statement::VariableDeclaration(v) => {
                    let decl = &v.declarations[0];
                    let ty = decl.type_annotation.as_ref().map_or(String::new(), |t| t.span.source_text(cx.text).to_string());
                    format!("{} {res_name}{ty}", v.kind.as_str())
                }
                _ => format!("const {res_name}"),
            };
            let rewritten = format!("{decl_prefix} = await Promise.all({iter_expr}.map({map_cb}));");
            if let Some(c) = make_candidate(
                cx,
                "await-in-loop-promise-all-map",
                format!("collect loop awaits into `Promise.all` at {}:{}", cx.path, line_num(cx.text, loop_.span.start)),
                vec![TextReplacement { file: cx.file, start: prev_stmt.span().start, end: loop_.span.end, text: rewritten }],
                None,
                false,
            ) {
                out.push(c);
            }
        }

        // Pattern B: General side-effecting `for (const x of xs) { ... await ... }` -> `await Promise.all(xs.map(async (x) => { ... }))`
        let body_src = match &loop_.body {
            Statement::BlockStatement(b) => b.span.source_text(cx.text).to_string(),
            stmt => format!("{{ {} }}", stmt.span().source_text(cx.text)),
        };
        let promise_all = format!("await Promise.all({iter_expr}.map(async ({binding_text}) => {body_src}));");
        if let Some(c) = make_candidate(
            cx,
            "await-in-loop-promise-all",
            format!("parallelize independent loop awaits with `Promise.all` at {}:{}", cx.path, line_num(cx.text, loop_.span.start)),
            vec![TextReplacement { file: cx.file, start: loop_.span.start, end: loop_.span.end, text: promise_all }],
            None,
            false,
        ) {
            out.push(c);
        }

        // If the loop does I/O, also offer a bounded-concurrency batch loop so `unbounded-concurrency` doesn't reject it!
        if info.has_io_call {
            let used = BTreeSet::new();
            let conc_name = fresh_ident(&used, cx.text, "CONCURRENCY");
            let idx_name = fresh_ident(&used, cx.text, "i");
            let bounded = format!(
                "const {conc_name} = 8;{nl}{indent}for (let {idx_name} = 0; {idx_name} < {iter_expr}.length; {idx_name} += {conc_name}) {{{nl}{indent}  await Promise.all({iter_expr}.slice({idx_name}, {idx_name} + {conc_name}).map(async ({binding_text}) => {body_src}));{nl}{indent}}}"
            );
            if let Some(c) = make_candidate(
                cx,
                "await-in-loop-bounded-batch",
                format!("parallelize I/O loop awaits in bounded concurrency batches at {}:{}", cx.path, line_num(cx.text, loop_.span.start)),
                vec![TextReplacement { file: cx.file, start: loop_.span.start, end: loop_.span.end, text: bounded }],
                None,
                false,
            ) {
                out.push(c);
            }
        }
        out
    })
    .unwrap_or_default()
}

fn detect_result_push_loop<'a>(
    semantic: &'a Semantic<'a>,
    text: &'a str,
    loop_id: NodeId,
    loop_: &oxc_ast::ast::ForOfStatement<'a>,
    body: &'a Statement<'a>,
) -> Option<(&'a Statement<'a>, &'a str, &'a Expression<'a>, String)> {
    let parent = semantic.nodes().parent_kind(loop_id);
    let stmts: &[Statement] = match parent {
        AstKind::BlockStatement(b) => &b.body,
        AstKind::FunctionBody(b) => &b.statements,
        _ => return None,
    };
    let pos = stmts.iter().position(|s| s.span() == loop_.span)?;
    if pos == 0 {
        return None;
    }
    let prev = &stmts[pos - 1];
    let Statement::VariableDeclaration(v) = prev else {
        return None;
    };
    let [decl] = v.declarations.as_slice() else {
        return None;
    };
    let BindingPattern::BindingIdentifier(res_id) = &decl.id else {
        return None;
    };
    let Some(Expression::ArrayExpression(arr)) = decl.init.as_ref().map(Expression::get_inner_expression) else {
        return None;
    };
    if !arr.elements.is_empty() {
        return None;
    }
    let res_sym = res_id.symbol_id.get()?;
    let body_stmts: &[Statement] = match body {
        Statement::BlockStatement(b) => &b.body,
        s => std::slice::from_ref(s),
    };
    let last = body_stmts.last()?;
    let Statement::ExpressionStatement(es) = last else {
        return None;
    };
    let Expression::CallExpression(push_call) = es.expression.get_inner_expression() else {
        return None;
    };
    let Expression::StaticMemberExpression(m) = push_call.callee.get_inner_expression() else {
        return None;
    };
    if m.property.name != "push" || push_call.arguments.len() != 1 {
        return None;
    }
    let Expression::Identifier(obj_id) = m.object.get_inner_expression() else {
        return None;
    };
    if obj_id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id()) != Some(res_sym) {
        return None;
    }
    // Ensure `res` is referenced inside the loop ONLY at this single `.push(...)`
    let refs_in_loop = semantic
        .scoping()
        .get_resolved_references(res_sym)
        .filter(|r| loop_.body.span().contains_inclusive(semantic.nodes().kind(r.node_id()).span()))
        .count();
    if refs_in_loop != 1 {
        return None;
    }
    let push_arg = push_call.arguments[0].as_expression()?;
    let prefix = if body_stmts.len() > 1 {
        let first_s = body_stmts[0].span().start as usize;
        let last_prev_e = body_stmts[body_stmts.len() - 2].span().end as usize;
        format!("{}{}", line_indent(text, first_s), &text[first_s..last_prev_e]) + newline(text)
    } else {
        String::new()
    };
    Some((prev, res_id.name.as_str(), push_arg, prefix))
}

// ============================================================================
// 6. sequential-await (P3)
// ============================================================================

pub fn fix_sequential_await(cx: &FileRewriteCx, span: (u32, u32), conflicts: &SequentialConflict) -> Vec<RewriteCandidate> {
    with_nodes_semantic(cx.path, cx.text, |_, semantic| {
        let Some(node) = innermost_node(semantic, span) else {
            return Vec::new();
        };
        let block_id = semantic
            .nodes()
            .ancestor_ids(node)
            .find(|&id| matches!(semantic.nodes().kind(id), AstKind::BlockStatement(_) | AstKind::FunctionBody(_)));
        let Some(block_id) = block_id else {
            return Vec::new();
        };
        let stmts: &[Statement] = match semantic.nodes().kind(block_id) {
            AstKind::BlockStatement(b) => &b.body,
            AstKind::FunctionBody(b) => &b.statements,
            _ => return Vec::new(),
        };
        // Find the statement containing `span` (the second of the sequential pair).
        let Some(second_idx) = stmts.iter().position(|s| s.span().start <= span.0 && span.1 <= s.span().end) else {
            return Vec::new();
        };
        if second_idx == 0 {
            return Vec::new();
        }
        // Expand maximally forward and backward while each statement is an independent `const x = await expr`.
        let mut start_idx = second_idx - 1;
        let mut end_idx = second_idx;
        let Some(first_info) = awaited_var_decl(&stmts[start_idx]) else {
            return Vec::new();
        };
        let Some(second_info) = awaited_var_decl(&stmts[end_idx]) else {
            return Vec::new();
        };
        if first_info.kind != second_info.kind || first_info.kind == VariableDeclarationKind::Var {
            return Vec::new();
        }
        if !pair_independent(semantic, &first_info, &second_info, conflicts) {
            return Vec::new();
        }
        let mut run = vec![first_info, second_info];
        while start_idx > 0 {
            if let Some(prev) = awaited_var_decl(&stmts[start_idx - 1])
                && prev.kind == run[0].kind
                && run.iter().all(|later| pair_independent(semantic, &prev, later, conflicts))
            {
                run.insert(0, prev);
                start_idx -= 1;
            } else {
                break;
            }
        }
        while end_idx + 1 < stmts.len() {
            if let Some(next) = awaited_var_decl(&stmts[end_idx + 1])
                && next.kind == run[0].kind
                && run.iter().all(|earlier| pair_independent(semantic, earlier, &next, conflicts))
            {
                run.push(next);
                end_idx += 1;
            } else {
                break;
            }
        }

        // Preserve type annotations cleanly: if any declarator has an explicit type annotation, only combine if ALL do or drop cleanly.
        let any_typed = run.iter().any(|r| r.type_ann.is_some());
        let all_typed = run.iter().all(|r| r.type_ann.is_some());
        if any_typed && !all_typed {
            return Vec::new();
        }
        let kw = run[0].kind.as_str();
        let bindings: Vec<&str> = run.iter().map(|r| r.binding_span.source_text(cx.text)).collect();
        let exprs: Vec<&str> = run.iter().map(|r| r.awaited_span.source_text(cx.text)).collect();
        let type_suffix = if all_typed {
            let tys: Vec<&str> = run.iter().filter_map(|r| r.type_ann.map(|s| s.source_text(cx.text))).collect();
            format!(": [{}]", tys.join(", "))
        } else {
            String::new()
        };
        let has_semi = stmts[end_idx].span().source_text(cx.text).trim_end().ends_with(';');
        let semi = if has_semi { ";" } else { "" };
        let combined = format!("{kw} [{}]{type_suffix} = await Promise.all([{}]){semi}", bindings.join(", "), exprs.join(", "));
        let rep = TextReplacement { file: cx.file, start: stmts[start_idx].span().start, end: stmts[end_idx].span().end, text: combined };
        make_candidate(
            cx,
            "sequential-await-promise-all",
            format!(
                "run {} independent awaits concurrently via `Promise.all` at {}:{}",
                run.len(),
                cx.path,
                line_num(cx.text, stmts[start_idx].span().start)
            ),
            vec![rep],
            None,
            false,
        )
        .into_iter()
        .collect()
    })
    .unwrap_or_default()
}

struct AwaitedDeclInfo {
    kind: VariableDeclarationKind,
    binding_span: Span,
    type_ann: Option<Span>,
    awaited_span: Span,
    call_span: Span,
    symbols: BTreeSet<SymbolId>,
    stmt_span: Span,
}

fn awaited_var_decl(stmt: &Statement) -> Option<AwaitedDeclInfo> {
    let Statement::VariableDeclaration(v) = stmt else {
        return None;
    };
    let [decl] = v.declarations.as_slice() else {
        return None;
    };
    let Expression::AwaitExpression(aw) = decl.init.as_ref()?.get_inner_expression() else {
        return None;
    };
    let inner = aw.argument.get_inner_expression();
    let Expression::CallExpression(call) = inner else {
        return None;
    };
    let symbols: BTreeSet<SymbolId> = decl.id.get_binding_identifiers().iter().filter_map(|b| b.symbol_id.get()).collect();
    Some(AwaitedDeclInfo {
        kind: v.kind,
        binding_span: decl.id.span(),
        type_ann: decl.type_annotation.as_ref().map(|t| t.type_annotation.span()),
        awaited_span: aw.argument.span(),
        call_span: call.span,
        symbols,
        stmt_span: stmt.span(),
    })
}

fn pair_independent(semantic: &Semantic, earlier: &AwaitedDeclInfo, later: &AwaitedDeclInfo, conflicts: &SequentialConflict) -> bool {
    let reads_earlier = earlier.symbols.iter().any(|s| {
        semantic
            .scoping()
            .get_resolved_references(*s)
            .any(|r| later.stmt_span.contains_inclusive(semantic.nodes().kind(r.node_id()).span()))
    });
    if reads_earlier {
        return false;
    }
    // Check Program.summaries: refuse if either call writes outer state or mutates a shared argument.
    let e_writes = conflicts.mutating_call_spans.contains(&(earlier.call_span.start, earlier.call_span.end));
    let l_writes = conflicts.mutating_call_spans.contains(&(later.call_span.start, later.call_span.end));
    !(e_writes || l_writes)
}

// ============================================================================
// 7. await-non-promise (P3)
// ============================================================================

pub fn fix_await_non_promise(
    cx: &FileRewriteCx,
    span: (u32, u32),
    files: &BTreeMap<FileId, FileRewriteCx>,
    targets: &BTreeMap<(FileId, u32, u32), SyncifyTarget>,
    callers_of: &BTreeMap<(FileId, u32, u32), Vec<CallerSite>>,
) -> Vec<RewriteCandidate> {
    with_nodes_semantic(cx.path, cx.text, |_, semantic| {
        let mut out = Vec::new();
        let Some(node) = innermost_node(semantic, span) else {
            return out;
        };
        let aw_id = std::iter::once(node)
            .chain(semantic.nodes().ancestor_ids(node))
            .find(|&id| matches!(semantic.nodes().kind(id), AstKind::AwaitExpression(_)));
        let Some(aw_id) = aw_id else {
            return out;
        };
        let aw_span = semantic.nodes().kind(aw_id).span();
        let Some(strip_rep) = strip_await_replacement(cx.file, semantic, cx.text, aw_id) else {
            return out;
        };

        // Check if this is the ONLY `await` inside an enclosing `async` function.
        let fn_node = enclosing_fn_node(semantic, aw_id);
        let is_last_await_in_async =
            fn_node.is_some_and(|f| fn_is_async(semantic, f) && own_awaits(semantic, f).len() == 1 && !is_async_in_context(semantic, f));

        // If this was the last `await` in a closed `async` function, combine with N06 transitive sync-ification
        // directly (stripping `await` alone is guaranteed to introduce `async-without-await` and would dominate
        // the cascade in pre-Judge search because its edit set is a strict subset).
        if is_last_await_in_async && let Some(fnode) = fn_node {
            let fspan = semantic.nodes().kind(fnode).span();
            let resolved_key = lookup_target_key(targets, cx.file, (fspan.start, fspan.end)).unwrap_or((cx.file, fspan.start, fspan.end));
            let mut stripped_map = BTreeMap::new();
            stripped_map.insert(resolved_key, BTreeSet::from([(aw_span.start, aw_span.end)]));
            for mut cand in
                fix_async_without_await_cascade(resolved_key, files, targets, callers_of, &stripped_map, vec![strip_rep.clone()])
            {
                cand.strategy = "await-non-promise-sync-cascade";
                cand.step =
                    format!("remove redundant `await` at {}:{} and sync-ify enclosing function", cx.path, line_num(cx.text, aw_span.start));
                out.push(cand);
            }
            if !out.is_empty() {
                return out;
            }
        }

        // Otherwise strip `await` alone (other awaits remain in the function, or async is contextual).
        if let Some(c) = make_candidate(
            cx,
            "await-non-promise-strip",
            format!("remove redundant `await` on non-promise at {}:{}", cx.path, line_num(cx.text, aw_span.start)),
            vec![strip_rep],
            None,
            true,
        ) {
            out.push(c);
        }
        out
    })
    .unwrap_or_default()
}

// ============================================================================
// 8. then-chain (P3)
// ============================================================================

enum ChainStep<'a> {
    Then(&'a Expression<'a>, Option<&'a Expression<'a>>),
    Catch(&'a Expression<'a>),
    Finally(&'a Expression<'a>),
}

fn unwind_then_chain<'a>(call: &'a CallExpression<'a>) -> Option<(&'a Expression<'a>, Vec<ChainStep<'a>>)> {
    let Expression::StaticMemberExpression(member) = call.callee.get_inner_expression() else {
        return None;
    };
    let step = match member.property.name.as_str() {
        "then" => {
            let on_ful = call.arguments.first()?.as_expression()?;
            let on_rej = call.arguments.get(1).and_then(Argument::as_expression);
            ChainStep::Then(on_ful, on_rej)
        }
        "catch" => ChainStep::Catch(call.arguments.first()?.as_expression()?),
        "finally" => ChainStep::Finally(call.arguments.first()?.as_expression()?),
        _ => return None,
    };
    let obj = member.object.get_inner_expression();
    if let Expression::CallExpression(prev_call) = obj
        && let Some((base, mut steps)) = unwind_then_chain(prev_call)
    {
        steps.push(step);
        return Some((base, steps));
    }
    Some((obj, vec![step]))
}

/// Extract `(param_name, body_lines, is_single_expr)` from a callback arrow/function expression.
fn extract_callback_body<'a>(
    semantic: &Semantic,
    text: &'a str,
    cb: &'a Expression<'a>,
    forbid_early_return: bool,
) -> Option<(Option<&'a str>, String, bool)> {
    match cb.get_inner_expression() {
        Expression::ArrowFunctionExpression(arrow) => {
            if arrow.params.items.len() > 1 || arrow.params.rest.is_some() {
                return None;
            }
            let param = arrow.params.items.first().map(|p| p.pattern.span().source_text(text));
            match &arrow.body {
                ArrowFunctionBody::FunctionBody(b) => {
                    if forbid_early_return && has_own_return(semantic, arrow.node_id.get(), b.span) {
                        return None;
                    }
                    let inner = inner_block_text(text, b.span)?;
                    Some((param, inner, false))
                }
                other => {
                    let e = other.as_expression()?;
                    Some((param, e.span().source_text(text).to_string(), true))
                }
            }
        }
        Expression::FunctionExpression(func) => {
            if func.params.items.len() > 1 || func.params.rest.is_some() {
                return None;
            }
            let param = func.params.items.first().map(|p| p.pattern.span().source_text(text));
            let b = func.body.as_ref()?;
            if forbid_early_return && has_own_return(semantic, func.node_id.get(), b.span) {
                return None;
            }
            let inner = inner_block_text(text, b.span)?;
            Some((param, inner, false))
        }
        _ => None,
    }
}

fn has_own_return(semantic: &Semantic, fn_node: NodeId, body_span: Span) -> bool {
    semantic.nodes().iter().any(|n| {
        matches!(n.kind(), AstKind::ReturnStatement(_))
            && body_span.contains_inclusive(n.kind().span())
            && enclosing_fn_node(semantic, n.id()) == Some(fn_node)
    })
}

fn inner_block_text(text: &str, block_span: Span) -> Option<String> {
    let raw = block_span.source_text(text);
    let inner = raw.strip_prefix('{')?.strip_suffix('}')?;
    Some(inner.trim().to_string())
}

pub fn fix_then_chain(cx: &FileRewriteCx, span: (u32, u32)) -> Vec<RewriteCandidate> {
    with_nodes_semantic(cx.path, cx.text, |_, semantic| {
        let Some(node) = innermost_node(semantic, span) else {
            return Vec::new();
        };
        let call_id = std::iter::once(node)
            .chain(semantic.nodes().ancestor_ids(node))
            .find(|&id| matches!(semantic.nodes().kind(id), AstKind::CallExpression(_)));
        let Some(call_id) = call_id else {
            return Vec::new();
        };
        let AstKind::CallExpression(call) = semantic.nodes().kind(call_id) else {
            return Vec::new();
        };
        let Some(fn_node) = enclosing_fn_node(semantic, call_id) else {
            return Vec::new();
        };
        if !fn_is_async(semantic, fn_node) {
            return Vec::new();
        }
        let Some((base, steps)) = unwind_then_chain(call) else {
            return Vec::new();
        };

        // Determine enclosing statement: `ExpressionStatement` or `ReturnStatement` (possibly with `await` wrapper).
        let mut cursor = call_id;
        loop {
            let pid = semantic.nodes().parent_id(cursor);
            match semantic.nodes().kind(pid) {
                AstKind::ParenthesizedExpression(_) | AstKind::AwaitExpression(_) => cursor = pid,
                _ => break,
            }
        }
        let stmt_id = semantic.nodes().parent_id(cursor);
        let (stmt_span, is_return) = match semantic.nodes().kind(stmt_id) {
            AstKind::ExpressionStatement(s) => (s.span, false),
            AstKind::ReturnStatement(s) => (s.span, true),
            _ => return Vec::new(),
        };
        let is_tail = is_tail_statement(semantic, fn_node, stmt_span);
        let forbid_early_return = !is_return && !is_tail;

        // Support clean patterns:
        // (a) `[Then(f, None)]`
        // (b) `[Then(f, Some(c))]`
        // (c) `[Then(f, None), Catch(c)]`
        // (d) `[Then(f, None), Finally(fin)]`
        // (e) `[Then(f, None), Catch(c), Finally(fin)]`
        // (f) `[Then(f1, None), Then(f2, None), ...]` (optionally followed by Catch/Finally)
        let mut then_cbs: Vec<&Expression> = Vec::new();
        let mut catch_cb: Option<&Expression> = None;
        let mut finally_cb: Option<&Expression> = None;
        for step in &steps {
            match step {
                ChainStep::Then(f, r) => {
                    if catch_cb.is_some() || finally_cb.is_some() {
                        return Vec::new();
                    }
                    then_cbs.push(f);
                    if let Some(rej) = r {
                        catch_cb = Some(rej);
                    }
                }
                ChainStep::Catch(c) => {
                    if catch_cb.is_some() || finally_cb.is_some() {
                        return Vec::new();
                    }
                    catch_cb = Some(c);
                }
                ChainStep::Finally(fin) => {
                    if finally_cb.is_some() {
                        return Vec::new();
                    }
                    finally_cb = Some(fin);
                }
            }
        }
        if then_cbs.is_empty() {
            return Vec::new();
        }

        let indent = line_indent(cx.text, stmt_span.start as usize);
        let nl = newline(cx.text);
        let inner_indent = if catch_cb.is_some() || finally_cb.is_some() { format!("{indent}  ") } else { indent.to_string() };

        let mut try_lines: Vec<String> = Vec::new();
        let mut current_expr = format_await(cx.text, base);
        for (idx, cb) in then_cbs.iter().enumerate() {
            let is_last = idx + 1 == then_cbs.len();
            let Some((param, body, single_expr)) = extract_callback_body(semantic, cx.text, cb, forbid_early_return && is_last) else {
                // Support passing a plain function identifier `p.then(handle)`
                if let Expression::Identifier(id) = cb.get_inner_expression() {
                    let call_str = format!("{}({current_expr})", id.name);
                    if is_last {
                        if is_return {
                            try_lines.push(format!("{inner_indent}return {call_str};"));
                        } else {
                            try_lines.push(format!("{inner_indent}{call_str};"));
                        }
                        continue;
                    } else {
                        current_expr = call_str;
                        continue;
                    }
                }
                return Vec::new();
            };
            if let Some(p) = param {
                try_lines.push(format!("{inner_indent}const {p} = {current_expr};"));
            } else {
                try_lines.push(format!("{inner_indent}{current_expr};"));
            }
            if is_last {
                if single_expr {
                    if is_return {
                        try_lines.push(format!("{inner_indent}return {body};"));
                    } else {
                        try_lines.push(format!("{inner_indent}{body};"));
                    }
                } else {
                    for line in body.lines() {
                        try_lines.push(format!("{inner_indent}{}", line.trim()));
                    }
                }
            } else if single_expr {
                current_expr = body;
            } else {
                return Vec::new();
            }
        }

        let rendered = if catch_cb.is_some() || finally_cb.is_some() {
            let mut out_str = format!("try {{{nl}{}{nl}{indent}}}", try_lines.join(nl));
            if let Some(c) = catch_cb {
                let Some((cparam, cbody, csingle)) = extract_callback_body(semantic, cx.text, c, false) else {
                    return Vec::new();
                };
                let catch_head = match cparam {
                    Some(p) => format!(" catch ({p})"),
                    None => " catch".to_string(),
                };
                let ctext = if csingle {
                    if is_return { format!("{indent}  return {cbody};") } else { format!("{indent}  {cbody};") }
                } else {
                    cbody.lines().map(|l| format!("{indent}  {}", l.trim())).collect::<Vec<_>>().join(nl)
                };
                out_str.push_str(&format!("{catch_head} {{{nl}{ctext}{nl}{indent}}}"));
            }
            if let Some(fin) = finally_cb {
                let Some((_, fbody, fsingle)) = extract_callback_body(semantic, cx.text, fin, true) else {
                    return Vec::new();
                };
                let ftext = if fsingle {
                    format!("{indent}  {fbody};")
                } else {
                    fbody.lines().map(|l| format!("{indent}  {}", l.trim())).collect::<Vec<_>>().join(nl)
                };
                out_str.push_str(&format!(" finally {{{nl}{ftext}{nl}{indent}}}"));
            }
            out_str
        } else {
            // Strip leading indent from first line because `stmt_span.start` is already after `indent`.
            let joined = try_lines.join(nl);
            joined.strip_prefix(indent).unwrap_or(&joined).to_string()
        };

        let rep = TextReplacement { file: cx.file, start: stmt_span.start, end: stmt_span.end, text: rendered };
        make_candidate(
            cx,
            "then-chain-linearize-await",
            format!("linearize promise `.then` chain into `await` at {}:{}", cx.path, line_num(cx.text, stmt_span.start)),
            vec![rep],
            None,
            false,
        )
        .into_iter()
        .collect()
    })
    .unwrap_or_default()
}

// ============================================================================
// 9. unawaited-async-assertion (P1)
// ============================================================================

pub fn fix_unawaited_async_assertions(cx: &FileRewriteCx, items: &[(usize, u32, u32)]) -> Vec<(Vec<usize>, RewriteCandidate)> {
    with_nodes_semantic(cx.path, cx.text, |_, semantic| {
        // Group findings inside the same non-async enclosing function so we emit ONE `async ` header edit + all `await `s!
        let mut by_sync_fn: BTreeMap<NodeId, Vec<(usize, Span)>> = BTreeMap::new();
        let mut out = Vec::new();

        for &(aim, start, end) in items {
            let Some(node) = innermost_node(semantic, (start, end)) else { continue };
            let call_id = std::iter::once(node)
                .chain(semantic.nodes().ancestor_ids(node))
                .find(|&id| matches!(semantic.nodes().kind(id), AstKind::CallExpression(_)));
            let Some(call_id) = call_id else { continue };
            let call_span = semantic.nodes().kind(call_id).span();
            let Some(fn_node) = enclosing_fn_node(semantic, call_id) else { continue };
            if fn_is_async(semantic, fn_node) {
                let rep = TextReplacement { file: cx.file, start: call_span.start, end: call_span.start, text: "await ".to_string() };
                if let Some(c) = make_candidate(
                    cx,
                    "unawaited-async-assertion-await",
                    format!("await the async assertion at {}:{}", cx.path, line_num(cx.text, call_span.start)),
                    vec![rep],
                    None,
                    false,
                ) {
                    out.push((vec![aim], c));
                }
            } else {
                by_sync_fn.entry(fn_node).or_default().push((aim, call_span));
            }
        }

        for (fn_node, group) in by_sync_fn {
            let Some(async_at) = async_insert_offset(semantic, cx.text, fn_node) else { continue };
            let mut edits = vec![TextReplacement { file: cx.file, start: async_at, end: async_at, text: "async ".to_string() }];
            let mut aims = Vec::with_capacity(group.len());
            for (aim, sp) in &group {
                aims.push(*aim);
                edits.push(TextReplacement { file: cx.file, start: sp.start, end: sp.start, text: "await ".to_string() });
            }
            let first_line = line_num(cx.text, group[0].1.start);
            if let Some(c) = make_candidate(
                cx,
                "unawaited-async-assertion-async-test",
                format!("make test callback `async` and await async assertion at {}:{}", cx.path, first_line),
                edits,
                None,
                false,
            ) {
                out.push((aims, c));
            }
        }
        out
    })
    .unwrap_or_default()
}

// ============================================================================
// 10. unawaited-return-in-try (P1)
// ============================================================================

pub fn fix_unawaited_return_in_try(cx: &FileRewriteCx, span: (u32, u32)) -> Vec<RewriteCandidate> {
    with_nodes_semantic(cx.path, cx.text, |_, semantic| {
        let Some(node) = innermost_node(semantic, span) else {
            return Vec::new();
        };
        let ret_id = std::iter::once(node)
            .chain(semantic.nodes().ancestor_ids(node))
            .find(|&id| matches!(semantic.nodes().kind(id), AstKind::ReturnStatement(_)));
        let Some(ret_id) = ret_id else {
            return Vec::new();
        };
        let AstKind::ReturnStatement(ret) = semantic.nodes().kind(ret_id) else {
            return Vec::new();
        };
        let Some(arg) = &ret.argument else {
            return Vec::new();
        };
        if let Expression::AwaitExpression(aw) = arg.get_inner_expression() {
            // Only strip redundant `return await` outside `try` when another `await` remains in the function.
            let has_other_await = enclosing_fn_node(semantic, ret_id).is_some_and(|f| own_awaits(semantic, f).len() > 1);
            if !has_other_await {
                return Vec::new();
            }
            let inner = aw.argument.span().source_text(cx.text).to_string();
            let rep = TextReplacement { file: cx.file, start: aw.span.start, end: aw.span.end, text: inner };
            return make_candidate(
                cx,
                "return-await-strip",
                format!("remove redundant `await` in `return` at {}:{}", cx.path, line_num(cx.text, ret.span.start)),
                vec![rep],
                None,
                false,
            )
            .into_iter()
            .collect();
        }
        let arg_span = arg.span();
        let rep = TextReplacement { file: cx.file, start: arg_span.start, end: arg_span.end, text: format_await(cx.text, arg) };
        make_candidate(
            cx,
            "unawaited-return-in-try-await",
            format!("rewrite `return` inside `try` to `return await` at {}:{}", cx.path, line_num(cx.text, ret.span.start)),
            vec![rep],
            None,
            false,
        )
        .into_iter()
        .collect()
    })
    .unwrap_or_default()
}

// ============================================================================
// 11. await-inside-promise-combinator (P2)
// ============================================================================

pub fn fix_await_inside_promise_combinator(cx: &FileRewriteCx, span: (u32, u32)) -> Vec<RewriteCandidate> {
    with_nodes_semantic(cx.path, cx.text, |_, semantic| {
        let Some(node) = innermost_node(semantic, span) else {
            return Vec::new();
        };
        // Find the enclosing `Promise.{all,allSettled,race,any}([...])` call and strip ALL inner `await` elements at once.
        let call_node = std::iter::once(node).chain(semantic.nodes().ancestor_ids(node)).find(|&id| {
            let AstKind::CallExpression(call) = semantic.nodes().kind(id) else { return false };
            let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return false };
            matches!(m.object.get_inner_expression(), Expression::Identifier(i) if i.name == "Promise")
                && matches!(m.property.name.as_str(), "all" | "allSettled" | "race" | "any")
        });
        let Some(call_id) = call_node else {
            return Vec::new();
        };
        let AstKind::CallExpression(call) = semantic.nodes().kind(call_id) else {
            return Vec::new();
        };
        let Some(Expression::ArrayExpression(arr)) =
            call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression)
        else {
            return Vec::new();
        };
        let mut edits = Vec::new();
        for elem in &arr.elements {
            let Some(expr) = elem.as_expression() else { continue };
            if let Expression::AwaitExpression(aw) = expr.get_inner_expression() {
                let inner = aw.argument.span().source_text(cx.text).to_string();
                edits.push(TextReplacement { file: cx.file, start: aw.span.start, end: aw.span.end, text: inner });
            }
        }
        make_candidate(
            cx,
            "await-inside-promise-combinator-strip",
            format!("remove inner `await` inside Promise combinator at {}:{}", cx.path, line_num(cx.text, call.span.start)),
            edits,
            None,
            false,
        )
        .into_iter()
        .collect()
    })
    .unwrap_or_default()
}

// ============================================================================
// 12. delayed-rejection (P2)
// ============================================================================

pub fn fix_delayed_rejection(cx: &FileRewriteCx, span: (u32, u32), conflicts: &SequentialConflict) -> Vec<RewriteCandidate> {
    with_nodes_semantic(cx.path, cx.text, |_, semantic| {
        let mut out = Vec::new();
        let Some(node) = innermost_node(semantic, span) else {
            return out;
        };
        let block_id = semantic
            .nodes()
            .ancestor_ids(node)
            .find(|&id| matches!(semantic.nodes().kind(id), AstKind::BlockStatement(_) | AstKind::FunctionBody(_)));
        let Some(block_id) = block_id else {
            return out;
        };
        let stmts: &[Statement] = match semantic.nodes().kind(block_id) {
            AstKind::BlockStatement(b) => &b.body,
            AstKind::FunctionBody(b) => &b.statements,
            _ => return out,
        };
        let Some(decl_idx) = stmts.iter().position(|s| s.span().start <= span.0 && span.1 <= s.span().end) else {
            return out;
        };
        let Statement::VariableDeclaration(var_decl) = &stmts[decl_idx] else {
            return out;
        };
        let [decl] = var_decl.declarations.as_slice() else {
            return out;
        };
        let BindingPattern::BindingIdentifier(p_ident) = &decl.id else {
            return out;
        };
        let Some(p_init) = &decl.init else {
            return out;
        };
        let Some(p_sym) = p_ident.symbol_id.get() else {
            return out;
        };
        let p_name = p_ident.name.as_str();
        let p_init_text = p_init.span().source_text(cx.text);

        // Variant 1: Combine adjacent `const p = load(); [const o = ] await other(); [const r = | return ] await p;` into `Promise.all`
        if decl_idx + 2 < stmts.len()
            && let Some(other_stmt) = extract_await_stmt(&stmts[decl_idx + 1])
            && let Some(p_await_stmt) = extract_await_stmt(&stmts[decl_idx + 2])
            && is_ident_of(semantic, p_await_stmt.awaited, p_sym)
        {
            // Verify `p` is referenced ONLY at `stmts[decl_idx + 2]`
            let refs: Vec<_> = semantic.scoping().get_resolved_references(p_sym).collect();
            let only_used_at_j =
                refs.len() == 1 && stmts[decl_idx + 2].span().contains_inclusive(semantic.nodes().kind(refs[0].node_id()).span());
            let mutates = conflicts.mutating_call_spans.contains(&(p_init.span().start, p_init.span().end))
                || conflicts.mutating_call_spans.contains(&(other_stmt.awaited.span().start, other_stmt.awaited.span().end));
            if only_used_at_j && !mutates {
                let other_text = other_stmt.awaited.span().source_text(cx.text);
                let has_semi = stmts[decl_idx + 2].span().source_text(cx.text).trim_end().ends_with(';');
                let semi = if has_semi { ";" } else { "" };
                let indent = line_indent(cx.text, stmts[decl_idx].span().start as usize);
                let nl = newline(cx.text);
                let combined = match (p_await_stmt.binding, other_stmt.binding, p_await_stmt.is_return) {
                    (None, None, false) => format!("await Promise.all([{p_init_text}, {other_text}]){semi}"),
                    (Some(r), None, false) => format!("const [{r}] = await Promise.all([{p_init_text}, {other_text}]){semi}"),
                    (None, Some(o), false) => format!("const [, {o}] = await Promise.all([{p_init_text}, {other_text}]){semi}"),
                    (Some(r), Some(o), false) => format!("const [{r}, {o}] = await Promise.all([{p_init_text}, {other_text}]){semi}"),
                    (None, None, true) => {
                        let res = fresh_ident(&BTreeSet::new(), cx.text, "result");
                        format!("const [{res}] = await Promise.all([{p_init_text}, {other_text}]){semi}{nl}{indent}return {res}{semi}")
                    }
                    (None, Some(o), true) => {
                        let res = fresh_ident(&BTreeSet::new(), cx.text, "result");
                        format!("const [{res}, {o}] = await Promise.all([{p_init_text}, {other_text}]){semi}{nl}{indent}return {res}{semi}")
                    }
                    _ => String::new(),
                };
                if !combined.is_empty()
                    && let Some(c) = make_candidate(
                        cx,
                        "delayed-rejection-promise-all",
                        format!(
                            "await both promises together with `Promise.all` at {}:{}",
                            cx.path,
                            line_num(cx.text, stmts[decl_idx].span().start)
                        ),
                        vec![TextReplacement {
                            file: cx.file,
                            start: stmts[decl_idx].span().start,
                            end: stmts[decl_idx + 2].span().end,
                            text: combined,
                        }],
                        None,
                        false,
                    )
                {
                    out.push(c);
                }
            }
        }

        // Variant 2: Pre-attach rejection guard right after `const p = load();` with explanatory comment so `swallowed-error` stays clean
        let indent = line_indent(cx.text, stmts[decl_idx].span().start as usize);
        let nl = newline(cx.text);
        let insert_at = stmts[decl_idx].span().end;
        let guard = format!(
            "{nl}{indent}// prevent unhandled rejection before this promise is awaited{nl}{indent}void {p_name}.catch(() => {{}});"
        );
        if let Some(c) = make_candidate(
            cx,
            "delayed-rejection-preattach-catch",
            format!(
                "attach rejection guard to `{p_name}` before awaiting other work at {}:{}",
                cx.path,
                line_num(cx.text, stmts[decl_idx].span().start)
            ),
            vec![TextReplacement { file: cx.file, start: insert_at, end: insert_at, text: guard }],
            None,
            false,
        ) {
            out.push(c);
        }
        out
    })
    .unwrap_or_default()
}

struct SimpleAwaitStmt<'a> {
    binding: Option<&'a str>,
    awaited: &'a Expression<'a>,
    is_return: bool,
}

fn extract_await_stmt<'a>(stmt: &'a Statement<'a>) -> Option<SimpleAwaitStmt<'a>> {
    match stmt {
        Statement::ExpressionStatement(s) => match s.expression.get_inner_expression() {
            Expression::AwaitExpression(aw) => Some(SimpleAwaitStmt { binding: None, awaited: &aw.argument, is_return: false }),
            _ => None,
        },
        Statement::VariableDeclaration(v) if v.declarations.len() == 1 && v.kind != VariableDeclarationKind::Var => {
            let decl = &v.declarations[0];
            if decl.type_annotation.is_some() {
                return None;
            }
            let Expression::AwaitExpression(aw) = decl.init.as_ref()?.get_inner_expression() else {
                return None;
            };
            let BindingPattern::BindingIdentifier(id) = &decl.id else {
                return None;
            };
            Some(SimpleAwaitStmt { binding: Some(id.name.as_str()), awaited: &aw.argument, is_return: false })
        }
        Statement::ReturnStatement(r) => match r.argument.as_ref()?.get_inner_expression() {
            Expression::AwaitExpression(aw) => Some(SimpleAwaitStmt { binding: None, awaited: &aw.argument, is_return: true }),
            _ => None,
        },
        _ => None,
    }
}

fn is_ident_of(semantic: &Semantic, expr: &Expression, sym: SymbolId) -> bool {
    let Expression::Identifier(id) = expr.get_inner_expression() else {
        return false;
    };
    id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id()) == Some(sym)
}

// ============================================================================
// 13. unbounded-concurrency (P2)
// ============================================================================

pub fn fix_unbounded_concurrency(cx: &FileRewriteCx, span: (u32, u32)) -> Vec<RewriteCandidate> {
    with_nodes_semantic(cx.path, cx.text, |_, semantic| {
        let Some(node) = innermost_node(semantic, span) else {
            return Vec::new();
        };
        let call_id = std::iter::once(node).chain(semantic.nodes().ancestor_ids(node)).find(|&id| {
            let AstKind::CallExpression(c) = semantic.nodes().kind(id) else { return false };
            let Expression::StaticMemberExpression(m) = c.callee.get_inner_expression() else { return false };
            matches!(m.object.get_inner_expression(), Expression::Identifier(i) if i.name == "Promise")
                && matches!(m.property.name.as_str(), "all" | "allSettled")
        });
        let Some(call_id) = call_id else {
            return Vec::new();
        };
        let AstKind::CallExpression(call) = semantic.nodes().kind(call_id) else {
            return Vec::new();
        };
        let Expression::StaticMemberExpression(prom_m) = call.callee.get_inner_expression() else {
            return Vec::new();
        };
        let combinator = prom_m.property.name.as_str();
        let Some(Expression::CallExpression(map_call)) =
            call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression)
        else {
            return Vec::new();
        };
        let Expression::StaticMemberExpression(map_m) = map_call.callee.get_inner_expression() else {
            return Vec::new();
        };
        if map_m.property.name != "map" || map_call.arguments.len() != 1 {
            return Vec::new();
        }
        let items_src = map_m.object.span().source_text(cx.text);
        let cb_src = map_call.arguments[0].span().source_text(cx.text);

        // Find enclosing `await` and enclosing statement (`ExpressionStatement`, `VariableDeclaration`, `ReturnStatement`).
        let mut cursor = call_id;
        let mut is_awaited = false;
        loop {
            let pid = semantic.nodes().parent_id(cursor);
            match semantic.nodes().kind(pid) {
                AstKind::ParenthesizedExpression(_) => cursor = pid,
                AstKind::AwaitExpression(_) => {
                    is_awaited = true;
                    cursor = pid;
                }
                _ => break,
            }
        }
        let parent_id = semantic.nodes().parent_id(cursor);
        let fn_node = enclosing_fn_node(semantic, call_id);
        let in_async = fn_node.is_some_and(|f| fn_is_async(semantic, f));
        if !in_async && !is_awaited {
            return Vec::new();
        }

        let used = BTreeSet::new();
        let conc = fresh_ident(&used, cx.text, "CONCURRENCY");
        let idx = fresh_ident(&used, cx.text, "i");
        let batch = fresh_ident(&used, cx.text, "batch");
        let items_is_ident = matches!(map_m.object.get_inner_expression(), Expression::Identifier(_));
        let list_var = if items_is_ident { items_src.to_string() } else { fresh_ident(&used, cx.text, "batchItems") };
        let nl = newline(cx.text);

        let build_loop = |stmt_start: usize, header_extra: &str, body_line: &str, footer: &str| -> String {
            let ind = line_indent(cx.text, stmt_start);
            let mut lines = Vec::new();
            if !items_is_ident {
                lines.push(format!("const {list_var} = {items_src};"));
            }
            lines.push(format!("const {conc} = 8;"));
            if !header_extra.is_empty() {
                lines.push(header_extra.to_string());
            }
            lines.push(format!("for (let {idx} = 0; {idx} < {list_var}.length; {idx} += {conc}) {{"));
            lines.push(format!("  const {batch} = {list_var}.slice({idx}, {idx} + {conc});"));
            lines.push(format!("  {body_line}"));
            lines.push("}".to_string());
            if !footer.is_empty() {
                lines.push(footer.to_string());
            }
            lines.into_iter().enumerate().map(|(k, l)| if k == 0 { l } else { format!("{ind}{l}") }).collect::<Vec<_>>().join(nl)
        };

        let (stmt_span, rewritten) = match semantic.nodes().kind(parent_id) {
            AstKind::ExpressionStatement(s) => {
                (s.span, build_loop(s.span.start as usize, "", &format!("await Promise.{combinator}({batch}.map({cb_src}));"), ""))
            }
            AstKind::ReturnStatement(s) => {
                let res = fresh_ident(&used, cx.text, "results");
                let out_ty =
                    if is_ts_file(cx.path) { format!(": Awaited<ReturnType<typeof Promise.{combinator}>>") } else { String::new() };
                // Avoid `Awaited<ReturnType<typeof Promise.all>>` generic mismatch: infer via `const results = []` or return array from typed helper!
                let _ = out_ty;
                let init = if is_ts_file(cx.path) {
                    // Preserve exact element type without `any` by collecting per-batch arrays and calling `.flat()`.
                    let batches = fresh_ident(&used, cx.text, "batches");
                    let loop_code = build_loop(
                        s.span.start as usize,
                        &format!("const {batches} = [];"),
                        &format!("{batches}.push(await Promise.{combinator}({batch}.map({cb_src})));"),
                        &format!("return {batches}.flat();"),
                    );
                    return make_candidate(
                        cx,
                        "unbounded-concurrency-bounded-batch",
                        format!("cap concurrency with a bounded batch loop at {}:{}", cx.path, line_num(cx.text, s.span.start)),
                        vec![TextReplacement { file: cx.file, start: s.span.start, end: s.span.end, text: loop_code }],
                        None,
                        false,
                    )
                    .into_iter()
                    .collect();
                } else {
                    format!("const {res} = [];")
                };
                (
                    s.span,
                    build_loop(
                        s.span.start as usize,
                        &init,
                        &format!("{res}.push(...(await Promise.{combinator}({batch}.map({cb_src}))));"),
                        &format!("return {res};"),
                    ),
                )
            }
            AstKind::VariableDeclarator(decl) => {
                let decl_parent = semantic.nodes().parent_id(parent_id);
                let AstKind::VariableDeclaration(var_decl) = semantic.nodes().kind(decl_parent) else {
                    return Vec::new();
                };
                if var_decl.declarations.len() != 1 {
                    return Vec::new();
                }
                let BindingPattern::BindingIdentifier(res_id) = &decl.id else {
                    return Vec::new();
                };
                let res_name = res_id.name.as_str();
                let batches = fresh_ident(&used, cx.text, "batches");
                let ty = decl.type_annotation.as_ref().map_or(String::new(), |t| t.span.source_text(cx.text).to_string());
                let kw = var_decl.kind.as_str();
                (
                    var_decl.span,
                    build_loop(
                        var_decl.span.start as usize,
                        &format!("const {batches} = [];"),
                        &format!("{batches}.push(await Promise.{combinator}({batch}.map({cb_src})));"),
                        &format!("{kw} {res_name}{ty} = {batches}.flat();"),
                    ),
                )
            }
            _ => return Vec::new(),
        };

        make_candidate(
            cx,
            "unbounded-concurrency-bounded-batch",
            format!("cap concurrency with a bounded batch loop at {}:{}", cx.path, line_num(cx.text, stmt_span.start)),
            vec![TextReplacement { file: cx.file, start: stmt_span.start, end: stmt_span.end, text: rewritten }],
            None,
            false,
        )
        .into_iter()
        .collect()
    })
    .unwrap_or_default()
}

// ============================================================================
// 14. sync-io-in-async-handler (P3)
// ============================================================================

const FS_SYNC_TO_ASYNC: &[(&str, &str)] = &[
    ("readFileSync", "readFile"),
    ("writeFileSync", "writeFile"),
    ("appendFileSync", "appendFile"),
    ("copyFileSync", "copyFile"),
    ("cpSync", "cp"),
    ("statSync", "stat"),
    ("lstatSync", "lstat"),
    ("readdirSync", "readdir"),
    ("mkdirSync", "mkdir"),
    ("rmSync", "rm"),
    ("unlinkSync", "unlink"),
    ("renameSync", "rename"),
    ("accessSync", "access"),
];

pub fn fix_sync_io_in_async_handler(cx: &FileRewriteCx, span: (u32, u32)) -> Vec<RewriteCandidate> {
    with_nodes_semantic(cx.path, cx.text, |program, semantic| {
        let Some(node) = innermost_node(semantic, span) else {
            return Vec::new();
        };
        let call_id = std::iter::once(node)
            .chain(semantic.nodes().ancestor_ids(node))
            .find(|&id| matches!(semantic.nodes().kind(id), AstKind::CallExpression(_)));
        let Some(call_id) = call_id else {
            return Vec::new();
        };
        let AstKind::CallExpression(call) = semantic.nodes().kind(call_id) else {
            return Vec::new();
        };
        let parent_kind = semantic.nodes().parent_kind(call_id);
        let wrap_parens =
            matches!(parent_kind, AstKind::StaticMemberExpression(_) | AstKind::ComputedMemberExpression(_) | AstKind::CallExpression(_));

        let args_src = if call.arguments.is_empty() {
            String::new()
        } else {
            let s = call.arguments.first().unwrap().span().start as usize;
            let e = call.arguments.last().unwrap().span().end as usize;
            cx.text[s..e].to_string()
        };

        // Case A: `fs.readFileSync(...)` / `fs.existsSync(...)` (member call on namespace or default `fs` import)
        if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() {
            let obj_src = m.object.span().source_text(cx.text);
            let sync_name = m.property.name.as_str();
            let replaced = if sync_name == "existsSync" {
                let raw = format!("await {obj_src}.promises.access({args_src}).then(() => true, () => false)");
                if wrap_parens { format!("({raw})") } else { raw }
            } else if let Some(&(_, async_name)) = FS_SYNC_TO_ASYNC.iter().find(|&&(s, _)| s == sync_name) {
                let raw = format!("await {obj_src}.promises.{async_name}({args_src})");
                if wrap_parens { format!("({raw})") } else { raw }
            } else {
                return Vec::new();
            };
            let rep = TextReplacement { file: cx.file, start: call.span.start, end: call.span.end, text: replaced };
            return make_candidate(
                cx,
                "sync-io-to-fs-promises",
                format!(
                    "replace blocking `{obj_src}.{sync_name}` with async `fs.promises` at {}:{}",
                    cx.path,
                    line_num(cx.text, call.span.start)
                ),
                vec![rep],
                None,
                false,
            )
            .into_iter()
            .collect();
        }

        // Case B: Named import `import { readFileSync } from 'node:fs'` -> `await readFile(...)` + import from `node:fs/promises`
        if let Expression::Identifier(id) = call.callee.get_inner_expression() {
            let sync_name = id.name.as_str();
            let async_name = if sync_name == "existsSync" {
                "access"
            } else if let Some(&(_, a)) = FS_SYNC_TO_ASYNC.iter().find(|&&(s, _)| s == sync_name) {
                a
            } else {
                return Vec::new();
            };
            let sym = id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id());
            let ref_count = sym.map_or(2, |s| semantic.scoping().get_resolved_references(s).count());
            let mut edits = Vec::new();

            // Check existing imports of `fs` / `node:fs` and `fs/promises` / `node:fs/promises`
            let mut fs_specifier_prefix = "node:fs";
            let mut already_imported_async = false;
            let mut promises_import_close: Option<u32> = None;

            for stmt in &program.body {
                let Statement::ImportDeclaration(imp) = stmt else { continue };
                let Some(src) = imp.source.value.as_str() else { continue };
                if src == "fs" || src == "node:fs" {
                    fs_specifier_prefix = src;
                    if ref_count == 1
                        && let Some(specs) = &imp.specifiers
                    {
                        let named: Vec<_> = specs
                            .iter()
                            .filter_map(|s| match s {
                                ImportDeclarationSpecifier::ImportSpecifier(sp) if sp.import_kind == ImportOrExportKind::Value => Some(sp),
                                _ => None,
                            })
                            .collect();
                        if named.len() == 1 && specs.len() == 1 && named[0].local.name == sync_name {
                            // Replace entire import statement with `fs/promises` import!
                            let prom_src = format!("{src}/promises");
                            edits.push(TextReplacement {
                                file: cx.file,
                                start: imp.span.start,
                                end: imp.span.end,
                                text: format!("import {{ {async_name} }} from '{prom_src}';"),
                            });
                            already_imported_async = true;
                        } else if let Some(idx) = named.iter().position(|sp| sp.local.name == sync_name) {
                            // Remove just this specifier from the import list
                            let sp = named[idx].span;
                            let (rm_s, rm_e) = remove_list_item_bounds(cx.text, sp.start as usize, sp.end as usize);
                            edits.push(TextReplacement { file: cx.file, start: rm_s as u32, end: rm_e as u32, text: String::new() });
                        }
                    }
                } else if (src == "fs/promises" || src == "node:fs/promises")
                    && let Some(specs) = &imp.specifiers
                {
                    for s in specs {
                        if let ImportDeclarationSpecifier::ImportSpecifier(sp) = s
                            && sp.local.name == async_name
                        {
                            already_imported_async = true;
                        }
                    }
                    if let Some(last) = specs.last() {
                        promises_import_close = Some(last.span().end);
                    }
                }
            }

            if !already_imported_async {
                if let Some(pos) = promises_import_close {
                    edits.push(TextReplacement { file: cx.file, start: pos, end: pos, text: format!(", {async_name}") });
                } else {
                    let ins = header_insert_offset(cx.text) as u32;
                    let nl = newline(cx.text);
                    edits.push(TextReplacement {
                        file: cx.file,
                        start: ins,
                        end: ins,
                        text: format!("import {{ {async_name} }} from '{fs_specifier_prefix}/promises';{nl}"),
                    });
                }
            }

            let raw = if sync_name == "existsSync" {
                format!("await {async_name}({args_src}).then(() => true, () => false)")
            } else {
                format!("await {async_name}({args_src})")
            };
            let call_text = if wrap_parens { format!("({raw})") } else { raw };
            edits.push(TextReplacement { file: cx.file, start: call.span.start, end: call.span.end, text: call_text });

            return make_candidate(
                cx,
                "sync-io-to-fs-promises",
                format!("replace blocking `{sync_name}` with async `{async_name}` at {}:{}", cx.path, line_num(cx.text, call.span.start)),
                edits,
                None,
                false,
            )
            .into_iter()
            .collect();
        }
        Vec::new()
    })
    .unwrap_or_default()
}

fn remove_list_item_bounds(text: &str, start: usize, end: usize) -> (usize, usize) {
    let bytes = text.as_bytes();
    let mut e = end;
    while e < bytes.len() && matches!(bytes[e], b' ' | b'\t') {
        e += 1;
    }
    if e < bytes.len() && bytes[e] == b',' {
        e += 1;
        while e < bytes.len() && matches!(bytes[e], b' ' | b'\t') {
            e += 1;
        }
        return (start, e);
    }
    let mut s = start;
    while s > 0 && matches!(bytes[s - 1], b' ' | b'\t') {
        s -= 1;
    }
    if s > 0 && bytes[s - 1] == b',' {
        s -= 1;
        return (s, end);
    }
    (start, end)
}

// ============================================================================
// 15. The 7 Promise-Correctness Rules
// ============================================================================

/// `async-promise-executor` (P1)
pub fn fix_async_promise_executor(cx: &FileRewriteCx, span: (u32, u32)) -> Vec<RewriteCandidate> {
    with_nodes_semantic(cx.path, cx.text, |_, semantic| {
        let mut out = Vec::new();
        let Some(node) = innermost_node(semantic, span) else {
            return out;
        };
        let new_id = std::iter::once(node)
            .chain(semantic.nodes().ancestor_ids(node))
            .find(|&id| matches!(semantic.nodes().kind(id), AstKind::NewExpression(_)));
        let Some(new_id) = new_id else {
            return out;
        };
        let AstKind::NewExpression(new_expr) = semantic.nodes().kind(new_id) else {
            return out;
        };
        let Some(exec) = new_expr.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression) else {
            return out;
        };
        let (params, body_src, fn_id) = match exec {
            Expression::ArrowFunctionExpression(f) if f.r#async => {
                let body = match &f.body {
                    ArrowFunctionBody::FunctionBody(b) => b.span.source_text(cx.text).to_string(),
                    other => {
                        let Some(e) = other.as_expression() else { return out };
                        format!("{{ return {}; }}", e.span().source_text(cx.text))
                    }
                };
                (&f.params, body, f.node_id.get())
            }
            Expression::FunctionExpression(f) if f.r#async => {
                let Some(b) = &f.body else { return out };
                (&f.params, b.span.source_text(cx.text).to_string(), f.node_id.get())
            }
            _ => return out,
        };
        let resolve_sym = params.items.first().and_then(|p| p.pattern.get_binding_identifier()).and_then(|id| id.symbol_id.get());
        let reject_sym = params.items.get(1).and_then(|p| p.pattern.get_binding_identifier()).and_then(|id| id.symbol_id.get());
        let resolve_used = resolve_sym.is_some_and(|s| semantic.scoping().get_resolved_references(s).next().is_some());
        let reject_used = reject_sym.is_some_and(|s| semantic.scoping().get_resolved_references(s).next().is_some());

        // Variant 1: If neither `resolve` nor `reject` is used, replace with `(async () => { ... })()`
        if !resolve_used && !reject_used {
            let iife = format!("(async () => {body_src})()");
            if let Some(c) = make_candidate(
                cx,
                "async-promise-executor-iife",
                format!(
                    "replace unused `new Promise(async ...)` with async IIFE at {}:{}",
                    cx.path,
                    line_num(cx.text, new_expr.span.start)
                ),
                vec![TextReplacement { file: cx.file, start: new_expr.span.start, end: new_expr.span.end, text: iife }],
                None,
                false,
            ) {
                out.push(c);
            }
        }

        // Variant 2 (general, sound for all async executors):
        // `new Promise((resolve, reject) => { void (async () => { body })().catch(reject); })`
        let res_name = params.items.first().and_then(|p| p.pattern.get_binding_identifier()).map_or("_resolve", |id| id.name.as_str());
        let rej_name = params.items.get(1).and_then(|p| p.pattern.get_binding_identifier()).map_or("reject", |id| id.name.as_str());
        let has_await = !own_awaits(semantic, fn_id).is_empty();
        let inner_fn = if has_await {
            format!("void (async () => {body_src})().catch({rej_name});")
        } else {
            // No await inside async executor: stripping `async` suffices and avoids `async-without-await`!
            if let Some((as_s, as_e)) = async_keyword_range(semantic, cx.text, fn_id)
                && let Some(c) = make_candidate(
                    cx,
                    "async-promise-executor-strip-async",
                    format!("remove unnecessary `async` from Promise executor at {}:{}", cx.path, line_num(cx.text, new_expr.span.start)),
                    vec![TextReplacement { file: cx.file, start: as_s, end: as_e, text: String::new() }],
                    None,
                    false,
                )
            {
                out.push(c);
                return out;
            }
            return out;
        };
        let type_args = new_expr.type_arguments.as_ref().map_or("", |t| t.span.source_text(cx.text));
        let wrapped = format!("new Promise{type_args}(({res_name}, {rej_name}) => {{ {inner_fn} }})");
        if let Some(c) = make_candidate(
            cx,
            "async-promise-executor-catch-reject",
            format!(
                "keep Promise executor synchronous and forward async errors to `{rej_name}` at {}:{}",
                cx.path,
                line_num(cx.text, new_expr.span.start)
            ),
            vec![TextReplacement { file: cx.file, start: new_expr.span.start, end: new_expr.span.end, text: wrapped }],
            None,
            false,
        ) {
            out.push(c);
        }
        out
    })
    .unwrap_or_default()
}

/// `promise-constructor-antipattern` (P1)
pub fn fix_promise_constructor_antipattern(cx: &FileRewriteCx, span: (u32, u32)) -> Vec<RewriteCandidate> {
    // First try unwrapping forwarding `new Promise((res, rej) => p.then(res, rej))` -> `p`
    let unwrapped = with_nodes_semantic(cx.path, cx.text, |_, semantic| {
        let node = innermost_node(semantic, span)?;
        let new_id = std::iter::once(node)
            .chain(semantic.nodes().ancestor_ids(node))
            .find(|&id| matches!(semantic.nodes().kind(id), AstKind::NewExpression(_)))?;
        let AstKind::NewExpression(new_expr) = semantic.nodes().kind(new_id) else {
            return None;
        };
        let exec = new_expr.arguments.first().and_then(Argument::as_expression)?.get_inner_expression();
        let inner_expr = match exec {
            Expression::ArrowFunctionExpression(f) if !f.r#async => match &f.body {
                ArrowFunctionBody::FunctionBody(b) => match b.statements.as_slice() {
                    [Statement::ExpressionStatement(s)] => Some(&s.expression),
                    _ => None,
                },
                other => other.as_expression(),
            },
            Expression::FunctionExpression(f) if !f.r#async => match f.body.as_ref()?.statements.as_slice() {
                [Statement::ExpressionStatement(s)] => Some(&s.expression),
                _ => None,
            },
            _ => None,
        }?;
        let Expression::CallExpression(call) = inner_expr.without_parentheses() else {
            return None;
        };
        let Expression::StaticMemberExpression(member) = &call.callee else {
            return None;
        };
        let forwarded = match member.property.name.as_str() {
            "then" => &member.object,
            "catch" => match member.object.without_parentheses() {
                Expression::CallExpression(inner_call) => match &inner_call.callee {
                    Expression::StaticMemberExpression(inner_m) if inner_m.property.name == "then" => &inner_m.object,
                    _ => return None,
                },
                _ => return None,
            },
            _ => return None,
        };
        let forwarded_text = forwarded.span().source_text(cx.text).to_string();
        make_candidate(
            cx,
            "promise-constructor-unwrap",
            format!(
                "return the existing promise directly instead of wrapping in `new Promise` at {}:{}",
                cx.path,
                line_num(cx.text, new_expr.span.start)
            ),
            vec![TextReplacement { file: cx.file, start: new_expr.span.start, end: new_expr.span.end, text: forwarded_text }],
            None,
            false,
        )
    })
    .flatten();
    if let Some(c) = unwrapped {
        return vec![c];
    }
    fix_async_promise_executor(cx, span)
}

/// `promise-executor-return` (P1)
pub fn fix_promise_executor_return(cx: &FileRewriteCx, span: (u32, u32)) -> Vec<RewriteCandidate> {
    with_nodes_semantic(cx.path, cx.text, |_, semantic| {
        let mut out = Vec::new();
        let Some(node) = innermost_node(semantic, span) else {
            return out;
        };
        let new_id = std::iter::once(node).chain(semantic.nodes().ancestor_ids(node)).find(|&id| {
            matches!(semantic.nodes().kind(id), AstKind::NewExpression(n)
                if matches!(n.callee.get_inner_expression(), Expression::Identifier(i) if i.name == "Promise"))
        });
        let Some(new_id) = new_id else {
            return out;
        };
        let AstKind::NewExpression(new_expr) = semantic.nodes().kind(new_id) else {
            return out;
        };
        let Some(exec) = new_expr.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression) else {
            return out;
        };
        let params: &FormalParameters = match exec {
            Expression::ArrowFunctionExpression(f) => &f.params,
            Expression::FunctionExpression(f) => &f.params,
            _ => return out,
        };
        let resolve_name = params.items.first().and_then(|p| p.pattern.get_binding_identifier()).map(|id| id.name.as_str());
        let settlers: Vec<&str> =
            params.items.iter().take(2).filter_map(|p| p.pattern.get_binding_identifier()).map(|id| id.name.as_str()).collect();

        // Case A: Concise arrow executor `new Promise((resolve) => expr)`
        if let Expression::ArrowFunctionExpression(arrow) = exec
            && let Some(expr) = arrow.body.as_expression()
        {
            let expr_span = expr.span();
            let expr_text = expr_span.source_text(cx.text);
            let uses_settler = settlers.iter().any(|s| super::contains_ident(expr_text, s));
            if uses_settler {
                // e.g. `new Promise((resolve) => setTimeout(resolve, 100))` -> `{ setTimeout(resolve, 100); }`
                if let Some(c) = make_candidate(
                    cx,
                    "promise-executor-return-block",
                    format!("wrap Promise executor expression in block body at {}:{}", cx.path, line_num(cx.text, expr_span.start)),
                    vec![TextReplacement {
                        file: cx.file,
                        start: expr_span.start,
                        end: expr_span.end,
                        text: format!("{{ {expr_text}; }}"),
                    }],
                    None,
                    false,
                ) {
                    out.push(c);
                }
            } else {
                // e.g. `new Promise((resolve) => value)` -> `Promise.resolve(value)`
                if let Some(c) = make_candidate(
                    cx,
                    "promise-executor-return-promise-resolve",
                    format!(
                        "replace `new Promise` returning value with `Promise.resolve` at {}:{}",
                        cx.path,
                        line_num(cx.text, new_expr.span.start)
                    ),
                    vec![TextReplacement {
                        file: cx.file,
                        start: new_expr.span.start,
                        end: new_expr.span.end,
                        text: format!("Promise.resolve({expr_text})"),
                    }],
                    None,
                    false,
                ) {
                    out.push(c);
                }
            }
            return out;
        }

        // Case B: `return expr;` inside block executor
        let ret_id = std::iter::once(node)
            .chain(semantic.nodes().ancestor_ids(node))
            .find(|&id| matches!(semantic.nodes().kind(id), AstKind::ReturnStatement(_)));
        let Some(ret_id) = ret_id else {
            return out;
        };
        let AstKind::ReturnStatement(ret) = semantic.nodes().kind(ret_id) else {
            return out;
        };
        let Some(arg) = &ret.argument else {
            return out;
        };
        let arg_text = arg.span().source_text(cx.text);
        let uses_settler = settlers.iter().any(|s| super::contains_ident(arg_text, s));
        let is_tail = enclosing_fn_node(semantic, ret_id).is_some_and(|f| is_tail_statement(semantic, f, ret.span));
        let in_single_stmt_branch = matches!(
            semantic.nodes().parent_kind(ret_id),
            AstKind::IfStatement(_) | AstKind::ForStatement(_) | AstKind::ForOfStatement(_) | AstKind::WhileStatement(_)
        );
        let replacement = if uses_settler {
            if is_tail {
                format!("{arg_text};")
            } else if in_single_stmt_branch {
                format!("{{ {arg_text}; return; }}")
            } else {
                format!("{arg_text}; return;")
            }
        } else if let Some(res) = resolve_name {
            if is_tail {
                format!("{res}({arg_text});")
            } else if in_single_stmt_branch {
                format!("{{ {res}({arg_text}); return; }}")
            } else {
                format!("{res}({arg_text}); return;")
            }
        } else if is_tail {
            format!("{arg_text};")
        } else if in_single_stmt_branch {
            format!("{{ {arg_text}; return; }}")
        } else {
            format!("{arg_text}; return;")
        };
        if let Some(c) = make_candidate(
            cx,
            "promise-executor-return-settle",
            format!("settle Promise instead of returning from executor at {}:{}", cx.path, line_num(cx.text, ret.span.start)),
            vec![TextReplacement { file: cx.file, start: ret.span.start, end: ret.span.end, text: replacement }],
            None,
            false,
        ) {
            out.push(c);
        }
        out
    })
    .unwrap_or_default()
}

/// `promise-finally-return-value` (P1)
pub fn fix_promise_finally_return_value(cx: &FileRewriteCx, span: (u32, u32)) -> Vec<RewriteCandidate> {
    with_nodes_semantic(cx.path, cx.text, |_, semantic| {
        let Some(node) = innermost_node(semantic, span) else {
            return Vec::new();
        };
        // Case A: `return expr;` inside `.finally(() => { ... return expr; })`
        if let Some(ret_id) = std::iter::once(node)
            .chain(semantic.nodes().ancestor_ids(node))
            .find(|&id| matches!(semantic.nodes().kind(id), AstKind::ReturnStatement(_)))
            && let AstKind::ReturnStatement(ret) = semantic.nodes().kind(ret_id)
            && let Some(arg) = &ret.argument
        {
            let is_tail = enclosing_fn_node(semantic, ret_id).is_some_and(|f| is_tail_statement(semantic, f, ret.span));
            let is_pure = matches!(
                arg.get_inner_expression(),
                Expression::Identifier(_)
                    | Expression::NumericLiteral(_)
                    | Expression::StringLiteral(_)
                    | Expression::BooleanLiteral(_)
                    | Expression::NullLiteral(_)
            );
            let rep = if is_pure && is_tail {
                let (ds, de) = statement_deletion_bounds(cx.text, ret.span.start as usize, ret.span.end as usize);
                TextReplacement { file: cx.file, start: ds as u32, end: de as u32, text: String::new() }
            } else if is_pure {
                TextReplacement { file: cx.file, start: ret.span.start, end: ret.span.end, text: "return;".to_string() }
            } else {
                let arg_text = arg.span().source_text(cx.text);
                let text = if is_tail { format!("{arg_text};") } else { format!("{arg_text}; return;") };
                TextReplacement { file: cx.file, start: ret.span.start, end: ret.span.end, text }
            };
            return make_candidate(
                cx,
                "promise-finally-drop-return",
                format!("drop ignored return value in `.finally` callback at {}:{}", cx.path, line_num(cx.text, ret.span.start)),
                vec![rep],
                None,
                false,
            )
            .into_iter()
            .collect();
        }

        // Case B: Concise arrow `.finally(() => cleanup())` -> `.finally(() => { cleanup(); })`
        if let Some(arrow_id) = std::iter::once(node)
            .chain(semantic.nodes().ancestor_ids(node))
            .find(|&id| matches!(semantic.nodes().kind(id), AstKind::ArrowFunctionExpression(_)))
            && let AstKind::ArrowFunctionExpression(arrow) = semantic.nodes().kind(arrow_id)
            && let Some(expr) = arrow.body.as_expression()
        {
            let expr_span = expr.span();
            let expr_text = expr_span.source_text(cx.text);
            let rep = TextReplacement { file: cx.file, start: expr_span.start, end: expr_span.end, text: format!("{{ {expr_text}; }}") };
            return make_candidate(
                cx,
                "promise-finally-block-body",
                format!(
                    "wrap `.finally` expression in block body to discard return value at {}:{}",
                    cx.path,
                    line_num(cx.text, expr_span.start)
                ),
                vec![rep],
                None,
                false,
            )
            .into_iter()
            .collect();
        }
        Vec::new()
    })
    .unwrap_or_default()
}

/// `invalid-promise-combinator-args` (P1)
pub fn fix_invalid_promise_combinator_args(cx: &FileRewriteCx, span: (u32, u32)) -> Vec<RewriteCandidate> {
    with_nodes_semantic(cx.path, cx.text, |_, semantic| {
        let Some(node) = innermost_node(semantic, span) else {
            return Vec::new();
        };
        let call_id = std::iter::once(node)
            .chain(semantic.nodes().ancestor_ids(node))
            .find(|&id| matches!(semantic.nodes().kind(id), AstKind::CallExpression(_)));
        let Some(call_id) = call_id else {
            return Vec::new();
        };
        let AstKind::CallExpression(call) = semantic.nodes().kind(call_id) else {
            return Vec::new();
        };
        let (start, end, replacement) = match call.arguments.as_slice() {
            [] => {
                // `Promise.all()` -> `Promise.all([])`
                let Some(open) = cx.text[call.callee.span().end as usize..call.span.end as usize].find('(') else {
                    return Vec::new();
                };
                let ins = call.callee.span().end as usize + open + 1;
                (ins as u32, ins as u32, "[]".to_string())
            }
            [only] => {
                let sp = only.span();
                let raw = sp.source_text(cx.text);
                match only.as_expression().map(Expression::get_inner_expression) {
                    Some(Expression::ObjectExpression(_)) => (sp.start, sp.end, format!("Object.values({raw})")),
                    _ => (sp.start, sp.end, format!("[{raw}]")),
                }
            }
            [first, .., last] => {
                let s = first.span().start;
                let e = last.span().end;
                (s, e, format!("[{}]", &cx.text[s as usize..e as usize]))
            }
        };
        make_candidate(
            cx,
            "invalid-promise-combinator-wrap-array",
            format!("pass an array iterable to Promise combinator at {}:{}", cx.path, line_num(cx.text, call.span.start)),
            vec![TextReplacement { file: cx.file, start, end, text: replacement }],
            None,
            false,
        )
        .into_iter()
        .collect()
    })
    .unwrap_or_default()
}

/// `duplicate-settlement` (P2)
pub fn fix_duplicate_settlement(cx: &FileRewriteCx, span: (u32, u32)) -> Vec<RewriteCandidate> {
    with_nodes_semantic(cx.path, cx.text, |_, semantic| {
        let Some(node) = innermost_node(semantic, span) else {
            return Vec::new();
        };
        let block_id = semantic
            .nodes()
            .ancestor_ids(node)
            .find(|&id| matches!(semantic.nodes().kind(id), AstKind::BlockStatement(_) | AstKind::FunctionBody(_)));
        let Some(block_id) = block_id else {
            return Vec::new();
        };
        let stmts: &[Statement] = match semantic.nodes().kind(block_id) {
            AstKind::BlockStatement(b) => &b.body,
            AstKind::FunctionBody(b) => &b.statements,
            _ => return Vec::new(),
        };
        let Some(second_idx) = stmts.iter().position(|s| s.span().start <= span.0 && span.1 <= s.span().end) else {
            return Vec::new();
        };
        let new_id = semantic.nodes().ancestor_ids(block_id).find(|&id| {
            matches!(semantic.nodes().kind(id), AstKind::NewExpression(n)
                if matches!(n.callee.get_inner_expression(), Expression::Identifier(i) if i.name == "Promise"))
        });
        let Some(new_id) = new_id else {
            return Vec::new();
        };
        let AstKind::NewExpression(new_expr) = semantic.nodes().kind(new_id) else {
            return Vec::new();
        };
        let settlers: Vec<&str> = match new_expr.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression) {
            Some(Expression::ArrowFunctionExpression(f)) => {
                f.params.items.iter().take(2).filter_map(|p| p.pattern.get_binding_identifier()).map(|id| id.name.as_str()).collect()
            }
            Some(Expression::FunctionExpression(f)) => {
                f.params.items.iter().take(2).filter_map(|p| p.pattern.get_binding_identifier()).map(|id| id.name.as_str()).collect()
            }
            _ => return Vec::new(),
        };

        // Check preceding statements in this block:
        // Case A: Preceding `if (...) { reject(e); }` or `if (...) reject(e);` without `return` -> add `return;` inside the `if`!
        let mut if_edits = Vec::new();
        let mut has_unconditional_prior = false;
        for prior in &stmts[..second_idx] {
            match prior {
                Statement::IfStatement(if_stmt) if if_stmt.alternate.is_none() => match &if_stmt.consequent {
                    Statement::BlockStatement(b) => {
                        let has_settle = b.body.iter().any(|s| stmt_is_settle(s, &settlers));
                        let has_exit = b.body.iter().any(|s| matches!(s, Statement::ReturnStatement(_) | Statement::ThrowStatement(_)));
                        if has_settle
                            && !has_exit
                            && let Some(last) = b.body.last()
                        {
                            let ind = line_indent(cx.text, last.span().start as usize);
                            let nl = newline(cx.text);
                            if_edits.push(TextReplacement {
                                file: cx.file,
                                start: last.span().end,
                                end: last.span().end,
                                text: format!("{nl}{ind}return;"),
                            });
                        }
                    }
                    s if stmt_is_settle(s, &settlers) => {
                        let raw = s.span().source_text(cx.text).trim_end_matches(';');
                        if_edits.push(TextReplacement {
                            file: cx.file,
                            start: s.span().start,
                            end: s.span().end,
                            text: format!("{{ {raw}; return; }}"),
                        });
                    }
                    _ => {}
                },
                s if stmt_is_settle(s, &settlers) => has_unconditional_prior = true,
                _ => {}
            }
        }

        if !has_unconditional_prior && !if_edits.is_empty() {
            return make_candidate(
                cx,
                "duplicate-settlement-return-in-branch",
                format!(
                    "return immediately after conditional settlement at {}:{}",
                    cx.path,
                    line_num(cx.text, stmts[second_idx].span().start)
                ),
                if_edits,
                None,
                false,
            )
            .into_iter()
            .collect();
        }

        // Case B: Unconditional prior settlement -> remove dead duplicate second settlement statement
        if has_unconditional_prior {
            let sp = stmts[second_idx].span();
            let (ds, de) = statement_deletion_bounds(cx.text, sp.start as usize, sp.end as usize);
            return make_candidate(
                cx,
                "duplicate-settlement-remove-dead",
                format!("remove unreachable duplicate settlement at {}:{}", cx.path, line_num(cx.text, sp.start)),
                vec![TextReplacement { file: cx.file, start: ds as u32, end: de as u32, text: String::new() }],
                None,
                false,
            )
            .into_iter()
            .collect();
        }
        Vec::new()
    })
    .unwrap_or_default()
}

fn stmt_is_settle(stmt: &Statement, settlers: &[&str]) -> bool {
    let Statement::ExpressionStatement(s) = stmt else {
        return false;
    };
    let Expression::CallExpression(call) = s.expression.get_inner_expression() else {
        return false;
    };
    matches!(call.callee.get_inner_expression(), Expression::Identifier(id) if settlers.contains(&id.name.as_str()))
}

/// `reject-non-error` (P2)
pub fn fix_reject_non_error(cx: &FileRewriteCx, span: (u32, u32)) -> Vec<RewriteCandidate> {
    with_nodes_semantic(cx.path, cx.text, |_, semantic| {
        let Some(node) = innermost_node(semantic, span) else {
            return Vec::new();
        };
        let call_id = std::iter::once(node)
            .chain(semantic.nodes().ancestor_ids(node))
            .find(|&id| matches!(semantic.nodes().kind(id), AstKind::CallExpression(_)));
        let Some(call_id) = call_id else {
            return Vec::new();
        };
        let AstKind::CallExpression(call) = semantic.nodes().kind(call_id) else {
            return Vec::new();
        };
        let (start, end, replacement) = match call.arguments.first().and_then(Argument::as_expression) {
            None => {
                let Some(open) = cx.text[call.callee.span().end as usize..call.span.end as usize].find('(') else {
                    return Vec::new();
                };
                let ins = (call.callee.span().end as usize + open + 1) as u32;
                (ins, ins, "new Error('Promise rejected')".to_string())
            }
            Some(arg) => {
                let sp = arg.span();
                let raw = sp.source_text(cx.text);
                let inner = arg.get_inner_expression();
                let is_string = matches!(inner, Expression::StringLiteral(_) | Expression::TemplateLiteral(_))
                    || cx
                        .facts
                        .oracle_types
                        .get(&(sp.start, sp.end))
                        .is_some_and(|ot| ot.declared.is_some_and(|(t, _)| t == crate::model::TyTag::String));
                let wrapped = if is_string { format!("new Error({raw})") } else { format!("new Error(String({raw}))") };
                (sp.start, sp.end, wrapped)
            }
        };
        make_candidate(
            cx,
            "reject-non-error-wrap-error",
            format!("wrap rejection reason in `new Error(...)` at {}:{}", cx.path, line_num(cx.text, call.span.start)),
            vec![TextReplacement { file: cx.file, start, end, text: replacement }],
            None,
            false,
        )
        .into_iter()
        .collect()
    })
    .unwrap_or_default()
}

// ============================================================================
// 16. N15: async-read-before-await-ordering (P1)
// ============================================================================

/// Detect & reorder `const title = ctx.title; await runHooks(ctx); use(title)` when `runHooks`
/// mutates `ctx` (proved via `Program.summaries`) and `title` is read ONLY after the `await`.
pub fn detect_and_fix_read_before_await(cx: &FileRewriteCx, mutating_calls: &[MutatingCallSite]) -> Vec<((u32, u32), RewriteCandidate)> {
    if mutating_calls.is_empty() {
        return Vec::new();
    }
    let call_map: BTreeMap<(u32, u32), &MutatingCallSite> = mutating_calls.iter().map(|m| (m.call_span, m)).collect();
    with_nodes_semantic(cx.path, cx.text, |_, semantic| {
        let mut out = Vec::new();
        for node in semantic.nodes().iter() {
            let stmts: &[Statement] = match node.kind() {
                AstKind::BlockStatement(b) => &b.body,
                AstKind::FunctionBody(b) => &b.statements,
                _ => continue,
            };
            let Some(fn_node) = enclosing_fn_node(semantic, node.id())
                .or_else(|| is_fn_kind(&semantic.nodes().parent_kind(node.id())).then(|| semantic.nodes().parent_id(node.id())))
            else {
                continue;
            };
            if !fn_is_async(semantic, fn_node) || stmts.len() < 3 {
                continue;
            }
            for read_idx in 0..stmts.len() - 2 {
                let Some((obj_sym, prop_chain, declared_syms)) = extract_pure_prop_read(semantic, &stmts[read_idx]) else {
                    continue;
                };
                if declared_syms.is_empty() {
                    continue;
                }
                let read_span = stmts[read_idx].span();

                // Find an `await` statement later in the same block whose call mutates `obj_sym`.
                let mut target_await_idx = None;
                for (await_idx, stmt) in stmts.iter().enumerate().skip(read_idx + 1) {
                    if stmt_has_mutating_await_on(semantic, stmt.span(), obj_sym, &prop_chain, &call_map) {
                        target_await_idx = Some(await_idx);
                        break;
                    }
                }
                let Some(await_idx) = target_await_idx else {
                    continue;
                };
                let await_span = stmts[await_idx].span();

                // Verify ALL references to every declared binding occur strictly AFTER `await_span.end`.
                let mut any_use = false;
                let mut all_uses_after = true;
                for &sym in &declared_syms {
                    for r in semantic.scoping().get_resolved_references(sym) {
                        any_use = true;
                        let rspan = semantic.nodes().kind(r.node_id()).span();
                        if rspan.start < await_span.end {
                            all_uses_after = false;
                            break;
                        }
                    }
                    if !all_uses_after {
                        break;
                    }
                }
                if !any_use || !all_uses_after {
                    continue;
                }

                // Ensure `obj_sym` itself is NOT reassigned between `read_span.end` and `await_span.end`.
                let obj_reassigned = semantic.scoping().get_resolved_references(obj_sym).any(|r| {
                    if !r.is_write() {
                        return false;
                    }
                    let rsp = semantic.nodes().kind(r.node_id()).span();
                    rsp.start >= read_span.end && rsp.end <= await_span.end
                });
                if obj_reassigned {
                    continue;
                }

                // Reorder: delete `read_stmt` and insert it right after `await_stmt`.
                let (del_start, del_end) = statement_deletion_bounds(cx.text, read_span.start as usize, read_span.end as usize);
                let read_src = read_span.source_text(cx.text);
                let indent = line_indent(cx.text, await_span.start as usize);
                let nl = newline(cx.text);
                let edits = vec![
                    TextReplacement { file: cx.file, start: del_start as u32, end: del_end as u32, text: String::new() },
                    TextReplacement { file: cx.file, start: await_span.end, end: await_span.end, text: format!("{nl}{indent}{read_src}") },
                ];
                if let Some(c) = make_candidate(
                    cx,
                    "async-read-before-await-reorder",
                    format!("move mutable property read after mutating `await` at {}:{}", cx.path, line_num(cx.text, read_span.start)),
                    edits,
                    None,
                    false,
                ) {
                    out.push(((read_span.start, read_span.end), c));
                }
            }
        }
        out
    })
    .unwrap_or_default()
}

/// Match `const x = obj.prop` (or `const x = obj.a.b` or `const { prop } = obj`) with a pure read.
fn extract_pure_prop_read(semantic: &Semantic, stmt: &Statement) -> Option<(SymbolId, Vec<String>, Vec<SymbolId>)> {
    let Statement::VariableDeclaration(v) = stmt else {
        return None;
    };
    if v.kind == VariableDeclarationKind::Var || v.declarations.len() != 1 {
        return None;
    }
    let decl = &v.declarations[0];
    let init = decl.init.as_ref()?.get_inner_expression();
    let declared_syms: Vec<SymbolId> = decl.id.get_binding_identifiers().iter().filter_map(|b| b.symbol_id.get()).collect();

    // Case 1: `const { prop } = obj`
    if let BindingPattern::ObjectPattern(obj_pat) = &decl.id
        && let Expression::Identifier(id) = init
    {
        let sym = id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id())?;
        let mut props = Vec::new();
        for p in &obj_pat.properties {
            if let Some(name) = p.key.static_name().and_then(|n| n.as_str().map(str::to_string)) {
                props.push(name);
            }
        }
        return Some((sym, props, declared_syms));
    }

    // Case 2: `const x = obj.prop` / `const x = obj.a.b`
    let mut chain = Vec::new();
    let mut cur = init;
    while let Expression::StaticMemberExpression(m) = cur {
        chain.push(m.property.name.to_string());
        cur = m.object.get_inner_expression();
    }
    if chain.is_empty() {
        return None;
    }
    chain.reverse();
    let Expression::Identifier(root_id) = cur else {
        return None;
    };
    let sym = root_id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id())?;
    Some((sym, chain, declared_syms))
}

fn stmt_has_mutating_await_on(
    semantic: &Semantic,
    stmt_span: Span,
    obj_sym: SymbolId,
    read_props: &[String],
    call_map: &BTreeMap<(u32, u32), &MutatingCallSite>,
) -> bool {
    let mut has_await = false;
    let mut mutates_obj = false;
    for n in semantic.nodes().iter() {
        let sp = n.kind().span();
        if !stmt_span.contains_inclusive(sp) {
            continue;
        }
        if matches!(n.kind(), AstKind::AwaitExpression(_)) {
            has_await = true;
        }
        if let AstKind::CallExpression(call) = n.kind()
            && let Some(site) = call_map.get(&(call.span.start, call.span.end))
        {
            // Check mutated arguments
            for (arg_idx, mut_path) in &site.mutated_args {
                if let Some(arg) = call.arguments.get(*arg_idx).and_then(Argument::as_expression)
                    && is_ident_of(semantic, arg, obj_sym)
                    && paths_overlap(mut_path, read_props)
                {
                    mutates_obj = true;
                }
            }
            // Check mutated `this` receiver (`await obj.runHooks()`)
            if site.mutates_this
                && let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
                && is_ident_of(semantic, &m.object, obj_sym)
            {
                mutates_obj = true;
            }
        }
    }
    has_await && mutates_obj
}

fn paths_overlap(mut_path: &[String], read_props: &[String]) -> bool {
    if mut_path.is_empty() || read_props.is_empty() {
        return true;
    }
    mut_path.iter().any(|mp| read_props.iter().any(|rp| rp == mp))
}

fn line_num(text: &str, byte_offset: u32) -> u32 {
    let end = (byte_offset as usize).min(text.len());
    text.as_bytes()[..end].iter().filter(|&&b| b == b'\n').count() as u32 + 1
}

// Keep unused-import lint happy when helpers from `super` are used transitively.
#[allow(dead_code, reason = "compile-time check that line_start stays accessible")]
fn _ensure_helpers(text: &str) -> usize {
    line_start(text, 0)
}
