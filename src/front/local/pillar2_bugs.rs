//! Pillar 2: six first-principles local bug provers targeting high-impact real-world defects:
//! - `promise-all-partial-resource-leak` (P1)
//! - `regexp-unescaped-dynamic-input` (P1)
//! - `stale-async-state-overwrite` (P1)
//! - `object-assign-proto-hijack` (P1)
//! - `date-month-zero-indexed-bug` (P2)
//! - `windows-drive-or-sep-slice` (P2)

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, ArrayExpressionElement, ArrowFunctionBody, AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern,
    CallExpression, Expression, ImportDeclarationSpecifier, LogicalOperator, ObjectPropertyKind, Statement, VariableDeclarationKind,
};
use oxc_semantic::{NodeId, SymbolId};
use oxc_span::{GetSpan, Span};
use std::collections::{BTreeMap, BTreeSet};

pub static PROMISE_ALL_PARTIAL_RESOURCE_LEAK: Rule = Rule {
    id: "promise-all-partial-resource-leak",
    summary: "`Promise.all(...)` allocating resources (files, connections, locks, temp dirs, browsers, servers) whose handles are only closed after `Promise.all` resolves: if any promise rejects, already-resolved resources leak",
    help: "use `Promise.allSettled(...)` and close every fulfilled resource before rethrowing, or track and release each opened handle on rejection",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_promise_all_partial_resource_leak),
    rewitness: None,
};

pub static REGEXP_UNESCAPED_DYNAMIC_INPUT: Rule = Rule {
    id: "regexp-unescaped-dynamic-input",
    summary: "`new RegExp(...)` interpolating a dynamic string (URL, path, prefix, host, name, key, word, delimiter) into a template or concatenation without escaping regex metacharacters",
    help: "escape dynamic segments (e.g. `RegExp.escape(x)` or `x.replace(/[.*+?^${}()|[\\]\\\\]/g, '\\\\$&')`) before passing them to `new RegExp(...)`",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_regexp_unescaped_dynamic_input),
    rewitness: None,
};

pub static STALE_ASYNC_STATE_OVERWRITE: Rule = Rule {
    id: "stale-async-state-overwrite",
    summary: "Reading shared/outer/`this` state before an `await` and writing back a value derived from that pre-await snapshot after `await` without re-reading or synchronizing, losing concurrent updates",
    help: "re-read the current state after `await` before computing the write, or guard the read-modify-write with a lock/mutex/version check",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_stale_async_state_overwrite),
    rewitness: None,
};

pub static OBJECT_ASSIGN_PROTO_HIJACK: Rule = Rule {
    id: "object-assign-proto-hijack",
    summary: "`Object.assign(target, src)` or `Object.defineProperties(target, src)` copying directly from `JSON.parse(...)` or an HTTP request body into a normal object without filtering `__proto__`/`constructor`/`prototype` or validating the schema",
    help: "validate the input with a schema (`zod`/`valibot`), strip `__proto__`/`constructor`/`prototype` keys (or use a `JSON.parse` reviver), or copy into `Object.create(null)`",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_object_assign_proto_hijack),
    rewitness: None,
};

pub static DATE_MONTH_ZERO_INDEXED_BUG: Rule = Rule {
    id: "date-month-zero-indexed-bug",
    summary: "Off-by-one 0-indexed `Date` month bug: `setMonth(12)`/`setUTCMonth(12)` overflowing to next year, formatting `getMonth()`/`getUTCMonth()` without `+ 1`, or comparing `getMonth() === 12`",
    help: "JS `Date` months are 0-indexed (`0..11`): pass `0..11` to `setMonth`, add `+ 1` before formatting `getMonth()`, and compare against `0..11`",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_date_month_zero_indexed_bug),
    rewitness: None,
};

pub static WINDOWS_DRIVE_OR_SEP_SLICE: Rule = Rule {
    id: "windows-drive-or-sep-slice",
    summary: "Cross-platform path slicing bug that breaks on Windows drive letters or `\\` separators: manually stripping `file://` with `.replace`/`.slice`, using `new URL(..., import.meta.url).pathname` as a filesystem path, or `.split('/')` on an unnormalized OS path",
    help: "use `fileURLToPath(url)` for `file://` URLs and `path.sep` / `path.parse()` or `.replaceAll('\\\\', '/')` before splitting OS paths",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_windows_drive_or_sep_slice),
    rewitness: None,
};

// ---------------------------------------------------------------------------
// Shared AST helpers
// ---------------------------------------------------------------------------

fn symbol_of(cx: &Cx, expr: &Expression) -> Option<SymbolId> {
    let Expression::Identifier(id) = expr.get_inner_expression() else { return None };
    id.reference_id.get().and_then(|r| cx.semantic.scoping().get_reference(r).symbol_id())
}

fn local_initializer<'a>(cx: &Cx<'_, 'a>, sym: SymbolId) -> Option<&'a Expression<'a>> {
    let decl = cx.semantic.scoping().symbol_declaration(sym);
    let AstKind::VariableDeclarator(d) = cx.semantic.nodes().kind(decl) else { return None };
    d.init.as_ref()
}

fn contains_ident_token(haystack: &str, ident: &str) -> bool {
    if ident.is_empty() {
        return false;
    }
    let bytes = haystack.as_bytes();
    let is_id = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'$';
    for (idx, _) in haystack.match_indices(ident) {
        let left_ok = idx == 0 || !is_id(bytes[idx - 1]);
        let right = idx + ident.len();
        let right_ok = right == bytes.len() || !is_id(bytes[right]);
        if left_ok && right_ok {
            return true;
        }
    }
    false
}

fn is_numeric_zero(expr: &Expression) -> bool {
    matches!(expr.get_inner_expression(), Expression::NumericLiteral(n) if n.value == 0.0)
}

// ---------------------------------------------------------------------------
// Rule 1: promise-all-partial-resource-leak
// ---------------------------------------------------------------------------

const RESOURCE_ALLOCATORS: &[&str] = &[
    "open",
    "openSync",
    "createConnection",
    "connect",
    "acquire",
    "acquireLock",
    "lock",
    "createWriteStream",
    "createReadStream",
    "mkdtemp",
    "spawn",
    "launch",
    "newClient",
    "borrow",
    "startServer",
    "createServer",
    "getConnection",
    "newPage",
    "newContext",
    "newBrowser",
    "createSession",
    "createChannel",
    "createWorker",
];

const RESOURCE_CLEANUPS: &[&str] = &[
    "close",
    "release",
    "unlock",
    "destroy",
    "dispose",
    "end",
    "disconnect",
    "kill",
    "terminate",
    "quit",
    "rm",
    "rmdir",
    "unlink",
    "free",
    "abort",
    "stop",
    "shutdown",
    "returnResource",
];

const TRACKING_METHODS: &[&str] = &["push", "add", "use", "adopt", "defer", "register"];

fn is_resource_allocator(name: &str) -> bool {
    RESOURCE_ALLOCATORS.contains(&name)
}

fn is_cleanup_call_name(name: &str) -> bool {
    RESOURCE_CLEANUPS.contains(&name)
}

fn is_browser_window_open(callee: &Expression) -> bool {
    matches!(
        callee.get_inner_expression(),
        Expression::StaticMemberExpression(m)
            if m.property.name == "open"
                && matches!(
                    m.object.get_inner_expression(),
                    Expression::Identifier(id) if matches!(id.name.as_str(), "window" | "document" | "self" | "globalThis")
                )
    )
}

fn span_has_cleanup_call(cx: &Cx, span: Span) -> bool {
    cx.nodes().any(|n| {
        span.contains_inclusive(n.kind().span())
            && matches!(n.kind(), AstKind::CallExpression(call) if super::callee_name(&call.callee).is_some_and(is_cleanup_call_name))
    })
}

fn span_registers_resource(cx: &Cx, span: Span) -> bool {
    cx.nodes().any(|n| {
        span.contains_inclusive(n.kind().span())
            && matches!(
                n.kind(),
                AstKind::CallExpression(call)
                    if matches!(call.callee.get_inner_expression(), Expression::StaticMemberExpression(m) if TRACKING_METHODS.contains(&m.property.name.as_str()))
            )
    })
}

fn enclosing_has_catch_or_finally_cleanup(cx: &Cx, node: NodeId) -> bool {
    cx.ancestors(node).any(|(_, kind)| match kind {
        AstKind::TryStatement(t) => {
            t.handler.as_ref().is_some_and(|h| span_has_cleanup_call(cx, h.span))
                || t.finalizer.as_ref().is_some_and(|f| span_has_cleanup_call(cx, f.span))
        }
        _ => false,
    })
}

fn find_allocator_in_span<'a>(cx: &Cx<'_, 'a>, span: Span, owner_fn: Option<NodeId>) -> Option<&'a str> {
    for n in cx.nodes() {
        if !span.contains_inclusive(n.kind().span()) {
            continue;
        }
        if owner_fn.is_some() && cx.enclosing_function(n.id()) != owner_fn {
            continue;
        }
        let AstKind::CallExpression(call) = n.kind() else { continue };
        let Some(name) = super::callee_name(&call.callee) else { continue };
        if is_resource_allocator(name) && !is_browser_window_open(&call.callee) {
            return Some(name);
        }
    }
    None
}

fn expr_has_rejection_handler(expr: &Expression) -> bool {
    let mut cur = expr.get_inner_expression();
    while let Expression::CallExpression(call) = cur {
        let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { break };
        let prop = m.property.name.as_str();
        if prop == "catch" || (prop == "then" && call.arguments.len() >= 2) {
            return true;
        }
        cur = m.object.get_inner_expression();
    }
    false
}

fn elem_allocates_escaping_resource<'a>(cx: &Cx<'_, 'a>, expr: &'a Expression<'a>, depth: u8) -> Option<&'a str> {
    if depth > 2 {
        return None;
    }
    let inner = expr.get_inner_expression();
    if expr_has_rejection_handler(inner) {
        return None;
    }
    match inner {
        Expression::Identifier(_) => {
            let sym = symbol_of(cx, inner)?;
            let init = local_initializer(cx, sym)?;
            elem_allocates_escaping_resource(cx, init, depth + 1)
        }
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
                && m.property.name == "then"
            {
                if call.arguments.len() >= 2 || span_has_cleanup_call(cx, call.span) {
                    return None;
                }
                return elem_allocates_escaping_resource(cx, &m.object, depth + 1);
            }
            if matches!(call.callee.get_inner_expression(), Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_)) {
                let cb_span = call.callee.span();
                return (!span_has_cleanup_call(cx, cb_span)).then(|| find_allocator_in_span(cx, cb_span, None)).flatten();
            }
            let name = super::callee_name(&call.callee)?;
            (is_resource_allocator(name) && !is_browser_window_open(&call.callee)).then_some(name)
        }
        _ => None,
    }
}

fn check_map_callback_leak<'a>(cx: &Cx<'_, 'a>, call_node: NodeId, cb: &'a Expression<'a>) -> Option<&'a str> {
    match cb {
        Expression::ArrowFunctionExpression(arrow) => {
            let cb_span = arrow.body.span();
            let cb_node = cx.nodes().find(|n| n.kind().span() == arrow.span).map(|n| n.id());
            if matches!(arrow.body, ArrowFunctionBody::FunctionBody(_)) {
                let has_return = cx.nodes().any(|n| {
                    cb_span.contains_inclusive(n.kind().span())
                        && cx.enclosing_function(n.id()) == cb_node
                        && matches!(n.kind(), AstKind::ReturnStatement(r) if r.argument.is_some())
                });
                if !has_return {
                    return None;
                }
            }
            if span_has_cleanup_call(cx, cb_span)
                || (span_registers_resource(cx, cb_span) && enclosing_has_catch_or_finally_cleanup(cx, call_node))
            {
                return None;
            }
            let alloc_has_catch = cx.nodes().any(|n| {
                cb_span.contains_inclusive(n.kind().span())
                    && matches!(
                        n.kind(),
                        AstKind::CallExpression(c)
                            if matches!(c.callee.get_inner_expression(), Expression::StaticMemberExpression(sm) if sm.property.name == "catch")
                    )
            });
            if alloc_has_catch {
                return None;
            }
            find_allocator_in_span(cx, cb_span, cb_node)
        }
        Expression::FunctionExpression(func) => {
            let body = func.body.as_ref()?;
            let cb_span = body.span;
            let cb_node = cx.nodes().find(|n| n.kind().span() == func.span).map(|n| n.id());
            let has_return = cx.nodes().any(|n| {
                cb_span.contains_inclusive(n.kind().span())
                    && cx.enclosing_function(n.id()) == cb_node
                    && matches!(n.kind(), AstKind::ReturnStatement(r) if r.argument.is_some())
            });
            if !has_return
                || span_has_cleanup_call(cx, cb_span)
                || (span_registers_resource(cx, cb_span) && enclosing_has_catch_or_finally_cleanup(cx, call_node))
            {
                return None;
            }
            find_allocator_in_span(cx, cb_span, cb_node)
        }
        Expression::Identifier(_) | Expression::StaticMemberExpression(_) => {
            super::callee_name(cb).filter(|n| is_resource_allocator(n) && !is_browser_window_open(cb))
        }
        _ => None,
    }
}

fn check_promise_all_partial_resource_leak(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        if super::callee_chain(&call.callee).as_slice() != ["Promise", "all"] {
            continue;
        }
        let Some(first) = call.arguments.first().and_then(Argument::as_expression) else { continue };
        match first.get_inner_expression() {
            Expression::ArrayExpression(arr) => {
                let exprs: Vec<&Expression> = arr
                    .elements
                    .iter()
                    .filter_map(|el| match el {
                        ArrayExpressionElement::SpreadElement(_) | ArrayExpressionElement::Elision(_) => None,
                        other => other.as_expression(),
                    })
                    .collect();
                if exprs.len() < 2 {
                    continue;
                }
                if let Some(alloc) = exprs.iter().find_map(|e| elem_allocates_escaping_resource(cx, e, 0)) {
                    out.push(cx.finding(
                        &PROMISE_ALL_PARTIAL_RESOURCE_LEAK,
                        node.id(),
                        format!(
                            "`Promise.all([...])` allocates a resource via `{alloc}()` across multiple promises; if a sibling rejects, already-resolved handles leak"
                        ),
                    ));
                }
            }
            Expression::CallExpression(map_call) => {
                let Expression::StaticMemberExpression(m) = map_call.callee.get_inner_expression() else { continue };
                if m.property.name != "map" {
                    continue;
                }
                let Some(cb) = map_call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression) else {
                    continue;
                };
                if let Some(alloc) = check_map_callback_leak(cx, node.id(), cb) {
                    out.push(cx.finding(
                        &PROMISE_ALL_PARTIAL_RESOURCE_LEAK,
                        node.id(),
                        format!(
                            "`Promise.all(...map(...))` allocates a resource via `{alloc}()` per item without per-item cleanup; if any item rejects, already-opened resources leak"
                        ),
                    ));
                }
            }
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// Rule 2: regexp-unescaped-dynamic-input
// ---------------------------------------------------------------------------

const REGEX_FRAGMENT_WORDS: &[&str] = &[
    "regex",
    "regexp",
    "pattern",
    "patterns",
    "re",
    "rx",
    "glob",
    "source",
    "matcher",
    "expr",
    "expression",
    "flags",
    "group",
    "charclass",
    "quantifier",
    "anchor",
    "part",
    "parts",
    "fragment",
    "fragments",
];

const ESCAPED_HINT_WORDS: &[&str] = &["escape", "escaped", "quote", "quoted", "sanitize", "sanitized", "safe"];

const LITERAL_INPUT_WORDS: &[&str] = &[
    "url",
    "uri",
    "href",
    "origin",
    "path",
    "pathname",
    "prefix",
    "suffix",
    "host",
    "hostname",
    "route",
    "domain",
    "name",
    "filename",
    "basename",
    "dirname",
    "key",
    "word",
    "token",
    "delimiter",
    "delim",
    "sep",
    "separator",
    "ext",
    "extension",
    "file",
    "dir",
    "base",
    "id",
    "query",
    "search",
    "filter",
    "text",
    "str",
    "string",
    "input",
    "term",
    "keyword",
    "tag",
    "label",
    "slug",
    "user",
    "email",
    "header",
    "param",
    "arg",
    "segment",
    "branch",
    "version",
    "pkg",
    "package",
    "module",
    "scope",
    "namespace",
    "endpoint",
    "target",
    "root",
    "cwd",
    "folder",
    "alias",
    "symbol",
    "ident",
    "identifier",
    "command",
    "cmd",
    "title",
    "subject",
    "message",
    "line",
    "needle",
    "substr",
    "substring",
    "marker",
    "boundary",
    "placeholder",
    "field",
    "column",
    "table",
    "schema",
    "prop",
    "attr",
    "selector",
    "method",
    "scheme",
    "protocol",
    "port",
    "locale",
    "lang",
    "code",
    "char",
    "ch",
];

/// Returns true if a non-raw JS literal drops a regex escape (`\w`, `\.`, etc.), which `broken-regex` owns.
fn raw_has_lost_regex_escape(raw: &str) -> bool {
    let bytes = raw.as_bytes();
    let mut i = 0;
    while i + 1 < bytes.len() {
        if bytes[i] == b'\\' {
            if matches!(
                bytes[i + 1],
                b'w' | b'W'
                    | b'd'
                    | b'D'
                    | b's'
                    | b'S'
                    | b'B'
                    | b'.'
                    | b'+'
                    | b'*'
                    | b'?'
                    | b'('
                    | b')'
                    | b'['
                    | b']'
                    | b'{'
                    | b'}'
                    | b'^'
                    | b'$'
                    | b'|'
            ) {
                return true;
            }
            i += 2;
        } else {
            i += 1;
        }
    }
    false
}

fn is_escaped_regex_expr(cx: &Cx, expr: &Expression, depth: u8) -> bool {
    if depth > 3 {
        return false;
    }
    let inner = expr.get_inner_expression();
    match inner {
        Expression::CallExpression(call) => {
            if super::callee_chain(&call.callee).iter().any(|part| {
                let lower = part.to_ascii_lowercase();
                lower.contains("escape")
                    || lower.contains("quote")
                    || lower.contains("sanitize")
                    || lower.contains("regex")
                    || lower.contains("regexp")
            }) {
                return true;
            }
            if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() {
                if matches!(m.property.name.as_str(), "replace" | "replaceAll") {
                    return true;
                }
                if m.property.name == "map"
                    && call.arguments.first().and_then(Argument::as_expression).is_some_and(|cb| {
                        let raw = cb.span().source_text(cx.text()).to_ascii_lowercase();
                        raw.contains("escape") || raw.contains("quote") || raw.contains("sanitize") || raw.contains(".replace(")
                    })
                {
                    return true;
                }
                return is_escaped_regex_expr(cx, &m.object, depth + 1);
            }
            false
        }
        Expression::Identifier(id) => {
            if super::words(id.name.as_str()).iter().any(|w| ESCAPED_HINT_WORDS.contains(&w.as_str())) {
                return true;
            }
            symbol_of(cx, inner).and_then(|sym| local_initializer(cx, sym)).is_some_and(|init| is_escaped_regex_expr(cx, init, depth + 1))
        }
        Expression::StaticMemberExpression(m) => {
            super::words(m.property.name.as_str()).iter().any(|w| ESCAPED_HINT_WORDS.contains(&w.as_str()))
                || is_escaped_regex_expr(cx, &m.object, depth + 1)
        }
        _ => false,
    }
}

fn is_const_literal_or_regex_binding(cx: &Cx, expr: &Expression, depth: u8) -> bool {
    if depth > 6 {
        return false;
    }
    let inner = expr.get_inner_expression();
    match inner {
        Expression::StringLiteral(_)
        | Expression::NumericLiteral(_)
        | Expression::BooleanLiteral(_)
        | Expression::BigIntLiteral(_)
        | Expression::RegExpLiteral(_) => true,
        Expression::ConditionalExpression(c) => {
            is_const_literal_or_regex_binding(cx, &c.consequent, depth + 1)
                && is_const_literal_or_regex_binding(cx, &c.alternate, depth + 1)
        }
        Expression::TemplateLiteral(t) => t.expressions.iter().all(|e| is_const_literal_or_regex_binding(cx, e, depth + 1)),
        Expression::NewExpression(n) => super::callee_name(&n.callee) == Some("RegExp"),
        Expression::StaticMemberExpression(m) => m.property.name == "source",
        Expression::Identifier(_) => {
            let Some(sym) = symbol_of(cx, inner) else { return false };
            let decl = cx.semantic.scoping().symbol_declaration(sym);
            let parent_id = cx.semantic.nodes().parent_id(decl);
            let is_const = matches!(
                cx.semantic.nodes().kind(parent_id),
                AstKind::VariableDeclaration(vd) if vd.kind == VariableDeclarationKind::Const
            );
            if is_const && local_initializer(cx, sym).is_some_and(|init| is_const_literal_or_regex_binding(cx, init, depth + 1)) {
                return true;
            }
            // `for (const field of ['description', 'keywords'])` iterates over fixed literal constants.
            if let AstKind::ForOfStatement(for_of) = cx.semantic.nodes().parent_kind(parent_id)
                && let Expression::ArrayExpression(arr) = for_of.right.get_inner_expression()
                && !arr.elements.is_empty()
                && arr.elements.iter().all(|el| {
                    el.as_expression().is_some_and(|e| match e.get_inner_expression() {
                        Expression::StringLiteral(s) => {
                            s.value.as_str().is_some_and(|v| !v.bytes().any(|b| b".*+?^${}()|[]\\".contains(&b)))
                        }
                        _ => false,
                    })
                })
            {
                return true;
            }
            false
        }
        _ => false,
    }
}

fn is_regex_fragment_name(name: &str) -> bool {
    super::words(name).iter().any(|w| REGEX_FRAGMENT_WORDS.contains(&w.as_str()))
}

fn is_literal_input_name(name: &str) -> bool {
    super::words(name).iter().any(|w| LITERAL_INPUT_WORDS.contains(&w.as_str()))
}

fn unwrap_trivial_string_expr<'a>(expr: &'a Expression<'a>) -> &'a Expression<'a> {
    let mut cur = expr.get_inner_expression();
    loop {
        match cur {
            Expression::CallExpression(call) => match call.callee.get_inner_expression() {
                Expression::Identifier(id) if id.name == "String" && call.arguments.len() == 1 => {
                    let Some(arg) = call.arguments[0].as_expression() else { break };
                    cur = arg.get_inner_expression();
                }
                Expression::StaticMemberExpression(m)
                    if matches!(
                        m.property.name.as_str(),
                        "trim" | "trimStart" | "trimEnd" | "toLowerCase" | "toUpperCase" | "toString" | "slice" | "substring"
                    ) =>
                {
                    cur = m.object.get_inner_expression();
                }
                _ => break,
            },
            Expression::LogicalExpression(l) if matches!(l.operator, LogicalOperator::Coalesce | LogicalOperator::Or) => {
                cur = l.left.get_inner_expression();
            }
            _ => break,
        }
    }
    cur
}

fn dynamic_input_candidate_name<'a>(cx: &Cx<'_, 'a>, expr: &'a Expression<'a>) -> Option<&'a str> {
    if is_const_literal_or_regex_binding(cx, expr, 0) || is_escaped_regex_expr(cx, expr, 0) {
        return None;
    }
    let inner = unwrap_trivial_string_expr(expr);
    if is_const_literal_or_regex_binding(cx, inner, 0) || is_escaped_regex_expr(cx, inner, 0) {
        return None;
    }
    match inner {
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            (!is_regex_fragment_name(name) && is_literal_input_name(name)).then_some(name)
        }
        Expression::StaticMemberExpression(m) => {
            let prop = m.property.name.as_str();
            if prop == "source" || is_regex_fragment_name(prop) {
                return None;
            }
            if is_literal_input_name(prop) {
                return Some(prop);
            }
            super::root_name(&m.object).filter(|root| !is_regex_fragment_name(root) && is_literal_input_name(root)).map(|_| prop)
        }
        Expression::CallExpression(call) => {
            let name = super::callee_name(&call.callee)?;
            matches!(name, "basename" | "dirname" | "extname" | "join" | "resolve" | "relative").then_some(name)
        }
        _ => None,
    }
}

fn flatten_concat<'a>(
    expr: &'a Expression<'a>,
    text: &'a str,
    has_static: &mut bool,
    has_lost_escape: &mut bool,
    out: &mut Vec<&'a Expression<'a>>,
) {
    match expr.get_inner_expression() {
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
            flatten_concat(&b.left, text, has_static, has_lost_escape, out);
            flatten_concat(&b.right, text, has_static, has_lost_escape, out);
        }
        Expression::StringLiteral(s) => {
            *has_static = true;
            let raw = s.span.source_text(text);
            let inner = raw.get(1..raw.len().saturating_sub(1)).unwrap_or("");
            if raw_has_lost_regex_escape(inner) {
                *has_lost_escape = true;
            }
        }
        Expression::TemplateLiteral(tpl) => {
            *has_static = true;
            if tpl.quasis.iter().any(|q| raw_has_lost_regex_escape(q.value.raw.as_str())) {
                *has_lost_escape = true;
            }
            out.extend(tpl.expressions.iter());
        }
        other => out.push(other),
    }
}

fn fn_validates_or_escapes_ident(cx: &Cx, node: NodeId, ident: &str) -> bool {
    let Some(fn_id) = cx.enclosing_function(node) else { return false };
    let fn_span = cx.semantic.nodes().kind(fn_id).span();
    let node_start = cx.semantic.nodes().kind(node).span().start;
    cx.nodes().any(|n| {
        let sp = n.kind().span();
        if !fn_span.contains_inclusive(sp) || sp.end > node_start {
            return false;
        }
        match n.kind() {
            AstKind::CallExpression(call) => {
                matches!(call.callee.get_inner_expression(), Expression::StaticMemberExpression(m) if m.property.name == "test")
                    && call
                        .arguments
                        .first()
                        .and_then(Argument::as_expression)
                        .is_some_and(|a| matches!(a.get_inner_expression(), Expression::Identifier(id) if id.name.as_str() == ident))
            }
            AstKind::AssignmentExpression(a) => {
                matches!(&a.left, AssignmentTarget::AssignmentTargetIdentifier(id) if id.name.as_str() == ident)
                    && is_escaped_regex_expr(cx, &a.right, 0)
            }
            _ => false,
        }
    })
}

fn check_regexp_unescaped_dynamic_input(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let text = cx.text();
    for node in cx.nodes() {
        let first_arg = match node.kind() {
            AstKind::NewExpression(n)
                if matches!(super::callee_chain(&n.callee).as_slice(), ["RegExp"] | ["globalThis" | "window", "RegExp"]) =>
            {
                n.arguments.first().and_then(Argument::as_expression)
            }
            AstKind::CallExpression(c)
                if matches!(super::callee_chain(&c.callee).as_slice(), ["RegExp"] | ["globalThis" | "window", "RegExp"]) =>
            {
                c.arguments.first().and_then(Argument::as_expression)
            }
            _ => None,
        };
        let Some(first_arg) = first_arg else { continue };
        let inner = first_arg.get_inner_expression();

        let mut dynamic_exprs: Vec<&Expression> = Vec::new();
        let mut has_lost_escape = false;

        match inner {
            Expression::TemplateLiteral(tpl) if !tpl.expressions.is_empty() => {
                has_lost_escape = tpl.quasis.iter().any(|q| raw_has_lost_regex_escape(q.value.raw.as_str()));
                dynamic_exprs.extend(tpl.expressions.iter());
            }
            Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
                let mut has_static = false;
                flatten_concat(inner, text, &mut has_static, &mut has_lost_escape, &mut dynamic_exprs);
                if !has_static || dynamic_exprs.is_empty() {
                    continue;
                }
            }
            _ => continue,
        }

        if has_lost_escape {
            continue;
        }

        for expr in dynamic_exprs {
            let Some(name) = dynamic_input_candidate_name(cx, expr) else { continue };
            if fn_validates_or_escapes_ident(cx, node.id(), name) {
                continue;
            }
            let raw_expr = expr.span().source_text(text).trim();
            out.push(cx.finding(
                &REGEXP_UNESCAPED_DYNAMIC_INPUT,
                node.id(),
                format!(
                    "`new RegExp(...)` interpolates unescaped `{raw_expr}`; regex metacharacters (`.`, `*`, `+`, `?`, `(`, `[`) in `{name}` will alter the pattern"
                ),
            ));
            break;
        }
    }
}

// ---------------------------------------------------------------------------
// Rule 3: stale-async-state-overwrite
// ---------------------------------------------------------------------------

const CONCURRENCY_WRAPPER_HINTS: &[&str] =
    &["lock", "mutex", "semaphore", "queue", "enqueue", "serialize", "exclusive", "atomic", "transaction", "critical"];

const STALENESS_GUARD_HINTS: &[&str] = &[
    "aborted",
    "abort",
    "cancelled",
    "canceled",
    "cancel",
    "stale",
    "disposed",
    "unmounted",
    "mounted",
    "closed",
    "version",
    "seq",
    "sequence",
    "epoch",
    "generation",
    "gen",
    "revision",
    "rev",
    "reqid",
    "requestid",
    "callid",
    "runid",
    "token",
    "ticket",
    "nonce",
    "latest",
];

const BUILTIN_ROOTS: &[&str] = &[
    "Math", "Object", "Array", "JSON", "Number", "String", "Date", "console", "process", "Promise", "Symbol", "Reflect", "Error", "RegExp",
    "Map", "Set", "WeakMap", "WeakSet", "Intl", "URL", "Buffer", "BigInt",
];

#[derive(Clone, Debug, PartialEq, Eq)]
enum StateTarget {
    Member(String),
    OuterVar(SymbolId, String),
    MapEntry { receiver: String, key: String },
}

impl StateTarget {
    fn display(&self) -> String {
        match self {
            StateTarget::Member(s) => s.clone(),
            StateTarget::OuterVar(_, name) => name.clone(),
            StateTarget::MapEntry { receiver, key } => format!("{receiver}.get({key})"),
        }
    }
}

#[derive(Clone)]
struct PreAwaitSnapshot {
    binding: String,
    target: StateTarget,
    seen_await: bool,
    derived: BTreeSet<String>,
    invalidated: bool,
}

fn compact_text(s: &str) -> String {
    s.chars().filter(|c| !c.is_whitespace()).collect()
}

fn is_wrapped_in_concurrency_guard(cx: &Cx, fn_node: NodeId) -> bool {
    let fn_span = cx.semantic.nodes().kind(fn_node).span();
    let AstKind::CallExpression(call) = cx.parent(fn_node).1 else { return false };
    if call.callee.span() == fn_span {
        return false;
    }
    super::callee_chain(&call.callee).iter().any(|part| {
        let lower = part.to_ascii_lowercase();
        CONCURRENCY_WRAPPER_HINTS.iter().any(|h| lower.contains(h))
    })
}

fn fn_acquires_lock(cx: &Cx, fn_node: NodeId, body_span: Span) -> bool {
    cx.nodes().any(|n| {
        if !body_span.contains_inclusive(n.kind().span()) || cx.enclosing_function(n.id()) != Some(fn_node) {
            return false;
        }
        let AstKind::CallExpression(call) = n.kind() else { return false };
        let chain = super::callee_chain(&call.callee);
        chain.iter().any(|p| {
            let l = p.to_ascii_lowercase();
            matches!(l.as_str(), "acquire" | "lock" | "acquirelock" | "waitforlock" | "entercritical")
                || (l.contains("mutex") || l.contains("semaphore") || l.contains("lock"))
                    && chain.last().is_some_and(|m| matches!(*m, "acquire" | "lock" | "wait" | "runExclusive" | "use"))
        })
    })
}

fn is_shared_root_expr(cx: &Cx, expr: &Expression, fn_node: NodeId, allow_param: bool) -> bool {
    match expr.get_inner_expression() {
        Expression::ThisExpression(_) => true,
        Expression::Identifier(id) => {
            if BUILTIN_ROOTS.contains(&id.name.as_str()) {
                return false;
            }
            let Some(sym) = symbol_of(cx, expr) else { return true };
            if allow_param && super::is_parameter(cx, sym) {
                return true;
            }
            let decl = cx.semantic.scoping().symbol_declaration(sym);
            cx.enclosing_function(decl) != Some(fn_node)
        }
        Expression::StaticMemberExpression(m) => is_shared_root_expr(cx, &m.object, fn_node, allow_param),
        Expression::PrivateFieldExpression(m) => is_shared_root_expr(cx, &m.object, fn_node, allow_param),
        _ => false,
    }
}

fn unwrap_snapshot_init<'a>(expr: &'a Expression<'a>) -> &'a Expression<'a> {
    let mut cur = expr.get_inner_expression();
    loop {
        match cur {
            Expression::LogicalExpression(l) if matches!(l.operator, LogicalOperator::Coalesce | LogicalOperator::Or) => {
                cur = l.left.get_inner_expression();
            }
            Expression::ArrayExpression(arr) if arr.elements.len() == 1 => {
                let ArrayExpressionElement::SpreadElement(sp) = &arr.elements[0] else { break };
                cur = sp.argument.get_inner_expression();
            }
            Expression::ObjectExpression(obj) if obj.properties.len() == 1 => {
                let ObjectPropertyKind::SpreadProperty(sp) = &obj.properties[0] else { break };
                cur = sp.argument.get_inner_expression();
            }
            Expression::CallExpression(call) => {
                let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { break };
                if m.property.name == "slice" && call.arguments.is_empty() {
                    cur = m.object.get_inner_expression();
                } else {
                    break;
                }
            }
            _ => break,
        }
    }
    cur
}

fn extract_state_target(cx: &Cx, expr: &Expression, fn_node: NodeId, text: &str) -> Option<StateTarget> {
    let inner = unwrap_snapshot_init(expr);
    match inner {
        Expression::StaticMemberExpression(m) if is_shared_root_expr(cx, &m.object, fn_node, true) => {
            Some(StateTarget::Member(compact_text(inner.span().source_text(text))))
        }
        Expression::PrivateFieldExpression(m) if is_shared_root_expr(cx, &m.object, fn_node, true) => {
            Some(StateTarget::Member(compact_text(inner.span().source_text(text))))
        }
        Expression::Identifier(id) => {
            if BUILTIN_ROOTS.contains(&id.name.as_str()) {
                return None;
            }
            let sym = symbol_of(cx, inner)?;
            if super::is_parameter(cx, sym) {
                return None;
            }
            let decl = cx.semantic.scoping().symbol_declaration(sym);
            if cx.enclosing_function(decl) == Some(fn_node) {
                return None;
            }
            let is_const = matches!(
                cx.semantic.nodes().parent_kind(decl),
                AstKind::VariableDeclaration(vd) if vd.kind == VariableDeclarationKind::Const
            );
            (!is_const).then(|| StateTarget::OuterVar(sym, id.name.to_string()))
        }
        Expression::CallExpression(call) => {
            // In-memory `Map.get(k)` (intentionally skips `getItem`, which `persisted-rmw-across-await` owns).
            let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return None };
            if m.property.name != "get" || call.arguments.len() != 1 || !is_shared_root_expr(cx, &m.object, fn_node, true) {
                return None;
            }
            let key_arg = call.arguments[0].as_expression()?;
            Some(StateTarget::MapEntry {
                receiver: compact_text(m.object.span().source_text(text)),
                key: compact_text(key_arg.span().source_text(text)),
            })
        }
        _ => None,
    }
}

fn span_has_own_await(cx: &Cx, span: Span, fn_node: NodeId) -> bool {
    cx.nodes().any(|n| {
        span.contains_inclusive(n.kind().span())
            && cx.enclosing_function(n.id()) == Some(fn_node)
            && matches!(n.kind(), AstKind::AwaitExpression(_))
    })
}

fn stmt_is_staleness_guard(stmt: &Statement, text: &str, snapshots: &[PreAwaitSnapshot]) -> bool {
    match stmt {
        Statement::IfStatement(ifs) => {
            let cond = ifs.test.span().source_text(text);
            let lower = cond.to_ascii_lowercase();
            if STALENESS_GUARD_HINTS.iter().any(|h| lower.contains(h)) {
                return true;
            }
            let compact = compact_text(cond);
            snapshots.iter().any(|s| {
                s.seen_await
                    && !s.invalidated
                    && match &s.target {
                        StateTarget::Member(m) => compact.contains(m),
                        StateTarget::OuterVar(_, name) => contains_ident_token(cond, name),
                        StateTarget::MapEntry { receiver, .. } => compact.contains(receiver),
                    }
            })
        }
        Statement::ExpressionStatement(es) => es.expression.span().source_text(text).to_ascii_lowercase().contains("throwifaborted"),
        _ => false,
    }
}

fn assign_target_matches(cx: &Cx, left: &AssignmentTarget, target: &StateTarget, text: &str) -> bool {
    match (left, target) {
        (AssignmentTarget::StaticMemberExpression(m), StateTarget::Member(expected)) => compact_text(m.span.source_text(text)) == *expected,
        (AssignmentTarget::PrivateFieldExpression(m), StateTarget::Member(expected)) => compact_text(m.span.source_text(text)) == *expected,
        (AssignmentTarget::AssignmentTargetIdentifier(id), StateTarget::OuterVar(sym, _)) => {
            id.reference_id.get().and_then(|r| cx.semantic.scoping().get_reference(r).symbol_id()) == Some(*sym)
        }
        _ => false,
    }
}

fn assign_target_is_shared_state(cx: &Cx, left: &AssignmentTarget, fn_node: NodeId, text: &str) -> Option<String> {
    match left {
        AssignmentTarget::StaticMemberExpression(m) if is_shared_root_expr(cx, &m.object, fn_node, true) => {
            Some(m.span.source_text(text).trim().to_string())
        }
        AssignmentTarget::PrivateFieldExpression(m) if is_shared_root_expr(cx, &m.object, fn_node, true) => {
            Some(m.span.source_text(text).trim().to_string())
        }
        AssignmentTarget::AssignmentTargetIdentifier(id) => {
            let sym = id.reference_id.get().and_then(|r| cx.semantic.scoping().get_reference(r).symbol_id())?;
            if super::is_parameter(cx, sym) {
                return None;
            }
            let decl = cx.semantic.scoping().symbol_declaration(sym);
            (cx.enclosing_function(decl) != Some(fn_node)).then(|| id.name.to_string())
        }
        _ => None,
    }
}

fn expr_uses_snapshot(rhs_text: &str, snap: &PreAwaitSnapshot) -> bool {
    contains_ident_token(rhs_text, &snap.binding) || snap.derived.iter().any(|d| contains_ident_token(rhs_text, d))
}

fn expr_rereads_target(rhs_text: &str, target: &StateTarget) -> bool {
    let compact = compact_text(rhs_text);
    match target {
        StateTarget::Member(m) => compact.contains(m),
        StateTarget::OuterVar(_, name) => contains_ident_token(rhs_text, name),
        StateTarget::MapEntry { receiver, key } => compact.contains(&format!("{receiver}.get({key})")),
    }
}

fn check_stmt_writes(
    cx: &Cx,
    fn_node: NodeId,
    stmt_span: Span,
    snapshots: &mut [PreAwaitSnapshot],
    text: &str,
    out: &mut Vec<Finding>,
    reported_nodes: &mut BTreeSet<NodeId>,
) {
    for inner in cx.nodes() {
        if !stmt_span.contains_inclusive(inner.kind().span()) || cx.enclosing_function(inner.id()) != Some(fn_node) {
            continue;
        }
        match inner.kind() {
            AstKind::AssignmentExpression(assign) => {
                if matches!(
                    assign.operator,
                    AssignmentOperator::Addition
                        | AssignmentOperator::Subtraction
                        | AssignmentOperator::Multiplication
                        | AssignmentOperator::Division
                        | AssignmentOperator::Remainder
                ) && span_has_own_await(cx, assign.right.span(), fn_node)
                    && let Some(target_name) = assign_target_is_shared_state(cx, &assign.left, fn_node, text)
                    && reported_nodes.insert(inner.id())
                {
                    out.push(cx.finding(
                        &STALE_ASYNC_STATE_OVERWRITE,
                        inner.id(),
                        format!(
                            "`{target_name}` is read before `await` in a compound assignment and written back after `await`, losing concurrent updates"
                        ),
                    ));
                    continue;
                }
                let rhs_span = assign.right.span();
                let rhs_text = rhs_span.source_text(text);
                let rhs_has_await = span_has_own_await(cx, rhs_span, fn_node);
                for snap in snapshots.iter_mut() {
                    if snap.invalidated || (!snap.seen_await && !rhs_has_await) {
                        continue;
                    }
                    if assign_target_matches(cx, &assign.left, &snap.target, text)
                        && expr_uses_snapshot(rhs_text, snap)
                        && !expr_rereads_target(rhs_text, &snap.target)
                        && reported_nodes.insert(inner.id())
                    {
                        out.push(cx.finding(
                            &STALE_ASYNC_STATE_OVERWRITE,
                            inner.id(),
                            format!(
                                "`{}` is overwritten after `await` using pre-await snapshot `{}` without re-reading or synchronizing",
                                snap.target.display(),
                                snap.binding
                            ),
                        ));
                        snap.invalidated = true;
                        break;
                    }
                }
            }
            AstKind::CallExpression(call) => {
                let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { continue };
                if m.property.name != "set" || call.arguments.len() < 2 {
                    continue;
                }
                let (Some(k_arg), Some(v_arg)) = (call.arguments[0].as_expression(), call.arguments[1].as_expression()) else {
                    continue;
                };
                let rec = compact_text(m.object.span().source_text(text));
                let key = compact_text(k_arg.span().source_text(text));
                let val_span = v_arg.span();
                let val_text = val_span.source_text(text);
                let val_has_await = span_has_own_await(cx, val_span, fn_node);
                for snap in snapshots.iter_mut() {
                    if snap.invalidated || (!snap.seen_await && !val_has_await) {
                        continue;
                    }
                    if let StateTarget::MapEntry { receiver, key: expected_key } = &snap.target
                        && *receiver == rec
                        && *expected_key == key
                        && expr_uses_snapshot(val_text, snap)
                        && !expr_rereads_target(val_text, &snap.target)
                        && reported_nodes.insert(inner.id())
                    {
                        out.push(cx.finding(
                            &STALE_ASYNC_STATE_OVERWRITE,
                            inner.id(),
                            format!(
                                "`{rec}.set({key}, ...)` writes back a value derived from pre-await snapshot `{}` after `await`, losing concurrent updates",
                                snap.binding
                            ),
                        ));
                        snap.invalidated = true;
                        break;
                    }
                }
            }
            _ => {}
        }
    }
}

fn scan_async_statements(
    cx: &Cx,
    fn_node: NodeId,
    stmts: &[Statement],
    snapshots: &mut Vec<PreAwaitSnapshot>,
    text: &str,
    out: &mut Vec<Finding>,
    reported_nodes: &mut BTreeSet<NodeId>,
) {
    for stmt in stmts {
        if let Statement::TryStatement(t) = stmt {
            scan_async_statements(cx, fn_node, &t.block.body, snapshots, text, out, reported_nodes);
            if let Some(h) = &t.handler {
                let mut catch_snaps = snapshots.clone();
                scan_async_statements(cx, fn_node, &h.body.body, &mut catch_snaps, text, out, reported_nodes);
            }
            if let Some(f) = &t.finalizer {
                let mut fin_snaps = snapshots.clone();
                scan_async_statements(cx, fn_node, &f.body, &mut fin_snaps, text, out, reported_nodes);
            }
            continue;
        }

        if stmt_is_staleness_guard(stmt, text, snapshots) {
            for s in snapshots.iter_mut().filter(|s| s.seen_await) {
                s.invalidated = true;
            }
        }

        if let Statement::IfStatement(ifs) = stmt {
            let mut then_snaps = snapshots.clone();
            match &ifs.consequent {
                Statement::BlockStatement(b) => scan_async_statements(cx, fn_node, &b.body, &mut then_snaps, text, out, reported_nodes),
                other => scan_async_statements(cx, fn_node, std::slice::from_ref(other), &mut then_snaps, text, out, reported_nodes),
            }
            if let Some(alt) = &ifs.alternate {
                let mut else_snaps = snapshots.clone();
                match alt {
                    Statement::BlockStatement(b) => scan_async_statements(cx, fn_node, &b.body, &mut else_snaps, text, out, reported_nodes),
                    other => scan_async_statements(cx, fn_node, std::slice::from_ref(other), &mut else_snaps, text, out, reported_nodes),
                }
            }
            if span_has_own_await(cx, stmt.span(), fn_node) {
                for s in snapshots.iter_mut() {
                    s.seen_await = true;
                }
            }
            continue;
        }

        let stmt_span = stmt.span();
        check_stmt_writes(cx, fn_node, stmt_span, snapshots, text, out, reported_nodes);

        let mut added_in_stmt = 0usize;
        if let Statement::VariableDeclaration(vd) = stmt {
            for d in &vd.declarations {
                let Some(init) = &d.init else { continue };
                let init_has_await = span_has_own_await(cx, init.span(), fn_node);
                match &d.id {
                    BindingPattern::BindingIdentifier(id) => {
                        let local_name = id.name.to_string();
                        if !init_has_await && let Some(target) = extract_state_target(cx, init, fn_node, text) {
                            snapshots.push(PreAwaitSnapshot {
                                binding: local_name,
                                target,
                                seen_await: false,
                                derived: BTreeSet::new(),
                                invalidated: false,
                            });
                            added_in_stmt += 1;
                            continue;
                        }
                        let init_text = init.span().source_text(text);
                        for snap in snapshots.iter_mut() {
                            if !snap.invalidated && expr_uses_snapshot(init_text, snap) && !expr_rereads_target(init_text, &snap.target) {
                                snap.derived.insert(local_name.clone());
                            }
                        }
                    }
                    BindingPattern::ObjectPattern(obj_pat) if !init_has_await && is_shared_root_expr(cx, init, fn_node, true) => {
                        let base = compact_text(init.span().source_text(text));
                        for prop in &obj_pat.properties {
                            let Some(prop_name) = super::key_name(&prop.key) else { continue };
                            let Some(bind_id) = prop.value.get_binding_identifier() else { continue };
                            snapshots.push(PreAwaitSnapshot {
                                binding: bind_id.name.to_string(),
                                target: StateTarget::Member(format!("{base}.{prop_name}")),
                                seen_await: false,
                                derived: BTreeSet::new(),
                                invalidated: false,
                            });
                            added_in_stmt += 1;
                        }
                    }
                    _ => {}
                }
            }
        }

        if span_has_own_await(cx, stmt_span, fn_node) {
            let existing_len = snapshots.len().saturating_sub(added_in_stmt);
            for snap in &mut snapshots[..existing_len] {
                snap.seen_await = true;
            }
        }
    }
}

fn check_stale_async_state_overwrite(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let text = cx.text();
    let mut reported_nodes = BTreeSet::new();
    for node in cx.nodes() {
        let (is_async, body_span, stmts) = match node.kind() {
            AstKind::Function(f) if f.r#async => match &f.body {
                Some(b) => (true, b.span, b.statements.as_slice()),
                None => (false, Span::default(), &[][..]),
            },
            AstKind::ArrowFunctionExpression(f) if f.r#async => match &f.body {
                oxc_ast::ast::ArrowFunctionBody::FunctionBody(b) => (true, b.span, b.statements.as_slice()),
                _ => (false, Span::default(), &[][..]),
            },
            _ => (false, Span::default(), &[][..]),
        };
        if !is_async || stmts.is_empty() {
            continue;
        }
        if is_wrapped_in_concurrency_guard(cx, node.id()) || fn_acquires_lock(cx, node.id(), body_span) {
            continue;
        }
        let mut snapshots = Vec::new();
        scan_async_statements(cx, node.id(), stmts, &mut snapshots, text, out, &mut reported_nodes);
    }
}

// ---------------------------------------------------------------------------
// Rule 4: object-assign-proto-hijack
// ---------------------------------------------------------------------------

const PROTO_GUARD_KEYS: &[&str] = &["__proto__", "constructor", "prototype"];

const VALIDATOR_HINTS: &[&str] = &[
    "safeparse",
    "validate",
    "validator",
    "zod",
    "valibot",
    "superstruct",
    "typebox",
    "arktype",
    "sanitize",
    "stripproto",
    "cleanproto",
    "assert",
    "omit",
    "pick",
];

fn is_object_create_null(expr: &Expression) -> bool {
    let Expression::CallExpression(call) = expr.get_inner_expression() else { return false };
    super::callee_chain(&call.callee).as_slice() == ["Object", "create"]
        && call
            .arguments
            .first()
            .and_then(Argument::as_expression)
            .is_some_and(|a| matches!(a.get_inner_expression(), Expression::NullLiteral(_)))
}

fn is_null_proto_target(cx: &Cx, expr: &Expression) -> bool {
    let inner = expr.get_inner_expression();
    if is_object_create_null(inner) {
        return true;
    }
    symbol_of(cx, inner).and_then(|sym| local_initializer(cx, sym)).is_some_and(is_object_create_null)
}

fn is_http_request_receiver(expr: &Expression) -> bool {
    let chain = super::callee_chain(expr);
    match chain.as_slice() {
        ["req" | "request" | "event"] | [_, "req" | "request"] => true,
        _ => match expr.get_inner_expression() {
            Expression::Identifier(id) => {
                let lower = id.name.to_ascii_lowercase();
                lower == "req" || lower == "request" || lower.ends_with("req") || lower.ends_with("request")
            }
            _ => false,
        },
    }
}

fn is_schema_parse_call(call: &CallExpression) -> bool {
    let chain = super::callee_chain(&call.callee);
    if chain.iter().any(|part| {
        let lower = part.to_ascii_lowercase();
        VALIDATOR_HINTS.iter().any(|h| lower.contains(h))
    }) {
        return true;
    }
    chain.last() == Some(&"parse")
        && !matches!(
            chain.first().copied(),
            Some("JSON" | "URL" | "Number" | "Date" | "path" | "qs" | "querystring" | "yaml" | "YAML" | "toml" | "TOML")
        )
}

fn untrusted_assign_source(cx: &Cx, expr: &Expression, depth: u8) -> Option<&'static str> {
    if depth > 3 {
        return None;
    }
    let inner = expr.get_inner_expression();
    match inner {
        Expression::ObjectExpression(_)
        | Expression::ArrayExpression(_)
        | Expression::StringLiteral(_)
        | Expression::NumericLiteral(_)
        | Expression::BooleanLiteral(_)
        | Expression::NullLiteral(_) => None,
        Expression::AwaitExpression(a) => untrusted_assign_source(cx, &a.argument, depth + 1),
        Expression::LogicalExpression(l) if matches!(l.operator, LogicalOperator::Coalesce | LogicalOperator::Or) => {
            untrusted_assign_source(cx, &l.left, depth + 1)
        }
        Expression::CallExpression(call) => {
            if is_schema_parse_call(call) {
                return None;
            }
            if super::callee_chain(&call.callee).as_slice() == ["JSON", "parse"] {
                return (call.arguments.len() == 1).then_some("`JSON.parse(...)`");
            }
            if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
                && m.property.name == "json"
                && call.arguments.is_empty()
                && is_http_request_receiver(&m.object)
            {
                return Some("HTTP request `.json()` payload");
            }
            None
        }
        Expression::StaticMemberExpression(m) => {
            if m.property.name == "body" && is_http_request_receiver(&m.object) {
                return Some("HTTP request `.body`");
            }
            untrusted_assign_source(cx, &m.object, depth + 1)
        }
        Expression::Identifier(_) => {
            let sym = symbol_of(cx, inner)?;
            let init = local_initializer(cx, sym)?;
            untrusted_assign_source(cx, init, depth + 1)
        }
        _ => None,
    }
}

fn scope_guards_proto_or_validates(cx: &Cx, call_node: NodeId, src_expr: &Expression) -> bool {
    let scope_span =
        cx.enclosing_function(call_node).map(|f| cx.semantic.nodes().kind(f).span()).unwrap_or_else(|| cx.semantic.nodes().program().span);
    let call_start = cx.semantic.nodes().kind(call_node).span().start;
    let src_sym = symbol_of(cx, src_expr);

    cx.nodes().any(|n| {
        let sp = n.kind().span();
        if !scope_span.contains_inclusive(sp) {
            return false;
        }
        match n.kind() {
            AstKind::StringLiteral(s) => s.value.as_str().is_some_and(|v| PROTO_GUARD_KEYS.contains(&v)),
            AstKind::StaticMemberExpression(m) => m.property.name == "__proto__",
            AstKind::CallExpression(c) if sp.end <= call_start && is_schema_parse_call(c) => {
                if let Some(sym) = src_sym {
                    c.arguments.iter().any(|a| a.as_expression().and_then(|e| symbol_of(cx, e)) == Some(sym))
                } else {
                    true
                }
            }
            _ => false,
        }
    })
}

fn check_object_assign_proto_hijack(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let api = match super::callee_chain(&call.callee).as_slice() {
            ["Object", "assign"] => "Object.assign",
            ["Object", "defineProperties"] => "Object.defineProperties",
            _ => continue,
        };
        if call.arguments.len() < 2 {
            continue;
        }
        let Some(target) = call.arguments[0].as_expression() else { continue };
        if is_null_proto_target(cx, target) {
            continue;
        }
        let sources = if api == "Object.defineProperties" { &call.arguments[1..2] } else { &call.arguments[1..] };
        for arg in sources {
            let Some(src) = arg.as_expression() else { continue };
            let Some(label) = untrusted_assign_source(cx, src, 0) else { continue };
            if scope_guards_proto_or_validates(cx, node.id(), src) {
                continue;
            }
            out.push(cx.finding(
                &OBJECT_ASSIGN_PROTO_HIJACK,
                node.id(),
                format!(
                    "`{api}()` copies untrusted keys from {label} into a non-null-prototype object without schema validation or `__proto__` filtering"
                ),
            ));
            break;
        }
    }
}

// ---------------------------------------------------------------------------
// Rule 5: date-month-zero-indexed-bug
// ---------------------------------------------------------------------------

fn is_direct_get_month_call(expr: &Expression) -> Option<&'static str> {
    let Expression::CallExpression(call) = expr.get_inner_expression() else { return None };
    if !call.arguments.is_empty() {
        return None;
    }
    let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return None };
    match m.property.name.as_str() {
        "getMonth" => Some("getMonth"),
        "getUTCMonth" => Some("getUTCMonth"),
        _ => None,
    }
}

fn is_raw_month_expr(cx: &Cx, expr: &Expression, raw_locals: &BTreeMap<SymbolId, &'static str>) -> Option<&'static str> {
    if let Some(m) = is_direct_get_month_call(expr) {
        return Some(m);
    }
    symbol_of(cx, expr).and_then(|sym| raw_locals.get(&sym).copied())
}

fn unwrap_month_string_conversion<'a>(expr: &'a Expression<'a>) -> &'a Expression<'a> {
    let inner = expr.get_inner_expression();
    match inner {
        Expression::CallExpression(call) => match call.callee.get_inner_expression() {
            Expression::Identifier(id) if id.name == "String" && call.arguments.len() == 1 => {
                call.arguments[0].as_expression().map_or(inner, Expression::get_inner_expression)
            }
            Expression::StaticMemberExpression(m) if m.property.name == "toString" && call.arguments.is_empty() => {
                m.object.get_inner_expression()
            }
            _ => inner,
        },
        Expression::TemplateLiteral(tpl) if tpl.expressions.len() == 1 && tpl.quasis.iter().all(|q| q.value.raw.as_str().is_empty()) => {
            tpl.expressions[0].get_inner_expression()
        }
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
            if matches!(b.left.get_inner_expression(), Expression::StringLiteral(s) if s.value.as_str() == Some("")) {
                b.right.get_inner_expression()
            } else if matches!(b.right.get_inner_expression(), Expression::StringLiteral(s) if s.value.as_str() == Some("")) {
                b.left.get_inner_expression()
            } else {
                inner
            }
        }
        _ => inner,
    }
}

fn expr_looks_like_year_or_day(expr: &Expression, text: &str) -> bool {
    let raw = expr.span().source_text(text);
    raw.contains("getFullYear")
        || raw.contains("getUTCFullYear")
        || raw.contains("getDate")
        || raw.contains("getUTCDate")
        || matches!(
            expr.get_inner_expression(),
            Expression::Identifier(id)
                if super::words(id.name.as_str()).iter().any(|w| matches!(w.as_str(), "year" | "yr" | "yyyy" | "day" | "dd" | "date"))
        )
}

fn check_date_month_zero_indexed_bug(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let text = cx.text();
    let scoping = cx.semantic.scoping();

    let mut raw_month_locals: BTreeMap<SymbolId, &'static str> = BTreeMap::new();
    for node in cx.nodes() {
        let AstKind::VariableDeclarator(d) = node.kind() else { continue };
        let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
        let (Some(sym), Some(init)) = (id.symbol_id.get(), &d.init) else { continue };
        if let Some(method) = is_direct_get_month_call(init)
            && scoping.get_resolved_references(sym).all(|r| !r.is_write())
        {
            raw_month_locals.insert(sym, method);
        }
    }

    for node in cx.nodes() {
        match node.kind() {
            // `new Date(y, 12, ...)` is owned by `broken-date-or-buffer-api`; check `setMonth`/`setUTCMonth` and `getMonth` formatting/comparisons here.
            AstKind::CallExpression(call) => {
                let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { continue };
                let method = m.property.name.as_str();
                if matches!(method, "setMonth" | "setUTCMonth") {
                    if call.arguments.get(1).and_then(Argument::as_expression).is_some_and(is_numeric_zero) {
                        continue;
                    }
                    if let Some(Expression::NumericLiteral(n)) =
                        call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression)
                        && n.value >= 12.0
                        && n.value.fract() == 0.0
                    {
                        out.push(cx.finding(
                            &DATE_MONTH_ZERO_INDEXED_BUG,
                            node.id(),
                            format!(
                                "`{method}({})` overflows to next year because JS `Date` months are 0-indexed (`0..11`)",
                                n.value as i64
                            ),
                        ));
                    }
                    continue;
                }
                if method == "padStart" {
                    let target = unwrap_month_string_conversion(&m.object);
                    if let Some(gm) = is_raw_month_expr(cx, target, &raw_month_locals) {
                        out.push(cx.finding(
                            &DATE_MONTH_ZERO_INDEXED_BUG,
                            node.id(),
                            format!("formatting `{gm}()` with `.padStart(...)` without `+ 1` outputs `00..11` instead of `01..12`"),
                        ));
                    }
                }
            }
            AstKind::TemplateLiteral(tpl) if tpl.expressions.len() >= 2 => {
                let has_date_sibling = tpl.expressions.iter().any(|e| expr_looks_like_year_or_day(e, text));
                let has_date_sep = tpl.quasis.iter().any(|q| {
                    let s = q.value.raw.as_str();
                    s.contains('-') || s.contains('/')
                });
                if !has_date_sibling && !has_date_sep {
                    continue;
                }
                for expr in &tpl.expressions {
                    if let Some(gm) = is_raw_month_expr(cx, expr, &raw_month_locals) {
                        out.push(cx.finding(
                            &DATE_MONTH_ZERO_INDEXED_BUG,
                            node.id(),
                            format!(
                                "interpolating `{gm}()` directly into a formatted date string without `+ 1` is off by one (`0..11` instead of `1..12`)"
                            ),
                        ));
                        break;
                    }
                }
            }
            AstKind::BinaryExpression(b) => {
                let check_cmp = |month_side: &Expression, num_side: &Expression, op: BinaryOperator, flipped: bool| -> Option<String> {
                    let gm = is_raw_month_expr(cx, month_side, &raw_month_locals)?;
                    let Expression::NumericLiteral(n) = num_side.get_inner_expression() else { return None };
                    if n.value.fract() != 0.0 {
                        return None;
                    }
                    let impossible = match (op, flipped) {
                        (
                            BinaryOperator::StrictEquality
                            | BinaryOperator::Equality
                            | BinaryOperator::StrictInequality
                            | BinaryOperator::Inequality,
                            _,
                        ) => n.value >= 12.0,
                        (BinaryOperator::GreaterEqualThan, false) | (BinaryOperator::LessEqualThan, true) => n.value >= 12.0,
                        (BinaryOperator::GreaterThan, false) | (BinaryOperator::LessThan, true) => n.value >= 11.0,
                        _ => false,
                    };
                    impossible.then(|| {
                        format!(
                            "`{gm}()` returns `0..11`, so comparing against `{}` treats months as 1-indexed and is always {}",
                            n.value as i64,
                            if matches!(op, BinaryOperator::StrictInequality | BinaryOperator::Inequality) { "true" } else { "false" }
                        )
                    })
                };
                if let Some(msg) =
                    check_cmp(&b.left, &b.right, b.operator, false).or_else(|| check_cmp(&b.right, &b.left, b.operator, true))
                {
                    out.push(cx.finding(&DATE_MONTH_ZERO_INDEXED_BUG, node.id(), msg));
                }
            }
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// Rule 6: windows-drive-or-sep-slice
// ---------------------------------------------------------------------------

const NAMED_OS_PATH_FNS: &[&str] = &["join", "resolve", "dirname", "normalize", "relative"];
const NAMED_OS_DIR_FNS: &[&str] = &["tmpdir", "homedir"];
const FS_PATH_SINK_FNS: &[&str] = &[
    "readFile",
    "readFileSync",
    "writeFile",
    "writeFileSync",
    "existsSync",
    "stat",
    "statSync",
    "lstat",
    "lstatSync",
    "open",
    "openSync",
    "readdir",
    "readdirSync",
    "createReadStream",
    "createWriteStream",
    "access",
    "accessSync",
    "mkdir",
    "mkdirSync",
    "unlink",
    "unlinkSync",
    "rm",
    "rmSync",
    "join",
    "resolve",
    "dirname",
    "basename",
    "relative",
];

fn is_import_meta_prop(expr: &Expression, prop: &str) -> bool {
    let Expression::StaticMemberExpression(m) = expr.get_inner_expression() else { return false };
    m.property.name == prop && matches!(m.object.get_inner_expression(), Expression::ImportMeta(_))
}

fn is_new_url_from_import_meta(expr: &Expression) -> bool {
    let Expression::NewExpression(n) = expr.get_inner_expression() else { return false };
    super::callee_name(&n.callee) == Some("URL")
        && n.arguments.get(1).and_then(Argument::as_expression).is_some_and(|base| is_import_meta_prop(base, "url"))
}

fn is_file_url_literal_len(expr: &Expression) -> bool {
    let Expression::StaticMemberExpression(m) = expr.get_inner_expression() else { return false };
    m.property.name == "length"
        && matches!(
            m.object.get_inner_expression(),
            Expression::StringLiteral(s) if matches!(s.value.as_str(), Some("file://" | "file:///"))
        )
}

fn is_file_url_replace_pattern(cx: &Cx, expr: &Expression) -> bool {
    match expr.get_inner_expression() {
        Expression::StringLiteral(s) => matches!(s.value.as_str(), Some("file://" | "file:///")),
        Expression::RegExpLiteral(re) => {
            let pat = re.regex.pattern.text.as_str();
            pat.contains("file:\\/\\/") || pat.contains("file://")
        }
        Expression::Identifier(_) => {
            symbol_of(cx, expr).and_then(|sym| local_initializer(cx, sym)).is_some_and(|init| is_file_url_replace_pattern(cx, init))
        }
        _ => false,
    }
}

fn fn_has_windows_drive_or_sep_guard(cx: &Cx, node: NodeId) -> bool {
    let scope_span =
        cx.enclosing_function(node).map(|f| cx.semantic.nodes().kind(f).span()).unwrap_or_else(|| cx.semantic.nodes().program().span);
    let scope_text = scope_span.source_text(cx.text());
    scope_text.contains("win32")
        || scope_text.contains("replaceAll('\\\\'")
        || scope_text.contains("replaceAll(\"\\\\\"")
        || scope_text.contains("replace(/\\\\/g")
        || scope_text.contains("toPosixPath")
        || scope_text.contains("fileURLToPath")
        || scope_text.contains("[A-Za-z]:")
        || scope_text.contains("[a-zA-Z]:")
}

fn receiver_looks_like_file_url(cx: &Cx, expr: &Expression, node: NodeId, file_url_locals: &BTreeSet<SymbolId>) -> bool {
    let inner = expr.get_inner_expression();
    if is_import_meta_prop(inner, "url") || symbol_of(cx, inner).is_some_and(|sym| file_url_locals.contains(&sym)) {
        return true;
    }
    if let Expression::Identifier(id) = inner {
        let lower = id.name.to_ascii_lowercase();
        if lower.contains("fileurl") || lower.contains("fileuri") || lower.contains("moduleurl") {
            return true;
        }
    }
    let recv_text = inner.span().source_text(cx.text());
    cx.ancestors(node).any(|(_, kind)| match kind {
        AstKind::IfStatement(ifs) => {
            let t = ifs.test.span().source_text(cx.text());
            t.contains(recv_text) && t.contains("file://")
        }
        AstKind::ConditionalExpression(c) => {
            let t = c.test.span().source_text(cx.text());
            t.contains(recv_text) && t.contains("file://")
        }
        _ => false,
    })
}

fn is_extended_os_path_expr(cx: &Cx, expr: &Expression, named_path_syms: &BTreeSet<SymbolId>) -> bool {
    let inner = expr.get_inner_expression();
    if is_import_meta_prop(inner, "dirname") || is_import_meta_prop(inner, "filename") {
        return true;
    }
    let Expression::CallExpression(call) = inner else { return false };
    match call.callee.get_inner_expression() {
        Expression::Identifier(_) => symbol_of(cx, &call.callee).is_some_and(|sym| named_path_syms.contains(&sym)),
        Expression::StaticMemberExpression(_) => matches!(
            super::callee_chain(&call.callee).as_slice(),
            ["path" | "nodePath", "win32", "join" | "resolve" | "dirname" | "normalize" | "relative"]
        ),
        _ => false,
    }
}

fn check_windows_drive_or_sep_slice(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }

    let mut named_path_syms: BTreeSet<SymbolId> = BTreeSet::new();
    for node in cx.nodes() {
        let AstKind::ImportDeclaration(imp) = node.kind() else { continue };
        let Some(src) = imp.source.value.as_str() else { continue };
        let Some(specifiers) = &imp.specifiers else { continue };
        for spec in specifiers {
            let ImportDeclarationSpecifier::ImportSpecifier(s) = spec else { continue };
            let imported = s.imported.name().as_str();
            let is_os_path_fn = match src {
                "path" | "node:path" | "path/win32" | "node:path/win32" => NAMED_OS_PATH_FNS.contains(&imported),
                "os" | "node:os" => NAMED_OS_DIR_FNS.contains(&imported),
                "process" | "node:process" => imported == "cwd",
                _ => false,
            };
            if is_os_path_fn && let Some(sym) = s.local.symbol_id.get() {
                named_path_syms.insert(sym);
            }
        }
    }

    let mut file_url_locals: BTreeSet<SymbolId> = BTreeSet::new();
    let mut meta_pathname_locals: BTreeSet<SymbolId> = BTreeSet::new();
    let mut extended_os_path_locals: BTreeSet<SymbolId> = BTreeSet::new();

    for node in cx.nodes() {
        let AstKind::VariableDeclarator(d) = node.kind() else { continue };
        let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
        let (Some(sym), Some(init)) = (id.symbol_id.get(), &d.init) else { continue };
        let inner = init.get_inner_expression();

        if is_import_meta_prop(inner, "url")
            || matches!(inner, Expression::CallExpression(c) if super::callee_name(&c.callee) == Some("pathToFileURL"))
            || matches!(inner, Expression::StringLiteral(s) if s.value.as_str().is_some_and(|v| v.starts_with("file://")))
        {
            file_url_locals.insert(sym);
        }
        if let Expression::StaticMemberExpression(m) = inner
            && m.property.name == "pathname"
            && is_new_url_from_import_meta(&m.object)
        {
            meta_pathname_locals.insert(sym);
        }
        if is_extended_os_path_expr(cx, inner, &named_path_syms) {
            extended_os_path_locals.insert(sym);
        }
    }

    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };

        if let Some(callee_name) = super::callee_name(&call.callee)
            && FS_PATH_SINK_FNS.contains(&callee_name)
            && !fn_has_windows_drive_or_sep_guard(cx, node.id())
        {
            let has_raw_meta_pathname = call.arguments.iter().filter_map(Argument::as_expression).any(|arg| {
                let inner = arg.get_inner_expression();
                matches!(inner, Expression::StaticMemberExpression(m) if m.property.name == "pathname" && is_new_url_from_import_meta(&m.object))
                    || symbol_of(cx, inner).is_some_and(|s| meta_pathname_locals.contains(&s))
            });
            if has_raw_meta_pathname {
                out.push(cx.finding(
                    &WINDOWS_DRIVE_OR_SEP_SLICE,
                    node.id(),
                    format!(
                        "`new URL(..., import.meta.url).pathname` passed to `{callee_name}()` produces a leading `/C:/...` path on Windows; use `fileURLToPath(...)`"
                    ),
                ));
                continue;
            }
        }

        let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { continue };
        let method = m.property.name.as_str();

        match method {
            "replace" | "replaceAll" => {
                let (Some(pat), Some(rep)) =
                    (call.arguments.first().and_then(Argument::as_expression), call.arguments.get(1).and_then(Argument::as_expression))
                else {
                    continue;
                };
                if is_file_url_replace_pattern(cx, pat)
                    && matches!(rep.get_inner_expression(), Expression::StringLiteral(s) if s.value.as_str() == Some(""))
                    && !fn_has_windows_drive_or_sep_guard(cx, node.id())
                {
                    out.push(cx.finding(
                        &WINDOWS_DRIVE_OR_SEP_SLICE,
                        node.id(),
                        "stripping `file://` manually leaves a leading `/C:/...` drive path on Windows; use `fileURLToPath(...)` instead"
                            .to_string(),
                    ));
                }
            }
            "slice" | "substring" => {
                let Some(arg0) = call.arguments.first().and_then(Argument::as_expression) else { continue };
                let explicit_file_len = is_file_url_literal_len(arg0);
                let magic_seven_on_file_url = matches!(arg0.get_inner_expression(), Expression::NumericLiteral(n) if n.value == 7.0)
                    && receiver_looks_like_file_url(cx, &m.object, node.id(), &file_url_locals);
                if (explicit_file_len || magic_seven_on_file_url) && !fn_has_windows_drive_or_sep_guard(cx, node.id()) {
                    out.push(cx.finding(
                        &WINDOWS_DRIVE_OR_SEP_SLICE,
                        node.id(),
                        format!(
                            "`.{method}()` stripping `file://` leaves a leading `/C:/...` drive path on Windows; use `fileURLToPath(...)` instead"
                        ),
                    ));
                }
            }
            // Default `path.join`/`__dirname`/`process.cwd`/`os.tmpdir` are owned by `hardcoded-posix-path-split`.
            "split" => {
                let is_slash = call
                    .arguments
                    .first()
                    .and_then(Argument::as_expression)
                    .is_some_and(|a| matches!(a.get_inner_expression(), Expression::StringLiteral(s) if s.value.as_str() == Some("/")));
                if !is_slash || fn_has_windows_drive_or_sep_guard(cx, node.id()) {
                    continue;
                }
                let recv = m.object.get_inner_expression();
                let is_unnormalized_os_path = is_extended_os_path_expr(cx, recv, &named_path_syms)
                    || symbol_of(cx, recv).is_some_and(|s| extended_os_path_locals.contains(&s));
                if is_unnormalized_os_path {
                    out.push(cx.finding(
                        &WINDOWS_DRIVE_OR_SEP_SLICE,
                        node.id(),
                        "`.split('/')` on an unnormalized OS path breaks on Windows `\\` separators; normalize backslashes or use `path.sep`"
                            .to_string(),
                    ));
                }
            }
            _ => {}
        }
    }
}
