//! High-signal local anti-slop rules mined from production bug reviews and real-world incidents:
//! - `async-read-before-await` (P1)
//! - `fanout-shared-mutable-payload` (P1)
//! - `mismatched-timer-cleanup` (P1)
//! - `unbounded-stream-buffer` (P1)
//! - `url-credential-leak-in-log` (P1)
//! - `date-utc-two-digit-year` (P2)
//! - `hardcoded-posix-path-split` (P2)
//! - `http-header-case-or-media-type` (P2)
//! - `shallow-clone-nested-mutable` (P2)
//! - `defensive-optional-chain-after-assert` (P3)
//! - `spread-concat-then-iterate` (P3)
//! - `repeated-branch-subexpression` (P4)

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    ArrayExpressionElement, AssignmentTarget, BinaryOperator, BindingPattern, ChainElement, Expression, ForStatementLeft, IfStatement,
    ObjectPropertyKind, PropertyKey, Statement,
};
use oxc_span::GetSpan;
use std::collections::{BTreeMap, BTreeSet};

pub static ASYNC_READ_BEFORE_AWAIT: Rule = Rule {
    id: "async-read-before-await",
    summary: "A property of an object read into a local before an `await` that receives that same object, and only used after the `await`",
    help: "read the property after the `await` so mutations performed during the awaited call are not lost",
    profile: None,
    priority: Priority::P1,
    category: Category::Async,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_async_read_before_await),
    rewitness: None,
};

pub static URL_CREDENTIAL_LEAK_IN_LOG: Rule = Rule {
    id: "url-credential-leak-in-log",
    summary: "A connection URL or DSN interpolated directly into an Error message or log call without redacting credentials",
    help: "strip `username:password@` with a URL redaction helper (or log only `origin` / `host`) before interpolating",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_url_credential_leak),
    rewitness: None,
};

pub static DATE_UTC_TWO_DIGIT_YEAR: Rule = Rule {
    id: "date-utc-two-digit-year",
    summary: "`Date.UTC(year, ...)` with a non-constant or two-digit year silently maps years 0-99 into 1900-1999",
    help: "construct the `Date` and call `setUTCFullYear(year, month, day)` when years below 100 are possible",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_date_utc_two_digit_year),
    rewitness: None,
};

pub static DEFENSIVE_OPTIONAL_CHAIN_AFTER_ASSERT: Rule = Rule {
    id: "defensive-optional-chain-after-assert",
    summary: "Optional chaining `x?.` on a binding already narrowed non-null by `assert(x)` in the same block",
    help: "replace `x?.` with direct property access `x.` after the assertion",
    profile: None,
    priority: Priority::P3,
    category: Category::Readability,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_defensive_optional_chain),
    rewitness: None,
};

pub static SPREAD_CONCAT_THEN_ITERATE: Rule = Rule {
    id: "spread-concat-then-iterate",
    summary: "`[...a, ...b].filter/some/find/every/forEach(...)` allocates a throwaway concatenated array copy just to iterate",
    help: "iterate each source directly or extract a zero-allocation helper instead of copying both arrays first",
    profile: None,
    priority: Priority::P3,
    category: Category::Readability,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_spread_concat_then_iterate),
    rewitness: None,
};

pub static REPEATED_BRANCH_SUBEXPRESSION: Rule = Rule {
    id: "repeated-branch-subexpression",
    summary: "The same non-trivial call expression repeated verbatim across every branch of an `if`/`else`",
    help: "hoist the repeated expression into a single `const` before the branch",
    profile: None,
    priority: Priority::P4,
    category: Category::Readability,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_repeated_branch_subexpression),
    rewitness: None,
};

pub static FANOUT_SHARED_MUTABLE_PAYLOAD: Rule = Rule {
    id: "fanout-shared-mutable-payload",
    summary: "A loop delivering the same mutable binary buffer (`Uint8Array`/`ArrayBuffer`/`Buffer`/`DataView`) to multiple listeners without cloning per recipient",
    help: "copy the buffer per recipient (e.g. `buf.slice()` or `new Uint8Array(buf)`) so one listener mutating or transferring it cannot corrupt other listeners",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_fanout_shared_mutable_payload),
    rewitness: None,
};

pub static UNBOUNDED_STREAM_BUFFER: Rule = Rule {
    id: "unbounded-stream-buffer",
    summary: "A stream reader loop or `'data'` handler accumulating chunks into memory without enforcing a byte or length cap",
    help: "track total bytes read and abort or reject once a maximum byte limit is exceeded",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_unbounded_stream_buffer),
    rewitness: None,
};

pub static SHALLOW_CLONE_NESTED_MUTABLE: Rule = Rule {
    id: "shallow-clone-nested-mutable",
    summary: "A shallow clone (`{ ...orig }` or `Object.assign({}, orig)`) followed by mutating a nested property or collection in place, corrupting the original",
    help: "clone the nested property too (e.g. `{ ...orig, items: [...orig.items] }` or `structuredClone(orig)`) before mutating it",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_shallow_clone_nested_mutable),
    rewitness: None,
};

pub static HARDCODED_POSIX_PATH_SPLIT: Rule = Rule {
    id: "hardcoded-posix-path-split",
    summary: "Calling `.split('/')`, `.startsWith('/')`, `.endsWith('/')`, or `.lastIndexOf('/')` directly on a raw OS filesystem path without separator normalization",
    help: "use `path.sep` / `path.parse()` or normalize backslashes first (`.replaceAll('\\\\', '/')`) so Windows paths do not break",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_hardcoded_posix_path_split),
    rewitness: None,
};

pub static HTTP_HEADER_CASE_OR_MEDIA_TYPE: Rule = Rule {
    id: "http-header-case-or-media-type",
    summary: "Case-sensitive or parameter-blind HTTP header / `Content-Type` handling (spreading unknown headers over a hardcoded header key, exact `=== 'application/json'` check, or uppercase `req.headers['Content-Type']`)",
    help: "use `new Headers(...)` or lowercase keys before merging/lookup, and parse the media type via `.split(';', 1)[0].trim().toLowerCase()`",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_http_header_case_or_media_type),
    rewitness: None,
};

pub static MISMATCHED_TIMER_CLEANUP: Rule = Rule {
    id: "mismatched-timer-cleanup",
    summary: "A timer created with `setTimeout` cleared with `clearInterval` (or `setInterval` cleared with `clearTimeout`)",
    help: "match `setTimeout` with `clearTimeout` and `setInterval` with `clearInterval`",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_mismatched_timer_cleanup),
    rewitness: None,
};

pub static SET_COOKIE_HEADER_OVERWRITE: Rule = Rule {
    id: "set-cookie-header-overwrite",
    summary: "Calling `headers.set('set-cookie', ...)` overwrites all previously set `Set-Cookie` headers instead of appending",
    help: "use `headers.append('set-cookie', ...)` so existing cookies (session, CSRF, auth) are preserved",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_set_cookie_header_overwrite),
    rewitness: None,
};

pub static FALSY_CACHE_LOOKUP: Rule = Rule {
    id: "falsy-cache-lookup",
    summary: "Testing `const v = map.get(k); if (!v)` before `map.set(k, ...)` silently misses cached falsy values (`false`, `0`, `''`, `null`)",
    help: "check `if (!map.has(k))` (or `if (v === undefined)`) instead of truthiness so falsy values remain cached",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_falsy_cache_lookup),
    rewitness: None,
};

const CREDENTIAL_URL_NAMES: &[&str] = &[
    "redisurl",
    "databaseurl",
    "dburl",
    "connectionurl",
    "connurl",
    "mongourl",
    "postgresurl",
    "pgurl",
    "amqpurl",
    "brokerurl",
    "proxyurl",
    "dsn",
    "connectionstring",
];

const REDACTION_HINTS: &[&str] = &["redact", "sanitize", "mask", "safe", "origin", "hostname", "host", "pathname", "protocol"];

fn is_credential_url_ident(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    CREDENTIAL_URL_NAMES.iter().any(|k| lower == *k || lower.ends_with(k))
}

fn contains_redaction_hint(snippet: &str) -> bool {
    let lower = snippet.to_ascii_lowercase();
    REDACTION_HINTS.iter().any(|h| lower.contains(h))
}

fn expr_exposes_credential_url(expr: &Expression, text: &str) -> Option<String> {
    let inner = expr.get_inner_expression();
    let span = inner.span();
    let raw = &text[span.start as usize..span.end as usize];
    if contains_redaction_hint(raw) {
        return None;
    }
    match inner {
        Expression::Identifier(id) if is_credential_url_ident(id.name.as_str()) => Some(id.name.to_string()),
        Expression::StaticMemberExpression(m) => {
            if matches!(m.property.name.as_str(), "href" | "url")
                && let Expression::Identifier(obj) = m.object.get_inner_expression()
                && is_credential_url_ident(obj.name.as_str())
            {
                return Some(raw.to_string());
            }
            if is_credential_url_ident(m.property.name.as_str()) {
                return Some(raw.to_string());
            }
            None
        }
        Expression::TemplateLiteral(tpl) => {
            for e in &tpl.expressions {
                if let Some(hit) = expr_exposes_credential_url(e, text) {
                    return Some(hit);
                }
            }
            None
        }
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
            expr_exposes_credential_url(&b.left, text).or_else(|| expr_exposes_credential_url(&b.right, text))
        }
        _ => None,
    }
}

fn check_url_credential_leak(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let text = cx.text();
    for node in cx.nodes() {
        let (is_sink, args) = match node.kind() {
            AstKind::NewExpression(n) => {
                let name = super::callee_name(&n.callee).unwrap_or("");
                (name == "Error" || name.ends_with("Error"), Some(&n.arguments))
            }
            AstKind::CallExpression(c) => {
                let sink = match &c.callee {
                    Expression::Identifier(id) => id.name == "Error" || id.name.ends_with("Error"),
                    Expression::StaticMemberExpression(m) => {
                        let method_log = matches!(m.property.name.as_str(), "log" | "error" | "warn" | "info" | "debug");
                        let obj_log = matches!(
                            m.object.get_inner_expression(),
                            Expression::Identifier(id) if matches!(id.name.as_str(), "console" | "logger" | "log")
                        );
                        method_log && obj_log
                    }
                    _ => false,
                };
                (sink, Some(&c.arguments))
            }
            _ => (false, None),
        };
        if !is_sink {
            continue;
        }
        let Some(args) = args else { continue };
        for arg in args {
            let Some(expr) = arg.as_expression() else { continue };
            if let Some(hit) = expr_exposes_credential_url(expr, text) {
                out.push(cx.finding(
                    &URL_CREDENTIAL_LEAK_IN_LOG,
                    node.id(),
                    format!("`{hit}` may contain embedded credentials when interpolated into an error or log message"),
                ));
                break;
            }
        }
    }
}

fn check_date_utc_two_digit_year(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let text = cx.text();
    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Expression::StaticMemberExpression(callee) = &call.callee else { continue };
        if callee.property.name != "UTC" {
            continue;
        }
        let Expression::Identifier(obj) = callee.object.get_inner_expression() else { continue };
        if obj.name != "Date" {
            continue;
        }
        let Some(first_arg) = call.arguments.first().and_then(|a| a.as_expression()) else { continue };
        let first_text = &text[first_arg.span().start as usize..first_arg.span().end as usize];
        if first_text.contains("getUTCFullYear") || first_text.contains("getFullYear") {
            continue;
        }
        let risky = match first_arg.get_inner_expression() {
            Expression::NumericLiteral(n) => n.value >= 0.0 && n.value < 100.0,
            Expression::UnaryExpression(_) => false,
            _ => true,
        };
        if !risky {
            continue;
        }
        if let Some(fn_node) = cx.enclosing_function(node.id()) {
            let fn_span = cx.semantic.nodes().kind(fn_node).span();
            let body = &text[fn_span.start as usize..fn_span.end as usize];
            if body.contains("setUTCFullYear") || body.contains("< 100") || body.contains(">= 100") || body.contains("DateTimeFormat") {
                continue;
            }
        }
        out.push(cx.finding(
            &DATE_UTC_TWO_DIGIT_YEAR,
            node.id(),
            "`Date.UTC()` silently maps years 0-99 to 1900-1999; use `setUTCFullYear()` for arbitrary years".to_string(),
        ));
    }
}

const ITERATING_ARRAY_METHODS: &[&str] = &["filter", "some", "find", "every", "forEach", "findIndex"];

fn check_spread_concat_then_iterate(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Expression::StaticMemberExpression(callee) = &call.callee else { continue };
        let method = callee.property.name.as_str();
        if !ITERATING_ARRAY_METHODS.contains(&method) {
            continue;
        }
        let Expression::ArrayExpression(arr) = callee.object.get_inner_expression() else { continue };
        let spreads = arr.elements.iter().filter(|el| matches!(el, ArrayExpressionElement::SpreadElement(_))).count();
        if spreads >= 2 {
            out.push(cx.finding(
                &SPREAD_CONCAT_THEN_ITERATE,
                node.id(),
                format!("spread concatenation allocates a throwaway array just to call `.{method}()`"),
            ));
        }
    }
}

fn asserted_binding(stmt: &Statement) -> Option<String> {
    let Statement::ExpressionStatement(es) = stmt else { return None };
    let Expression::CallExpression(call) = es.expression.get_inner_expression() else { return None };
    let callee = super::callee_name(&call.callee)?;
    if !matches!(callee, "assert" | "assertUsage" | "invariant") {
        return None;
    }
    let first = call.arguments.first()?.as_expression()?.get_inner_expression();
    match first {
        Expression::Identifier(id) => Some(id.name.to_string()),
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::Inequality | BinaryOperator::StrictInequality) => {
            let is_nullish = |e: &Expression| {
                matches!(e.get_inner_expression(), Expression::NullLiteral(_))
                    || matches!(e.get_inner_expression(), Expression::Identifier(id) if id.name == "undefined")
            };
            if let Expression::Identifier(id) = b.left.get_inner_expression()
                && is_nullish(&b.right)
            {
                return Some(id.name.to_string());
            }
            if let Expression::Identifier(id) = b.right.get_inner_expression()
                && is_nullish(&b.left)
            {
                return Some(id.name.to_string());
            }
            None
        }
        _ => None,
    }
}

fn check_defensive_optional_chain(cx: &Cx, out: &mut Vec<Finding>) {
    let text = cx.text();
    for node in cx.nodes() {
        let stmts: &[Statement] = match node.kind() {
            AstKind::BlockStatement(block) => &block.body,
            AstKind::FunctionBody(body) => &body.statements,
            _ => continue,
        };
        let mut asserted: BTreeSet<String> = BTreeSet::new();
        for stmt in stmts {
            if let Some(name) = asserted_binding(stmt) {
                asserted.insert(name);
                continue;
            }
            if asserted.is_empty() {
                continue;
            }
            let stmt_span = stmt.span();
            let stmt_text = &text[stmt_span.start as usize..stmt_span.end as usize];
            // Conservative invalidation if any asserted name appears on the LHS of an assignment.
            asserted.retain(|name| !stmt_text.contains(&format!("{name} =")) && !stmt_text.contains(&format!("{name}=")));
            if asserted.is_empty() {
                continue;
            }
            for inner in cx.nodes() {
                let AstKind::ChainExpression(chain) = inner.kind() else { continue };
                if !stmt_span.contains_inclusive(chain.span) {
                    continue;
                }
                let root_opt = match &chain.expression {
                    ChainElement::StaticMemberExpression(m) if m.optional => match m.object.get_inner_expression() {
                        Expression::Identifier(id) => Some(id.name.as_str()),
                        _ => None,
                    },
                    ChainElement::CallExpression(c) if c.optional => match c.callee.get_inner_expression() {
                        Expression::Identifier(id) => Some(id.name.as_str()),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(name) = root_opt
                    && asserted.contains(name)
                {
                    out.push(cx.finding(
                        &DEFENSIVE_OPTIONAL_CHAIN_AFTER_ASSERT,
                        inner.id(),
                        format!("`{name}` was already asserted non-null above; replace `?.` with direct access"),
                    ));
                }
            }
        }
    }
}

const IMPURE_METHOD_NAMES: &[&str] = &[
    "push",
    "pop",
    "shift",
    "unshift",
    "splice",
    "set",
    "delete",
    "clear",
    "add",
    "write",
    "send",
    "emit",
    "log",
    "warn",
    "error",
    "info",
    "debug",
    "next",
    "resolve",
    "reject",
    "abort",
    "assign",
    "objectAssign",
    "consumed",
    "onConsumed",
    "close",
    "dispose",
    "notify",
    "record",
];

fn is_impure_callee(name: &str) -> bool {
    if IMPURE_METHOD_NAMES.contains(&name) {
        return true;
    }
    let prefixes = [
        "set", "add", "remove", "delete", "abort", "assert", "assign", "emit", "send", "on", "handle", "start", "stop", "close", "dispose",
        "update", "write", "notify", "record", "log", "warn", "throw", "mark", "register", "enqueue", "flush",
    ];
    prefixes.iter().any(|p| name.starts_with(p) && (name.len() == p.len() || name.as_bytes()[p.len()].is_ascii_uppercase()))
}

fn call_uses_branch_local(cx: &Cx, call_span: oxc_span::Span, if_start: u32) -> bool {
    let scoping = cx.semantic.scoping();
    for node in cx.nodes() {
        let AstKind::IdentifierReference(id) = node.kind() else { continue };
        if !call_span.contains_inclusive(id.span) {
            continue;
        }
        if let Some(sym) = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) {
            let decl_span = cx.semantic.nodes().kind(scoping.symbol_declaration(sym)).span();
            if decl_span.start >= if_start {
                return true;
            }
        }
    }
    false
}

fn collect_branch_calls<'a>(cx: &Cx, span: oxc_span::Span, if_start: u32, text: &'a str) -> BTreeSet<&'a str> {
    let mut calls = BTreeSet::new();
    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        if !span.contains_inclusive(call.span) {
            continue;
        }
        // Only hoist pure value expressions, never standalone void side-effect statements.
        if matches!(cx.parent(node.id()).1, AstKind::ExpressionStatement(_)) {
            continue;
        }
        let s = call.span;
        let len = (s.end - s.start) as usize;
        if !(18..=120).contains(&len) {
            continue;
        }
        if super::callee_name(&call.callee).is_some_and(is_impure_callee) {
            continue;
        }
        if call_uses_branch_local(cx, s, if_start) {
            continue;
        }
        let snippet = text[s.start as usize..s.end as usize].trim();
        if !snippet.contains('\n') {
            calls.insert(snippet);
        }
    }
    calls
}

fn check_repeated_branch_subexpression(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let text = cx.text();
    for node in cx.nodes() {
        let AstKind::IfStatement(if_stmt) = node.kind() else { continue };
        // Skip nested `else if` — evaluate at the top of the chain only.
        if matches!(cx.parent(node.id()).1, AstKind::IfStatement(p) if p.alternate.as_ref().is_some_and(|a| a.span() == if_stmt.span)) {
            continue;
        }
        let mut branches: Vec<&Statement> = Vec::new();
        let mut cur: &IfStatement = if_stmt;
        let has_final_else = loop {
            branches.push(&cur.consequent);
            match &cur.alternate {
                Some(Statement::IfStatement(next)) => cur = next,
                Some(other) => {
                    branches.push(other);
                    break true;
                }
                None => break false,
            }
        };
        if !has_final_else || branches.len() < 2 {
            continue;
        }
        // When every branch executes the exact same statements (ignoring comments/braces),
        // `identical-branches` already owns the finding.
        let distinct_branches: BTreeSet<Vec<&str>> = branches
            .iter()
            .map(|stmt| match stmt {
                Statement::BlockStatement(b) => {
                    b.body.iter().map(|s| text[s.span().start as usize..s.span().end as usize].trim()).collect()
                }
                other => vec![text[other.span().start as usize..other.span().end as usize].trim()],
            })
            .collect();
        if distinct_branches.len() < 2 {
            continue;
        }
        let mut common = collect_branch_calls(cx, branches[0].span(), if_stmt.span.start, text);
        for stmt in &branches[1..] {
            if common.is_empty() {
                break;
            }
            let next = collect_branch_calls(cx, stmt.span(), if_stmt.span.start, text);
            common.retain(|c| next.contains(c));
        }
        if let Some(expr) = common.into_iter().max_by_key(|s| s.len()) {
            out.push(cx.finding(
                &REPEATED_BRANCH_SUBEXPRESSION,
                node.id(),
                format!("`{expr}` is evaluated identically in every branch; hoist it into one `const` before the `if`"),
            ));
        }
    }
}

fn root_identifier<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => Some(id.name.as_str()),
        Expression::StaticMemberExpression(m) => root_identifier(&m.object),
        Expression::ChainExpression(c) => match &c.expression {
            ChainElement::StaticMemberExpression(m) => root_identifier(&m.object),
            _ => None,
        },
        _ => None,
    }
}

fn contains_ident_token(haystack: &str, ident: &str) -> bool {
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

fn is_snapshot_local_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    matches!(
        lower.as_str(),
        "old" | "prev" | "before" | "from" | "initial" | "orig" | "original" | "prior" | "snapshot" | "start" | "first"
    ) || lower.starts_with("old")
        || lower.ends_with("old")
        || lower.starts_with("prev")
        || lower.ends_with("prev")
        || lower.starts_with("before")
        || lower.ends_with("before")
        || lower.starts_with("initial")
        || lower.starts_with("orig")
        || lower.starts_with("prior")
        || lower.starts_with("existing")
        || lower.starts_with("saved")
        || lower.starts_with("was")
}

fn stmt_awaits_call_with_root(cx: &Cx, stmt_span: oxc_span::Span, root: &str) -> bool {
    for node in cx.nodes() {
        let AstKind::AwaitExpression(aw) = node.kind() else { continue };
        if !stmt_span.contains_inclusive(aw.span) {
            continue;
        }
        let Expression::CallExpression(call) = aw.argument.get_inner_expression() else { continue };
        let receiver_matches = match call.callee.get_inner_expression() {
            Expression::StaticMemberExpression(m) => root_identifier(&m.object) == Some(root),
            _ => false,
        };
        let arg_matches = call.arguments.iter().any(|a| a.as_expression().and_then(root_identifier) == Some(root));
        if receiver_matches || arg_matches {
            return true;
        }
    }
    false
}

fn check_async_read_before_await(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let text = cx.text();
    for node in cx.nodes() {
        let stmts: &[Statement] = match node.kind() {
            AstKind::BlockStatement(block) => &block.body,
            AstKind::FunctionBody(body) => &body.statements,
            _ => continue,
        };
        let Some(enclosing) = cx.enclosing_function(node.id()) else { continue };
        let is_async = match cx.semantic.nodes().kind(enclosing) {
            AstKind::Function(f) => f.r#async,
            AstKind::ArrowFunctionExpression(f) => f.r#async,
            _ => false,
        };
        if !is_async || stmts.len() < 3 {
            continue;
        }
        // Track `const local = root.prop` declarations before an `await call(root)` statement.
        let mut pre_reads: BTreeMap<String, (usize, String, String, oxc_span::Span)> = BTreeMap::new();
        for (idx, stmt) in stmts.iter().enumerate() {
            if let Statement::VariableDeclaration(decl) = stmt
                && decl.declarations.len() == 1
                && let Some(d) = decl.declarations.first()
                && let BindingPattern::BindingIdentifier(id) = &d.id
                && !is_snapshot_local_name(id.name.as_str())
                && let Some(init) = &d.init
                && matches!(init.get_inner_expression(), Expression::StaticMemberExpression(_) | Expression::ChainExpression(_))
                && let Some(root) = root_identifier(init)
                && !matches!(root, "process" | "Math" | "Object" | "Array" | "JSON" | "Number" | "String" | "Date" | "console")
            {
                let init_span = init.span();
                let init_text = text[init_span.start as usize..init_span.end as usize].trim().to_string();
                pre_reads.insert(id.name.to_string(), (idx, root.to_string(), init_text, d.span));
                continue;
            }
            if pre_reads.is_empty() {
                continue;
            }
            let stmt_span = stmt.span();
            let mut flagged = Vec::new();
            for (local, &(decl_idx, ref root, ref init_text, decl_span)) in &pre_reads {
                if !stmt_awaits_call_with_root(cx, stmt_span, root) {
                    continue;
                }
                // Ensure `local` was NOT read between declaration and the await statement,
                // IS read after the await statement, and `root.prop` is NOT also re-read for a before/after diff.
                let read_before = stmts[decl_idx + 1..=idx].iter().any(|s| {
                    let sp = s.span();
                    contains_ident_token(&text[sp.start as usize..sp.end as usize], local)
                });
                if read_before {
                    continue;
                }
                let read_after = stmts[idx + 1..].iter().any(|s| {
                    let sp = s.span();
                    contains_ident_token(&text[sp.start as usize..sp.end as usize], local)
                });
                let re_read_same_prop = stmts[idx + 1..].iter().any(|s| {
                    let sp = s.span();
                    text[sp.start as usize..sp.end as usize].contains(init_text.as_str())
                });
                if read_after
                    && !re_read_same_prop
                    && let Some(target_node) = cx.nodes().find(|n| n.kind().span() == decl_span)
                {
                    out.push(cx.finding(
                        &ASYNC_READ_BEFORE_AWAIT,
                        target_node.id(),
                        format!(
                            "`{local}` is read from `{root}` before `await` passes `{root}` to an async call, and only used afterwards"
                        ),
                    ));
                    flagged.push(local.clone());
                }
            }
            for name in flagged {
                pre_reads.remove(&name);
            }
        }
    }
}

const BINARY_BUFFER_TYPES: &[&str] = &[
    "Uint8Array",
    "Uint8ClampedArray",
    "Int8Array",
    "Uint16Array",
    "Int16Array",
    "Uint32Array",
    "Int32Array",
    "Float32Array",
    "Float64Array",
    "BigInt64Array",
    "BigUint64Array",
    "ArrayBuffer",
    "DataView",
    "Buffer",
];

fn is_binary_buffer_type(ty_text: &str) -> bool {
    BINARY_BUFFER_TYPES.iter().any(|t| contains_ident_token(ty_text, t))
}

fn is_binary_buffer_expr(expr: &Expression) -> bool {
    match expr.get_inner_expression() {
        Expression::NewExpression(n) => {
            matches!(n.callee.get_inner_expression(), Expression::Identifier(id) if BINARY_BUFFER_TYPES.contains(&id.name.as_str()))
        }
        Expression::CallExpression(c) => match c.callee.get_inner_expression() {
            Expression::StaticMemberExpression(m) => {
                let method = m.property.name.as_str();
                matches!(
                    (m.object.get_inner_expression(), method),
                    (Expression::Identifier(id), "from" | "alloc" | "allocUnsafe" | "concat") if id.name.as_str() == "Buffer"
                ) || matches!(method, "encode" | "subarray")
            }
            _ => false,
        },
        _ => false,
    }
}

fn collect_outer_binary_buffers(cx: &Cx, enclosing_fn: oxc_syntax::node::NodeId, loop_start: u32) -> BTreeSet<String> {
    let mut bufs = BTreeSet::new();
    let fn_span = cx.semantic.nodes().kind(enclosing_fn).span();
    let text = cx.text();
    // Typed parameters of enclosing function
    let params = match cx.semantic.nodes().kind(enclosing_fn) {
        AstKind::Function(f) => Some(&f.params),
        AstKind::ArrowFunctionExpression(f) => Some(&f.params),
        _ => None,
    };
    if let Some(params) = params {
        for p in &params.items {
            if let BindingPattern::BindingIdentifier(id) = &p.pattern
                && let Some(ann) = &p.type_annotation
                && is_binary_buffer_type(&text[ann.span.start as usize..ann.span.end as usize])
            {
                bufs.insert(id.name.to_string());
            }
        }
    }
    // Local buffer variables declared before the loop inside the same function
    for node in cx.nodes() {
        let AstKind::VariableDeclarator(decl) = node.kind() else { continue };
        if !fn_span.contains_inclusive(decl.span) || decl.span.start >= loop_start {
            continue;
        }
        let BindingPattern::BindingIdentifier(id) = &decl.id else { continue };
        let typed_buf =
            decl.type_annotation.as_ref().is_some_and(|ann| is_binary_buffer_type(&text[ann.span.start as usize..ann.span.end as usize]));
        let init_buf = decl.init.as_ref().is_some_and(is_binary_buffer_expr);
        if typed_buf || init_buf {
            bufs.insert(id.name.to_string());
        }
    }
    bufs
}

const FANOUT_METHODS: &[&str] = &["emit", "send", "notify", "dispatch", "deliver", "onMessage", "handle", "call", "postMessage", "next"];

fn check_fanout_shared_mutable_payload(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    for node in cx.nodes() {
        let (loop_span, loop_var, body_span) = match node.kind() {
            AstKind::ForOfStatement(f) => {
                let var = match &f.left {
                    ForStatementLeft::VariableDeclaration(vd) => vd.declarations.first().and_then(|d| match &d.id {
                        BindingPattern::BindingIdentifier(id) => Some(id.name.as_str()),
                        _ => None,
                    }),
                    _ => None,
                };
                (f.span, var, f.body.span())
            }
            AstKind::CallExpression(call) => {
                let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { continue };
                if m.property.name.as_str() != "forEach" {
                    continue;
                }
                let Some(cb) = call.arguments.first().and_then(|a| a.as_expression()) else { continue };
                let (var, bspan) = match cb.get_inner_expression() {
                    Expression::ArrowFunctionExpression(f) => (
                        f.params.items.first().and_then(|p| match &p.pattern {
                            BindingPattern::BindingIdentifier(id) => Some(id.name.as_str()),
                            _ => None,
                        }),
                        f.body.span(),
                    ),
                    Expression::FunctionExpression(f) => (
                        f.params.items.first().and_then(|p| match &p.pattern {
                            BindingPattern::BindingIdentifier(id) => Some(id.name.as_str()),
                            _ => None,
                        }),
                        f.body.as_ref().map_or(f.span, |b| b.span),
                    ),
                    _ => continue,
                };
                (call.span, var, bspan)
            }
            _ => continue,
        };
        let Some(loop_var) = loop_var else { continue };
        let Some(enclosing_fn) = cx.enclosing_function(node.id()) else { continue };
        let outer_bufs = collect_outer_binary_buffers(cx, enclosing_fn, loop_span.start);
        if outer_bufs.is_empty() {
            continue;
        }
        // Scan calls inside the loop body that invoke the loop variable directly (`listener(buf)`)
        // or call a delivery method on it (`sub.send(buf)`), passing a bare outer buffer identifier.
        for inner in cx.nodes() {
            let AstKind::CallExpression(call) = inner.kind() else { continue };
            if !body_span.contains_inclusive(call.span) {
                continue;
            }
            let invokes_recipient = match call.callee.get_inner_expression() {
                Expression::Identifier(id) => id.name.as_str() == loop_var,
                Expression::StaticMemberExpression(m) => {
                    matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name.as_str() == loop_var)
                        && FANOUT_METHODS.contains(&m.property.name.as_str())
                }
                _ => false,
            };
            if !invokes_recipient {
                continue;
            }
            for arg in &call.arguments {
                let Some(expr) = arg.as_expression() else { continue };
                if let Expression::Identifier(id) = expr.get_inner_expression()
                    && outer_bufs.contains(id.name.as_str())
                {
                    out.push(cx.finding(
                        &FANOUT_SHARED_MUTABLE_PAYLOAD,
                        inner.id(),
                        format!(
                            "passing shared mutable buffer `{}` directly to `{loop_var}` inside a fan-out loop lets one recipient corrupt or detach bytes for the others",
                            id.name
                        ),
                    ));
                    break;
                }
            }
        }
    }
}

const STREAM_CAP_HINTS: &[&str] = &[
    "byteLength",
    "maxBytes",
    "maxSize",
    "maxLength",
    "limit",
    "MAX_",
    "totalBytes",
    "receivedBytes",
    "bufferedBytes",
    "bytesRead",
    "chunkSize",
    "contentLength",
    "highWaterMark",
];

fn body_has_size_cap(cx: &Cx, body_span: oxc_span::Span, body_text: &str) -> bool {
    if STREAM_CAP_HINTS.iter().any(|h| body_text.contains(h)) {
        return true;
    }
    if body_text.contains(".length >")
        || body_text.contains(".length >=")
        || body_text.contains(".length<")
        || body_text.contains(".size >")
        || body_text.contains(".size >=")
    {
        return true;
    }
    // AST check: any `if (<numeric comparison>) { return | throw | break | destroy | abort | end | close }`
    // inside the loop/handler bounds the buffered size even when named `size`, `total`, `n`, etc.
    let text = cx.text();
    for inner in cx.nodes() {
        let AstKind::IfStatement(stmt) = inner.kind() else { continue };
        if !body_span.contains_inclusive(stmt.span) {
            continue;
        }
        let test_span = stmt.test.span();
        let test_text = &text[test_span.start as usize..test_span.end as usize];
        let has_rel = test_text.contains('>') || test_text.contains('<');
        if !has_rel {
            continue;
        }
        let cons_span = stmt.consequent.span();
        let cons_text = &text[cons_span.start as usize..cons_span.end as usize];
        if cons_text.contains("return")
            || cons_text.contains("throw")
            || cons_text.contains("break")
            || cons_text.contains("destroy")
            || cons_text.contains("abort")
            || cons_text.contains("close")
            || cons_text.contains("end(")
        {
            return true;
        }
    }
    false
}

fn is_bounded_event_or_stdin(cx: &Cx, right: &Expression, body_span: oxc_span::Span) -> bool {
    let text = cx.text();
    let rspan = right.span();
    let rtext = &text[rspan.start as usize..rspan.end as usize];
    // CLI reading process.stdin is standard terminal input, not an untrusted network body.
    if rtext.contains("process.stdin") {
        return true;
    }
    // Domain async iterators bounded by an AbortSignal and an explicit `break` sentinel
    // (e.g. `for await (const event of host.events(run, stop.signal)) { if (...) break }`).
    let has_signal = rtext.contains("signal") || rtext.contains("Signal");
    let body_text = &text[body_span.start as usize..body_span.end as usize];
    has_signal && body_text.contains("break")
}

fn body_accumulates_chunk(cx: &Cx, body_span: oxc_span::Span, chunk_name: &str) -> bool {
    for inner in cx.nodes() {
        if !body_span.contains_inclusive(inner.kind().span()) {
            continue;
        }
        match inner.kind() {
            AstKind::CallExpression(call) => {
                if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
                    && m.property.name.as_str() == "push"
                    && call.arguments.iter().any(|a| {
                        a.as_expression().is_some_and(
                            |e| matches!(e.get_inner_expression(), Expression::Identifier(id) if id.name.as_str() == chunk_name),
                        )
                    })
                {
                    return true;
                }
            }
            AstKind::AssignmentExpression(assign)
                if assign.operator == oxc_syntax::operator::AssignmentOperator::Addition
                    && matches!(assign.right.get_inner_expression(), Expression::Identifier(id) if id.name.as_str() == chunk_name) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn check_unbounded_stream_buffer(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let text = cx.text();
    for node in cx.nodes() {
        match node.kind() {
            AstKind::ForOfStatement(f) if f.r#await => {
                let chunk_name = match &f.left {
                    ForStatementLeft::VariableDeclaration(vd) => vd.declarations.first().and_then(|d| match &d.id {
                        BindingPattern::BindingIdentifier(id) => Some(id.name.as_str()),
                        _ => None,
                    }),
                    _ => None,
                };
                let Some(chunk_name) = chunk_name else { continue };
                let body_span = f.body.span();
                if is_bounded_event_or_stdin(cx, &f.right, body_span) {
                    continue;
                }
                let body_text = &text[body_span.start as usize..body_span.end as usize];
                if body_accumulates_chunk(cx, body_span, chunk_name) && !body_has_size_cap(cx, body_span, body_text) {
                    out.push(cx.finding(
                        &UNBOUNDED_STREAM_BUFFER,
                        node.id(),
                        format!("`for await` accumulates `{chunk_name}` chunks into memory without a byte or length cap"),
                    ));
                }
            }
            AstKind::CallExpression(call) => {
                let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { continue };
                if !matches!(m.property.name.as_str(), "on" | "addListener") || call.arguments.len() < 2 {
                    continue;
                }
                let is_data_event = call.arguments[0]
                    .as_expression()
                    .is_some_and(|e| matches!(e.get_inner_expression(), Expression::StringLiteral(s) if s.value.as_str() == Some("data")));
                if !is_data_event {
                    continue;
                }
                let Some(cb) = call.arguments[1].as_expression() else { continue };
                let (chunk_name, body_span) = match cb.get_inner_expression() {
                    Expression::ArrowFunctionExpression(f) => (
                        f.params.items.first().and_then(|p| match &p.pattern {
                            BindingPattern::BindingIdentifier(id) => Some(id.name.as_str()),
                            _ => None,
                        }),
                        f.body.span(),
                    ),
                    Expression::FunctionExpression(f) => (
                        f.params.items.first().and_then(|p| match &p.pattern {
                            BindingPattern::BindingIdentifier(id) => Some(id.name.as_str()),
                            _ => None,
                        }),
                        f.body.as_ref().map_or(f.span, |b| b.span),
                    ),
                    _ => continue,
                };
                let Some(chunk_name) = chunk_name else { continue };
                let body_text = &text[body_span.start as usize..body_span.end as usize];
                if body_accumulates_chunk(cx, body_span, chunk_name) && !body_has_size_cap(cx, body_span, body_text) {
                    out.push(cx.finding(
                        &UNBOUNDED_STREAM_BUFFER,
                        node.id(),
                        format!("`'data'` listener accumulates `{chunk_name}` chunks into memory without a byte or length cap"),
                    ));
                }
            }
            _ => {}
        }
    }
}

const MUTATING_COLLECTION_METHODS: &[&str] =
    &["push", "pop", "splice", "sort", "reverse", "shift", "unshift", "set", "delete", "add", "clear", "fill", "copyWithin"];

fn shallow_clone_overridden_keys(init: &Expression) -> Option<BTreeSet<String>> {
    match init.get_inner_expression() {
        Expression::ObjectExpression(obj) => {
            let mut has_spread = false;
            let mut overridden = BTreeSet::new();
            for prop in &obj.properties {
                match prop {
                    ObjectPropertyKind::SpreadProperty(_) => has_spread = true,
                    ObjectPropertyKind::ObjectProperty(p) => {
                        if let PropertyKey::StaticIdentifier(id) = &p.key {
                            overridden.insert(id.name.to_string());
                        }
                    }
                    ObjectPropertyKind::MethodProperty(m) => {
                        if let PropertyKey::StaticIdentifier(id) = &m.key {
                            overridden.insert(id.name.to_string());
                        }
                    }
                }
            }
            has_spread.then_some(overridden)
        }
        Expression::CallExpression(call) => {
            let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return None };
            if !matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name.as_str() == "Object")
                || m.property.name.as_str() != "assign"
                || call.arguments.len() < 2
            {
                return None;
            }
            let first_empty_obj = call.arguments[0]
                .as_expression()
                .is_some_and(|e| matches!(e.get_inner_expression(), Expression::ObjectExpression(o) if o.properties.is_empty()));
            first_empty_obj.then(BTreeSet::new)
        }
        _ => None,
    }
}

fn check_shallow_clone_nested_mutable(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    for node in cx.nodes() {
        let stmts: &[Statement] = match node.kind() {
            AstKind::BlockStatement(b) => &b.body,
            AstKind::FunctionBody(b) => &b.statements,
            _ => continue,
        };
        // Track `const copy = { ...orig }` -> set of top-level keys already cloned/overridden.
        let mut clones: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for stmt in stmts {
            if let Statement::VariableDeclaration(vd) = stmt {
                for d in &vd.declarations {
                    if let BindingPattern::BindingIdentifier(id) = &d.id
                        && let Some(init) = &d.init
                        && let Some(overridden) = shallow_clone_overridden_keys(init)
                    {
                        clones.insert(id.name.to_string(), overridden);
                    }
                }
                continue;
            }
            if clones.is_empty() {
                continue;
            }
            let sp = stmt.span();
            // First check if this statement directly overwrites `copy.prop = ...` (marking `prop` safe).
            if let Statement::ExpressionStatement(es) = stmt
                && let Expression::AssignmentExpression(assign) = es.expression.get_inner_expression()
                && let AssignmentTarget::StaticMemberExpression(m) = &assign.left
                && let Expression::Identifier(obj) = m.object.get_inner_expression()
                && let Some(overridden) = clones.get_mut(obj.name.as_str())
            {
                overridden.insert(m.property.name.to_string());
                continue;
            }
            // Check nested property mutations (`copy.a.b = ...`) or nested mutating calls (`copy.a.push(...)`).
            for inner in cx.nodes() {
                if !sp.contains_inclusive(inner.kind().span()) {
                    continue;
                }
                match inner.kind() {
                    AstKind::AssignmentExpression(assign) => {
                        let (nested_obj, prop_name) = match &assign.left {
                            AssignmentTarget::StaticMemberExpression(outer) => {
                                (outer.object.get_inner_expression(), outer.property.name.as_str())
                            }
                            AssignmentTarget::ComputedMemberExpression(outer) => (outer.object.get_inner_expression(), "[...]"),
                            _ => continue,
                        };
                        if let Expression::StaticMemberExpression(mid) = nested_obj
                            && let Expression::Identifier(root) = mid.object.get_inner_expression()
                            && let Some(overridden) = clones.get(root.name.as_str())
                            && !overridden.contains(mid.property.name.as_str())
                        {
                            out.push(cx.finding(
                                &SHALLOW_CLONE_NESTED_MUTABLE,
                                inner.id(),
                                format!(
                                    "`{}.{}.{prop_name}` mutates a nested property on shallow clone `{}`; clone `{}` first to avoid corrupting the original",
                                    root.name, mid.property.name, root.name, mid.property.name
                                ),
                            ));
                        }
                    }
                    AstKind::CallExpression(call) => {
                        let Expression::StaticMemberExpression(outer) = call.callee.get_inner_expression() else { continue };
                        if !MUTATING_COLLECTION_METHODS.contains(&outer.property.name.as_str()) {
                            continue;
                        }
                        if let Expression::StaticMemberExpression(mid) = outer.object.get_inner_expression()
                            && let Expression::Identifier(root) = mid.object.get_inner_expression()
                            && let Some(overridden) = clones.get(root.name.as_str())
                            && !overridden.contains(mid.property.name.as_str())
                        {
                            out.push(cx.finding(
                                &SHALLOW_CLONE_NESTED_MUTABLE,
                                inner.id(),
                                format!(
                                    "`{}.{}.{}()` mutates a nested collection on shallow clone `{}`; clone `{}` first to avoid corrupting the original",
                                    root.name, mid.property.name, outer.property.name, root.name, mid.property.name
                                ),
                            ));
                        }
                    }
                    _ => {}
                }
            }
        }
    }
}

fn is_raw_os_path_expr(expr: &Expression) -> bool {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => matches!(id.name.as_str(), "__dirname" | "__filename"),
        Expression::CallExpression(call) => match call.callee.get_inner_expression() {
            Expression::Identifier(id) => matches!(id.name.as_str(), "fileURLToPath"),
            Expression::StaticMemberExpression(m) => {
                let prop = m.property.name.as_str();
                match m.object.get_inner_expression() {
                    Expression::Identifier(obj) => {
                        (matches!(obj.name.as_str(), "path" | "nodePath")
                            && matches!(prop, "join" | "resolve" | "dirname" | "normalize" | "relative"))
                            || (obj.name.as_str() == "process" && prop == "cwd")
                            || (obj.name.as_str() == "os" && matches!(prop, "tmpdir" | "homedir"))
                    }
                    _ => false,
                }
            }
            _ => false,
        },
        _ => false,
    }
}

fn is_posix_slash_arg(arg: Option<&Expression>) -> bool {
    arg.is_some_and(|e| matches!(e.get_inner_expression(), Expression::StringLiteral(s) if s.value.as_str() == Some("/")))
}

fn check_hardcoded_posix_path_split(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let text = cx.text();
    // Collect locals initialized directly from raw OS path expressions (never normalized).
    let mut raw_path_locals: BTreeSet<String> = BTreeSet::new();
    for node in cx.nodes() {
        let AstKind::VariableDeclarator(d) = node.kind() else { continue };
        let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
        if let Some(init) = &d.init
            && is_raw_os_path_expr(init)
        {
            raw_path_locals.insert(id.name.to_string());
        }
    }
    // Exclude any local that gets reassigned or normalized in the file.
    if text.contains("replaceAll('\\\\'") || text.contains("replace(/\\\\/g") || text.contains("toPosixPath") {
        // Keep direct expression calls like `path.resolve(...).split('/')` even if other code normalizes.
        raw_path_locals.clear();
    }
    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { continue };
        let method = m.property.name.as_str();
        if !matches!(method, "split" | "startsWith" | "endsWith" | "lastIndexOf") {
            continue;
        }
        if !is_posix_slash_arg(call.arguments.first().and_then(|a| a.as_expression())) {
            continue;
        }
        let receiver = m.object.get_inner_expression();
        let is_raw =
            is_raw_os_path_expr(receiver) || matches!(receiver, Expression::Identifier(id) if raw_path_locals.contains(id.name.as_str()));
        if is_raw {
            out.push(cx.finding(
                &HARDCODED_POSIX_PATH_SPLIT,
                node.id(),
                format!("`.{method}('/')` on an OS filesystem path breaks on Windows `\\` separators; use `path.sep` or normalize first"),
            ));
        }
    }
}

const KNOWN_HTTP_HEADERS: &[&str] = &[
    "content-type",
    "authorization",
    "accept",
    "cache-control",
    "user-agent",
    "cookie",
    "set-cookie",
    "origin",
    "host",
    "content-length",
    "x-forwarded-for",
    "x-forwarded-proto",
    "x-forwarded-host",
    "x-requested-with",
];

const KNOWN_MEDIA_TYPES: &[&str] = &[
    "application/json",
    "multipart/form-data",
    "application/x-www-form-urlencoded",
    "text/plain",
    "text/html",
    "application/xml",
    "application/octet-stream",
];

fn is_known_http_header(s: &str) -> bool {
    let lower = s.to_ascii_lowercase();
    KNOWN_HTTP_HEADERS.contains(&lower.as_str())
}

fn object_has_known_http_header_key(obj: &oxc_ast::ast::ObjectExpression) -> Option<String> {
    for prop in &obj.properties {
        match prop {
            ObjectPropertyKind::ObjectProperty(p) => {
                if let Some(k) = super::key_name(&p.key)
                    && is_known_http_header(k)
                {
                    return Some(k.to_string());
                }
            }
            ObjectPropertyKind::SpreadProperty(sp) => {
                if let Expression::ConditionalExpression(c) = sp.argument.get_inner_expression() {
                    for branch in [&c.consequent, &c.alternate] {
                        if let Expression::ObjectExpression(inner) = branch.get_inner_expression()
                            && let Some(k) = object_has_known_http_header_key(inner)
                        {
                            return Some(k);
                        }
                    }
                }
            }
            ObjectPropertyKind::MethodProperty(_) => {}
        }
    }
    None
}

fn is_direct_content_type_expr(expr: &Expression) -> bool {
    match expr.get_inner_expression() {
        Expression::ChainExpression(c) => match &c.expression {
            oxc_ast::ast::ChainElement::CallExpression(call) => is_content_type_getter(call),
            oxc_ast::ast::ChainElement::ComputedMemberExpression(m) => is_content_type_index(m),
            _ => false,
        },
        Expression::CallExpression(call) => is_content_type_getter(call),
        Expression::ComputedMemberExpression(m) => is_content_type_index(m),
        _ => false,
    }
}

fn is_content_type_getter(call: &oxc_ast::ast::CallExpression) -> bool {
    let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return false };
    if !matches!(m.property.name.as_str(), "get" | "header") {
        return false;
    }
    call.arguments.first().and_then(|a| a.as_expression()).is_some_and(|e| {
        matches!(e.get_inner_expression(), Expression::StringLiteral(s) if s.value.as_str().is_some_and(|v| v.eq_ignore_ascii_case("content-type")))
    })
}

fn is_content_type_index(m: &oxc_ast::ast::ComputedMemberExpression) -> bool {
    matches!(m.expression.get_inner_expression(), Expression::StringLiteral(s) if s.value.as_str().is_some_and(|v| v.eq_ignore_ascii_case("content-type")))
}

fn is_raw_content_type_ident(cx: &Cx, expr: &Expression) -> bool {
    let Expression::Identifier(id) = expr.get_inner_expression() else { return false };
    let scoping = cx.semantic.scoping();
    let Some(sym) = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { return false };
    let AstKind::VariableDeclarator(decl) = cx.semantic.nodes().kind(scoping.symbol_declaration(sym)) else { return false };
    let Some(init) = &decl.init else { return false };
    let span = init.span();
    let init_text = &cx.text()[span.start as usize..span.end as usize];
    if init_text.contains("toLowerCase") || init_text.contains("split(") {
        return false;
    }
    is_direct_content_type_expr(init)
}

fn check_http_header_case_or_media_type(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let text = cx.text();
    for node in cx.nodes() {
        match node.kind() {
            // (a) Plain object literal mixing a hardcoded HTTP header key with `...callerHeaders`
            // without case-insensitive normalization (causes duplicate headers / HTTP 415).
            AstKind::ObjectExpression(obj) => {
                let Some(hdr_key) = object_has_known_http_header_key(obj) else { continue };
                let has_caller_header_spread = obj.properties.iter().any(|p| {
                    let ObjectPropertyKind::SpreadProperty(sp) = p else { return false };
                    let inner = sp.argument.get_inner_expression();
                    if matches!(inner, Expression::ConditionalExpression(_) | Expression::ObjectExpression(_)) {
                        return false;
                    }
                    let s = inner.span();
                    let raw = &text[s.start as usize..s.end as usize];
                    raw.to_ascii_lowercase().contains("header")
                });
                if !has_caller_header_spread {
                    continue;
                }
                let fn_has_case_guard = cx.enclosing_function(node.id()).is_some_and(|fn_id| {
                    let fspan = cx.semantic.nodes().kind(fn_id).span();
                    let ftext = &text[fspan.start as usize..fspan.end as usize];
                    ftext.contains("toLowerCase") || ftext.contains("new Headers")
                });
                if fn_has_case_guard {
                    continue;
                }
                out.push(cx.finding(
                    &HTTP_HEADER_CASE_OR_MEDIA_TYPE,
                    node.id(),
                    format!(
                        "spreading caller headers alongside `{hdr_key}` in a plain object sends duplicate headers if the caller uses different casing; merge with `new Headers(...)` or check keys case-insensitively"
                    ),
                ));
            }
            // (b) Uppercase HTTP header key on Node `req.headers['Content-Type']` (always undefined on IncomingMessage).
            AstKind::ComputedMemberExpression(m) => {
                let Expression::StringLiteral(s) = m.expression.get_inner_expression() else { continue };
                let Some(key) = s.value.as_str() else { continue };
                if !key.bytes().any(|b| b.is_ascii_uppercase()) || !is_known_http_header(key) {
                    continue;
                }
                let is_req_headers = match m.object.get_inner_expression() {
                    Expression::StaticMemberExpression(sm) => {
                        sm.property.name.as_str() == "headers"
                            && matches!(sm.object.get_inner_expression(), Expression::Identifier(id) if matches!(id.name.as_str(), "req" | "request" | "incoming"))
                    }
                    _ => false,
                };
                if is_req_headers {
                    out.push(cx.finding(
                        &HTTP_HEADER_CASE_OR_MEDIA_TYPE,
                        node.id(),
                        format!("Node HTTP request headers are lowercased; `{key}` should be `{}`", key.to_ascii_lowercase()),
                    ));
                }
            }
            // (c) Exact equality `contentType === 'application/json'` (breaks when `; charset=utf-8` or uppercase is sent).
            AstKind::BinaryExpression(b)
                if matches!(
                    b.operator,
                    BinaryOperator::StrictEquality
                        | BinaryOperator::StrictInequality
                        | BinaryOperator::Equality
                        | BinaryOperator::Inequality
                ) =>
            {
                let check_pair = |lhs: &Expression, rhs: &Expression| -> Option<String> {
                    let Expression::StringLiteral(s) = rhs.get_inner_expression() else { return None };
                    let media = s.value.as_str()?;
                    let lower = media.to_ascii_lowercase();
                    if !KNOWN_MEDIA_TYPES.contains(&lower.as_str()) {
                        return None;
                    }
                    if is_direct_content_type_expr(lhs) || is_raw_content_type_ident(cx, lhs) { Some(media.to_string()) } else { None }
                };
                if let Some(media) = check_pair(&b.left, &b.right).or_else(|| check_pair(&b.right, &b.left)) {
                    out.push(cx.finding(
                        &HTTP_HEADER_CASE_OR_MEDIA_TYPE,
                        node.id(),
                        format!(
                            "exact comparison against `{media}` fails when `Content-Type` includes parameters (e.g. `; charset=utf-8`) or different casing; compare `contentType.split(';', 1)[0].trim().toLowerCase()`"
                        ),
                    ));
                }
            }
            // (d) Case-sensitive `req.headers.get('content-type')?.startsWith('application/json')` without `.toLowerCase()`.
            AstKind::CallExpression(call) => {
                let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { continue };
                if m.property.name.as_str() != "startsWith" {
                    continue;
                }
                let Some(arg) = call.arguments.first().and_then(|a| a.as_expression()) else { continue };
                let Expression::StringLiteral(s) = arg.get_inner_expression() else { continue };
                let Some(media) = s.value.as_str() else { continue };
                if !KNOWN_MEDIA_TYPES.contains(&media.to_ascii_lowercase().as_str()) {
                    continue;
                }
                if is_direct_content_type_expr(&m.object) || is_raw_content_type_ident(cx, &m.object) {
                    out.push(cx.finding(
                        &HTTP_HEADER_CASE_OR_MEDIA_TYPE,
                        node.id(),
                        format!(
                            "case-sensitive `.startsWith('{media}')` on `Content-Type` misses uppercase media types per RFC 9110; lowercase and strip `;` parameters first"
                        ),
                    ));
                }
            }
            _ => {}
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum TimerKind {
    Timeout,
    Interval,
}

fn timer_creator_kind(expr: &Expression<'_>) -> Option<TimerKind> {
    let Expression::CallExpression(call) = expr.get_inner_expression() else { return None };
    let chain = super::callee_chain(&call.callee);
    match chain.as_slice() {
        ["setTimeout"] | ["window" | "globalThis" | "self", "setTimeout"] => Some(TimerKind::Timeout),
        ["setInterval"] | ["window" | "globalThis" | "self", "setInterval"] => Some(TimerKind::Interval),
        _ => None,
    }
}

fn timer_clear_kind(call: &oxc_ast::ast::CallExpression<'_>) -> Option<TimerKind> {
    let chain = super::callee_chain(&call.callee);
    match chain.as_slice() {
        ["clearTimeout"] | ["window" | "globalThis" | "self", "clearTimeout"] => Some(TimerKind::Timeout),
        ["clearInterval"] | ["window" | "globalThis" | "self", "clearInterval"] => Some(TimerKind::Interval),
        _ => None,
    }
}

fn this_prop_name<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match expr.get_inner_expression() {
        Expression::StaticMemberExpression(m) if matches!(m.object.get_inner_expression(), Expression::ThisExpression(_)) => {
            Some(m.property.name.as_str())
        }
        Expression::PrivateFieldExpression(m) if matches!(m.object.get_inner_expression(), Expression::ThisExpression(_)) => {
            Some(m.field.name.as_str())
        }
        _ => None,
    }
}

fn this_prop_target<'a>(target: &'a AssignmentTarget<'a>) -> Option<&'a str> {
    match target {
        AssignmentTarget::StaticMemberExpression(m) if matches!(m.object.get_inner_expression(), Expression::ThisExpression(_)) => {
            Some(m.property.name.as_str())
        }
        AssignmentTarget::PrivateFieldExpression(m) if matches!(m.object.get_inner_expression(), Expression::ThisExpression(_)) => {
            Some(m.field.name.as_str())
        }
        _ => None,
    }
}

fn enclosing_class_span(cx: &Cx, id: oxc_semantic::NodeId) -> Option<oxc_span::Span> {
    cx.ancestors(id).find_map(|(_, k)| match k {
        AstKind::Class(c) => Some(c.span),
        _ => None,
    })
}

fn check_mismatched_timer_cleanup(cx: &Cx, out: &mut Vec<Finding>) {
    let scoping = cx.semantic.scoping();
    let mut sym_kinds: BTreeMap<oxc_semantic::SymbolId, BTreeSet<TimerKind>> = BTreeMap::new();
    let mut prop_kinds: BTreeMap<(oxc_span::Span, String), BTreeSet<TimerKind>> = BTreeMap::new();

    for node in cx.nodes() {
        match node.kind() {
            AstKind::VariableDeclarator(d) => {
                let Some(init) = d.init.as_ref() else { continue };
                let Some(kind) = timer_creator_kind(init) else { continue };
                if let Some(sym) = d.id.get_binding_identifier().and_then(|b| b.symbol_id.get()) {
                    sym_kinds.entry(sym).or_default().insert(kind);
                }
            }
            AstKind::AssignmentExpression(a) => {
                let Some(kind) = timer_creator_kind(&a.right) else { continue };
                match &a.left {
                    AssignmentTarget::AssignmentTargetIdentifier(id) => {
                        if let Some(sym) = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) {
                            sym_kinds.entry(sym).or_default().insert(kind);
                        }
                    }
                    other => {
                        if let Some(prop) = this_prop_target(other)
                            && let Some(class_span) = enclosing_class_span(cx, node.id())
                        {
                            prop_kinds.entry((class_span, prop.to_owned())).or_default().insert(kind);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    if sym_kinds.is_empty() && prop_kinds.is_empty() {
        return;
    }

    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Some(clear_kind) = timer_clear_kind(call) else { continue };
        let Some(arg) = call.arguments.first().and_then(|a| a.as_expression()) else { continue };
        let created_kinds = match arg.get_inner_expression() {
            Expression::Identifier(id) => {
                id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()).and_then(|sym| sym_kinds.get(&sym))
            }
            other => this_prop_name(other)
                .and_then(|prop| enclosing_class_span(cx, node.id()).map(|c| (c, prop.to_owned())))
                .and_then(|k| prop_kinds.get(&k)),
        };
        let Some(kinds) = created_kinds else { continue };
        if kinds.len() != 1 {
            continue;
        }
        let created = *kinds.iter().next().unwrap();
        if created == clear_kind {
            continue;
        }
        let (creator_name, wrong_clear, right_clear) = match created {
            TimerKind::Timeout => ("setTimeout", "clearInterval", "clearTimeout"),
            TimerKind::Interval => ("setInterval", "clearTimeout", "clearInterval"),
        };
        out.push(cx.finding(
            &MISMATCHED_TIMER_CLEANUP,
            node.id(),
            format!("timer created with `{creator_name}` is cleared with `{wrong_clear}`; use `{right_clear}` instead"),
        ));
    }
}

fn is_fresh_empty_headers_binding(cx: &Cx, expr: &Expression<'_>, func: oxc_semantic::NodeId) -> Option<oxc_semantic::SymbolId> {
    let Expression::Identifier(id) = expr.get_inner_expression() else { return None };
    let sym = id.reference_id.get().and_then(|r| cx.semantic.scoping().get_reference(r).symbol_id())?;
    let decl = cx.semantic.scoping().symbol_declaration(sym);
    if cx.enclosing_function(decl) != Some(func) {
        return None;
    }
    let AstKind::VariableDeclarator(d) = cx.semantic.nodes().kind(decl) else { return None };
    let Some(Expression::NewExpression(ne)) = d.init.as_ref().map(Expression::get_inner_expression) else { return None };
    if matches!(ne.callee.get_inner_expression(), Expression::Identifier(c) if c.name == "Headers") && ne.arguments.is_empty() {
        Some(sym)
    } else {
        None
    }
}

fn check_set_cookie_header_overwrite(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let scoping = cx.semantic.scoping();
    let mut set_cookie_calls: Vec<(oxc_semantic::NodeId, Option<oxc_semantic::SymbolId>, bool)> = Vec::new();
    let mut count_by_sym: BTreeMap<oxc_semantic::SymbolId, usize> = BTreeMap::new();

    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        if call.arguments.len() < 2 {
            continue;
        }
        let Expression::StaticMemberExpression(member) = call.callee.get_inner_expression() else { continue };
        if member.property.name.as_str() != "set" {
            continue;
        }
        let Some(first) = call.arguments[0].as_expression() else { continue };
        let Expression::StringLiteral(s) = first.get_inner_expression() else { continue };
        if !s.value.as_str().is_some_and(|v| v.eq_ignore_ascii_case("set-cookie")) {
            continue;
        }
        let obj_text = member.object.span().source_text(cx.text()).to_ascii_lowercase();
        if !obj_text.contains("header") {
            continue;
        }
        let in_loop = cx.ancestors(node.id()).any(|(_, k)| {
            matches!(
                k,
                AstKind::ForStatement(_)
                    | AstKind::ForInStatement(_)
                    | AstKind::ForOfStatement(_)
                    | AstKind::WhileStatement(_)
                    | AstKind::DoWhileStatement(_)
            )
        });
        let fresh_sym = cx.enclosing_function(node.id()).and_then(|f| is_fresh_empty_headers_binding(cx, &member.object, f));
        if let Some(sym) = fresh_sym {
            *count_by_sym.entry(sym).or_default() += 1;
            // Also count any `.append('set-cookie', ...)` on the same fresh Headers binding.
            for r in scoping.get_resolved_references(sym) {
                let mut anc = cx.ancestors(r.node_id());
                if let Some((_, AstKind::StaticMemberExpression(m))) = anc.next()
                    && m.property.name == "append"
                {
                    *count_by_sym.entry(sym).or_default() += 1;
                }
            }
        }
        set_cookie_calls.push((node.id(), fresh_sym, in_loop));
    }

    for (node_id, fresh_sym, in_loop) in set_cookie_calls {
        if let Some(sym) = fresh_sym
            && !in_loop
            && count_by_sym.get(&sym).copied().unwrap_or(0) <= 1
        {
            continue;
        }
        out.push(cx.finding(
            &SET_COOKIE_HEADER_OVERWRITE,
            node_id,
            "`headers.set('set-cookie', …)` overwrites any previously set `Set-Cookie` headers; use `.append('set-cookie', …)`".to_string(),
        ));
    }
}

fn expr_always_truthy(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::ObjectExpression(_)
        | Expression::ArrayExpression(_)
        | Expression::NewExpression(_)
        | Expression::ArrowFunctionExpression(_)
        | Expression::FunctionExpression(_)
        | Expression::ClassExpression(_)
        | Expression::RegExpLiteral(_)
        | Expression::JSXElement(_)
        | Expression::JSXFragment(_) => true,
        Expression::StringLiteral(s) => s.value.as_str().is_some_and(|v| !v.is_empty()),
        Expression::BooleanLiteral(b) => b.value,
        Expression::NumericLiteral(n) => n.value != 0.0 && !n.value.is_nan(),
        Expression::CallExpression(c) => {
            let chain = super::callee_chain(&c.callee);
            matches!(chain.as_slice(), ["Object", "create" | "assign" | "fromEntries"] | ["Array", "from"] | ["Promise", _])
        }
        _ => false,
    }
}

fn local_type_decl_always_truthy(cx: &Cx, name: &str) -> bool {
    for node in cx.nodes() {
        match node.kind() {
            AstKind::TSInterfaceDeclaration(d) if d.id.name.as_str() == name => return true,
            AstKind::Class(c) if c.id.as_ref().is_some_and(|id| id.name.as_str() == name) => return true,
            AstKind::TSTypeAliasDeclaration(d) if d.id.name.as_str() == name => {
                return matches!(
                    &d.type_annotation,
                    oxc_ast::ast::TSType::TSTypeLiteral(_)
                        | oxc_ast::ast::TSType::TSArrayType(_)
                        | oxc_ast::ast::TSType::TSTupleType(_)
                        | oxc_ast::ast::TSType::TSFunctionType(_)
                        | oxc_ast::ast::TSType::TSIntersectionType(_)
                );
            }
            _ => {}
        }
    }
    false
}

fn symbol_invoked_as_function(cx: &Cx, sym: oxc_semantic::SymbolId) -> bool {
    let scoping = cx.semantic.scoping();
    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        if let Expression::Identifier(id) = call.callee.get_inner_expression()
            && id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) == Some(sym)
        {
            return true;
        }
    }
    false
}

fn map_value_type_always_truthy(cx: &Cx, map_sym: oxc_semantic::SymbolId) -> bool {
    let decl = cx.semantic.scoping().symbol_declaration(map_sym);
    let AstKind::VariableDeclarator(d) = cx.semantic.nodes().kind(decl) else { return false };
    let val_ts_type = d
        .init
        .as_ref()
        .and_then(|init| match init.get_inner_expression() {
            Expression::NewExpression(ne) => ne.type_arguments.as_ref().and_then(|ta| ta.params.get(1)),
            _ => None,
        })
        .or_else(|| {
            d.type_annotation.as_ref().and_then(|ta| match &ta.type_annotation {
                oxc_ast::ast::TSType::TSTypeReference(tr) => tr.type_arguments.as_ref().and_then(|a| a.params.get(1)),
                _ => None,
            })
        });
    let Some(ty) = val_ts_type else { return false };
    match ty {
        oxc_ast::ast::TSType::TSTypeLiteral(_)
        | oxc_ast::ast::TSType::TSArrayType(_)
        | oxc_ast::ast::TSType::TSTupleType(_)
        | oxc_ast::ast::TSType::TSFunctionType(_) => true,
        oxc_ast::ast::TSType::TSTypeReference(tr) => {
            let name = tr.type_name.span().source_text(cx.text());
            if local_type_decl_always_truthy(cx, name) {
                return true;
            }
            // Common always-truthy container/object types (exclude single-letter/generic type params like `State` or `V`).
            matches!(
                name,
                "Map"
                    | "WeakMap"
                    | "Set"
                    | "WeakSet"
                    | "Array"
                    | "ReadonlyArray"
                    | "Promise"
                    | "Record"
                    | "Date"
                    | "RegExp"
                    | "Error"
                    | "URL"
                    | "Headers"
                    | "AbortController"
                    | "Uint8Array"
                    | "Buffer"
            ) || name.ends_with("Map")
                || name.ends_with("Set")
                || name.ends_with("Array")
                || name.ends_with("Promise")
                || name.ends_with("Client")
                || name.ends_with("Server")
                || name.ends_with("Instance")
                || name.ends_with("Context")
                || name.ends_with("Handler")
                || name.ends_with("Controller")
                || name.ends_with("Stream")
                || name.ends_with("Socket")
                || name.ends_with("Config")
                || name.ends_with("Options")
                || name.ends_with("Entry")
                || name.ends_with("Node")
                || name.ends_with("Info")
                || name.ends_with("Record")
        }
        _ => false,
    }
}

fn check_falsy_cache_lookup(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let scoping = cx.semantic.scoping();
    let sym_of = |e: &Expression<'_>| match e.get_inner_expression() {
        Expression::Identifier(id) => id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()),
        _ => None,
    };

    // Match `let v = cache.get(k); if (!v) { v = compute(...); cache.set(k, v); }`
    // where `cache` is a Map/WeakMap whose value type is not provably always-truthy.
    for node in cx.nodes() {
        let AstKind::IfStatement(ifs) = node.kind() else { continue };
        let Expression::UnaryExpression(u) = ifs.test.get_inner_expression() else { continue };
        if u.operator != oxc_ast::ast::UnaryOperator::LogicalNot {
            continue;
        }
        let Some(val_sym) = sym_of(&u.argument) else { continue };
        let val_decl = scoping.symbol_declaration(val_sym);
        let AstKind::VariableDeclarator(d) = cx.semantic.nodes().kind(val_decl) else { continue };
        let Some(Expression::CallExpression(get_call)) = d.init.as_ref().map(Expression::get_inner_expression) else { continue };
        let Expression::StaticMemberExpression(get_mem) = get_call.callee.get_inner_expression() else { continue };
        if get_mem.property.name.as_str() != "get" || get_call.arguments.len() != 1 {
            continue;
        }
        let Some(map_sym) = sym_of(&get_mem.object) else { continue };
        if map_value_type_always_truthy(cx, map_sym) || symbol_invoked_as_function(cx, val_sym) {
            continue;
        }
        // Verify `map_sym` is actually declared as `new Map(...)` or `new WeakMap(...)`.
        let map_decl = scoping.symbol_declaration(map_sym);
        let is_map_decl = match cx.semantic.nodes().kind(map_decl) {
            AstKind::VariableDeclarator(md) => matches!(
                md.init.as_ref().map(Expression::get_inner_expression),
                Some(Expression::NewExpression(ne))
                    if matches!(ne.callee.get_inner_expression(), Expression::Identifier(c) if matches!(c.name.as_str(), "Map" | "WeakMap"))
            ),
            _ => false,
        };
        if !is_map_decl {
            continue;
        }
        let key_text = get_call.arguments[0].span().source_text(cx.text()).trim();
        let cons_span = ifs.consequent.span();

        // Check that the `if (!v)` consequent writes `v = <non-always-truthy>` and calls `map.set(key, v)`.
        let mut found_set_same_key = false;
        let mut set_always_truthy = false;
        for inner in cx.nodes() {
            let sp = inner.kind().span();
            if !cons_span.contains_inclusive(sp) {
                continue;
            }
            match inner.kind() {
                AstKind::AssignmentExpression(a) => {
                    if let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left
                        && id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) == Some(val_sym)
                        && expr_always_truthy(&a.right)
                    {
                        set_always_truthy = true;
                    }
                }
                AstKind::CallExpression(set_call) => {
                    if let Expression::StaticMemberExpression(sm) = set_call.callee.get_inner_expression()
                        && sm.property.name.as_str() == "set"
                        && set_call.arguments.len() == 2
                        && sym_of(&sm.object) == Some(map_sym)
                        && set_call.arguments[0].span().source_text(cx.text()).trim() == key_text
                    {
                        found_set_same_key = true;
                        if let Some(val_arg) = set_call.arguments[1].as_expression()
                            && expr_always_truthy(val_arg)
                        {
                            set_always_truthy = true;
                        }
                    }
                }
                _ => {}
            }
        }
        if !found_set_same_key || set_always_truthy {
            continue;
        }
        let val_name = u.argument.span().source_text(cx.text());
        let map_name = get_mem.object.span().source_text(cx.text());
        out.push(cx.finding(
            &FALSY_CACHE_LOOKUP,
            node.id(),
            format!(
                "`if (!{val_name})` after `{map_name}.get({key_text})` treats cached `false`, `0`, `''`, and `null` as cache misses; check `!{map_name}.has({key_text})` or `{val_name} === undefined`"
            ),
        ));
    }
}

#[cfg(test)]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::snapshot::Snapshot;

    fn rules_on(code: &str) -> Vec<String> {
        let snap = Snapshot::from_texts(&[("package.json", r#"{"name":"app","private":true}"#), ("src/a.ts", code)]);
        let policy = Policy::load(&snap, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let analysis = crate::program::analyze(&snap, &policy).unwrap();
        analysis.findings.into_iter().map(|f| f.rule.name().to_string()).collect()
    }

    #[test]
    fn catches_mined_local_anti_slop_patterns() {
        let code = r#"
export async function render(ctx: { title: string; run: (c: unknown) => Promise<void> }) {
  const title = ctx.title
  await ctx.run(ctx)
  return title
}
export function connect(redisUrl: string) {
  throw new Error(`Cannot connect to ${redisUrl}`)
}
export function utc(y: number, m: number, d: number) {
  return new Date(Date.UTC(y, m, d))
}
export function findPassing(a: number[], b: number[]) {
  return [...a, ...b].filter((x) => x > 0)
}
export function readVal(x: { v: number } | null, assert: (v: unknown) => asserts v) {
  assert(x)
  return x?.v
}
export function fanout(listeners: Array<(buf: Uint8Array) => void>, payload: Uint8Array) {
  for (const listener of listeners) {
    listener(payload)
  }
}
export async function readAll(stream: AsyncIterable<Uint8Array>) {
  const chunks: Uint8Array[] = []
  for await (const chunk of stream) {
    chunks.push(chunk)
  }
  return chunks
}
export function mutateClone(orig: { items: string[] }) {
  const copy = { ...orig }
  copy.items.push('x')
  return copy
}
import path from 'node:path'
export function topDir(name: string) {
  return path.resolve(name).split('/')
}
export function mergeHeaders(callerHeaders: Record<string, string>) {
  return { 'content-type': 'application/json', ...callerHeaders }
}
export function isJson(req: Request) {
  return req.headers.get('content-type') === 'application/json'
}
export function badTimer() {
  const id = setTimeout(() => {}, 100)
  clearInterval(id)
}
function genMap(block: string, offset = 0) {
  return `${block}:${offset}`
}
export function badCallbacks(items: string[]) {
  items.forEach(genMap)
  return items.map(parseInt)
}
export function overwriteCookie(res: Response, cookie: string) {
  res.headers.set('set-cookie', cookie)
}
export function perEnv<State>(initial: (env: object) => State) {
  const stateMap = new WeakMap<object, State>()
  return function (env: object) {
    let state = stateMap.get(env)
    if (!state) {
      state = initial(env)
      stateMap.set(env, state)
    }
    return state
  }
}
"#;
        let found = rules_on(code);
        for expected in [
            "async-read-before-await",
            "url-credential-leak-in-log",
            "date-utc-two-digit-year",
            "spread-concat-then-iterate",
            "defensive-optional-chain-after-assert",
            "fanout-shared-mutable-payload",
            "unbounded-stream-buffer",
            "shallow-clone-nested-mutable",
            "hardcoded-posix-path-split",
            "http-header-case-or-media-type",
            "mismatched-timer-cleanup",
            "array-callback-extra-args",
            "set-cookie-header-overwrite",
            "falsy-cache-lookup",
        ] {
            assert!(found.iter().any(|r| r == expected), "expected {expected} in {found:?}");
        }
    }

    #[test]
    fn skips_safe_patterns_for_mined_rules() {
        let code = r#"
import path from 'node:path'
export function safeConnect(redisUrl: string) {
  throw new Error(`Cannot connect to ${new URL(redisUrl).hostname}`)
}
export function safeUtc(y: number, m: number, d: number) {
  const dt = new Date(Date.UTC(y, m, d))
  dt.setUTCFullYear(y, m, d)
  return dt
}
export async function snapshotBeforeUpdate(state: { version: string; refresh: (s: unknown) => Promise<void> }) {
  const prevVersion = state.version
  await state.refresh(state)
  return prevVersion !== state.version
}
export function sideEffectsInBranches(cond: boolean, ctrl: { abort: () => void; log: (m: string) => void }) {
  if (cond) {
    const msg = 'left'
    ctrl.log(msg)
    ctrl.abort()
  } else {
    const msg = 'right'
    ctrl.log(msg)
    ctrl.abort()
  }
}
export function safeFanout(listeners: Array<(buf: Uint8Array) => void>, payload: Uint8Array) {
  for (const listener of listeners) {
    listener(payload.slice())
  }
}
export async function safeReadAll(stream: AsyncIterable<Uint8Array>, maxBytes: number) {
  const chunks: Uint8Array[] = []
  let total = 0
  for await (const chunk of stream) {
    total += chunk.byteLength
    if (total > maxBytes) throw new Error('too large')
    chunks.push(chunk)
  }
  return chunks
}
export function safeMutateClone(orig: { items: string[] }) {
  const copy = { ...orig, items: [...orig.items] }
  copy.items.push('x')
  return copy
}
export function safePosixPath(name: string) {
  return path.posix.resolve(name).split('/')
}
export function safeContentType(req: Request) {
  const media = req.headers.get('content-type')?.split(';', 1)[0]?.trim().toLowerCase()
  return media === 'application/json'
}
export function safeMergeHeaders(callerHeaders: Record<string, string>) {
  const headers = new Headers(callerHeaders)
  if (!headers.has('content-type')) headers.set('content-type', 'application/json')
  return headers
}
export function safeTimer() {
  const id = setTimeout(() => {}, 100)
  clearTimeout(id)
}
export function safeCookie(res: Response, cookie: string) {
  res.headers.append('set-cookie', cookie)
}
export function safeCache<State>(initial: (env: object) => State) {
  const stateMap = new WeakMap<object, State>()
  return function (env: object) {
    if (!stateMap.has(env)) {
      stateMap.set(env, initial(env))
    }
    return stateMap.get(env)!
  }
}
export function safeObjectCache(key: string) {
  const cache = new Map<string, { items: string[] }>()
  let bucket = cache.get(key)
  if (!bucket) {
    bucket = { items: [] }
    cache.set(key, bucket)
  }
  return bucket
}
type LocalObj = { value: unknown; push: (x: string) => void }
export function safeTypedAliasCache(id: number, make: () => LocalObj) {
  const map = new Map<number, LocalObj>()
  let item = map.get(id)
  if (!item) {
    item = make()
    map.set(id, item)
  }
  return item.value
}
export function safeCallableCache(key: object, build: (k: object) => (x: number) => number) {
  const cache = new WeakMap<object, (x: number) => number>()
  let fn = cache.get(key)
  if (!fn) cache.set(key, (fn = build(key)))
  return fn(42)
}
"#;
        let found = rules_on(code);
        assert!(!found.iter().any(|r| r == "url-credential-leak-in-log"), "{found:?}");
        assert!(!found.iter().any(|r| r == "date-utc-two-digit-year"), "{found:?}");
        assert!(!found.iter().any(|r| r == "async-read-before-await"), "{found:?}");
        assert!(!found.iter().any(|r| r == "fanout-shared-mutable-payload"), "{found:?}");
        assert!(!found.iter().any(|r| r == "unbounded-stream-buffer"), "{found:?}");
        assert!(!found.iter().any(|r| r == "shallow-clone-nested-mutable"), "{found:?}");
        assert!(!found.iter().any(|r| r == "hardcoded-posix-path-split"), "{found:?}");
        assert!(!found.iter().any(|r| r == "http-header-case-or-media-type"), "{found:?}");
        assert!(!found.iter().any(|r| r == "mismatched-timer-cleanup"), "{found:?}");
        assert!(!found.iter().any(|r| r == "set-cookie-header-overwrite"), "{found:?}");
        assert!(!found.iter().any(|r| r == "falsy-cache-lookup"), "{found:?}");
        assert!(!found.iter().any(|r| r == "repeated-branch-subexpression"), "{found:?}");
    }
}
