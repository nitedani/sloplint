//! High-signal local anti-slop rules mined from production bug reviews and real-world incidents:
//! - `async-read-before-await` (P1)
//! - `url-credential-leak-in-log` (P1)
//! - `date-utc-two-digit-year` (P2)
//! - `defensive-optional-chain-after-assert` (P3)
//! - `spread-concat-then-iterate` (P3)
//! - `repeated-branch-subexpression` (P4)

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{ArrayExpressionElement, BinaryOperator, BindingPattern, ChainElement, Expression, IfStatement, Statement};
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
            if body.contains("setUTCFullYear") || body.contains("< 100") || body.contains(">= 100") {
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
    "push", "pop", "shift", "unshift", "splice", "set", "delete", "clear", "add", "write", "send", "emit", "log", "warn", "error", "info",
    "debug", "next", "resolve", "reject",
];

fn collect_branch_calls<'a>(cx: &Cx, span: oxc_span::Span, text: &'a str) -> BTreeSet<&'a str> {
    let mut calls = BTreeSet::new();
    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        if !span.contains_inclusive(call.span) {
            continue;
        }
        let s = call.span;
        let len = (s.end - s.start) as usize;
        if !(18..=120).contains(&len) {
            continue;
        }
        if super::callee_name(&call.callee).is_some_and(|n| IMPURE_METHOD_NAMES.contains(&n)) {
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
        let mut branch_spans = Vec::new();
        let mut cur: &IfStatement = if_stmt;
        let has_final_else = loop {
            branch_spans.push(cur.consequent.span());
            match &cur.alternate {
                Some(Statement::IfStatement(next)) => cur = next,
                Some(other) => {
                    branch_spans.push(other.span());
                    break true;
                }
                None => break false,
            }
        };
        if !has_final_else || branch_spans.len() < 2 {
            continue;
        }
        let mut common = collect_branch_calls(cx, branch_spans[0], text);
        for &sp in &branch_spans[1..] {
            if common.is_empty() {
                break;
            }
            let next = collect_branch_calls(cx, sp, text);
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
        let mut pre_reads: BTreeMap<String, (usize, String, oxc_span::Span)> = BTreeMap::new();
        for (idx, stmt) in stmts.iter().enumerate() {
            if let Statement::VariableDeclaration(decl) = stmt
                && decl.declarations.len() == 1
                && let Some(d) = decl.declarations.first()
                && let BindingPattern::BindingIdentifier(id) = &d.id
                && let Some(init) = &d.init
                && matches!(init.get_inner_expression(), Expression::StaticMemberExpression(_) | Expression::ChainExpression(_))
                && let Some(root) = root_identifier(init)
                && !matches!(root, "process" | "Math" | "Object" | "Array" | "JSON" | "Number" | "String" | "Date" | "console")
            {
                pre_reads.insert(id.name.to_string(), (idx, root.to_string(), d.span));
                continue;
            }
            // Check whether this statement awaits a call passing `root` as an argument.
            let stmt_span = stmt.span();
            let stmt_text = &text[stmt_span.start as usize..stmt_span.end as usize];
            let awaits_call = stmt_text.contains("await ");
            if awaits_call && !pre_reads.is_empty() {
                let mut flagged = Vec::new();
                for (local, &(decl_idx, ref root, decl_span)) in &pre_reads {
                    if !contains_ident_token(stmt_text, root) {
                        continue;
                    }
                    // Ensure `local` was NOT read between declaration and the await statement,
                    // and IS read after the await statement.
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
                    if read_after {
                        // Find the matching AST node for the declarator span.
                        if let Some(target_node) = cx.nodes().find(|n| n.kind().span() == decl_span) {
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
                }
                for name in flagged {
                    pre_reads.remove(&name);
                }
            }
        }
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
"#;
        let found = rules_on(code);
        for expected in [
            "async-read-before-await",
            "url-credential-leak-in-log",
            "date-utc-two-digit-year",
            "spread-concat-then-iterate",
            "defensive-optional-chain-after-assert",
        ] {
            assert!(found.iter().any(|r| r == expected), "expected {expected} in {found:?}");
        }
    }

    #[test]
    fn skips_safe_patterns_for_mined_rules() {
        let code = r#"
export function safeConnect(redisUrl: string) {
  throw new Error(`Cannot connect to ${new URL(redisUrl).hostname}`)
}
export function safeUtc(y: number, m: number, d: number) {
  const dt = new Date(Date.UTC(y, m, d))
  dt.setUTCFullYear(y, m, d)
  return dt
}
"#;
        let found = rules_on(code);
        assert!(!found.iter().any(|r| r == "url-credential-leak-in-log"), "{found:?}");
        assert!(!found.iter().any(|r| r == "date-utc-two-digit-year"), "{found:?}");
    }
}
