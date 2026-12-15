//! Astra Wave 3 (Stream W3-C): three first-principles OSS real-bug provers:
//! - `unquoted-json-template-interpolation` (P1)
//! - `url-extension-check-with-query` (P2)
//! - `socket-once-listener-leak` (P2)

use super::{Cx, callee_chain, callee_name, is_parameter, key_name};
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{
    Argument, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, ChainElement, Expression, IdentifierReference,
    LogicalOperator, Statement, TSLiteral, TSType, TSTypeName, TemplateLiteral, UnaryOperator,
};
use oxc_ast::{AstKind, AstType};
use oxc_semantic::{NodeId, SymbolId};
use oxc_span::{GetSpan, Span};
use std::collections::BTreeSet;

pub static UNQUOTED_JSON_TEMPLATE_INTERPOLATION: Rule = Rule {
    id: "unquoted-json-template-interpolation",
    summary: "Hand-assembled JSON object or array template literal interpolating an unescaped value inside double quotes (`\"${expr}\"`), which breaks JSON or allows injection when the value contains quotes, backslashes, or control characters",
    help: "build the object and serialize with `JSON.stringify(...)`, or pass the interpolated value through `JSON.stringify(...)` outside quotes",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_unquoted_json_template_interpolation),
    rewitness: None,
};

pub static URL_EXTENSION_CHECK_WITH_QUERY: Rule = Rule {
    id: "url-extension-check-with-query",
    summary: "Checking a file extension (`.endsWith('.js')` or `extname(...)`) directly on an unstripped URL or request path (`req.url`, `originalUrl`, `href`) without stripping query strings or hashes first",
    help: "parse the URL with `new URL(...)` and check `.pathname`, or strip `?` and `#` before checking the file extension",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_url_extension_check_with_query),
    rewitness: None,
};

pub static SOCKET_ONCE_LISTENER_LEAK: Rule = Rule {
    id: "socket-once-listener-leak",
    summary: "Attaching `socket.once('close' | 'error' | 'end' | 'finish', handler)` on a keep-alive socket inside a handler or Promise without removing it via `off`/`removeListener`/`removeAllListeners` on completion",
    help: "remove the socket listener with `socket.off(event, handler)` or `socket.removeListener(event, handler)` in `finally` or the request teardown callback",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_socket_once_listener_leak),
    rewitness: None,
};

// ---------------------------------------------------------------------------
// Shared AST helpers
// ---------------------------------------------------------------------------

fn ident_symbol(cx: &Cx, id: &IdentifierReference) -> Option<SymbolId> {
    id.reference_id.get().and_then(|r| cx.semantic.scoping().get_reference(r).symbol_id())
}

fn local_initializer<'a>(cx: &Cx<'_, 'a>, sym: SymbolId) -> Option<&'a Expression<'a>> {
    let decl = cx.semantic.scoping().symbol_declaration(sym);
    let AstKind::VariableDeclarator(d) = cx.semantic.nodes().kind(decl) else { return None };
    d.init.as_ref()
}

fn symbol_type_annotation<'a>(cx: &Cx<'_, 'a>, sym: SymbolId) -> Option<&'a TSType<'a>> {
    let decl = cx.semantic.scoping().symbol_declaration(sym);
    match cx.semantic.nodes().kind(decl) {
        AstKind::FormalParameter(p) => p.type_annotation.as_ref().map(|a| &a.type_annotation),
        AstKind::VariableDeclarator(d) => d.type_annotation.as_ref().map(|a| &a.type_annotation),
        _ => match cx.semantic.nodes().parent_kind(decl) {
            AstKind::FormalParameter(p) => p.type_annotation.as_ref().map(|a| &a.type_annotation),
            AstKind::VariableDeclarator(d) => d.type_annotation.as_ref().map(|a| &a.type_annotation),
            _ => None,
        },
    }
}

fn static_string_value<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match expr.get_inner_expression() {
        Expression::StringLiteral(s) => s.value.as_str(),
        Expression::TemplateLiteral(t) if t.expressions.is_empty() => {
            t.quasis.first().and_then(|q| q.value.cooked.as_ref().and_then(|c| c.as_str()))
        }
        _ => None,
    }
}

fn compact_member_path(text: &str) -> String {
    text.chars().filter(|c| !c.is_whitespace() && *c != '?' && *c != '!').collect()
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

fn is_symbol_reassigned(cx: &Cx, sym: SymbolId) -> bool {
    cx.semantic.scoping().get_resolved_references(sym).any(|r| r.is_write())
}

// ---------------------------------------------------------------------------
// Rule 1: unquoted-json-template-interpolation
// ---------------------------------------------------------------------------

const NON_PROD_PATH_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__"];

fn is_fixture_or_codegen_path(path: &str) -> bool {
    let lower = path.to_ascii_lowercase();
    if lower.ends_with(".snap") || lower.ends_with(".generated.ts") || lower.ends_with(".generated.js") || lower.ends_with(".g.ts") {
        return true;
    }
    lower.split('/').any(|seg| NON_PROD_PATH_SEGMENTS.contains(&seg))
}

fn check_unquoted_json_template_interpolation(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() || is_fixture_or_codegen_path(cx.path().as_str()) {
        return;
    }
    for node in cx.of_kind(AstType::TemplateLiteral) {
        let AstKind::TemplateLiteral(tpl) = node.kind() else { continue };
        if tpl.expressions.is_empty() || matches!(cx.parent(node.id()).1, AstKind::TaggedTemplateExpression(_)) {
            continue;
        }
        let Some(quoted_indices) = quoted_json_interpolations(tpl) else { continue };
        for idx in quoted_indices {
            let expr = &tpl.expressions[idx];
            if is_json_string_safe(cx, expr, 0) {
                continue;
            }
            let snippet = expr.span().source_text(cx.text()).trim();
            let message = format!(
                "interpolating `{snippet}` inside quotes in a JSON template literal breaks JSON or allows injection when it contains `\"`, `\\`, or control characters; serialize with `JSON.stringify(...)` instead"
            );
            out.push(cx.finding(&UNQUOTED_JSON_TEMPLATE_INTERPOLATION, node.id(), message));
            break;
        }
    }
}

/// Validates that `tpl` is a JSON object or array template literal by substituting safe JSON
/// placeholders and parsing with `serde_json`, returning expression indices that sit inside `"..."`.
fn quoted_json_interpolations(tpl: &TemplateLiteral) -> Option<Vec<usize>> {
    let mut candidate = String::new();
    let mut quoted = Vec::new();
    let mut in_string = false;
    let mut escaped = false;

    for (i, quasi) in tpl.quasis.iter().enumerate() {
        let text = quasi.value.cooked.as_ref().and_then(|c| c.as_str()).unwrap_or(quasi.value.raw.as_str());
        for ch in text.chars() {
            if in_string {
                if escaped {
                    escaped = false;
                } else if ch == '\\' {
                    escaped = true;
                } else if ch == '"' {
                    in_string = false;
                }
            } else if ch == '"' {
                in_string = true;
            }
        }
        candidate.push_str(text);
        if i < tpl.expressions.len() {
            if in_string {
                if escaped {
                    candidate.push('n');
                    escaped = false;
                }
                quoted.push(i);
                candidate.push('X');
            } else {
                candidate.push('0');
            }
        }
    }

    if in_string || escaped || quoted.is_empty() {
        return None;
    }
    let trimmed = candidate.trim();
    let looks_like_container = (trimmed.starts_with('{') && trimmed.ends_with('}')) || (trimmed.starts_with('[') && trimmed.ends_with(']'));
    if !looks_like_container {
        return None;
    }
    match serde_json::from_str::<serde_json::Value>(trimmed).ok()? {
        serde_json::Value::Object(map) if !map.is_empty() => Some(quoted),
        serde_json::Value::Array(arr) if !arr.is_empty() => Some(quoted),
        _ => None,
    }
}

fn is_safe_json_string_literal(s: &str) -> bool {
    !s.chars().any(|c| c == '"' || c == '\\' || (c as u32) < 0x20)
}

fn is_json_string_safe(cx: &Cx, expr: &Expression, depth: u8) -> bool {
    if depth > 4 {
        return false;
    }
    match expr.get_inner_expression() {
        Expression::NumericLiteral(_) | Expression::BigIntLiteral(_) | Expression::BooleanLiteral(_) | Expression::NullLiteral(_) => true,
        Expression::StringLiteral(s) => s.value.as_str().is_some_and(is_safe_json_string_literal),
        Expression::TemplateLiteral(t) => {
            t.quasis.iter().all(|q| q.value.cooked.as_ref().and_then(|c| c.as_str()).is_some_and(is_safe_json_string_literal))
                && t.expressions.iter().all(|e| is_json_string_safe(cx, e, depth + 1))
        }
        Expression::UnaryExpression(u) => matches!(
            u.operator,
            UnaryOperator::Typeof
                | UnaryOperator::LogicalNot
                | UnaryOperator::UnaryPlus
                | UnaryOperator::UnaryNegation
                | UnaryOperator::BitwiseNot
                | UnaryOperator::Void
        ),
        Expression::UpdateExpression(_) => true,
        Expression::BinaryExpression(b) => match b.operator {
            BinaryOperator::Addition => is_json_string_safe(cx, &b.left, depth + 1) && is_json_string_safe(cx, &b.right, depth + 1),
            _ => true,
        },
        Expression::ConditionalExpression(c) => {
            is_json_string_safe(cx, &c.consequent, depth + 1) && is_json_string_safe(cx, &c.alternate, depth + 1)
        }
        Expression::LogicalExpression(l) => match l.operator {
            LogicalOperator::And => is_json_string_safe(cx, &l.right, depth + 1),
            LogicalOperator::Or | LogicalOperator::Coalesce => {
                is_json_string_safe(cx, &l.left, depth + 1) && is_json_string_safe(cx, &l.right, depth + 1)
            }
        },
        Expression::CallExpression(call) => is_json_safe_call(cx, call, depth),
        Expression::StaticMemberExpression(m) => is_json_safe_member(&m.object, m.property.name.as_str()),
        Expression::Identifier(id) => is_json_safe_ident(cx, id, depth),
        _ => false,
    }
}

fn is_json_safe_member(object: &Expression, prop: &str) -> bool {
    if matches!(prop, "length" | "size" | "byteLength" | "status" | "statusCode" | "port" | "pid" | "errno") {
        return true;
    }
    matches!(object.get_inner_expression(), Expression::Identifier(id) if matches!(id.name.as_str(), "Math" | "Number"))
}

fn is_json_safe_call(cx: &Cx, call: &CallExpression, depth: u8) -> bool {
    let chain = callee_chain(&call.callee);
    if matches!(
        chain.as_slice(),
        ["JSON", "stringify"]
            | ["encodeURIComponent"]
            | ["encodeURI"]
            | ["btoa"]
            | ["Number"]
            | ["Boolean"]
            | ["BigInt"]
            | ["parseInt"]
            | ["parseFloat"]
            | ["Date", "now" | "parse" | "UTC"]
            | ["performance", "now"]
            | ["crypto", "randomUUID"]
            | ["process", "uptime"]
    ) {
        return true;
    }
    if chain.first() == Some(&"Math") {
        return true;
    }
    if let Some(last) = chain.last() {
        let lower = last.to_ascii_lowercase();
        if lower.starts_with("escape") || lower.contains("escapejson") || lower.contains("jsonescape") || lower.starts_with("sanitize") {
            return true;
        }
    }
    if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() {
        let prop = m.property.name.as_str();
        if matches!(
            prop,
            "getTime"
                | "toISOString"
                | "toFixed"
                | "toPrecision"
                | "toExponential"
                | "indexOf"
                | "lastIndexOf"
                | "charCodeAt"
                | "codePointAt"
        ) {
            return true;
        }
        if prop == "toString" {
            if let Some(arg) = call.arguments.first().and_then(Argument::as_expression)
                && let Some(enc) = static_string_value(arg)
                && matches!(enc, "hex" | "base64" | "base64url")
            {
                return true;
            }
            if is_json_string_safe(cx, &m.object, depth + 1) {
                return true;
            }
        }
        if prop == "slice" && is_json_string_safe(cx, &m.object, depth + 1) {
            return true;
        }
        if matches!(prop, "replace" | "replaceAll") && replace_chain_escapes_json(cx, call) {
            return true;
        }
    }
    chain.as_slice() == ["String"]
        && call.arguments.first().and_then(Argument::as_expression).is_some_and(|arg| is_json_string_safe(cx, arg, depth + 1))
}

/// Checks whether a `.replace`/`.replaceAll` chain handles both `"` and `\` (or passes an escaper).
fn replace_chain_escapes_json(cx: &Cx, call: &CallExpression) -> bool {
    let mut escapes_quote = false;
    let mut escapes_backslash = false;
    let mut cur = Some(call);
    while let Some(c) = cur {
        let Expression::StaticMemberExpression(m) = c.callee.get_inner_expression() else { break };
        if !matches!(m.property.name.as_str(), "replace" | "replaceAll") {
            break;
        }
        if let Some(pattern) = c.arguments.first().and_then(Argument::as_expression) {
            let pat = pattern.span().source_text(cx.text());
            if pat.contains('"') {
                escapes_quote = true;
            }
            if pat.contains("\\\\") {
                escapes_backslash = true;
            }
        }
        if let Some(replacer) = c.arguments.get(1).and_then(Argument::as_expression) {
            let rep = replacer.span().source_text(cx.text()).to_ascii_lowercase();
            if rep.contains("escape") || rep.contains("json") {
                return true;
            }
        }
        cur = match m.object.get_inner_expression() {
            Expression::CallExpression(inner) => Some(inner),
            _ => None,
        };
    }
    escapes_quote && escapes_backslash
}

fn is_json_safe_ident(cx: &Cx, id: &IdentifierReference, depth: u8) -> bool {
    if matches!(id.name.as_str(), "undefined" | "NaN" | "Infinity") {
        return true;
    }
    let Some(sym) = ident_symbol(cx, id) else { return false };
    if let Some(ty) = symbol_type_annotation(cx, sym)
        && ts_type_is_json_safe(cx, ty, 0)
    {
        return true;
    }
    !is_symbol_reassigned(cx, sym) && local_initializer(cx, sym).is_some_and(|init| is_json_string_safe(cx, init, depth + 1))
}

fn ts_type_is_json_safe(cx: &Cx, ty: &TSType, depth: u8) -> bool {
    if depth > 3 {
        return false;
    }
    match ty {
        TSType::TSNumberKeyword(_)
        | TSType::TSBigIntKeyword(_)
        | TSType::TSBooleanKeyword(_)
        | TSType::TSNullKeyword(_)
        | TSType::TSUndefinedKeyword(_)
        | TSType::TSNeverKeyword(_) => true,
        TSType::TSLiteralType(lit) => match &lit.literal {
            TSLiteral::NumericLiteral(_) | TSLiteral::BigIntLiteral(_) | TSLiteral::BooleanLiteral(_) => true,
            TSLiteral::StringLiteral(s) => s.value.as_str().is_some_and(is_safe_json_string_literal),
            TSLiteral::TemplateLiteral(t) => {
                t.expressions.is_empty()
                    && t.quasis.iter().all(|q| q.value.cooked.as_ref().and_then(|c| c.as_str()).is_some_and(is_safe_json_string_literal))
            }
            _ => false,
        },
        TSType::TSUnionType(u) => !u.types.is_empty() && u.types.iter().all(|t| ts_type_is_json_safe(cx, t, depth + 1)),
        TSType::TSParenthesizedType(p) => ts_type_is_json_safe(cx, &p.type_annotation, depth + 1),
        TSType::TSTypeReference(r) => {
            let TSTypeName::IdentifierReference(id) = &r.type_name else { return false };
            let name = id.name.as_str();
            for node in cx.of_kinds([AstType::TSTypeAliasDeclaration, AstType::TSEnumDeclaration]) {
                match node.kind() {
                    AstKind::TSTypeAliasDeclaration(alias) if alias.id.name == name => {
                        return ts_type_is_json_safe(cx, &alias.type_annotation, depth + 1);
                    }
                    AstKind::TSEnumDeclaration(en) if en.id.name == name => {
                        return en.body.members.iter().all(|m| match &m.initializer {
                            None => true,
                            Some(init) => match init.get_inner_expression() {
                                Expression::NumericLiteral(_) => true,
                                Expression::StringLiteral(s) => s.value.as_str().is_some_and(is_safe_json_string_literal),
                                _ => false,
                            },
                        });
                    }
                    _ => {}
                }
            }
            false
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Rule 2: url-extension-check-with-query
// ---------------------------------------------------------------------------

const URL_PARAM_NAMES: &[&str] = &["url", "reqUrl", "rawUrl", "requestUrl", "href"];

const REQUEST_OBJECT_NAMES: &[&str] = &["req", "request", "ctx", "context", "event", "incoming", "httpreq", "rawreq", "nextreq", "raw"];

const LOCAL_FS_PATH_NAMES: &[&str] = &[
    "filePath",
    "filepath",
    "filename",
    "fileName",
    "file",
    "id",
    "path",
    "pathname",
    "pathName",
    "relPath",
    "absPath",
    "fullPath",
    "fsPath",
    "localPath",
    "resolvedPath",
    "dir",
    "ext",
];

enum UrlOrigin {
    Ident(SymbolId, String),
    Member(String),
}

impl UrlOrigin {
    fn key(&self) -> &str {
        match self {
            UrlOrigin::Ident(_, name) | UrlOrigin::Member(name) => name,
        }
    }
}

fn is_file_extension_literal(s: &str) -> bool {
    let Some(rest) = s.strip_prefix('.') else { return false };
    (1..=8).contains(&rest.len()) && rest.bytes().all(|b| b.is_ascii_alphanumeric())
}

fn check_url_extension_check_with_query(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let mut seen = BTreeSet::new();
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Some((target, ext_label)) = extract_extension_check_target(call) else { continue };
        let Some(origin) = resolve_unstripped_url(cx, target, 0) else { continue };
        if is_url_stripped_or_guarded(cx, node.id(), target, &origin) {
            continue;
        }
        if !seen.insert((cx.enclosing_function(node.id()), origin.key().to_string())) {
            continue;
        }
        let target_snippet = target.span().source_text(cx.text()).trim();
        let message = match ext_label {
            Some(ext) => format!(
                "`{target_snippet}.endsWith('{ext}')` checks a file extension directly on an unstripped URL; query strings or hashes like `{ext}?v=1` make it return `false` — parse with `new URL(...)` and check `.pathname`, or strip `?`/`#` first"
            ),
            None => format!(
                "`extname({target_snippet})` inspects an unstripped URL; query strings or hashes like `.js?v=1` corrupt the extension — parse with `new URL(...)` and pass `.pathname`, or strip `?`/`#` first"
            ),
        };
        out.push(cx.finding(&URL_EXTENSION_CHECK_WITH_QUERY, node.id(), message));
    }
}

fn extract_extension_check_target<'a>(call: &'a CallExpression<'a>) -> Option<(&'a Expression<'a>, Option<&'a str>)> {
    if call.arguments.len() != 1 {
        return None;
    }
    let arg = call.arguments[0].as_expression()?;
    if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
        && m.property.name == "endsWith"
        && let Some(lit) = static_string_value(arg)
        && is_file_extension_literal(lit)
    {
        return Some((&m.object, Some(lit)));
    }
    if callee_name(&call.callee) == Some("extname") {
        return Some((arg, None));
    }
    None
}

fn ts_type_allows_string(ty: &TSType) -> bool {
    match ty {
        TSType::TSStringKeyword(_) => true,
        TSType::TSUnionType(u) => u.types.iter().any(ts_type_allows_string),
        TSType::TSParenthesizedType(p) => ts_type_allows_string(&p.type_annotation),
        _ => false,
    }
}

fn object_last_name<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => Some(id.name.as_str()),
        Expression::StaticMemberExpression(m) => Some(m.property.name.as_str()),
        Expression::ChainExpression(c) => match &c.expression {
            ChainElement::StaticMemberExpression(m) => Some(m.property.name.as_str()),
            _ => None,
        },
        _ => None,
    }
}

fn resolve_unstripped_url(cx: &Cx, expr: &Expression, depth: u8) -> Option<UrlOrigin> {
    if depth > 3 {
        return None;
    }
    let inner = expr.get_inner_expression();
    match inner {
        Expression::ChainExpression(c) => match &c.expression {
            ChainElement::StaticMemberExpression(m) => resolve_url_member(cx, &m.object, m.property.name.as_str()),
            _ => None,
        },
        Expression::LogicalExpression(l) if matches!(l.operator, LogicalOperator::Coalesce | LogicalOperator::Or) => {
            resolve_unstripped_url(cx, &l.left, depth + 1)
        }
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
                && matches!(m.property.name.as_str(), "toLowerCase" | "toUpperCase" | "trim" | "trimStart" | "trimEnd")
            {
                return resolve_unstripped_url(cx, &m.object, depth + 1);
            }
            if matches!(callee_name(&call.callee), Some("decodeURI" | "decodeURIComponent" | "String"))
                && let Some(arg) = call.arguments.first().and_then(Argument::as_expression)
            {
                return resolve_unstripped_url(cx, arg, depth + 1);
            }
            None
        }
        Expression::StaticMemberExpression(m) => resolve_url_member(cx, &m.object, m.property.name.as_str()),
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            if LOCAL_FS_PATH_NAMES.contains(&name) {
                return None;
            }
            let sym = ident_symbol(cx, id)?;
            if is_parameter(cx, sym) {
                if !URL_PARAM_NAMES.contains(&name) {
                    return None;
                }
                if let Some(ty) = symbol_type_annotation(cx, sym)
                    && !ts_type_allows_string(ty)
                {
                    return None;
                }
                return Some(UrlOrigin::Ident(sym, name.to_string()));
            }
            let decl = cx.semantic.scoping().symbol_declaration(sym);
            let AstKind::VariableDeclarator(d) = cx.semantic.nodes().kind(decl) else { return None };
            let init = d.init.as_ref()?;
            if let BindingPattern::ObjectPattern(pat) = &d.id {
                for prop in &pat.properties {
                    let bound = prop.value.get_binding_identifier().and_then(|b| b.symbol_id.get());
                    if bound != Some(sym) {
                        continue;
                    }
                    let prop_key = key_name(&prop.key)?;
                    if resolve_url_member(cx, init, prop_key).is_some() {
                        return Some(UrlOrigin::Ident(sym, name.to_string()));
                    }
                }
                return None;
            }
            resolve_unstripped_url(cx, init, depth + 1).map(|_| UrlOrigin::Ident(sym, name.to_string()))
        }
        _ => None,
    }
}

fn resolve_url_member(cx: &Cx, object: &Expression, prop: &str) -> Option<UrlOrigin> {
    if prop == "pathname" {
        return None;
    }
    let full = format!("{}.{}", compact_member_path(object.span().source_text(cx.text())), prop);
    if matches!(prop, "originalUrl" | "href") {
        return Some(UrlOrigin::Member(full));
    }
    if prop == "url"
        && let Some(recv) = object_last_name(object)
        && REQUEST_OBJECT_NAMES.contains(&recv.to_ascii_lowercase().as_str())
    {
        return Some(UrlOrigin::Member(full));
    }
    None
}

fn expr_strips_query(cx: &Cx, expr: &Expression) -> bool {
    let raw = expr.span().source_text(cx.text());
    let lower = raw.to_ascii_lowercase();
    raw.contains(".split('?')")
        || raw.contains(".split(\"?\")")
        || raw.contains(".split('#')")
        || raw.contains(".split(\"#\")")
        || raw.contains(".pathname")
        || raw.contains("new URL(")
        || (raw.contains(".replace(") && (raw.contains('?') || raw.contains('#')))
        || raw.contains(".slice(")
        || raw.contains(".substring(")
        || lower.contains("stripquery")
        || lower.contains("cleanurl")
        || lower.contains("removequery")
        || lower.contains("withoutquery")
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum QueryGuard {
    NoQuery,
    HasQuery,
}

fn classify_query_guard(cx: &Cx, cond: &Expression, target_key: &str) -> Option<QueryGuard> {
    let raw = cond.span().source_text(cx.text()).trim();
    if !raw.contains('?') && !raw.contains(".search") {
        return None;
    }
    let compact = compact_member_path(raw);
    if !compact.contains(target_key) && !contains_ident_token(raw, target_key) {
        return None;
    }
    let is_negated_check = |s: &str| {
        s.starts_with('!')
            || s.contains("=== -1")
            || s.contains("== -1")
            || s.contains("===-1")
            || s.contains("< 0")
            || s.contains("<0")
            || s.contains("=== ''")
            || s.contains("=== \"\"")
    };
    let mentions_query_check = raw.contains("includes('?')")
        || raw.contains("includes(\"?\")")
        || raw.contains("indexOf('?')")
        || raw.contains("indexOf(\"?\")")
        || raw.contains(".test(")
        || raw.contains(".search");
    if !mentions_query_check {
        return None;
    }
    if is_negated_check(raw) { Some(QueryGuard::NoQuery) } else { Some(QueryGuard::HasQuery) }
}

fn guard_matches(cx: &Cx, cond: &Expression, target_key: &str, target_compact: &str, expected: QueryGuard) -> bool {
    classify_query_guard(cx, cond, target_key) == Some(expected) || classify_query_guard(cx, cond, target_compact) == Some(expected)
}

fn stmt_always_exits(stmt: &Statement) -> bool {
    match stmt {
        Statement::ReturnStatement(_) | Statement::ThrowStatement(_) | Statement::ContinueStatement(_) | Statement::BreakStatement(_) => {
            true
        }
        Statement::BlockStatement(b) => !super::can_complete(&b.body),
        _ => false,
    }
}

fn is_url_stripped_or_guarded(cx: &Cx, call_node: NodeId, target: &Expression, origin: &UrlOrigin) -> bool {
    let target_key = origin.key();
    let target_compact = compact_member_path(target.span().source_text(cx.text()));
    let call_span = cx.semantic.nodes().kind(call_node).span();

    for (_, ancestor) in cx.ancestors(call_node) {
        match ancestor {
            AstKind::IfStatement(i)
                if i.consequent.span().contains_inclusive(call_span)
                    && guard_matches(cx, &i.test, target_key, &target_compact, QueryGuard::NoQuery) =>
            {
                return true;
            }
            AstKind::IfStatement(i)
                if i.alternate.as_ref().is_some_and(|a| a.span().contains_inclusive(call_span))
                    && guard_matches(cx, &i.test, target_key, &target_compact, QueryGuard::HasQuery) =>
            {
                return true;
            }
            AstKind::ConditionalExpression(c)
                if c.consequent.span().contains_inclusive(call_span)
                    && guard_matches(cx, &c.test, target_key, &target_compact, QueryGuard::NoQuery) =>
            {
                return true;
            }
            AstKind::ConditionalExpression(c)
                if c.alternate.span().contains_inclusive(call_span)
                    && guard_matches(cx, &c.test, target_key, &target_compact, QueryGuard::HasQuery) =>
            {
                return true;
            }
            AstKind::LogicalExpression(l)
                if l.operator == LogicalOperator::And
                    && l.right.span().contains_inclusive(call_span)
                    && guard_matches(cx, &l.left, target_key, &target_compact, QueryGuard::NoQuery) =>
            {
                return true;
            }
            AstKind::Function(_) | AstKind::ArrowFunctionExpression(_) => break,
            _ => {}
        }
    }

    let Some(fn_id) = cx.enclosing_function(call_node) else { return false };
    let fn_span = cx.semantic.nodes().kind(fn_id).span();
    for node in cx.in_span(fn_span) {
        let sp = node.kind().span();
        if sp.end > call_span.start {
            continue;
        }
        match node.kind() {
            AstKind::AssignmentExpression(a) => {
                let matches_lhs = match &a.left {
                    AssignmentTarget::AssignmentTargetIdentifier(id) => {
                        matches!(origin, UrlOrigin::Ident(sym, _) if id.reference_id.get().and_then(|r| cx.semantic.scoping().get_reference(r).symbol_id()) == Some(*sym))
                    }
                    AssignmentTarget::StaticMemberExpression(m) => compact_member_path(m.span().source_text(cx.text())) == target_compact,
                    _ => false,
                };
                if matches_lhs && expr_strips_query(cx, &a.right) {
                    return true;
                }
            }
            AstKind::IfStatement(i)
                if stmt_always_exits(&i.consequent) && guard_matches(cx, &i.test, target_key, &target_compact, QueryGuard::HasQuery) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

// ---------------------------------------------------------------------------
// Rule 3: socket-once-listener-leak
// ---------------------------------------------------------------------------

const SOCKET_LIFECYCLE_EVENTS: &[&str] = &["close", "error", "end", "finish"];
const BARE_SOCKET_NAMES: &[&str] = &["socket", "netSocket", "rawSocket"];
const SOCKET_CLEANUP_METHODS: &[&str] = &["off", "removeListener", "removeAllListeners", "end", "destroy"];

fn check_socket_once_listener_leak(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Expression::StaticMemberExpression(callee) = call.callee.get_inner_expression() else { continue };
        if callee.property.name != "once" || call.arguments.len() < 2 {
            continue;
        }
        let Some(event_arg) = call.arguments.first().and_then(Argument::as_expression) else { continue };
        let Some(event_name) = static_string_value(event_arg) else { continue };
        if !SOCKET_LIFECYCLE_EVENTS.contains(&event_name) {
            continue;
        }
        let Some(enclosing_fn) = cx.enclosing_function(node.id()) else { continue };
        let Some((display_target, target_keys, is_bare_ident)) = resolve_socket_target(cx, &callee.object, enclosing_fn) else {
            continue;
        };
        if is_bare_ident && is_connection_lifecycle_callback(cx, enclosing_fn) {
            continue;
        }
        if has_socket_cleanup(cx, enclosing_fn, &target_keys, event_name) {
            continue;
        }
        let message = format!(
            "`{display_target}.once('{event_name}', ...)` attaches a listener to a keep-alive socket without removing it via `off`/`removeListener` on completion; under HTTP keep-alive, listeners accumulate across requests on the same socket"
        );
        out.push(cx.finding(&SOCKET_ONCE_LISTENER_LEAK, node.id(), message));
    }
}

fn is_fresh_socket_constructor(expr: &Expression) -> bool {
    match expr.get_inner_expression() {
        Expression::CallExpression(call) => {
            let chain = callee_chain(&call.callee);
            matches!(
                chain.as_slice(),
                ["net", "connect" | "createConnection"]
                    | ["tls", "connect"]
                    | ["dgram", "createSocket"]
                    | ["connect"]
                    | ["createConnection"]
                    | ["createSocket"]
            )
        }
        Expression::NewExpression(new_expr) => {
            matches!(callee_name(&new_expr.callee), Some("Socket" | "TLSSocket"))
        }
        _ => false,
    }
}

fn expanded_binding_init_key(cx: &Cx, sym: SymbolId) -> Option<String> {
    let decl = cx.semantic.scoping().symbol_declaration(sym);
    let AstKind::VariableDeclarator(d) = cx.semantic.nodes().kind(decl) else { return None };
    let init = d.init.as_ref()?;
    let init_norm = compact_member_path(init.span().source_text(cx.text()));
    if let BindingPattern::ObjectPattern(pat) = &d.id {
        for prop in &pat.properties {
            if prop.value.get_binding_identifier().and_then(|b| b.symbol_id.get()) == Some(sym)
                && let Some(k) = key_name(&prop.key)
            {
                return Some(format!("{init_norm}.{k}"));
            }
        }
        None
    } else {
        Some(init_norm)
    }
}

fn socket_member_span(expr: &Expression) -> Option<Span> {
    match expr.get_inner_expression() {
        Expression::StaticMemberExpression(m) if m.property.name == "socket" => Some(m.span()),
        Expression::ChainExpression(c) => match &c.expression {
            ChainElement::StaticMemberExpression(m) if m.property.name == "socket" => Some(m.span()),
            _ => None,
        },
        _ => None,
    }
}

fn resolve_socket_target(cx: &Cx, recv: &Expression, enclosing_fn: NodeId) -> Option<(String, BTreeSet<String>, bool)> {
    let mut keys = BTreeSet::new();
    if let Some(span) = socket_member_span(recv) {
        let norm = compact_member_path(span.source_text(cx.text()));
        keys.insert(norm.clone());
        collect_socket_aliases(cx, enclosing_fn, &norm, &mut keys);
        return Some((norm, keys, false));
    }
    let Expression::Identifier(id) = recv.get_inner_expression() else { return None };
    if !BARE_SOCKET_NAMES.contains(&id.name.as_str()) {
        return None;
    }
    let name = id.name.as_str().to_string();
    if let Some(sym) = ident_symbol(cx, id) {
        let decl = cx.semantic.scoping().symbol_declaration(sym);
        if cx.enclosing_function(decl) == Some(enclosing_fn) && local_initializer(cx, sym).is_some_and(is_fresh_socket_constructor) {
            return None;
        }
        if let Some(expanded) = expanded_binding_init_key(cx, sym) {
            keys.insert(expanded);
        }
    }
    keys.insert(name.clone());
    Some((name, keys, true))
}

/// Adds any local binding in `enclosing_fn` initialized from `member_key` (e.g. `const s = req.socket`).
fn collect_socket_aliases(cx: &Cx, enclosing_fn: NodeId, member_key: &str, keys: &mut BTreeSet<String>) {
    let fn_span = cx.semantic.nodes().kind(enclosing_fn).span();
    for node in cx.in_span(fn_span) {
        let AstKind::VariableDeclarator(d) = node.kind() else { continue };
        let Some(init) = &d.init else { continue };
        if let Some(id) = d.id.get_binding_identifier()
            && compact_member_path(init.span().source_text(cx.text())) == member_key
        {
            keys.insert(id.name.as_str().to_string());
        } else if let BindingPattern::ObjectPattern(pat) = &d.id {
            let init_norm = compact_member_path(init.span().source_text(cx.text()));
            for prop in &pat.properties {
                if let Some(k) = key_name(&prop.key)
                    && format!("{init_norm}.{k}") == member_key
                    && let Some(id) = prop.value.get_binding_identifier()
                {
                    keys.insert(id.name.as_str().to_string());
                }
            }
        }
    }
}

/// `server.on('connection', (socket) => ...)` and `net.createServer((socket) => ...)` run once per socket lifetime.
fn is_connection_lifecycle_callback(cx: &Cx, fn_id: NodeId) -> bool {
    let (_, parent) = cx.parent(fn_id);
    let AstKind::CallExpression(call) = parent else { return false };
    let chain = callee_chain(&call.callee);
    if matches!(chain.as_slice(), ["net" | "tls", "createServer"]) {
        return true;
    }
    matches!(chain.last(), Some(&("on" | "addListener" | "once")))
        && call
            .arguments
            .first()
            .and_then(Argument::as_expression)
            .and_then(static_string_value)
            .is_some_and(|ev| matches!(ev, "connection" | "secureConnection" | "upgrade"))
}

fn cleanup_search_spans(cx: &Cx, enclosing_fn: NodeId) -> Vec<Span> {
    let mut spans = vec![cx.semantic.nodes().kind(enclosing_fn).span()];
    let mut cur = enclosing_fn;
    while cx.is_callback(cur) {
        let Some(parent_fn) = cx.enclosing_function(cur) else { break };
        spans.push(cx.semantic.nodes().kind(parent_fn).span());
        cur = parent_fn;
    }
    spans
}

fn cleanup_receiver_keys(cx: &Cx, expr: &Expression) -> Vec<String> {
    let mut out = vec![compact_member_path(expr.span().source_text(cx.text()))];
    if let Expression::Identifier(id) = expr.get_inner_expression()
        && let Some(sym) = ident_symbol(cx, id)
        && let Some(expanded) = expanded_binding_init_key(cx, sym)
    {
        out.push(expanded);
    }
    out
}

fn has_socket_cleanup(cx: &Cx, enclosing_fn: NodeId, target_keys: &BTreeSet<String>, event_name: &str) -> bool {
    let spans = cleanup_search_spans(cx, enclosing_fn);
    for node in cx.of_kind(AstType::CallExpression) {
        let sp = node.kind().span();
        if !spans.iter().any(|s| s.contains_inclusive(sp)) {
            continue;
        }
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { continue };
        let method = m.property.name.as_str();
        if !SOCKET_CLEANUP_METHODS.contains(&method) {
            continue;
        }
        let recv_keys = cleanup_receiver_keys(cx, &m.object);
        if !recv_keys.iter().any(|k| target_keys.contains(k)) {
            continue;
        }
        if matches!(method, "end" | "destroy") || (method == "removeAllListeners" && call.arguments.is_empty()) {
            return true;
        }
        match call.arguments.first().and_then(Argument::as_expression).and_then(static_string_value) {
            Some(ev) if ev == event_name => return true,
            Some(_) => continue,
            None => return true,
        }
    }
    false
}
