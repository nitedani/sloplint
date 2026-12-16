//! Unprecedented Wave (Stream U2): three first-principles local bug provers:
//! - `test-order-state-leak` (P2)
//! - `url-dot-segment-route-collapse` (P2)
//! - `dual-package-instanceof` (P2)

use super::Cx;
use crate::finding::Finding;
use crate::model::FileKind;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{
    Argument, AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, Declaration, Expression,
    ImportDeclarationSpecifier, ImportOrExportKind, LogicalOperator, SimpleAssignmentTarget, Statement, TSLiteral, TSType, TSTypeName,
    UnaryOperator, VariableDeclarationKind,
};
use oxc_ast::{AstKind, AstType};
use oxc_semantic::{NodeId, SymbolId};
use oxc_span::{GetSpan, Span};
use std::collections::{BTreeMap, BTreeSet};

pub static TEST_ORDER_STATE_LEAK: Rule = Rule {
    id: "test-order-state-leak",
    summary: "A test mutates shared state (`process.env`, `globalThis`, builtin methods, imported singletons, or outer `let` bindings) without restoring it in `finally`/`afterEach`/`beforeEach`, or a `set*`/`install*`/`register*` helper latches a sticky boolean flag with no reset path",
    help: "restore mutated globals, env vars, and shared bindings inside `try { ... } finally { ... }` or `afterEach` (or `vi.unstubAllEnvs()`/`vi.restoreAllMocks()`), and reset sticky latch flags when clearing or uninstalling state",
    profile: None,
    priority: Priority::P2,
    category: Category::Tests,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_test_order_state_leak),
    rewitness: None,
};

pub static URL_DOT_SEGMENT_ROUTE_COLLAPSE: Rule = Rule {
    id: "url-dot-segment-route-collapse",
    summary: "A dynamic path segment is interpolated directly after `/` into a URL or route passed to navigation, `new URL(...)`, or `fetch(...)` without `encodeURIComponent(...)` or `..`/`.` segment validation, allowing WHATWG URL dot-segment normalization to collapse the route",
    help: "encode dynamic path segments with `encodeURIComponent(segment)` or reject `.`, `..`, and `/` before interpolating into a URL path",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_url_dot_segment_route_collapse),
    rewitness: None,
};

pub static DUAL_PACKAGE_INSTANCEOF: Rule = Rule {
    id: "dual-package-instanceof",
    summary: "`expr instanceof ImportedClass` checks against a class imported from a third-party package, which silently returns `false` when multiple copies or dual ESM/CJS builds coexist in `node_modules`",
    help: "use a package-provided type guard, a `Symbol.for(...)` brand check, or a structural fallback (`x instanceof Foo || ...`) instead of relying solely on cross-package `instanceof`",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_dual_package_instanceof),
    rewitness: None,
};

// ---------------------------------------------------------------------------
// Shared AST helpers
// ---------------------------------------------------------------------------

fn symbol_of(cx: &Cx, expr: &Expression) -> Option<SymbolId> {
    let Expression::Identifier(id) = expr.get_inner_expression() else { return None };
    id.reference_id.get().and_then(|r| cx.semantic.scoping().get_reference(r).symbol_id())
}

fn assign_ident_symbol(cx: &Cx, target: &AssignmentTarget) -> Option<SymbolId> {
    let AssignmentTarget::AssignmentTargetIdentifier(id) = target else { return None };
    id.reference_id.get().and_then(|r| cx.semantic.scoping().get_reference(r).symbol_id())
}

fn simple_assign_ident_symbol(cx: &Cx, target: &SimpleAssignmentTarget) -> Option<SymbolId> {
    let SimpleAssignmentTarget::AssignmentTargetIdentifier(id) = target else { return None };
    id.reference_id.get().and_then(|r| cx.semantic.scoping().get_reference(r).symbol_id())
}

fn local_initializer<'a>(cx: &Cx<'_, 'a>, sym: SymbolId) -> Option<&'a Expression<'a>> {
    let decl = cx.semantic.scoping().symbol_declaration(sym);
    let AstKind::VariableDeclarator(d) = cx.semantic.nodes().kind(decl) else { return None };
    d.init.as_ref()
}

fn compact_text(s: &str) -> String {
    s.chars().filter(|c| !c.is_whitespace()).collect()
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

// ---------------------------------------------------------------------------
// Rule 1: test-order-state-leak
// ---------------------------------------------------------------------------

const MUTATING_METHODS: &[&str] = &["push", "pop", "shift", "unshift", "splice", "sort", "reverse", "set", "add", "delete", "clear"];

const TEST_RUNNER_PACKAGES: &[&str] = &[
    "vitest",
    "jest",
    "@jest/globals",
    "node:test",
    "node:assert",
    "node:assert/strict",
    "assert",
    "chai",
    "sinon",
    "expect",
    "playwright",
    "@playwright/test",
    "mocha",
    "ava",
    "tap",
];

const TEST_RUNNER_IDENTIFIERS: &[&str] = &["vi", "jest", "expect", "assert", "sinon", "chai", "test", "it", "describe"];

const GLOBAL_ROOTS: &[&str] = &["globalThis", "global", "window", "self"];

const BUILTIN_PATCH_OWNERS: &[&str] = &["Date", "Math", "performance", "console"];

const BUILTIN_GLOBAL_FUNCTIONS: &[&str] = &["fetch", "setTimeout", "clearTimeout", "setInterval", "clearInterval", "queueMicrotask"];

const RESET_HELPER_PREFIXES: &[&str] = &["reset", "restore", "clear", "cleanup", "teardown", "uninstall", "unstub", "unmount", "dispose"];

const SAVED_SNAPSHOT_PREFIXES: &[&str] = &["prev", "orig", "original", "old", "saved", "initial", "init", "backup", "default"];

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum MutationTarget {
    Env(Option<String>),
    Global(String),
    Builtin(String),
    Imported(SymbolId, String),
    OuterLet(SymbolId, String),
}

impl MutationTarget {
    fn display(&self) -> String {
        match self {
            MutationTarget::Env(Some(k)) => format!("process.env.{k}"),
            MutationTarget::Env(None) => "process.env".to_string(),
            MutationTarget::Global(prop) => format!("globalThis.{prop}"),
            MutationTarget::Builtin(name) => name.clone(),
            MutationTarget::Imported(_, name) | MutationTarget::OuterLet(_, name) => name.clone(),
        }
    }

    fn matches(&self, other: &Self) -> bool {
        match (self, other) {
            (MutationTarget::Env(Some(a)), MutationTarget::Env(Some(b))) => a == b,
            (MutationTarget::Env(_), MutationTarget::Env(None)) | (MutationTarget::Env(None), MutationTarget::Env(_)) => true,
            (MutationTarget::Global(a), MutationTarget::Global(b)) => a == b,
            (MutationTarget::Builtin(a), MutationTarget::Builtin(b)) => a == b,
            (MutationTarget::Imported(a, _), MutationTarget::Imported(b, _)) => a == b,
            (MutationTarget::OuterLet(a, _), MutationTarget::OuterLet(b, _)) => a == b,
            _ => false,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum HookKind {
    BeforeEach,
    AfterEach,
    AfterAll,
}

struct HookInfo {
    kind: HookKind,
    scope_span: Span,
    targets: Vec<MutationTarget>,
    unstub_envs: bool,
    unstub_globals: bool,
    restore_mocks: bool,
    reset_callees: Vec<String>,
}

struct TryProtection {
    protected_span: Span,
    finally_span: Span,
    restored: Vec<MutationTarget>,
    reset_callees: Vec<String>,
    unstub_envs: bool,
    unstub_globals: bool,
    restore_mocks: bool,
}

fn is_setter_helper_name(name: &str) -> bool {
    for prefix in ["set", "install", "register"] {
        if let Some(rest) = name.strip_prefix(prefix)
            && (rest.is_empty() || rest.starts_with('_') || rest.chars().next().is_some_and(|c| c.is_ascii_uppercase()))
        {
            return true;
        }
    }
    false
}

fn is_boolean_annotation(ann: Option<&oxc_ast::ast::TSTypeAnnotation>) -> bool {
    matches!(ann.map(|a| &a.type_annotation), Some(TSType::TSBooleanKeyword(_)))
}

fn is_bool_literal(expr: &Expression, expected: bool) -> bool {
    matches!(expr.get_inner_expression(), Expression::BooleanLiteral(b) if b.value == expected)
}

fn check_sticky_latch_setters(cx: &Cx, out: &mut Vec<Finding>) {
    let scoping = cx.semantic.scoping();
    let mut payload_lets: BTreeMap<SymbolId, String> = BTreeMap::new();
    let mut latch_candidates: BTreeMap<SymbolId, String> = BTreeMap::new();

    for stmt in &cx.semantic.nodes().program().body {
        let decl = match stmt {
            Statement::VariableDeclaration(vd) => vd,
            Statement::ExportDeclaration(ed) => match &ed.declaration {
                Declaration::VariableDeclaration(vd) => vd,
                _ => continue,
            },
            _ => continue,
        };
        if decl.kind != VariableDeclarationKind::Let {
            continue;
        }
        for d in &decl.declarations {
            let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
            let Some(sym) = id.symbol_id.get() else { continue };
            let is_false_init = d.init.as_ref().is_some_and(|e| is_bool_literal(e, false));
            let is_uninit_bool = d.init.is_none() && is_boolean_annotation(d.type_annotation.as_deref());
            if is_false_init || is_uninit_bool {
                latch_candidates.insert(sym, id.name.to_string());
            } else {
                payload_lets.insert(sym, id.name.to_string());
            }
        }
    }

    if latch_candidates.is_empty() || payload_lets.is_empty() {
        return;
    }

    let mut one_way_latches: BTreeMap<SymbolId, String> = BTreeMap::new();
    for (sym, name) in &latch_candidates {
        let mut saw_write = false;
        let mut all_true = true;
        for r in scoping.get_resolved_references(*sym).filter(|r| r.is_write()) {
            saw_write = true;
            match cx.parent(r.node_id()).1 {
                AstKind::AssignmentExpression(a) if a.operator == AssignmentOperator::Assign && is_bool_literal(&a.right, true) => {}
                _ => {
                    all_true = false;
                    break;
                }
            }
        }
        if saw_write && all_true {
            one_way_latches.insert(*sym, name.clone());
        }
    }

    if one_way_latches.is_empty() {
        return;
    }

    let mut reported: BTreeSet<NodeId> = BTreeSet::new();
    for node in cx.of_kinds([AstType::Function, AstType::ArrowFunctionExpression]) {
        let (has_param, body_span) = match node.kind() {
            AstKind::Function(f) => (!f.params.items.is_empty(), f.body.as_ref().map(|b| b.span)),
            AstKind::ArrowFunctionExpression(f) => (!f.params.items.is_empty(), Some(f.body.span())),
            _ => continue,
        };
        let Some(body_span) = body_span else { continue };
        if !has_param {
            continue;
        }
        let Some(fn_name) = cx.function_name(node.id()) else { continue };
        if !is_setter_helper_name(fn_name) {
            continue;
        }

        let mut written_payload: Option<String> = None;
        let mut latch_writes: Vec<(NodeId, String)> = Vec::new();
        for inner in cx.in_span(body_span) {
            if cx.enclosing_function(inner.id()) != Some(node.id()) {
                continue;
            }
            let AstKind::AssignmentExpression(assign) = inner.kind() else { continue };
            let Some(sym) = assign_ident_symbol(cx, &assign.left) else { continue };
            if let Some(pname) = payload_lets.get(&sym) {
                written_payload = Some(pname.clone());
            } else if let Some(lname) = one_way_latches.get(&sym)
                && assign.operator == AssignmentOperator::Assign
                && is_bool_literal(&assign.right, true)
            {
                latch_writes.push((inner.id(), lname.clone()));
            }
        }

        if let Some(payload_name) = written_payload {
            for (latch_node, latch_name) in latch_writes {
                if reported.insert(latch_node) {
                    out.push(cx.finding(
                        &TEST_ORDER_STATE_LEAK,
                        latch_node,
                        format!(
                            "`{fn_name}()` writes `{payload_name}` and sets sticky latch `{latch_name} = true` with no reset path (`{latch_name} = false`), leaking state across tests after teardown"
                        ),
                    ));
                }
            }
        }
    }
}

fn is_describe_call(call: &CallExpression) -> bool {
    let chain = super::callee_chain(&call.callee);
    chain.first() == Some(&"describe") || chain.contains(&"describe")
}

fn callback_span_of_call(call: &CallExpression) -> Option<Span> {
    call.arguments.iter().filter_map(Argument::as_expression).find_map(|arg| match arg.get_inner_expression() {
        Expression::ArrowFunctionExpression(a) => Some(a.span),
        Expression::FunctionExpression(f) => Some(f.span),
        _ => None,
    })
}

fn hook_kind_of(call: &CallExpression) -> Option<HookKind> {
    match super::callee_name(&call.callee)? {
        "beforeEach" => Some(HookKind::BeforeEach),
        "afterEach" => Some(HookKind::AfterEach),
        "afterAll" => Some(HookKind::AfterAll),
        _ => None,
    }
}

fn is_global_root_expr(expr: &Expression) -> bool {
    matches!(expr.get_inner_expression(), Expression::Identifier(id) if GLOBAL_ROOTS.contains(&id.name.as_str()))
}

fn is_prototype_member(expr: &Expression) -> Option<String> {
    let Expression::StaticMemberExpression(m) = expr.get_inner_expression() else { return None };
    if m.property.name != "prototype" {
        return None;
    }
    let Expression::Identifier(id) = m.object.get_inner_expression() else { return None };
    id.name.chars().next().is_some_and(|c| c.is_ascii_uppercase()).then(|| format!("{}.prototype", id.name))
}

fn classify_member_target(
    cx: &Cx,
    object: &Expression,
    prop_name: Option<&str>,
    imported_syms: &BTreeMap<SymbolId, String>,
    outer_let_syms: &BTreeMap<SymbolId, (String, Span)>,
    text: &str,
) -> Option<MutationTarget> {
    let obj = object.get_inner_expression();
    if super::is_env(obj) || (matches!(obj, Expression::Identifier(id) if id.name == "process") && prop_name == Some("env")) {
        return Some(MutationTarget::Env(if super::is_env(obj) { prop_name.map(str::to_string) } else { None }));
    }
    if is_global_root_expr(obj) {
        let key = prop_name.map(str::to_string).unwrap_or_else(|| compact_text(object.span().source_text(text)));
        return Some(MutationTarget::Global(key));
    }
    if let Some(proto) = is_prototype_member(obj) {
        let key = prop_name.unwrap_or("*");
        return Some(MutationTarget::Builtin(format!("{proto}.{key}")));
    }
    if let Expression::Identifier(id) = obj {
        if BUILTIN_PATCH_OWNERS.contains(&id.name.as_str())
            && let Some(prop) = prop_name
        {
            return Some(MutationTarget::Builtin(format!("{}.{prop}", id.name)));
        }
        if let Some(sym) = symbol_of(cx, obj) {
            if let Some(imp_name) = imported_syms.get(&sym) {
                return Some(MutationTarget::Imported(sym, imp_name.clone()));
            }
            if let Some((let_name, _)) = outer_let_syms.get(&sym) {
                return Some(MutationTarget::OuterLet(sym, let_name.clone()));
            }
        }
    }
    if let Expression::StaticMemberExpression(m) = obj {
        if super::is_env(&m.object) {
            return Some(MutationTarget::Env(Some(m.property.name.to_string())));
        }
        if is_global_root_expr(&m.object) {
            return Some(MutationTarget::Global(m.property.name.to_string()));
        }
        if let Some(sym) = symbol_of(cx, &m.object) {
            if let Some(imp_name) = imported_syms.get(&sym) {
                return Some(MutationTarget::Imported(sym, imp_name.clone()));
            }
            if let Some((let_name, _)) = outer_let_syms.get(&sym) {
                return Some(MutationTarget::OuterLet(sym, let_name.clone()));
            }
        }
    }
    None
}

fn classify_mutation_node(
    cx: &Cx,
    node_kind: AstKind,
    imported_syms: &BTreeMap<SymbolId, String>,
    outer_let_syms: &BTreeMap<SymbolId, (String, Span)>,
    text: &str,
) -> Option<MutationTarget> {
    match node_kind {
        AstKind::AssignmentExpression(assign) => match &assign.left {
            AssignmentTarget::AssignmentTargetIdentifier(id) => {
                if let Some(sym) = assign_ident_symbol(cx, &assign.left) {
                    if let Some((let_name, _)) = outer_let_syms.get(&sym) {
                        return Some(MutationTarget::OuterLet(sym, let_name.clone()));
                    }
                    return None;
                }
                if BUILTIN_GLOBAL_FUNCTIONS.contains(&id.name.as_str()) {
                    return Some(MutationTarget::Builtin(id.name.to_string()));
                }
                None
            }
            AssignmentTarget::StaticMemberExpression(m) => {
                classify_member_target(cx, &m.object, Some(m.property.name.as_str()), imported_syms, outer_let_syms, text)
            }
            AssignmentTarget::ComputedMemberExpression(m) => {
                let key = match m.expression.get_inner_expression() {
                    Expression::StringLiteral(s) => s.value.as_str(),
                    _ => None,
                };
                classify_member_target(cx, &m.object, key, imported_syms, outer_let_syms, text)
            }
            _ => None,
        },
        AstKind::UpdateExpression(upd) => match &upd.argument {
            SimpleAssignmentTarget::AssignmentTargetIdentifier(_) => {
                let sym = simple_assign_ident_symbol(cx, &upd.argument)?;
                outer_let_syms.get(&sym).map(|(n, _)| MutationTarget::OuterLet(sym, n.clone()))
            }
            SimpleAssignmentTarget::StaticMemberExpression(m) => {
                classify_member_target(cx, &m.object, Some(m.property.name.as_str()), imported_syms, outer_let_syms, text)
            }
            SimpleAssignmentTarget::ComputedMemberExpression(m) => {
                let key = match m.expression.get_inner_expression() {
                    Expression::StringLiteral(s) => s.value.as_str(),
                    _ => None,
                };
                classify_member_target(cx, &m.object, key, imported_syms, outer_let_syms, text)
            }
            _ => None,
        },
        AstKind::UnaryExpression(u) if u.operator == UnaryOperator::Delete => match u.argument.get_inner_expression() {
            Expression::StaticMemberExpression(m) => {
                classify_member_target(cx, &m.object, Some(m.property.name.as_str()), imported_syms, outer_let_syms, text)
            }
            Expression::ComputedMemberExpression(m) => {
                let key = match m.expression.get_inner_expression() {
                    Expression::StringLiteral(s) => s.value.as_str(),
                    _ => None,
                };
                classify_member_target(cx, &m.object, key, imported_syms, outer_let_syms, text)
            }
            _ => None,
        },
        AstKind::CallExpression(call) => {
            let chain = super::callee_chain(&call.callee);
            if chain.as_slice() == ["Object", "assign"]
                && let Some(first) = call.arguments.first().and_then(Argument::as_expression)
            {
                let inner = first.get_inner_expression();
                if super::is_env(inner) {
                    return Some(MutationTarget::Env(None));
                }
                if let Some(sym) = symbol_of(cx, inner) {
                    if let Some(name) = imported_syms.get(&sym) {
                        return Some(MutationTarget::Imported(sym, name.clone()));
                    }
                    if let Some((name, _)) = outer_let_syms.get(&sym) {
                        return Some(MutationTarget::OuterLet(sym, name.clone()));
                    }
                }
            }
            if chain.as_slice() == ["Object", "defineProperty"]
                && let Some(first) = call.arguments.first().and_then(Argument::as_expression)
                && is_global_root_expr(first)
                && let Some(Expression::StringLiteral(prop)) =
                    call.arguments.get(1).and_then(Argument::as_expression).map(Expression::get_inner_expression)
                && let Some(key) = prop.value.as_str()
            {
                return Some(MutationTarget::Global(key.to_string()));
            }
            let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return None };
            if !MUTATING_METHODS.contains(&m.property.name.as_str()) {
                return None;
            }
            let obj = m.object.get_inner_expression();
            if let Some(sym) = symbol_of(cx, obj) {
                if let Some(name) = imported_syms.get(&sym) {
                    return Some(MutationTarget::Imported(sym, name.clone()));
                }
                if let Some((name, _)) = outer_let_syms.get(&sym) {
                    return Some(MutationTarget::OuterLet(sym, name.clone()));
                }
            }
            None
        }
        _ => None,
    }
}

fn collect_cleanup_signals(
    cx: &Cx,
    span: Span,
    imported_syms: &BTreeMap<SymbolId, String>,
    outer_let_syms: &BTreeMap<SymbolId, (String, Span)>,
    text: &str,
) -> (Vec<MutationTarget>, bool, bool, bool, Vec<String>) {
    let mut targets = Vec::new();
    let mut unstub_envs = false;
    let mut unstub_globals = false;
    let mut restore_mocks = false;
    let mut reset_callees = Vec::new();

    for n in cx.in_span(span) {
        if let Some(t) = classify_mutation_node(cx, n.kind(), imported_syms, outer_let_syms, text) {
            targets.push(t);
        }
        if let AstKind::CallExpression(call) = n.kind()
            && let Some(name) = super::callee_name(&call.callee)
        {
            match name {
                "unstubAllEnvs" => unstub_envs = true,
                "unstubAllGlobals" => unstub_globals = true,
                "restoreAllMocks" | "resetAllMocks" | "restore" | "resetModules" => restore_mocks = true,
                _ => {
                    let lower = name.to_ascii_lowercase();
                    if RESET_HELPER_PREFIXES.iter().any(|p| lower.starts_with(p)) {
                        reset_callees.push(lower);
                    }
                }
            }
        }
    }

    (targets, unstub_envs, unstub_globals, restore_mocks, reset_callees)
}

fn reset_helper_covers_target(reset_callees: &[String], target: &MutationTarget) -> bool {
    if reset_callees.is_empty() {
        return false;
    }
    match target {
        MutationTarget::Env(key) => reset_callees
            .iter()
            .any(|c| c.contains("env") || c.contains("all") || key.as_ref().is_some_and(|k| c.contains(&k.to_ascii_lowercase()))),
        MutationTarget::Global(prop) => {
            let p = prop.to_ascii_lowercase();
            reset_callees.iter().any(|c| c.contains("global") || c.contains("all") || c.contains(&p))
        }
        MutationTarget::Builtin(name) => {
            let root = name.split('.').next().unwrap_or("").to_ascii_lowercase();
            reset_callees.iter().any(|c| c.contains("mock") || c.contains("timer") || c.contains("clock") || c.contains(&root))
        }
        MutationTarget::Imported(_, name) | MutationTarget::OuterLet(_, name) => {
            let n = name.to_ascii_lowercase();
            reset_callees
                .iter()
                .any(|c| c.contains(&n) || c.contains("state") || c.contains("all") || c == "reset" || c == "restore" || c == "cleanup")
        }
    }
}

fn target_restored_by_signals(
    target: &MutationTarget,
    targets: &[MutationTarget],
    unstub_envs: bool,
    unstub_globals: bool,
    restore_mocks: bool,
    reset_callees: &[String],
) -> bool {
    if targets.iter().any(|t| t.matches(target)) {
        return true;
    }
    match target {
        MutationTarget::Env(_) if unstub_envs => return true,
        MutationTarget::Global(_) if unstub_globals || restore_mocks => return true,
        MutationTarget::Builtin(_) if unstub_globals || restore_mocks => return true,
        MutationTarget::Imported(_, _) if restore_mocks => return true,
        _ => {}
    }
    reset_helper_covers_target(reset_callees, target)
}

fn is_saved_snapshot_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    SAVED_SNAPSHOT_PREFIXES.iter().any(|p| lower.starts_with(p))
}

fn is_clean_reset_rhs(expr: &Expression) -> bool {
    match expr.get_inner_expression() {
        Expression::BooleanLiteral(b) => !b.value,
        Expression::NullLiteral(_) => true,
        Expression::NumericLiteral(n) => n.value == 0.0,
        Expression::StringLiteral(s) => s.value.as_str() == Some(""),
        Expression::ArrayExpression(a) => a.elements.is_empty(),
        Expression::ObjectExpression(o) => o.properties.is_empty(),
        Expression::NewExpression(n) => super::callee_name(&n.callee).is_some_and(|c| matches!(c, "Map" | "Set")),
        Expression::Identifier(id) => id.name == "undefined" || is_saved_snapshot_name(&id.name),
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::Void => true,
        Expression::StaticMemberExpression(m) => {
            super::root_name(&m.object).is_some_and(is_saved_snapshot_name) || is_saved_snapshot_name(&m.property.name)
        }
        Expression::CallExpression(c) => super::callee_name(&c.callee).is_some_and(|name| {
            let l = name.to_ascii_lowercase();
            l.starts_with("create") || l.starts_with("make") || l.starts_with("build") || l.starts_with("init") || l.starts_with("default")
        }),
        _ => false,
    }
}

fn is_dirty_cleanup_mutation(node_kind: AstKind) -> bool {
    match node_kind {
        AstKind::AssignmentExpression(a) => {
            if a.operator != AssignmentOperator::Assign {
                return true;
            }
            !is_clean_reset_rhs(&a.right)
        }
        AstKind::UpdateExpression(_) => true,
        AstKind::CallExpression(c) => {
            matches!(c.callee.get_inner_expression(), Expression::StaticMemberExpression(m) if matches!(m.property.name.as_str(), "push" | "unshift" | "add" | "set"))
        }
        _ => false,
    }
}

fn outer_let_referenced_outside_span(cx: &Cx, sym: SymbolId, test_span: Span) -> bool {
    let decl_span = cx.semantic.nodes().kind(cx.semantic.scoping().symbol_declaration(sym)).span();
    cx.semantic.scoping().get_resolved_references(sym).any(|r| {
        let sp = cx.semantic.nodes().kind(r.node_id()).span();
        sp != decl_span && !test_span.contains_inclusive(sp)
    })
}

fn collect_try_protections(
    cx: &Cx,
    test_span: Span,
    imported_syms: &BTreeMap<SymbolId, String>,
    outer_let_syms: &BTreeMap<SymbolId, (String, Span)>,
    text: &str,
) -> Vec<TryProtection> {
    let mut protections = Vec::new();
    for node in cx.in_span(test_span) {
        match node.kind() {
            AstKind::TryStatement(t) => {
                let Some(fin) = &t.finalizer else { continue };
                // Extend protection backwards to the enclosing block start so `env.X = '1'; try { ... } finally { env.X = prev }` is safe.
                let protected_start = cx
                    .sibling_statements(node.id())
                    .and_then(|stmts| stmts.first().map(|s| s.span().start))
                    .unwrap_or(t.block.span.start)
                    .min(t.block.span.start);
                let protected_span = Span::new(protected_start, t.block.span.end);
                let (restored, unstub_envs, unstub_globals, restore_mocks, reset_callees) =
                    collect_cleanup_signals(cx, fin.span, imported_syms, outer_let_syms, text);
                protections.push(TryProtection {
                    protected_span,
                    finally_span: fin.span,
                    restored,
                    reset_callees,
                    unstub_envs,
                    unstub_globals,
                    restore_mocks,
                });
            }
            AstKind::CallExpression(call) => {
                let Some(cb_span) = callback_span_of_call(call) else { continue };
                if matches!(super::callee_name(&call.callee), Some("onTestFinished" | "after")) {
                    let (restored, unstub_envs, unstub_globals, restore_mocks, reset_callees) =
                        collect_cleanup_signals(cx, cb_span, imported_syms, outer_let_syms, text);
                    protections.push(TryProtection {
                        protected_span: test_span,
                        finally_span: cb_span,
                        restored,
                        reset_callees,
                        unstub_envs,
                        unstub_globals,
                        restore_mocks,
                    });
                } else if let Some(sym) = symbol_of(cx, &call.callee) {
                    let decl = cx.semantic.scoping().symbol_declaration(sym);
                    let helper_span = match cx.semantic.nodes().kind(decl) {
                        AstKind::Function(f) => Some(f.span),
                        AstKind::VariableDeclarator(d) => d.init.as_ref().map(|e| e.span()),
                        _ => None,
                    };
                    if let Some(hspan) = helper_span {
                        for hnode in cx.in_span(hspan) {
                            let AstKind::TryStatement(t) = hnode.kind() else { continue };
                            let Some(fin) = &t.finalizer else { continue };
                            let (restored, unstub_envs, unstub_globals, restore_mocks, reset_callees) =
                                collect_cleanup_signals(cx, fin.span, imported_syms, outer_let_syms, text);
                            protections.push(TryProtection {
                                protected_span: cb_span,
                                finally_span: fin.span,
                                restored,
                                reset_callees,
                                unstub_envs,
                                unstub_globals,
                                restore_mocks,
                            });
                        }
                    }
                }
            }
            _ => {}
        }
    }
    protections
}

fn check_test_order_state_leak(cx: &Cx, out: &mut Vec<Finding>) {
    if matches!(cx.kind, FileKind::Source | FileKind::Test) {
        check_sticky_latch_setters(cx, out);
    }
    if !cx.is_test() {
        return;
    }

    let text = cx.text();
    let program_span = cx.semantic.nodes().program().span;

    let mut test_spans: Vec<Span> = Vec::new();
    let mut describe_spans: Vec<Span> = Vec::new();
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        if super::is_test_call(call)
            && let Some(cb_span) = callback_span_of_call(call)
        {
            test_spans.push(cb_span);
        } else if is_describe_call(call)
            && let Some(cb_span) = callback_span_of_call(call)
        {
            describe_spans.push(cb_span);
        }
    }
    let test_count = test_spans.len();

    let mut imported_syms: BTreeMap<SymbolId, String> = BTreeMap::new();
    for stmt in &cx.semantic.nodes().program().body {
        let Statement::ImportDeclaration(imp) = stmt else { continue };
        if imp.import_kind == ImportOrExportKind::Type {
            continue;
        }
        let src = imp.source.value.as_str().unwrap_or_default();
        if TEST_RUNNER_PACKAGES.contains(&src) || src.starts_with("@testing-library/") {
            continue;
        }
        for spec in imp.specifiers.iter().flatten() {
            let (local, is_type) = match spec {
                ImportDeclarationSpecifier::ImportSpecifier(s) => (&s.local, s.import_kind == ImportOrExportKind::Type),
                ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => (&s.local, false),
                ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => (&s.local, false),
            };
            if is_type || TEST_RUNNER_IDENTIFIERS.contains(&local.name.as_str()) {
                continue;
            }
            if let Some(sym) = local.symbol_id.get() {
                imported_syms.insert(sym, local.name.to_string());
            }
        }
    }

    let mut outer_let_syms: BTreeMap<SymbolId, (String, Span)> = BTreeMap::new();
    for node in cx.of_kind(AstType::VariableDeclaration) {
        let AstKind::VariableDeclaration(vd) = node.kind() else { continue };
        if vd.kind != VariableDeclarationKind::Let {
            continue;
        }
        if test_spans.iter().any(|ts| ts.contains_inclusive(vd.span)) {
            continue;
        }
        let enc_fn = cx.enclosing_function(node.id());
        let in_describe_only = enc_fn.is_none_or(|fn_id| {
            let fn_span = cx.semantic.nodes().kind(fn_id).span();
            describe_spans.contains(&fn_span)
        });
        if !in_describe_only {
            continue;
        }
        for d in &vd.declarations {
            if let BindingPattern::BindingIdentifier(id) = &d.id
                && let Some(sym) = id.symbol_id.get()
            {
                outer_let_syms.insert(sym, (id.name.to_string(), vd.span));
            }
        }
    }

    let mut hooks: Vec<(HookInfo, Span)> = Vec::new();
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Some(kind) = hook_kind_of(call) else { continue };
        let Some(cb_span) = callback_span_of_call(call) else { continue };
        let scope_span =
            describe_spans.iter().filter(|ds| ds.contains_inclusive(call.span)).min_by_key(|ds| ds.size()).copied().unwrap_or(program_span);
        let (targets, unstub_envs, unstub_globals, restore_mocks, reset_callees) =
            collect_cleanup_signals(cx, cb_span, &imported_syms, &outer_let_syms, text);
        hooks.push((HookInfo { kind, scope_span, targets, unstub_envs, unstub_globals, restore_mocks, reset_callees }, cb_span));
    }

    let is_restored_by_hook = |target: &MutationTarget, site_span: Span, allow_before_each: bool| -> bool {
        hooks.iter().any(|(h, _)| {
            if !h.scope_span.contains_inclusive(site_span) {
                return false;
            }
            match h.kind {
                HookKind::AfterEach | HookKind::AfterAll => {
                    target_restored_by_signals(target, &h.targets, h.unstub_envs, h.unstub_globals, h.restore_mocks, &h.reset_callees)
                }
                HookKind::BeforeEach => {
                    allow_before_each
                        && target_restored_by_signals(
                            target,
                            &h.targets,
                            h.unstub_envs,
                            h.unstub_globals,
                            h.restore_mocks,
                            &h.reset_callees,
                        )
                }
            }
        })
    };

    for &test_span in &test_spans {
        let try_protections = collect_try_protections(cx, test_span, &imported_syms, &outer_let_syms, text);
        let mut reported_in_test: BTreeSet<MutationTarget> = BTreeSet::new();

        for node in cx.in_span(test_span) {
            let sp = node.kind().span();
            let Some(target) = classify_mutation_node(cx, node.kind(), &imported_syms, &outer_let_syms, text) else {
                continue;
            };

            if let MutationTarget::OuterLet(sym, _) = &target
                && (test_count < 2 || !outer_let_referenced_outside_span(cx, *sym, test_span))
            {
                continue;
            }

            if let Some(tp) = try_protections.iter().find(|tp| tp.finally_span.contains_inclusive(sp)) {
                let mutated_in_try = cx.in_span(tp.protected_span).any(|tn| {
                    classify_mutation_node(cx, tn.kind(), &imported_syms, &outer_let_syms, text).is_some_and(|tt| tt.matches(&target))
                });
                if !mutated_in_try
                    && is_dirty_cleanup_mutation(node.kind())
                    && !is_restored_by_hook(&target, test_span, true)
                    && reported_in_test.insert(target.clone())
                {
                    out.push(cx.finding(
                        &TEST_ORDER_STATE_LEAK,
                        node.id(),
                        format!(
                            "`finally` mutates unrelated shared state `{}` without resetting it, leaking state to subsequent tests",
                            target.display()
                        ),
                    ));
                }
                continue;
            }

            let covered_by_finally = try_protections.iter().any(|tp| {
                tp.protected_span.contains_inclusive(sp)
                    && target_restored_by_signals(
                        &target,
                        &tp.restored,
                        tp.unstub_envs,
                        tp.unstub_globals,
                        tp.restore_mocks,
                        &tp.reset_callees,
                    )
            });
            if covered_by_finally {
                continue;
            }

            let allow_before_each = matches!(target, MutationTarget::OuterLet(_, _));
            if is_restored_by_hook(&target, test_span, allow_before_each) {
                continue;
            }

            if reported_in_test.insert(target.clone()) {
                out.push(cx.finding(
                    &TEST_ORDER_STATE_LEAK,
                    node.id(),
                    format!(
                        "test mutates shared state `{}` without restoring it in `finally` or `afterEach`, leaking state to later tests",
                        target.display()
                    ),
                ));
            }
        }
    }

    for (hook, cb_span) in &hooks {
        if hook.kind != HookKind::AfterEach {
            continue;
        }
        let mut reported_in_hook: BTreeSet<MutationTarget> = BTreeSet::new();
        for node in cx.in_span(*cb_span) {
            let Some(target) = classify_mutation_node(cx, node.kind(), &imported_syms, &outer_let_syms, text) else {
                continue;
            };
            if let MutationTarget::OuterLet(_, _) = &target
                && test_count < 2
            {
                continue;
            }
            if !is_dirty_cleanup_mutation(node.kind()) {
                continue;
            }
            let clearly_dirty = match node.kind() {
                AstKind::AssignmentExpression(a) => match a.right.get_inner_expression() {
                    Expression::BooleanLiteral(b) => b.value,
                    Expression::StringLiteral(s) => s.value.as_str().is_some_and(|v| !v.is_empty()),
                    Expression::NumericLiteral(n) => n.value != 0.0,
                    _ => a.operator != AssignmentOperator::Assign,
                },
                AstKind::UpdateExpression(_) => true,
                AstKind::CallExpression(c) => matches!(
                    c.callee.get_inner_expression(),
                    Expression::StaticMemberExpression(m) if matches!(m.property.name.as_str(), "push" | "unshift" | "add")
                ),
                _ => false,
            };
            if !clearly_dirty {
                continue;
            }
            let reset_in_before_each = hooks.iter().any(|(bh, _)| {
                bh.kind == HookKind::BeforeEach
                    && bh.scope_span.contains_inclusive(hook.scope_span)
                    && bh.targets.iter().any(|t| t.matches(&target))
            });
            if reset_in_before_each {
                continue;
            }
            if reported_in_hook.insert(target.clone()) {
                out.push(cx.finding(
                    &TEST_ORDER_STATE_LEAK,
                    node.id(),
                    format!(
                        "`afterEach` mutates shared state `{}` to a non-reset value without clearing it before the next test",
                        target.display()
                    ),
                ));
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Rule 2: url-dot-segment-route-collapse
// ---------------------------------------------------------------------------

const NUMERIC_NAME_WORDS: &[&str] = &[
    "page",
    "index",
    "idx",
    "count",
    "port",
    "year",
    "month",
    "day",
    "hour",
    "minute",
    "second",
    "num",
    "number",
    "offset",
    "limit",
    "size",
    "len",
    "length",
    "width",
    "height",
    "version",
    "ver",
    "status",
    "code",
    "timestamp",
    "ts",
    "epoch",
    "seq",
    "step",
    "retry",
    "attempt",
    "line",
    "col",
    "column",
    "total",
];

const ENCODE_OR_VALIDATE_HINTS: &[&str] =
    &["encodeuricomponent", "encodeuri", "encode", "escape", "sanitize", "validate", "slugify", "clean", "safesegment"];

const FETCH_SEGMENT_NAME_WORDS: &[&str] = &[
    "segment", "seg", "slug", "subpath", "route", "path", "file", "filename", "filepath", "dir", "folder", "branch", "ref", "tag",
    "section", "tab", "entry", "log", "channel", "topic", "target", "param", "input", "raw", "key",
];

#[derive(Clone, Copy, PartialEq, Eq)]
enum UrlSinkKind {
    NavigationOrUrl,
    Fetch,
}

enum UrlPart<'a> {
    Static(String),
    Dynamic(&'a Expression<'a>),
}

fn flatten_url_expr<'a>(expr: &'a Expression<'a>, out: &mut Vec<UrlPart<'a>>) {
    match expr.get_inner_expression() {
        Expression::StringLiteral(s) => {
            if let Some(v) = s.value.as_str() {
                out.push(UrlPart::Static(v.to_string()));
            }
        }
        Expression::TemplateLiteral(tpl) => {
            for (i, q) in tpl.quasis.iter().enumerate() {
                let s = q.value.cooked.as_ref().and_then(|c| c.as_str()).unwrap_or(q.value.raw.as_str());
                if !s.is_empty() {
                    out.push(UrlPart::Static(s.to_string()));
                }
                if let Some(e) = tpl.expressions.get(i) {
                    out.push(UrlPart::Dynamic(e));
                }
            }
        }
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
            flatten_url_expr(&b.left, out);
            flatten_url_expr(&b.right, out);
        }
        other => out.push(UrlPart::Dynamic(other)),
    }
}

fn safe_string_literal(s: &str) -> bool {
    s != "." && s != ".." && !s.contains('/') && !s.contains('\\')
}

fn type_is_safe_path_segment(cx: &Cx, ty: &TSType, depth: u8) -> bool {
    if depth > 3 {
        return false;
    }
    match ty {
        TSType::TSNumberKeyword(_) | TSType::TSBigIntKeyword(_) | TSType::TSBooleanKeyword(_) => true,
        TSType::TSLiteralType(lit) => match &lit.literal {
            TSLiteral::NumericLiteral(_) | TSLiteral::BigIntLiteral(_) | TSLiteral::BooleanLiteral(_) => true,
            TSLiteral::StringLiteral(s) => s.value.as_str().is_some_and(safe_string_literal),
            TSLiteral::TemplateLiteral(t) => t.expressions.is_empty(),
            _ => false,
        },
        TSType::TSUnionType(u) => !u.types.is_empty() && u.types.iter().all(|t| type_is_safe_path_segment(cx, t, depth + 1)),
        TSType::TSParenthesizedType(p) => type_is_safe_path_segment(cx, &p.type_annotation, depth + 1),
        TSType::TSTypeReference(r) => {
            let TSTypeName::IdentifierReference(id) = &r.type_name else { return false };
            let name = id.name.as_str();
            for node in cx.of_kinds([AstType::TSTypeAliasDeclaration, AstType::TSEnumDeclaration]) {
                match node.kind() {
                    AstKind::TSTypeAliasDeclaration(alias) if alias.id.name == name => {
                        return type_is_safe_path_segment(cx, &alias.type_annotation, depth + 1);
                    }
                    AstKind::TSEnumDeclaration(en) if en.id.name == name => {
                        return en.body.members.iter().all(|m| match &m.initializer {
                            None => true,
                            Some(init) => match init.get_inner_expression() {
                                Expression::NumericLiteral(_) => true,
                                Expression::StringLiteral(s) => s.value.as_str().is_some_and(safe_string_literal),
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

fn is_numeric_name(name: &str) -> bool {
    let ws = super::words(name);
    if ws.is_empty() {
        return false;
    }
    ws.last().is_some_and(|last| NUMERIC_NAME_WORDS.contains(&last.as_str()))
        || (ws.len() == 1 && NUMERIC_NAME_WORDS.contains(&ws[0].as_str()))
}

fn is_safe_segment_expr(cx: &Cx, expr: &Expression, depth: u8) -> bool {
    if depth > 3 {
        return false;
    }
    let inner = expr.get_inner_expression();
    match inner {
        Expression::NumericLiteral(_) | Expression::BigIntLiteral(_) | Expression::BooleanLiteral(_) | Expression::NullLiteral(_) => true,
        Expression::StringLiteral(s) => s.value.as_str().is_some_and(safe_string_literal),
        Expression::ConditionalExpression(c) => {
            is_safe_segment_expr(cx, &c.consequent, depth + 1) && is_safe_segment_expr(cx, &c.alternate, depth + 1)
        }
        Expression::BinaryExpression(b)
            if matches!(
                b.operator,
                BinaryOperator::Subtraction
                    | BinaryOperator::Multiplication
                    | BinaryOperator::Division
                    | BinaryOperator::Remainder
                    | BinaryOperator::Exponential
                    | BinaryOperator::BitwiseOR
                    | BinaryOperator::BitwiseAnd
                    | BinaryOperator::BitwiseXOR
                    | BinaryOperator::ShiftLeft
                    | BinaryOperator::ShiftRight
                    | BinaryOperator::ShiftRightZeroFill
            ) =>
        {
            true
        }
        Expression::UnaryExpression(u)
            if matches!(
                u.operator,
                UnaryOperator::UnaryPlus | UnaryOperator::UnaryNegation | UnaryOperator::BitwiseNot | UnaryOperator::Typeof
            ) =>
        {
            true
        }
        Expression::CallExpression(call) => {
            let chain = super::callee_chain(&call.callee);
            if chain.iter().any(|part| {
                let l = part.to_ascii_lowercase();
                ENCODE_OR_VALIDATE_HINTS.iter().any(|h| l.contains(h))
            }) {
                return true;
            }
            if matches!(chain.as_slice(), ["Number" | "parseInt" | "parseFloat" | "BigInt"] | ["Math", _] | ["Date", "now"]) {
                return true;
            }
            if chain.as_slice() == ["String"]
                && let Some(arg) = call.arguments.first().and_then(Argument::as_expression)
            {
                return is_safe_segment_expr(cx, arg, depth + 1);
            }
            if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() {
                let prop = m.property.name.as_str();
                if matches!(prop, "replace" | "replaceAll") {
                    return true;
                }
                if matches!(prop, "toString" | "trim" | "toLowerCase" | "toUpperCase") && is_safe_segment_expr(cx, &m.object, depth + 1) {
                    return true;
                }
            }
            false
        }
        Expression::StaticMemberExpression(m) => {
            let prop = m.property.name.as_str();
            if matches!(prop, "length" | "size" | "pathname") || is_numeric_name(prop) {
                return true;
            }
            if let Expression::Identifier(obj_id) = m.object.get_inner_expression()
                && obj_id.name.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                && cx
                    .of_kind(AstType::TSEnumDeclaration)
                    .any(|n| matches!(n.kind(), AstKind::TSEnumDeclaration(e) if e.id.name == obj_id.name))
            {
                return true;
            }
            false
        }
        Expression::ComputedMemberExpression(m) => {
            if let Some(sym) = symbol_of(cx, &m.object)
                && let Some(init) = local_initializer(cx, sym)
            {
                return match init.get_inner_expression() {
                    Expression::ArrayExpression(arr) => {
                        !arr.elements.is_empty()
                            && arr.elements.iter().all(|el| el.as_expression().is_some_and(|e| is_safe_segment_expr(cx, e, depth + 1)))
                    }
                    Expression::ObjectExpression(obj) => {
                        !obj.properties.is_empty()
                            && obj.properties.iter().all(|p| match p {
                                oxc_ast::ast::ObjectPropertyKind::ObjectProperty(prop) => is_safe_segment_expr(cx, &prop.value, depth + 1),
                                oxc_ast::ast::ObjectPropertyKind::SpreadProperty(_)
                                | oxc_ast::ast::ObjectPropertyKind::MethodProperty(_) => false,
                            })
                    }
                    _ => false,
                };
            }
            false
        }
        Expression::Identifier(id) => {
            if is_numeric_name(&id.name) {
                return true;
            }
            let Some(sym) = symbol_of(cx, inner) else { return false };
            if let Some(ty) = symbol_type_annotation(cx, sym)
                && type_is_safe_path_segment(cx, ty, 0)
            {
                return true;
            }
            let decl = cx.semantic.scoping().symbol_declaration(sym);
            let parent_id = cx.semantic.nodes().parent_id(decl);
            let is_const = matches!(
                cx.semantic.nodes().kind(parent_id),
                AstKind::VariableDeclaration(vd) if vd.kind == VariableDeclarationKind::Const
            );
            if is_const && local_initializer(cx, sym).is_some_and(|init| is_safe_segment_expr(cx, init, depth + 1)) {
                return true;
            }
            if let AstKind::ForOfStatement(for_of) = cx.semantic.nodes().parent_kind(parent_id)
                && let Expression::ArrayExpression(arr) = for_of.right.get_inner_expression()
                && !arr.elements.is_empty()
                && arr.elements.iter().all(|el| el.as_expression().is_some_and(|e| is_safe_segment_expr(cx, e, depth + 1)))
            {
                return true;
            }
            false
        }
        _ => false,
    }
}

fn segment_ident_name<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => Some(id.name.as_str()),
        Expression::StaticMemberExpression(m) => Some(m.property.name.as_str()),
        _ => None,
    }
}

fn fn_guards_dot_segment(cx: &Cx, site_node: NodeId, seg_expr: &Expression, extra_fn: Option<NodeId>) -> bool {
    let seg_name = segment_ident_name(seg_expr);
    let seg_raw = seg_expr.span().source_text(cx.text()).trim();
    let site_start = cx.semantic.nodes().kind(site_node).span().start;

    let check_scope = |fn_node: NodeId, cutoff: Option<u32>| -> bool {
        let fn_span = cx.semantic.nodes().kind(fn_node).span();
        cx.in_span(fn_span).any(|n| {
            let sp = n.kind().span();
            if cutoff.is_some_and(|c| sp.end > c) {
                return false;
            }
            match n.kind() {
                AstKind::StringLiteral(s) => matches!(s.value.as_str(), Some(".." | "." | "../" | "/.." | "/../")),
                AstKind::CallExpression(call) => {
                    let has_seg_arg = call.arguments.iter().filter_map(Argument::as_expression).any(|a| {
                        let raw = a.span().source_text(cx.text()).trim();
                        raw == seg_raw || seg_name.is_some_and(|name| contains_ident_token(raw, name))
                    });
                    if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() {
                        let prop = m.property.name.as_str();
                        let recv_raw = m.object.span().source_text(cx.text()).trim();
                        let recv_matches = recv_raw == seg_raw || seg_name.is_some_and(|name| contains_ident_token(recv_raw, name));
                        if prop == "test" && has_seg_arg {
                            return true;
                        }
                        if matches!(prop, "match" | "startsWith" | "endsWith") && recv_matches {
                            return true;
                        }
                        if matches!(prop, "has" | "includes") && has_seg_arg {
                            return true;
                        }
                    }
                    has_seg_arg
                        && super::callee_name(&call.callee).is_some_and(|name| {
                            let l = name.to_ascii_lowercase();
                            ENCODE_OR_VALIDATE_HINTS.iter().any(|h| l.contains(h)) || l.starts_with("assert") || l.starts_with("check")
                        })
                }
                AstKind::SwitchStatement(sw) => {
                    let disc = sw.discriminant.span().source_text(cx.text()).trim();
                    disc == seg_raw || seg_name.is_some_and(|name| disc == name)
                }
                _ => false,
            }
        })
    };

    if let Some(fn_node) = cx.enclosing_function(site_node)
        && check_scope(fn_node, Some(site_start))
    {
        return true;
    }
    if let Some(helper_fn) = extra_fn
        && check_scope(helper_fn, None)
    {
        return true;
    }
    false
}

fn is_fetch_segment_name(expr: &Expression) -> bool {
    let Some(name) = segment_ident_name(expr) else { return false };
    super::words(name).iter().any(|w| FETCH_SEGMENT_NAME_WORDS.contains(&w.as_str()))
}

fn resolve_url_source<'a>(cx: &Cx<'_, 'a>, expr: &'a Expression<'a>, depth: u8) -> Option<(&'a Expression<'a>, Option<NodeId>)> {
    if depth > 3 {
        return None;
    }
    let inner = expr.get_inner_expression();
    match inner {
        Expression::TemplateLiteral(tpl) if !tpl.expressions.is_empty() => Some((inner, None)),
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => Some((inner, None)),
        Expression::Identifier(_) => {
            let sym = symbol_of(cx, inner)?;
            let init = local_initializer(cx, sym)?;
            resolve_url_source(cx, init, depth + 1)
        }
        Expression::CallExpression(call) => {
            let sym = symbol_of(cx, &call.callee)?;
            let decl = cx.semantic.scoping().symbol_declaration(sym);
            let fn_node = match cx.semantic.nodes().kind(decl) {
                AstKind::Function(_) => decl,
                AstKind::VariableDeclarator(d) => match d.init.as_ref().map(Expression::get_inner_expression) {
                    Some(Expression::ArrowFunctionExpression(a)) => cx.node_at(a.span)?,
                    Some(Expression::FunctionExpression(f)) => cx.node_at(f.span)?,
                    _ => return None,
                },
                _ => return None,
            };
            let fn_kind = cx.semantic.nodes().kind(fn_node);
            if let AstKind::ArrowFunctionExpression(a) = fn_kind
                && let Some(ret_expr) = a.body.as_expression()
            {
                return resolve_url_source(cx, ret_expr, depth + 1).map(|(e, _)| (e, Some(fn_node)));
            }
            let stmts = super::function_statements(&fn_kind)?;
            for stmt in stmts {
                if let Statement::ReturnStatement(ret) = stmt
                    && let Some(arg) = &ret.argument
                    && let Some((e, _)) = resolve_url_source(cx, arg, depth + 1)
                {
                    return Some((e, Some(fn_node)));
                }
            }
            None
        }
        _ => None,
    }
}

fn find_vulnerable_url_segment<'a>(
    cx: &Cx<'_, 'a>,
    site_node: NodeId,
    url_expr: &'a Expression<'a>,
    sink_kind: UrlSinkKind,
    helper_fn: Option<NodeId>,
) -> Option<String> {
    let mut parts = Vec::new();
    flatten_url_expr(url_expr, &mut parts);

    let mut prefix = String::new();
    let mut seen_query_or_hash = false;

    for (idx, part) in parts.iter().enumerate() {
        match part {
            UrlPart::Static(s) => {
                if s.contains('?') || s.contains('#') {
                    seen_query_or_hash = true;
                }
                prefix.push_str(s);
            }
            UrlPart::Dynamic(expr) => {
                if seen_query_or_hash {
                    prefix.push('X');
                    continue;
                }
                let immediately_after_slash = prefix.ends_with('/') && !prefix.ends_with("://") && prefix != "//";
                let next_static = match parts.get(idx + 1) {
                    Some(UrlPart::Static(s)) => s.as_str(),
                    Some(UrlPart::Dynamic(_)) => "",
                    None => "",
                };
                let full_segment_end =
                    next_static.is_empty() || next_static.starts_with('/') || next_static.starts_with('?') || next_static.starts_with('#');
                let has_trailing_path_segment = next_static.starts_with('/');

                prefix.push('X');

                if !immediately_after_slash || !full_segment_end {
                    continue;
                }
                if is_safe_segment_expr(cx, expr, 0) || fn_guards_dot_segment(cx, site_node, expr, helper_fn) {
                    continue;
                }
                if sink_kind == UrlSinkKind::Fetch && !has_trailing_path_segment && !is_fetch_segment_name(expr) {
                    continue;
                }
                return Some(expr.span().source_text(cx.text()).trim().to_string());
            }
        }
    }
    None
}

fn is_router_receiver(expr: &Expression) -> bool {
    let chain = super::callee_chain(expr);
    chain.iter().any(|part| {
        let l = part.to_ascii_lowercase();
        l.contains("router") || l.contains("navigator") || l == "nav" || l == "history"
    })
}

fn check_url_dot_segment_route_collapse(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }

    for node in cx.of_kinds([AstType::CallExpression, AstType::NewExpression, AstType::AssignmentExpression]) {
        let (sink_label, sink_kind, url_arg): (&str, UrlSinkKind, &Expression) = match node.kind() {
            AstKind::CallExpression(call) => {
                let chain = super::callee_chain(&call.callee);
                match chain.as_slice() {
                    ["history", "pushState" | "replaceState"] | ["window" | "globalThis", "history", "pushState" | "replaceState"] => {
                        let Some(arg) = call.arguments.get(2).and_then(Argument::as_expression) else { continue };
                        let method = *chain.last().unwrap_or(&"pushState");
                        (method, UrlSinkKind::NavigationOrUrl, arg)
                    }
                    ["location", "assign" | "replace"] | ["window" | "document" | "globalThis", "location", "assign" | "replace"] => {
                        let Some(arg) = call.arguments.first().and_then(Argument::as_expression) else { continue };
                        let method = *chain.last().unwrap_or(&"assign");
                        (method, UrlSinkKind::NavigationOrUrl, arg)
                    }
                    ["navigate"] => {
                        let Some(arg) = call.arguments.first().and_then(Argument::as_expression) else { continue };
                        ("navigate", UrlSinkKind::NavigationOrUrl, arg)
                    }
                    ["fetch"] | ["window" | "globalThis", "fetch"] => {
                        let Some(arg) = call.arguments.first().and_then(Argument::as_expression) else { continue };
                        ("fetch", UrlSinkKind::Fetch, arg)
                    }
                    _ => {
                        let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { continue };
                        let prop = m.property.name.as_str();
                        if prop == "navigate" || (matches!(prop, "push" | "replace") && is_router_receiver(&m.object)) {
                            let Some(arg) = call.arguments.first().and_then(Argument::as_expression) else { continue };
                            (prop, UrlSinkKind::NavigationOrUrl, arg)
                        } else {
                            continue;
                        }
                    }
                }
            }
            AstKind::NewExpression(new_expr) => {
                let chain = super::callee_chain(&new_expr.callee);
                if matches!(chain.as_slice(), ["URL"] | ["window" | "globalThis", "URL"]) {
                    let Some(arg) = new_expr.arguments.first().and_then(Argument::as_expression) else { continue };
                    ("new URL", UrlSinkKind::NavigationOrUrl, arg)
                } else {
                    continue;
                }
            }
            AstKind::AssignmentExpression(assign) => {
                let AssignmentTarget::StaticMemberExpression(m) = &assign.left else { continue };
                if !matches!(m.property.name.as_str(), "href" | "pathname") {
                    continue;
                }
                let chain = super::callee_chain(&m.object);
                if matches!(chain.as_slice(), ["location"] | ["window" | "document" | "globalThis", "location"]) {
                    ("location.href", UrlSinkKind::NavigationOrUrl, &assign.right)
                } else {
                    continue;
                }
            }
            _ => continue,
        };

        let Some((resolved_url, helper_fn)) = resolve_url_source(cx, url_arg, 0) else { continue };
        if let Some(seg_raw) = find_vulnerable_url_segment(cx, node.id(), resolved_url, sink_kind, helper_fn) {
            out.push(cx.finding(
                &URL_DOT_SEGMENT_ROUTE_COLLAPSE,
                node.id(),
                format!(
                    "`{sink_label}` interpolates unencoded dynamic path segment `{seg_raw}` directly after `/`; a `..` or `.` value triggers WHATWG URL dot-segment normalization and collapses the route"
                ),
            ));
        }
    }
}

// ---------------------------------------------------------------------------
// Rule 3: dual-package-instanceof
// ---------------------------------------------------------------------------

const NODE_BUILTINS: &[&str] = &[
    "assert",
    "async_hooks",
    "buffer",
    "child_process",
    "cluster",
    "console",
    "constants",
    "crypto",
    "dgram",
    "diagnostics_channel",
    "dns",
    "domain",
    "events",
    "fs",
    "http",
    "http2",
    "https",
    "inspector",
    "module",
    "net",
    "os",
    "path",
    "perf_hooks",
    "process",
    "punycode",
    "querystring",
    "readline",
    "repl",
    "sqlite",
    "stream",
    "string_decoder",
    "sys",
    "test",
    "timers",
    "tls",
    "trace_events",
    "tty",
    "url",
    "util",
    "v8",
    "vm",
    "wasi",
    "worker_threads",
    "zlib",
];

fn is_third_party_package(source: &str) -> bool {
    if source.is_empty()
        || source.starts_with('.')
        || source.starts_with('/')
        || source.starts_with("@/")
        || source.starts_with("~/")
        || source.starts_with('#')
        || source.starts_with('$')
        || source.starts_with("virtual:")
        || source.starts_with("node:")
        || source.starts_with("bun:")
        || source.starts_with("cloudflare:")
        || source.starts_with("deno:")
        || source == "bun"
    {
        return false;
    }
    let root = source.split('/').next().unwrap_or("");
    !NODE_BUILTINS.contains(&root)
}

#[derive(Clone)]
enum ImportedPkgBinding {
    Named { package: String, export_name: String },
    Namespace { package: String },
}

fn is_bare_instanceof(expr: &Expression) -> bool {
    match expr.get_inner_expression() {
        Expression::BinaryExpression(b) => b.operator == BinaryOperator::Instanceof,
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => is_bare_instanceof(&u.argument),
        _ => false,
    }
}

fn has_inline_fallback_guard(cx: &Cx, bin_node: NodeId) -> bool {
    let mut cur_id = bin_node;
    let mut negated = false;

    for (anc_id, anc_kind) in cx.ancestors(bin_node) {
        match anc_kind {
            AstKind::ParenthesizedExpression(_) => {
                cur_id = anc_id;
            }
            AstKind::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
                negated = !negated;
                cur_id = anc_id;
            }
            AstKind::LogicalExpression(l) => {
                let cur_span = cx.semantic.nodes().kind(cur_id).span();
                let sibling = if l.left.span().contains_inclusive(cur_span) { &l.right } else { &l.left };
                let is_fallback_op = (!negated && l.operator == LogicalOperator::Or) || (negated && l.operator == LogicalOperator::And);
                if is_fallback_op && !is_bare_instanceof(sibling) {
                    return true;
                }
                cur_id = anc_id;
            }
            AstKind::IfStatement(_)
            | AstKind::ConditionalExpression(_)
            | AstKind::ReturnStatement(_)
            | AstKind::VariableDeclarator(_)
            | AstKind::ExpressionStatement(_) => break,
            _ => break,
        }
    }
    false
}

fn has_sequential_type_guard_fallback(cx: &Cx, bin_node: NodeId, subject_text: &str) -> bool {
    let Some((if_id, AstKind::IfStatement(ifs))) = cx.ancestors(bin_node).find(|(_, k)| matches!(k, AstKind::IfStatement(_))) else {
        return false;
    };
    if !ifs.test.span().contains_inclusive(cx.semantic.nodes().kind(bin_node).span()) {
        return false;
    }
    let returns_true = match &ifs.consequent {
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(|a| is_bool_literal(a, true)),
        Statement::BlockStatement(b) => {
            b.body.len() == 1
                && matches!(&b.body[0], Statement::ReturnStatement(r) if r.argument.as_ref().is_some_and(|a| is_bool_literal(a, true)))
        }
        _ => false,
    };
    if !returns_true {
        return false;
    }
    let Some(siblings) = cx.sibling_statements(if_id) else { return false };
    let Some(pos) = siblings.iter().position(|s| s.span() == ifs.span) else { return false };
    let Some(next_stmt) = siblings.get(pos + 1) else { return false };
    let next_text = next_stmt.span().source_text(cx.text());
    contains_ident_token(next_text, subject_text)
        && (next_text.contains("typeof") || next_text.contains(" in ") || next_text.contains(".name") || next_text.contains("Symbol"))
}

fn check_dual_package_instanceof(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }

    let mut third_party_bindings: BTreeMap<SymbolId, ImportedPkgBinding> = BTreeMap::new();

    for stmt in &cx.semantic.nodes().program().body {
        match stmt {
            Statement::ImportDeclaration(imp) => {
                if imp.import_kind == ImportOrExportKind::Type {
                    continue;
                }
                let src = imp.source.value.as_str().unwrap_or_default();
                if !is_third_party_package(src) {
                    continue;
                }
                for spec in imp.specifiers.iter().flatten() {
                    match spec {
                        ImportDeclarationSpecifier::ImportSpecifier(s) if s.import_kind != ImportOrExportKind::Type => {
                            if let Some(sym) = s.local.symbol_id.get() {
                                third_party_bindings.insert(
                                    sym,
                                    ImportedPkgBinding::Named { package: src.to_string(), export_name: s.imported.name().to_string() },
                                );
                            }
                        }
                        ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                            if let Some(sym) = s.local.symbol_id.get() {
                                third_party_bindings.insert(
                                    sym,
                                    ImportedPkgBinding::Named { package: src.to_string(), export_name: s.local.name.to_string() },
                                );
                            }
                        }
                        ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => {
                            if let Some(sym) = s.local.symbol_id.get() {
                                third_party_bindings.insert(sym, ImportedPkgBinding::Namespace { package: src.to_string() });
                            }
                        }
                        _ => {}
                    }
                }
            }
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    let Some(Expression::CallExpression(call)) = d.init.as_ref().map(Expression::get_inner_expression) else {
                        continue;
                    };
                    if super::callee_name(&call.callee) != Some("require") {
                        continue;
                    }
                    let Some(Expression::StringLiteral(s)) =
                        call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression)
                    else {
                        continue;
                    };
                    let Some(src) = s.value.as_str() else { continue };
                    if !is_third_party_package(src) {
                        continue;
                    }
                    match &d.id {
                        BindingPattern::BindingIdentifier(id) => {
                            if let Some(sym) = id.symbol_id.get() {
                                third_party_bindings.insert(sym, ImportedPkgBinding::Namespace { package: src.to_string() });
                            }
                        }
                        BindingPattern::ObjectPattern(obj) => {
                            for prop in &obj.properties {
                                let Some(export_name) = super::key_name(&prop.key) else { continue };
                                let Some(bind_id) = prop.value.get_binding_identifier() else { continue };
                                if let Some(sym) = bind_id.symbol_id.get() {
                                    third_party_bindings.insert(
                                        sym,
                                        ImportedPkgBinding::Named { package: src.to_string(), export_name: export_name.to_string() },
                                    );
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    if third_party_bindings.is_empty() {
        return;
    }

    for node in cx.of_kind(AstType::BinaryExpression) {
        let AstKind::BinaryExpression(bin) = node.kind() else { continue };
        if bin.operator != BinaryOperator::Instanceof {
            continue;
        }
        let match_info: Option<(String, String)> = match bin.right.get_inner_expression() {
            Expression::Identifier(_) => symbol_of(cx, &bin.right).and_then(|sym| match third_party_bindings.get(&sym) {
                Some(ImportedPkgBinding::Named { package, export_name }) => Some((export_name.clone(), package.clone())),
                Some(ImportedPkgBinding::Namespace { package }) => {
                    Some((bin.right.span().source_text(cx.text()).trim().to_string(), package.clone()))
                }
                None => None,
            }),
            Expression::StaticMemberExpression(m) => {
                let prop = m.property.name.as_str();
                prop.chars().next().is_some_and(|c| c.is_ascii_uppercase()).then(|| symbol_of(cx, &m.object)).flatten().and_then(|sym| {
                    match third_party_bindings.get(&sym) {
                        Some(ImportedPkgBinding::Namespace { package } | ImportedPkgBinding::Named { package, .. }) => {
                            Some((prop.to_string(), package.clone()))
                        }
                        None => None,
                    }
                })
            }
            _ => None,
        };

        let Some((class_name, pkg_name)) = match_info else { continue };
        if has_inline_fallback_guard(cx, node.id()) {
            continue;
        }
        let subject_text = bin.left.span().source_text(cx.text()).trim();
        if has_sequential_type_guard_fallback(cx, node.id(), subject_text) {
            continue;
        }

        out.push(cx.finding(
            &DUAL_PACKAGE_INSTANCEOF,
            node.id(),
            format!(
                "`instanceof {class_name}` from third-party package `{pkg_name}` returns `false` across duplicate copies or dual ESM/CJS builds without a brand or structural fallback"
            ),
        ));
    }
}
