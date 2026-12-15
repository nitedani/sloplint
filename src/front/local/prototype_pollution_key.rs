//! A loop that copies every key of one object into a parameter's object: a `__proto__` key in
//! parsed input writes to `Object.prototype` and changes every object in the process.

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, AssignmentTarget, BindingPattern, Expression, ForStatementLeft};
use oxc_semantic::SymbolId;
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "prototype-pollution-key",
    summary: "`for (const k in src) target[k] = …` or `for (const [k] of Object.entries(src))` writing into a parameter's object with no `__proto__`/`constructor` check: a `__proto__` key in the input changes `Object.prototype`",
    help: "skip `__proto__`, `constructor` and `prototype` keys, check `Object.hasOwn(target, k)`, or copy into a `Map` or `Object.create(null)`",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

/// Keys a loop that checks them compares with.
const KEYS: &[&str] = &["__proto__", "constructor", "prototype"];

pub(crate) fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let scoping = cx.semantic.scoping();
    let symbol_of = |e: &Expression| match e.get_inner_expression() {
        Expression::Identifier(id) => id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()),
        _ => None,
    };
    for node in cx.nodes() {
        let AstKind::AssignmentExpression(a) = node.kind() else { continue };
        let AssignmentTarget::ComputedMemberExpression(m) = &a.left else { continue };
        if is_primitive_literal(&a.right) {
            continue;
        }
        let (Some(key), Some(target)) = (symbol_of(&m.expression), root(&m.object).and_then(&symbol_of)) else { continue };
        let Some((loop_span, source)) = key_loop(cx, key).or_else(|| foreach_key_loop(cx, key)) else { continue };
        let target_is_exposed = super::is_parameter(cx, target) || is_returned_plain_object(cx, target);
        if !target_is_exposed || symbol_of(source) == Some(target) || is_literal_object(cx, source) {
            continue;
        }
        if guarded(cx, loop_span, node.id(), key) {
            continue;
        }
        let name = m.expression.span().source_text(cx.text());
        let message = format!("`{name}` comes from another object's keys unchecked; a `__proto__` key writes to `Object.prototype`");
        out.push(cx.finding(&RULE, node.id(), message));
    }
}

/// The object a member chain starts from: `target` in `target[a][b]`.
fn root<'b, 'a>(e: &'b Expression<'a>) -> Option<&'b Expression<'a>> {
    match e.get_inner_expression() {
        Expression::ComputedMemberExpression(m) => root(&m.object),
        Expression::StaticMemberExpression(m) => root(&m.object),
        e @ Expression::Identifier(_) => Some(e),
        _ => None,
    }
}

/// The loop that declares `key` as each key of an object, and that object: `src` in
/// `for (const k in src)`, `for (const k of Object.keys(src))`, `for (const [k, v] of Object.entries(src))`.
fn key_loop<'a>(cx: &Cx<'_, 'a>, key: SymbolId) -> Option<(oxc_span::Span, &'a Expression<'a>)> {
    let declaration = cx.semantic.scoping().symbol_declaration(key);
    let (_, kind) = cx.ancestors(declaration).find(|(_, k)| matches!(k, AstKind::ForInStatement(_) | AstKind::ForOfStatement(_)))?;
    let declared = |left: &ForStatementLeft<'a>, entries: bool| {
        let ForStatementLeft::VariableDeclaration(v) = left else { return false };
        let Some(d) = v.declarations.first() else { return false };
        let binding = match &d.id {
            BindingPattern::ArrayPattern(p) if entries => {
                p.elements.first().and_then(|e| e.as_binding_pattern()).and_then(|e| e.get_binding_identifier())
            }
            pattern if !entries => pattern.get_binding_identifier(),
            _ => None,
        };
        binding.and_then(|b| b.symbol_id.get()) == Some(key)
    };
    match kind {
        AstKind::ForInStatement(f) if declared(&f.left, false) => Some((f.span, &f.right)),
        AstKind::ForOfStatement(f) => {
            let Expression::CallExpression(call) = f.right.get_inner_expression() else { return None };
            let chain = super::callee_chain(&call.callee);
            let entries = match chain.as_slice() {
                ["Object", "keys"] => false,
                ["Object", "entries"] => true,
                _ => return None,
            };
            let source = call.arguments.first().and_then(Argument::as_expression)?;
            declared(&f.left, entries).then_some((f.span, source))
        }
        _ => None,
    }
}

/// Also handles `src.forEach((value, key) => { target[key] = value })` (Headers/URLSearchParams/Map),
/// `Object.entries(src).forEach(([key, value]) => { target[key] = value })`,
/// `Object.keys(src).forEach((key) => { target[key] = src[key] })`,
/// and named local callbacks passed directly (`const writeHeader = (value, key) => ...; src.forEach(writeHeader)`).
fn foreach_key_loop<'a>(cx: &Cx<'_, 'a>, key: SymbolId) -> Option<(oxc_span::Span, &'a Expression<'a>)> {
    let declaration = cx.semantic.scoping().symbol_declaration(key);
    let mut ancestors = cx.ancestors(declaration);
    let (cb_id, cb_kind) = ancestors.find(|(_, k)| matches!(k, AstKind::ArrowFunctionExpression(_) | AstKind::Function(_)))?;
    let (cb_span, params) = match cb_kind {
        AstKind::ArrowFunctionExpression(a) => (a.span, &a.params),
        AstKind::Function(f) => (f.span, &f.params),
        _ => return None,
    };
    if let Some((_, AstKind::CallExpression(call))) = ancestors.find(|(_, k)| matches!(k, AstKind::CallExpression(_)))
        && let Some((loop_span, source)) = match_foreach_call(cx, call, cb_span, params, key)
    {
        return Some((loop_span, source));
    }
    let cb_sym = local_callback_symbol(cx, cb_id)?;
    let scoping = cx.semantic.scoping();
    if scoping.symbol_is_mutated(cb_sym) {
        return None;
    }
    for reference in scoping.get_resolved_references(cb_sym) {
        let ref_span = cx.semantic.nodes().kind(reference.node_id()).span();
        if let (_, AstKind::CallExpression(call)) = cx.parent(reference.node_id())
            && let Some((_, source)) = match_foreach_call(cx, call, ref_span, params, key)
        {
            return Some((cb_span, source));
        }
    }
    None
}

fn local_callback_symbol(cx: &Cx, cb_id: oxc_semantic::NodeId) -> Option<SymbolId> {
    match cx.semantic.nodes().kind(cb_id) {
        AstKind::Function(f) => {
            if let Some(sym) = f.id.as_ref().and_then(|id| id.symbol_id.get()) {
                return Some(sym);
            }
        }
        AstKind::ArrowFunctionExpression(_) => {}
        _ => return None,
    }
    let mut cur = cb_id;
    loop {
        let (pid, pkind) = cx.parent(cur);
        if pid == cur {
            return None;
        }
        match pkind {
            AstKind::ParenthesizedExpression(_) | AstKind::TSAsExpression(_) | AstKind::TSSatisfiesExpression(_) => cur = pid,
            AstKind::VariableDeclarator(vd) => return vd.id.get_binding_identifier()?.symbol_id.get(),
            _ => return None,
        }
    }
}

fn match_foreach_call<'a>(
    cx: &Cx<'_, 'a>,
    call: &'a oxc_ast::ast::CallExpression<'a>,
    arg_span: oxc_span::Span,
    params: &'a oxc_ast::ast::FormalParameters<'a>,
    key: SymbolId,
) -> Option<(oxc_span::Span, &'a Expression<'a>)> {
    let Expression::StaticMemberExpression(member) = call.callee.get_inner_expression() else { return None };
    if member.property.name.as_str() != "forEach" {
        return None;
    }
    let first_arg = call.arguments.first().and_then(Argument::as_expression)?;
    if first_arg.get_inner_expression().span() != arg_span && first_arg.span() != arg_span {
        return None;
    }
    if let Expression::CallExpression(inner) = member.object.get_inner_expression() {
        let chain = super::callee_chain(&inner.callee);
        let source = inner.arguments.first().and_then(Argument::as_expression)?;
        match chain.as_slice() {
            ["Object", "keys"] => {
                let p0 = params.items.first()?.pattern.get_binding_identifier()?;
                return (p0.symbol_id.get() == Some(key)).then_some((call.span, source));
            }
            ["Object", "entries"] => {
                let BindingPattern::ArrayPattern(arr) = &params.items.first()?.pattern else { return None };
                let p0 = arr.elements.first()?.as_binding_pattern()?.get_binding_identifier()?;
                return (p0.symbol_id.get() == Some(key)).then_some((call.span, source));
            }
            _ => {}
        }
    }
    // `headers.forEach((value, key) => ...)`, `searchParams.forEach((value, key) => ...)`, `map.forEach((value, key) => ...)`
    let second = params.items.get(1)?.pattern.get_binding_identifier()?;
    if second.symbol_id.get() != Some(key) {
        return None;
    }
    let obj_text = member.object.span().source_text(cx.text()).to_ascii_lowercase();
    let looks_keyed = ["header", "searchparam", "params", "query", "formdata", "map", "entries"].iter().any(|h| obj_text.contains(h));
    looks_keyed.then_some((call.span, &member.object))
}

/// A local plain `{}` object (not `Object.create(null)`) that is returned directly from its function.
fn is_returned_plain_object(cx: &Cx, target: SymbolId) -> bool {
    let scoping = cx.semantic.scoping();
    let decl = scoping.symbol_declaration(target);
    let AstKind::VariableDeclarator(d) = cx.semantic.nodes().kind(decl) else { return false };
    if !matches!(d.init.as_ref().map(Expression::get_inner_expression), Some(Expression::ObjectExpression(_))) {
        return false;
    }
    scoping.get_resolved_references(target).any(|r| {
        cx.ancestors(r.node_id()).take(3).any(|(_, k)| match k {
            AstKind::ReturnStatement(ret) => ret.argument.as_ref().is_some_and(|arg| {
                matches!(
                    arg.get_inner_expression(),
                    Expression::Identifier(id) if id.reference_id.get().and_then(|rid| scoping.get_reference(rid).symbol_id()) == Some(target)
                )
            }),
            _ => false,
        })
    })
}

/// A name bound to an object literal the file writes: its keys are known.
fn is_literal_object(cx: &Cx, source: &Expression) -> bool {
    let Expression::Identifier(id) = source.get_inner_expression() else { return false };
    let scoping = cx.semantic.scoping();
    let Some(symbol) = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { return false };
    matches!(
        cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)),
        AstKind::VariableDeclarator(d) if matches!(d.init.as_ref().map(Expression::get_inner_expression), Some(Expression::ObjectExpression(_)))
    )
}

/// Assigning a primitive literal (`true`, `false`, number, string, `undefined`) to `obj['__proto__']`
/// is a strict no-op per ES6 `Object.prototype.__proto__` setter (only objects/null alter `[[Prototype]]`).
fn is_primitive_literal(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::BooleanLiteral(_) | Expression::NumericLiteral(_) | Expression::StringLiteral(_) | Expression::BigIntLiteral(_) => true,
        Expression::Identifier(id) if id.name == "undefined" => true,
        Expression::UnaryExpression(u)
            if matches!(u.operator, oxc_ast::ast::UnaryOperator::UnaryNegation | oxc_ast::ast::UnaryOperator::LogicalNot) =>
        {
            is_primitive_literal(&u.argument)
        }
        _ => false,
    }
}

/// Whether `test` is an allow-list membership check (`ALLOW.includes(key)` or `ALLOW.has(key)`).
fn is_allowlist_check(cx: &Cx, test: &Expression<'_>, key: SymbolId) -> bool {
    let Expression::CallExpression(call) = test.get_inner_expression() else { return false };
    let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return false };
    if !matches!(m.property.name.as_str(), "includes" | "has") {
        return false;
    }
    let Some(Expression::Identifier(id)) = call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression)
    else {
        return false;
    };
    id.reference_id.get().and_then(|r| cx.semantic.scoping().get_reference(r).symbol_id()) == Some(key)
}

/// A loop that names `__proto__`, `constructor` or `prototype`, calls `hasOwn`/`hasOwnProperty`,
/// calls a `*safe*` key check, or guards the write behind a positive allow-list check
/// (`if (ALLOWED.includes(key)) { target[key] = ... }` or `if (!ALLOWED.includes(key)) ... else { target[key] = ... }`).
fn guarded(cx: &Cx, span: oxc_span::Span, assign_node: oxc_semantic::NodeId, key: SymbolId) -> bool {
    let assign_span = cx.semantic.nodes().kind(assign_node).span();
    let allowlisted = cx.ancestors(assign_node).any(|(_, k)| {
        let AstKind::IfStatement(ifs) = k else { return false };
        if !span.contains_inclusive(ifs.span) {
            return false;
        }
        match ifs.test.get_inner_expression() {
            Expression::UnaryExpression(u) if u.operator == oxc_ast::ast::UnaryOperator::LogicalNot => {
                is_allowlist_check(cx, &u.argument, key)
                    && ifs.alternate.as_ref().is_some_and(|alt| alt.span().contains_inclusive(assign_span))
            }
            test => is_allowlist_check(cx, test, key) && ifs.consequent.span().contains_inclusive(assign_span),
        }
    });
    if allowlisted {
        return true;
    }
    cx.nodes().filter(|n| span.contains_inclusive(n.kind().span())).any(|n| match n.kind() {
        AstKind::StringLiteral(s) => s.value.as_str().is_some_and(|v| KEYS.contains(&v)),
        AstKind::CallExpression(call) => super::callee_chain(&call.callee).iter().any(|name| {
            let name = name.to_ascii_lowercase();
            name.starts_with("hasown") || name.contains("safe")
        }),
        _ => false,
    })
}
