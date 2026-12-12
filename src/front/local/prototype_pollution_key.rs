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

fn check(cx: &Cx, out: &mut Vec<Finding>) {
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
        let (Some(key), Some(target)) = (symbol_of(&m.expression), root(&m.object).and_then(&symbol_of)) else { continue };
        let Some((loop_span, source)) = key_loop(cx, key) else { continue };
        if !super::is_parameter(cx, target) || symbol_of(source) == Some(target) || is_literal_object(cx, source) {
            continue;
        }
        if guarded(cx, loop_span) {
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

/// A loop that names `__proto__`, `constructor` or `prototype`, calls `hasOwn`/`hasOwnProperty`,
/// or calls a `*safe*` key check.
fn guarded(cx: &Cx, span: oxc_span::Span) -> bool {
    cx.nodes().filter(|n| span.contains_inclusive(n.kind().span())).any(|n| match n.kind() {
        AstKind::StringLiteral(s) => s.value.as_str().is_some_and(|v| KEYS.contains(&v)),
        AstKind::CallExpression(call) => super::callee_chain(&call.callee).iter().any(|name| {
            let name = name.to_ascii_lowercase();
            name.starts_with("hasown") || name.contains("safe")
        }),
        _ => false,
    })
}
