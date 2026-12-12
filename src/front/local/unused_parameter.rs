use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;

pub static RULE: Rule = Rule {
    id: "unused-parameter",
    summary: "A parameter the function never reads, after the last one it does; `_`-prefixed names, imposed signatures and empty bodies aside",
    help: "remove the parameter, or prefix it with `_` when the signature is imposed",
    profile: None,
    priority: Priority::P3,
    category: Category::Readability,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};
use super::{function_statements, is_function};
use oxc_ast::ast::Statement;

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let overloaded = cx.overloaded_names();
    let scoping = cx.semantic.scoping();
    for node in cx.nodes() {
        let kind = node.kind();
        if !is_function(&kind) {
            continue;
        }
        let params = match &kind {
            AstKind::Function(f) if f.body.is_some() && !f.declare => &f.params,
            AstKind::ArrowFunctionExpression(f) => &f.params,
            _ => continue,
        };
        let empty = function_statements(&kind).is_some_and(|s| s.is_empty() || matches!(s, [Statement::ThrowStatement(_)]));
        let interface = cx.is_exported_function(node.id()) || matches!(cx.parent(node.id()).1, AstKind::ExportDefaultDeclaration(_));
        if empty
            || interface
            || params.items.iter().any(|p| p.accessibility.is_some() || p.readonly)
            || cx.signature_is_imposed(node.id(), &overloaded)
        {
            continue;
        }
        if matches!(cx.parent(node.id()).1, AstKind::MethodDefinition(m) if m.r#override) {
            continue;
        }
        let read: Vec<bool> = params
            .items
            .iter()
            .map(|p| match p.pattern.get_binding_identifier() {
                Some(id) => id.symbol_id.get().is_none_or(|s| scoping.get_resolved_references(s).any(|r| !r.is_type())),
                None => true,
            })
            .collect();
        let last_read = read.iter().rposition(|r| *r).map_or(0, |i| i + 1);
        for param in &params.items[last_read..] {
            let Some(id) = param.pattern.get_binding_identifier() else { continue };
            if id.name.starts_with('_') {
                continue;
            }
            let message = format!("`{}` is never read", id.name);
            out.push(cx.text_finding(&RULE, param.span.start, param.span.end, &id.name, message));
        }
    }
}
