//! Rule-agnostic facts read from one file's syntax.

use super::fingerprint;
use super::local::Cx;
use crate::model::Import;
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, CallExpression, Expression, Statement, StringLiteral, TSModuleReference};

/// Every module specifier written as a string literal.
pub fn imports(cx: &Cx) -> Vec<Import> {
    let mut out = Vec::new();
    for node in cx.nodes() {
        let source: Option<&StringLiteral> = match node.kind() {
            AstKind::ImportDeclaration(d) => Some(&d.source),
            AstKind::ExportFromDeclaration(d) => Some(&d.source),
            AstKind::ExportAllDeclaration(d) => Some(&d.source),
            AstKind::ImportExpression(e) => match &e.source {
                Expression::StringLiteral(s) => Some(s),
                _ => None,
            },
            AstKind::TSImportEqualsDeclaration(d) => match &d.module_reference {
                TSModuleReference::ExternalModuleReference(r) => Some(&r.expression),
                _ => None,
            },
            AstKind::CallExpression(call) if is_global_call(cx, call, "require") => match call.arguments.first() {
                Some(Argument::StringLiteral(s)) => Some(s),
                _ => None,
            },
            _ => None,
        };
        let Some(source) = source else { continue };
        let Some(specifier) = source.value.as_str() else { continue };
        out.push(Import {
            specifier: specifier.to_string(),
            span: cx.span(source.span.start, source.span.end),
            anchor: fingerprint::anchor(cx.semantic, node.id()),
        });
    }
    out
}

/// A `describe`, `it` or `test` call at the top level, as test files have.
pub fn has_module_level_tests(cx: &Cx) -> bool {
    cx.semantic.nodes().program().body.iter().any(|statement| {
        let Statement::ExpressionStatement(s) = statement else { return false };
        let Expression::CallExpression(call) = s.expression.get_inner_expression() else { return false };
        matches!(callee_root(&call.callee), Some("describe" | "it" | "test"))
    })
}

/// The identifier a call chain starts from: `describe` in `describe.each(rows)(…)`.
fn callee_root<'a>(callee: &'a Expression<'a>) -> Option<&'a str> {
    match callee {
        Expression::Identifier(id) => Some(id.name.as_str()),
        Expression::StaticMemberExpression(m) => callee_root(&m.object),
        Expression::CallExpression(c) => callee_root(&c.callee),
        _ => None,
    }
}

/// A call of `name` that no declaration in the file shadows.
fn is_global_call(cx: &Cx, call: &CallExpression, name: &str) -> bool {
    let Expression::Identifier(id) = &call.callee else { return false };
    id.name == name
        && id.reference_id.get().is_none_or(|r| cx.semantic.scoping().get_reference(r).symbol_id().is_none())
}
