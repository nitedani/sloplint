use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{BindingPattern, Expression, ModuleExportName, Statement};
use oxc_semantic::SymbolId;
use oxc_span::GetSpan;
use std::collections::BTreeSet;

pub static RULE: Rule = Rule {
    id: "wrapper-registry",
    summary: "A public wrapper factory that keeps a module `WeakMap`/`WeakSet` to detect what it already wrapped",
    help: "wrapping twice is caller misuse: drop the registry, or fail fast with a usage error",
    profile: None,
    priority: Priority::P2,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let registries = module_weak_collections(cx);
    if registries.is_empty() {
        return;
    }
    let exported = exported_names(cx);
    for node in cx.nodes() {
        if !super::is_function(&node.kind()) {
            continue;
        }
        let public =
            cx.ancestors(node.id()).any(|(_, k)| matches!(k, AstKind::ExportDeclaration(_) | AstKind::ExportDefaultDeclaration(_)))
                || cx.function_name(node.id()).is_some_and(|n| exported.contains(n));
        if !public || cx.enclosing_function(node.id()).is_some() || !returns_function(cx, node.id()) {
            continue;
        }
        let span = node.kind().span();
        let methods: BTreeSet<&str> = registries
            .iter()
            .flat_map(|symbol| cx.semantic.scoping().get_resolved_references(*symbol))
            .filter(|r| cx.within(r.node_id(), span))
            .filter_map(|r| match cx.parent(r.node_id()).1 {
                AstKind::StaticMemberExpression(m) => Some(m.property.name.as_str()),
                _ => None,
            })
            .collect();
        let checks = methods.contains("has") || methods.contains("get");
        let records = methods.contains("set") || methods.contains("add");
        if checks && records {
            out.push(cx.finding(&RULE, node.id(), "this factory remembers what it wrapped in a module registry".to_string()));
        }
    }
}

/// A factory returns a function: a literal, or a binding holding one.
fn returns_function(cx: &Cx, function: oxc_semantic::NodeId) -> bool {
    let is_function = |e: &Expression| match e.get_inner_expression() {
        Expression::Identifier(id) => {
            let scoping = cx.semantic.scoping();
            id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()).is_some_and(|s| {
                matches!(cx.semantic.nodes().kind(scoping.symbol_declaration(s)),
                    AstKind::VariableDeclarator(d) if d.init.as_ref().is_some_and(|i| i.get_inner_expression().is_function()))
            })
        }
        e => e.is_function(),
    };
    let span = cx.semantic.nodes().kind(function).span();
    cx.nodes().any(|n| match n.kind() {
        AstKind::ReturnStatement(r) => {
            span.contains_inclusive(r.span)
                && r.argument.as_ref().is_some_and(is_function)
                && cx.enclosing_function(n.id()) == Some(function)
        }
        _ => false,
    })
}

fn module_weak_collections(cx: &Cx) -> Vec<SymbolId> {
    let mut out = Vec::new();
    for statement in &cx.semantic.nodes().program().body {
        let declaration = match statement {
            Statement::VariableDeclaration(v) => v,
            Statement::ExportDeclaration(d) => match &d.declaration {
                oxc_ast::ast::Declaration::VariableDeclaration(v) => v,
                _ => continue,
            },
            _ => continue,
        };
        for d in &declaration.declarations {
            let weak = matches!(d.init.as_ref().map(|e| e.get_inner_expression()), Some(Expression::NewExpression(n))
                if n.callee.is_specific_id("WeakMap") || n.callee.is_specific_id("WeakSet"));
            if let (true, BindingPattern::BindingIdentifier(id)) = (weak, &d.id) {
                out.extend(id.symbol_id.get());
            }
        }
    }
    out
}

fn exported_names<'a>(cx: &Cx<'_, 'a>) -> BTreeSet<&'a str> {
    let mut names = BTreeSet::new();
    for statement in &cx.semantic.nodes().program().body {
        if let Statement::ExportNamedDeclaration(d) = statement {
            for s in &d.specifiers {
                if let ModuleExportName::IdentifierReference(local) = &s.local {
                    names.insert(local.name.as_str());
                }
            }
        }
    }
    names
}
