use super::Cx;
use crate::finding::Finding;
use crate::model::FileKind;
use crate::rules::{Category, Lane, Priority, Rule, Run, lexicon};
use oxc_ast::AstKind;
use oxc_ast::ast::{BindingPattern, Declaration, Expression, Statement, VariableDeclarationKind};
use oxc_semantic::NodeId;

pub static RULE: Rule = Rule {
    id: "module-state",
    summary: "Mutable state at module level: a reassigned `let`, or a `Map`, `Set`, array or object the file changes",
    help: "pass state explicitly, hold it on an instance, or scope it to a request/context",
    profile: None,
    priority: Priority::P3,
    category: Category::Architecture,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.kind != FileKind::Source || external_store(cx) {
        return;
    }
    for statement in &cx.semantic.nodes().program().body {
        let declaration = match statement {
            Statement::VariableDeclaration(d) => d,
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::VariableDeclaration(d) => d,
                _ => continue,
            },
            _ => continue,
        };
        for declarator in &declaration.declarations {
            let BindingPattern::BindingIdentifier(id) = &declarator.id else { continue };
            let container = declarator.init.as_ref().is_some_and(is_container);
            let watched = match declaration.kind {
                VariableDeclarationKind::Let => true,
                VariableDeclarationKind::Const => container,
                _ => false,
            };
            if watched
                && let Some(symbol) = id.symbol_id.get()
                && mutated(cx, symbol)
            {
                let message = format!("`{}` is state the module changes", id.name);
                out.push(cx.finding(&RULE, declarator.node_id.get(), message));
            }
        }
    }
}

/// A small external store exposes both sides of the subscription contract.
fn external_store(cx: &Cx) -> bool {
    const MAX_STATEMENTS: usize = 12;
    let body = &cx.semantic.nodes().program().body;
    if body.len() > MAX_STATEMENTS {
        return false;
    }
    let mut subscribe = false;
    let mut snapshot = false;
    for statement in body {
        match statement {
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id {
                        store_member(&id.name, &mut subscribe, &mut snapshot);
                    }
                }
                Declaration::VariableDeclaration(v) => {
                    for d in &v.declarations {
                        if let Some(id) = d.id.get_binding_identifier()
                            && d.init.as_ref().is_some_and(|e| e.get_inner_expression().is_function())
                        {
                            store_member(&id.name, &mut subscribe, &mut snapshot);
                        }
                    }
                }
                _ => {}
            },
            Statement::ExportNamedDeclaration(e) => {
                for s in &e.specifiers {
                    if s.export_kind.is_value() && e.export_kind.is_value() {
                        store_member(s.exported.name().as_str(), &mut subscribe, &mut snapshot);
                    }
                }
            }
            _ => {}
        }
    }
    subscribe && snapshot
}

fn store_member(name: &str, subscribe: &mut bool, snapshot: &mut bool) {
    *subscribe |= name == "subscribe";
    *snapshot |= matches!(name, "getSnapshot" | "getServerSnapshot");
}

/// `new Map()`, `new Set()`, `[]` or `{}`.
fn is_container(init: &Expression) -> bool {
    match init.get_inner_expression() {
        Expression::NewExpression(new) => {
            matches!(new.callee.get_inner_expression(), Expression::Identifier(c) if matches!(c.name.as_str(), "Map" | "Set"))
        }
        Expression::ArrayExpression(_) | Expression::ObjectExpression(_) => true,
        _ => false,
    }
}

/// Reassigned, called with a mutating method, or written through a property or index.
fn mutated(cx: &Cx, symbol: oxc_semantic::SymbolId) -> bool {
    cx.semantic.scoping().get_resolved_references(symbol).any(|r| r.is_write() || mutated_through(cx, r.node_id()))
}

fn mutated_through(cx: &Cx, reference: NodeId) -> bool {
    let (member, kind) = cx.parent(reference);
    let name = match kind {
        AstKind::StaticMemberExpression(m) => m.property.name.as_str(),
        AstKind::ComputedMemberExpression(_) => "",
        _ => return false,
    };
    match cx.parent(member).1 {
        AstKind::CallExpression(_) => lexicon::mutates(name),
        AstKind::AssignmentExpression(_) | AstKind::UpdateExpression(_) => true,
        AstKind::UnaryExpression(u) => u.operator == oxc_syntax::operator::UnaryOperator::Delete,
        _ => false,
    }
}
