use super::Cx;
use crate::finding::{Finding, Level};
use crate::model::FileKind;
use crate::rules::{Category, Priority, Rule, Run, lexicon};
use oxc_ast::AstKind;
use oxc_ast::ast::{BindingPattern, Declaration, Expression, Statement, VariableDeclarationKind};
use oxc_semantic::NodeId;

pub static RULE: Rule = Rule {
    id: "module-state",
    summary: "Mutable state at module level: a reassigned `let`, or a `Map`, `Set`, array or object the file changes (`[policy] global_state`)",
    help: "keep the state on the object `getGlobalObject()` returns, so every copy of the module shares it",
    default: [Level::Off; 2],
    priority: Priority::P2,
    category: Category::Policy,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.kind != FileKind::Source || cx.conventions().allows_module_state(cx.path()) {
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
