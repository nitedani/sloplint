//! The state a file holds outside React: class fields and module-level bindings it changes.

use super::fingerprint;
use super::local::Cx;
use crate::model::{ClassState, ModuleStateSlot};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    AssignmentTarget, BindingPattern, ClassElement, Declaration, Expression, MethodDefinitionKind, PropertyKey, Statement,
    VariableDeclaration, VariableDeclarationKind,
};
use oxc_semantic::NodeId;
use oxc_span::GetSpan;
use std::collections::BTreeMap;

/// Containers a `const` holds as state: what it maps or collects changes while the module runs.
const CONTAINERS: &[&str] = &["Map", "Set", "WeakMap", "WeakSet"];

/// Each class's instance state: property definitions other than `static readonly` constants and
/// methods written as arrows, constructor parameter properties, and `this.x = …` in the constructor.
pub fn class_states(cx: &Cx) -> Vec<ClassState> {
    let mut assigned: BTreeMap<NodeId, Vec<String>> = BTreeMap::new();
    for node in cx.nodes() {
        let AstKind::AssignmentExpression(e) = node.kind() else { continue };
        let AssignmentTarget::StaticMemberExpression(m) = &e.left else { continue };
        if matches!(m.object, Expression::ThisExpression(_))
            && let Some(function) = cx.enclosing_function(node.id())
        {
            assigned.entry(function).or_default().push(m.property.name.to_string());
        }
    }
    let mut out = Vec::new();
    for node in cx.nodes() {
        let AstKind::Class(class) = node.kind() else { continue };
        let mut fields: Vec<String> = Vec::new();
        let mut add = |name: String| {
            if !fields.contains(&name) {
                fields.push(name);
            }
        };
        for element in &class.body.body {
            match element {
                ClassElement::PropertyDefinition(p) if !(p.r#static && p.readonly) && !holds_function(p.value.as_ref()) => {
                    add_key(&p.key, &mut add);
                }
                ClassElement::MethodDefinition(m) if m.kind == MethodDefinitionKind::Constructor => {
                    for param in &m.value.params.items {
                        if (param.accessibility.is_some() || param.readonly || param.r#override)
                            && let BindingPattern::BindingIdentifier(id) = &param.pattern
                        {
                            add(id.name.to_string());
                        }
                    }
                    assigned.get(&m.value.node_id()).into_iter().flatten().for_each(|name| add(name.clone()));
                }
                _ => {}
            }
        }
        let anchor = fingerprint::anchor(cx.semantic, node.id());
        let name = class.id.as_ref().map_or_else(|| anchor.rsplit('.').next().unwrap_or_default().to_string(), |id| id.name.to_string());
        out.push(ClassState { name, anchor, span: cx.span(class.span.start, class.span.end), fields });
    }
    out
}

fn add_key(key: &PropertyKey, add: &mut impl FnMut(String)) {
    match key {
        PropertyKey::PrivateIdentifier(id) => add(format!("#{}", id.name)),
        key => key.static_name().and_then(|n| n.as_str().map(String::from)).into_iter().for_each(add),
    }
}

fn holds_function(value: Option<&Expression>) -> bool {
    matches!(value.map(Expression::get_inner_expression), Some(Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_)))
}

/// The module's top-level `let` and `var` bindings, and its top-level `const`s holding a new `Map`,
/// `Set`, `WeakMap` or `WeakSet`.
pub fn module_state_slots(cx: &Cx) -> Vec<ModuleStateSlot> {
    let Some(program) = cx.nodes().find_map(|n| match n.kind() {
        AstKind::Program(p) => Some(p),
        _ => None,
    }) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for statement in &program.body {
        let declaration = match statement {
            Statement::VariableDeclaration(d) => d,
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::VariableDeclaration(d) => d,
                _ => continue,
            },
            _ => continue,
        };
        slots(cx, declaration, &mut out);
    }
    out
}

fn slots(cx: &Cx, declaration: &VariableDeclaration, out: &mut Vec<ModuleStateSlot>) {
    for declarator in &declaration.declarations {
        let state = match declaration.kind {
            VariableDeclarationKind::Let | VariableDeclarationKind::Var => true,
            VariableDeclarationKind::Const => declarator.init.as_ref().is_some_and(|init| match init.get_inner_expression() {
                Expression::NewExpression(new) => {
                    matches!(&new.callee, Expression::Identifier(id) if CONTAINERS.contains(&id.name.as_str()))
                }
                _ => false,
            }),
            _ => false,
        };
        if !state {
            continue;
        }
        for id in declarator.id.get_binding_identifiers() {
            let span = id.span();
            out.push(ModuleStateSlot { name: id.name.to_string(), span: cx.span(span.start, span.end) });
        }
    }
}
