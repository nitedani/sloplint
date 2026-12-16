//! Patching objects the module does not own: a parameter's, an import's or a global's behavior,
//! or another class's prototype.

use super::Cx;
use crate::finding::Finding;
use crate::model::Profile;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, AssignmentTarget, Expression, ObjectPropertyKind};
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "monkey-patch",
    summary: "A patch on an object the module does not own: a parameter's or import's method, a global, another class's prototype",
    help: "wrap or compose instead; a shared marker goes on a `Symbol.for(..)` key with `configurable: true`",
    profile: Some(Profile::Library),
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const GLOBAL_OBJECTS: &[&str] = &["window", "globalThis", "global", "self"];
const MODULE_GLOBALS: &[&str] = &["module", "exports"];

#[derive(PartialEq)]
enum Owner {
    Module,
    Parameter,
    Import,
    Global,
}

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    for node in cx.nodes() {
        let message = match node.kind() {
            AstKind::CallExpression(call) if is_define_property(&call.callee) => {
                let Some(target) = call.arguments.first().and_then(Argument::as_expression) else { continue };
                if marked(&call.arguments) {
                    continue;
                }
                match (prototype_of_foreign(cx, target), owner(cx, target), plain_value(&call.arguments)) {
                    (true, ..) => "this defines a property on another class's prototype",
                    (_, Owner::Module, _) => continue,
                    // A descriptor that only sets an ordinary value is an assignment, judged as one.
                    (_, Owner::Parameter | Owner::Import, Some(value)) if !is_function_value(value) => continue,
                    (_, Owner::Parameter | Owner::Import, Some(_)) => "this replaces a method of an object the module does not own",
                    _ => "this defines a property on an object the module does not own",
                }
            }
            AstKind::AssignmentExpression(e) => {
                let (object, computed_symbol, slot) = match &e.left {
                    AssignmentTarget::StaticMemberExpression(m) => {
                        (&m.object, false, matches!(m.property.name.as_str(), "current" | "rules") || is_handler_slot(&m.property.name))
                    }
                    AssignmentTarget::ComputedMemberExpression(m) => (&m.object, is_symbol_for(&m.expression), false),
                    _ => continue,
                };
                if computed_symbol || initializes_lazily(cx, e) || slot && owner(cx, object) != Owner::Global {
                    continue;
                }
                let behavior = is_function_value(&e.right);
                let new_global = matches!(object.get_inner_expression(), Expression::Identifier(id) if GLOBAL_OBJECTS.contains(&id.name.as_str()))
                    && owner(cx, object) == Owner::Global;
                match (prototype_of_foreign(cx, object), owner(cx, object)) {
                    (true, _) => "this patches another class's prototype",
                    (_, Owner::Global) if new_global || behavior => "this patches a global",
                    (_, Owner::Parameter | Owner::Import) if behavior => "this replaces a method of an object the module does not own",
                    _ => continue,
                }
            }
            _ => continue,
        };
        out.push(cx.finding(&RULE, node.id(), message.to_string()));
    }
}

/// `g.x ??= {}` and `g.x = g.x || {}`: one shared value created on first use, the
/// `getGlobalObject` idiom.
fn initializes_lazily(cx: &Cx, e: &oxc_ast::ast::AssignmentExpression) -> bool {
    if e.operator.is_logical() {
        return true;
    }
    let Expression::LogicalExpression(l) = e.right.get_inner_expression() else { return false };
    let text = |span: oxc_span::Span| &cx.text()[span.start as usize..span.end as usize];
    text(l.left.get_inner_expression().span()) == text(e.left.span())
}

fn is_define_property(callee: &Expression) -> bool {
    matches!(callee, Expression::StaticMemberExpression(m)
        if m.object.is_specific_id("Object") && matches!(m.property.name.as_str(), "defineProperty" | "defineProperties"))
}

/// `Object.defineProperty(x, Symbol.for(..), { configurable: true, … })`.
fn marked(arguments: &[Argument]) -> bool {
    let key = arguments.get(1).and_then(Argument::as_expression).is_some_and(is_symbol_for);
    let configurable = matches!(arguments.get(2).and_then(Argument::as_expression).map(|e| e.get_inner_expression()),
        Some(Expression::ObjectExpression(o)) if o.properties.iter().any(|p| matches!(p,
            ObjectPropertyKind::ObjectProperty(p) if super::key_name(&p.key) == Some("configurable") && matches!(p.value, Expression::BooleanLiteral(ref b) if b.value))));
    key && configurable
}

/// The `value` of a descriptor that defines an ordinary property, writable, enumerable and
/// configurable, with no accessor: what an assignment would create.
fn plain_value<'b, 'a>(arguments: &'b [Argument<'a>]) -> Option<&'b Expression<'a>> {
    let Some(Expression::ObjectExpression(o)) = arguments.get(2).and_then(Argument::as_expression).map(|e| e.get_inner_expression()) else {
        return None;
    };
    let mut value = None;
    let mut flags = 0;
    for property in &o.properties {
        let ObjectPropertyKind::ObjectProperty(p) = property else { return None };
        match super::key_name(&p.key) {
            Some("value") => value = Some(&p.value),
            Some("writable" | "enumerable" | "configurable") if matches!(p.value, Expression::BooleanLiteral(ref b) if b.value) => {
                flags += 1
            }
            _ => return None,
        }
    }
    value.filter(|_| flags == 3)
}

/// `onclose`, `onBytes`: a property that holds a callback for its owner to call, there to be assigned.
fn is_handler_slot(name: &str) -> bool {
    name.strip_prefix("on").is_some_and(|event| {
        event.starts_with(|c: char| c.is_ascii_uppercase()) || event.len() >= 3 && event.chars().all(|c| c.is_ascii_lowercase())
    })
}

fn is_symbol_for(e: &Expression) -> bool {
    matches!(e.get_inner_expression(), Expression::CallExpression(c)
        if matches!(&c.callee, Expression::StaticMemberExpression(m) if m.object.is_specific_id("Symbol") && m.property.name == "for"))
}

fn is_function_value(e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_) => true,
        Expression::CallExpression(c) => matches!(&c.callee, Expression::StaticMemberExpression(m) if m.property.name == "bind"),
        _ => false,
    }
}

/// Who declares the object at the root of `target`.
fn owner(cx: &Cx, target: &Expression) -> Owner {
    let Some(root) = root_identifier(target) else { return Owner::Module };
    let scoping = cx.semantic.scoping();
    let Some(symbol) = root.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else {
        return if MODULE_GLOBALS.contains(&root.name.as_str()) { Owner::Module } else { Owner::Global };
    };
    if scoping.symbol_flags(symbol).is_import() {
        return Owner::Import;
    }
    match cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)) {
        AstKind::FormalParameter(_) => Owner::Parameter,
        _ => Owner::Module,
    }
}

fn root_identifier<'b, 'a>(e: &'b Expression<'a>) -> Option<&'b oxc_ast::ast::IdentifierReference<'a>> {
    match e.get_inner_expression() {
        Expression::Identifier(id) => Some(id),
        Expression::StaticMemberExpression(m) => root_identifier(&m.object),
        Expression::ComputedMemberExpression(m) => root_identifier(&m.object),
        _ => None,
    }
}

/// `X.prototype` or a member of it, for an `X` this module does not declare.
fn prototype_of_foreign(cx: &Cx, target: &Expression) -> bool {
    let mut current = target.get_inner_expression();
    loop {
        match current {
            Expression::StaticMemberExpression(m) if m.property.name == "prototype" => {
                return matches!(m.object.get_inner_expression(), Expression::Identifier(_)) && owner(cx, &m.object) != Owner::Module;
            }
            Expression::StaticMemberExpression(m) => current = m.object.get_inner_expression(),
            Expression::ComputedMemberExpression(m) => current = m.object.get_inner_expression(),
            _ => return false,
        }
    }
}
