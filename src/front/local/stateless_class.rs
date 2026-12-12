use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{ClassElement, Expression, MethodDefinitionKind};
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "stateless-class",
    summary: "A class of only static methods, or of one method that uses no state, used only to call them",
    help: "write plain functions in the module; a module already groups them",
    profile: None,
    priority: Priority::P4,
    category: Category::Readability,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let scoping = cx.semantic.scoping();
    let nodes = cx.semantic.nodes();
    for node in cx.nodes() {
        let AstKind::Class(class) = node.kind() else { continue };
        let Some(symbol) = class.id.as_ref().and_then(|id| id.symbol_id.get()) else { continue };
        if class.heritage.is_some()
            || !class.implements.is_empty()
            || !class.decorators.is_empty()
            || class.r#abstract
            || cx.is_exported(symbol)
        {
            continue;
        }
        let mut statics = 0;
        let mut instance = Vec::new();
        // A field, accessor, decorated method or real constructor: the class holds or sets up state.
        let mut stateful = false;
        for element in &class.body.body {
            match element {
                ClassElement::MethodDefinition(m) if !m.decorators.is_empty() => stateful = true,
                ClassElement::MethodDefinition(m) if m.kind == MethodDefinitionKind::Method && m.r#static => statics += 1,
                ClassElement::MethodDefinition(m) if m.kind == MethodDefinitionKind::Method => instance.push(m.value.span),
                ClassElement::MethodDefinition(m)
                    if m.kind == MethodDefinitionKind::Constructor
                        && m.value.params.items.is_empty()
                        && m.value.body.as_ref().is_some_and(|b| b.statements.is_empty()) => {}
                _ => stateful = true,
            }
        }
        let uses_this = |span: oxc_span::Span| {
            cx.nodes().any(|n| matches!(n.kind(), AstKind::ThisExpression(_)) && span.contains_inclusive(n.kind().span()))
        };
        let shape = match (statics, instance.as_slice()) {
            _ if stateful => continue,
            (s, []) if s > 0 => "only static methods",
            (0, [method]) if !uses_this(*method) => "one method that uses no state",
            _ => continue,
        };
        // Every use calls a method straight away: `C.m()` or `new C().m()`.
        let called = scoping.get_resolved_references(symbol).filter(|r| !r.is_type()).all(|r| {
            let (user, kind) = cx.parent(r.node_id());
            let object = match kind {
                AstKind::NewExpression(_) => (user, kind),
                _ => (r.node_id(), nodes.kind(r.node_id())),
            };
            matches!(cx.parent(object.0).1, AstKind::StaticMemberExpression(m) if m.object.without_parentheses().span() == object.1.span())
                && matches!(cx.parent(cx.parent(object.0).0).1, AstKind::CallExpression(c) if matches!(&c.callee, Expression::StaticMemberExpression(_)))
        });
        if called && scoping.get_resolved_references(symbol).next().is_some() {
            out.push(cx.finding(&RULE, node.id(), format!("this class has {shape} and is only used to call them")));
        }
    }
}
