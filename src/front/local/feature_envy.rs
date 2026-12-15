use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{Expression, MethodDefinitionKind, TSType};
use oxc_ast::{AstKind, AstType};
use oxc_span::GetSpan;
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "feature-envy",
    summary: "A method that uses five or more members of one parameter and nothing of its own class",
    help: "move the method to the parameter's type, or make it a function of that type's module",
    profile: None,
    priority: Priority::P3,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const MEMBERS: usize = 5;
/// Methods whose job is to read another object: conversions, rendering, comparison.
const ADAPTERS: &[&str] = &[
    "to",
    "from",
    "serialize",
    "format",
    "render",
    "map",
    "convert",
    "parse",
    "print",
    "build",
    "create",
    "validate",
    "compare",
    "equals",
    "clone",
    "copy",
    "describe",
];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let scoping = cx.semantic.scoping();
    let nodes = cx.semantic.nodes();
    for node in cx.of_kind(AstType::MethodDefinition) {
        let AstKind::MethodDefinition(method) = node.kind() else { continue };
        let name = super::key_name(&method.key).unwrap_or_default();
        if method.r#static
            || method.kind != MethodDefinitionKind::Method
            || ADAPTERS.iter().any(|a| super::words(name).first().is_some_and(|w| w == a))
        {
            continue;
        }
        let span = method.value.span;
        let uses_this = cx
            .nodes()
            .any(|n| matches!(n.kind(), AstKind::ThisExpression(_) | AstKind::Super(_)) && span.contains_inclusive(n.kind().span()));
        if uses_this {
            continue;
        }
        let mut members: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
        for param in &method.value.params.items {
            let named = param.type_annotation.as_ref().is_some_and(|a| matches!(a.type_annotation, TSType::TSTypeReference(_)));
            let Some(id) = param.pattern.get_binding_identifier() else { continue };
            let Some(symbol) = id.symbol_id.get().filter(|_| named) else { continue };
            for reference in scoping.get_resolved_references(symbol) {
                if let AstKind::StaticMemberExpression(m) = cx.parent(reference.node_id()).1
                    && matches!(&m.object, Expression::Identifier(o) if o.span == nodes.kind(reference.node_id()).span())
                {
                    members.entry(id.name.as_str()).or_default().insert(m.property.name.as_str());
                }
            }
        }
        let total: usize = members.values().map(BTreeSet::len).sum();
        let Some((param, read)) = members.iter().max_by_key(|(_, read)| read.len()) else { continue };
        if read.len() >= MEMBERS && read.len() * 5 >= total * 4 {
            let message = format!("`{name}` uses {} members of `{param}` and nothing of its own class", read.len());
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}
