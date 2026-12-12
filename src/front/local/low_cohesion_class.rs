use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;

pub static RULE: Rule = Rule {
    id: "low-cohesion-class",
    summary: "A class of four or more methods whose methods and fields fall into two or more groups that never touch each other",
    help: "split the class along the groups, one responsibility each",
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
use super::key_name;
use oxc_ast::ast::{ClassElement, Expression, MethodDefinitionKind};
use std::collections::{BTreeMap, BTreeSet};

const MIN_METHODS: usize = 4;
const MIN_FIELDS: usize = 2;

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        let AstKind::Class(class) = node.kind() else { continue };
        let mut methods: Vec<(&str, oxc_span::Span)> = Vec::new();
        let mut fields: BTreeSet<&str> = BTreeSet::new();
        for element in &class.body.body {
            match element {
                ClassElement::MethodDefinition(m) if !m.r#static && m.kind != MethodDefinitionKind::Constructor => {
                    methods.extend(key_name(&m.key).map(|n| (n, m.value.span)));
                }
                ClassElement::PropertyDefinition(p) if !p.r#static => {
                    if p.value.as_ref().is_some_and(|v| {
                        matches!(v.get_inner_expression(), Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_))
                    }) {
                        methods.extend(key_name(&p.key).map(|n| (n, p.span)));
                    } else {
                        fields.extend(key_name(&p.key));
                    }
                }
                _ => {}
            }
        }
        if methods.len() < MIN_METHODS || fields.len() < MIN_FIELDS {
            continue;
        }
        let names: BTreeSet<&str> = methods.iter().map(|(n, _)| *n).collect();
        // Union-find over members: a method joins every member of `this` it reads, writes or calls.
        let mut parent: BTreeMap<&str, &str> = names.iter().chain(&fields).map(|n| (*n, *n)).collect();
        fn root<'n>(parent: &BTreeMap<&'n str, &'n str>, mut n: &'n str) -> &'n str {
            while parent[n] != n {
                n = parent[n];
            }
            n
        }
        for (method, span) in &methods {
            for inner in cx.nodes() {
                let AstKind::StaticMemberExpression(m) = inner.kind() else { continue };
                if !span.contains_inclusive(m.span) || !matches!(m.object.get_inner_expression(), Expression::ThisExpression(_)) {
                    continue;
                }
                let member = m.property.name.as_str();
                if parent.contains_key(member) {
                    let (a, b) = (root(&parent, method), root(&parent, member));
                    parent.insert(a, b);
                }
            }
        }
        let groups: BTreeSet<&str> =
            names.iter().map(|n| root(&parent, n)).filter(|r| fields.iter().any(|f| root(&parent, f) == *r)).collect();
        if groups.len() >= 2 {
            let declared = match cx.parent(node.id()).1 {
                AstKind::VariableDeclarator(d) => d.id.get_binding_identifier().map(|id| id.name.as_str()),
                _ => None,
            };
            let name = class.id.as_ref().map(|id| id.name.as_str()).or(declared).unwrap_or("this class");
            let message = format!("`{name}` holds {} groups of methods and fields that never use each other", groups.len());
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}
