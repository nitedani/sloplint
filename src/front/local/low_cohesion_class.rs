use super::Cx;
use crate::finding::{Finding, Witness};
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
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};

const MIN_METHODS: usize = 4;
const MIN_FIELDS: usize = 2;
/// The second largest group must hold this many methods or lines: a smaller one is a cell, not a responsibility.
const SECOND_METHODS: usize = 3;
const SECOND_LINES: usize = 20;

/// Methods and fields that use each other, and the methods' lines.
#[derive(Default)]
struct Group<'a> {
    lines: usize,
    methods: Vec<(&'a str, oxc_span::Span)>,
    fields: Vec<&'a str>,
}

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
        // Per group with a field: its lines, methods and fields, the largest first.
        let mut groups: BTreeMap<&str, Group> = BTreeMap::new();
        for (method, span) in &methods {
            let group = groups.entry(root(&parent, method)).or_default();
            group.lines += cx.text().get(span.start as usize..span.end as usize).map_or(1, |body| body.lines().count());
            group.methods.push((method, *span));
        }
        for field in &fields {
            if let Some(group) = groups.get_mut(root(&parent, field)) {
                group.fields.push(field);
            }
        }
        let mut groups: Vec<Group> = groups.into_values().filter(|g| !g.fields.is_empty()).collect();
        groups.sort_by_key(|g| (Reverse(g.lines), Reverse(g.methods.len()), g.methods[0].1.start));
        if groups.get(1).is_some_and(|g| g.methods.len() >= SECOND_METHODS || g.lines >= SECOND_LINES) {
            let declared = match cx.parent(node.id()).1 {
                AstKind::VariableDeclarator(d) => d.id.get_binding_identifier().map(|id| id.name.as_str()),
                _ => None,
            };
            let name = class.id.as_ref().map(|id| id.name.as_str()).or(declared).unwrap_or("this class");
            let message = format!("`{name}` holds {} groups of methods and fields that never use each other", groups.len());
            let mut finding = cx.finding(&RULE, node.id(), message);
            for Group { lines, methods, fields } in &groups {
                let names = |names: &mut dyn Iterator<Item = &str>| names.map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", ");
                let (count, listed) = (methods.len(), names(&mut methods.iter().map(|(n, _)| *n)));
                let note = format!("{count} method(s), {lines} line(s): {listed}; field(s) {}", names(&mut fields.iter().copied()));
                finding.witness.push(Witness { path: cx.path().clone(), span: cx.span(methods[0].1.start, methods[0].1.end), note });
            }
            out.push(finding);
        }
    }
}
