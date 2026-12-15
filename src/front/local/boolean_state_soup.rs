use super::Cx;
use crate::finding::{Finding, Witness};
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{Argument, AssignmentTarget, BindingPattern, Expression, Statement};
use oxc_ast::{AstKind, AstType};
use oxc_semantic::NodeId;
use oxc_span::{GetSpan, Span};
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "boolean-state-soup",
    summary: "Three or more boolean states that always change together, one at a time true: one state spread over several flags",
    help: "keep one `status` of a union type, such as `'idle' | 'loading' | 'done'`, and derive each flag from it",
    profile: None,
    priority: Priority::P2,
    category: Category::Types,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const CELLS: usize = 3;

/// One run of statements that sets several flags to literals, as `(flag, value)` pairs.
struct Transition {
    span: Span,
    values: BTreeMap<String, bool>,
}

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    // Per owner (a component function or a class), its flags and every write to them.
    let mut flags: BTreeMap<NodeId, BTreeSet<String>> = BTreeMap::new();
    let mut setters: BTreeMap<String, (NodeId, String)> = BTreeMap::new();
    for node in cx.of_kinds([AstType::VariableDeclarator, AstType::PropertyDefinition]) {
        match node.kind() {
            AstKind::VariableDeclarator(d) => {
                let (BindingPattern::ArrayPattern(pair), Some(Expression::CallExpression(call))) = (&d.id, &d.init) else { continue };
                let boolean = matches!(call.arguments.first(), Some(Argument::BooleanLiteral(_)));
                let names: Vec<&str> = pair
                    .elements
                    .iter()
                    .map(|e| e.as_binding_pattern().and_then(|p| p.get_binding_identifier()).map_or("", |id| id.name.as_str()))
                    .collect();
                if super::callee_name(&call.callee) != Some("useState") || !boolean || names.len() != 2 || names.contains(&"") {
                    continue;
                }
                let Some(owner) = cx.enclosing_function(node.id()) else { continue };
                flags.entry(owner).or_default().insert(names[0].to_string());
                setters.insert(names[1].to_string(), (owner, names[0].to_string()));
            }
            AstKind::PropertyDefinition(p) if matches!(p.value, Some(Expression::BooleanLiteral(_))) => {
                let (Some(name), Some((owner, _))) =
                    (super::key_name(&p.key), cx.ancestors(node.id()).find(|(_, k)| matches!(k, AstKind::Class(_))))
                else {
                    continue;
                };
                flags.entry(owner).or_default().insert(format!("this.{name}"));
            }
            _ => {}
        }
    }
    if flags.values().all(|owned| owned.len() < CELLS) {
        return;
    }
    let mut transitions: BTreeMap<NodeId, Vec<Transition>> = BTreeMap::new();
    for node in cx.of_kinds([AstType::BlockStatement, AstType::FunctionBody]) {
        let statements = match node.kind() {
            AstKind::BlockStatement(b) => &b.body,
            AstKind::FunctionBody(b) => &b.statements,
            _ => continue,
        };
        let mut run: Option<(NodeId, Transition)> = None;
        for statement in statements {
            match flag_write(cx, statement, &setters, &flags) {
                Some((owner, flag, value)) if run.as_ref().is_some_and(|(current, _)| *current == owner) => {
                    let (_, transition) = run.as_mut().expect("checked above");
                    transition.values.insert(flag, value);
                    transition.span.end = statement.span().end;
                }
                set => {
                    if let Some((owner, transition)) = run.take() {
                        transitions.entry(owner).or_default().push(transition);
                    }
                    run = set.map(|(owner, flag, value)| {
                        (owner, Transition { span: statement.span(), values: BTreeMap::from([(flag, value)]) })
                    });
                }
            }
        }
        if let Some((owner, transition)) = run {
            transitions.entry(owner).or_default().push(transition);
        }
    }
    // Every write to each flag, literal or not, inside a run or not.
    let mut writes: BTreeMap<(NodeId, String), usize> = BTreeMap::new();
    for node in cx.of_kinds([AstType::CallExpression, AstType::AssignmentExpression]) {
        let key = match node.kind() {
            AstKind::CallExpression(call) => match &call.callee {
                Expression::Identifier(callee) => setters.get(callee.name.as_str()).cloned(),
                _ => None,
            },
            AstKind::AssignmentExpression(a) => match &a.left {
                AssignmentTarget::StaticMemberExpression(m) if matches!(m.object, Expression::ThisExpression(_)) => {
                    class_of(cx, a.span).map(|owner| (owner, format!("this.{}", m.property.name)))
                }
                _ => None,
            },
            _ => None,
        };
        if let Some(key) = key {
            *writes.entry(key).or_default() += 1;
        }
    }
    for (owner, list) in transitions {
        let Some(owned) = flags.get(&owner) else { continue };
        // The transitions that set the same flags, and whether each sets at most one of them true.
        let mut by_set: BTreeMap<Vec<&String>, Vec<&Transition>> = BTreeMap::new();
        for t in &list {
            by_set.entry(t.values.keys().collect()).or_default().push(t);
        }
        for (set, group) in by_set {
            let vectors: BTreeSet<Vec<bool>> = group.iter().map(|t| t.values.values().copied().collect()).collect();
            let one_hot = vectors.iter().all(|v| v.iter().filter(|b| **b).count() <= 1);
            let all_writes = set.iter().all(|f| writes.get(&(owner, f.to_string())) == Some(&group.len()));
            if set.len() < CELLS || !set.iter().all(|f| owned.contains(*f)) || vectors.len() < CELLS || !one_hot || !all_writes {
                continue;
            }
            let names: Vec<&str> = set.iter().map(|f| f.as_str()).collect();
            let message = format!("`{}` change together through {} states, at most one of them true", names.join("`, `"), vectors.len());
            let mut finding = cx.finding(&RULE, owner, message);
            for t in group {
                let note = t.values.iter().map(|(f, v)| format!("{f} = {v}")).collect::<Vec<_>>().join(", ");
                finding.witness.push(Witness { path: cx.path().clone(), span: cx.span(t.span.start, t.span.end), note });
            }
            out.push(finding);
        }
    }
}

/// `setFlag(true)` for a `useState` flag, or `this.flag = false`: its owner, flag and value.
fn flag_write(
    cx: &Cx,
    statement: &Statement,
    setters: &BTreeMap<String, (NodeId, String)>,
    flags: &BTreeMap<NodeId, BTreeSet<String>>,
) -> Option<(NodeId, String, bool)> {
    let Statement::ExpressionStatement(s) = statement else { return None };
    match &s.expression {
        Expression::CallExpression(call) => {
            let Expression::Identifier(callee) = &call.callee else { return None };
            let [Argument::BooleanLiteral(value)] = call.arguments.as_slice() else { return None };
            let (owner, flag) = setters.get(callee.name.as_str())?;
            Some((*owner, flag.clone(), value.value))
        }
        Expression::AssignmentExpression(a) => {
            let (AssignmentTarget::StaticMemberExpression(member), Expression::BooleanLiteral(value)) = (&a.left, &a.right) else {
                return None;
            };
            if !matches!(member.object, Expression::ThisExpression(_)) {
                return None;
            }
            let flag = format!("this.{}", member.property.name);
            let owner = class_of(cx, s.span)?;
            flags.get(&owner)?.contains(&flag).then_some((owner, flag, value.value))
        }
        _ => None,
    }
}

/// The innermost class around `span`.
fn class_of(cx: &Cx, span: Span) -> Option<NodeId> {
    cx.of_kind(AstType::Class).filter(|n| matches!(n.kind(), AstKind::Class(c) if c.span.contains_inclusive(span))).last().map(|n| n.id())
}
