use super::Cx;
use super::mixed_positional_options::own_params;
use crate::finding::{Finding, Witness};
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{Argument, BindingPattern, ObjectPropertyKind, TSSignature, TSType};
use oxc_span::GetSpan;
use std::collections::BTreeSet;

pub static RULE: Rule = Rule {
    id: "speculative-option",
    summary: "An option of a function that no call passes: a choice nobody makes",
    help: "remove the option and keep the behavior every caller gets; add it back when a caller needs it",
    profile: None,
    priority: Priority::P2,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const CALLS: usize = 2;

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    for node in cx.nodes() {
        let Some(params) = own_params(&node.kind()) else { continue };
        let Some(calls) = cx.function_symbol(node.id()).and_then(|s| cx.only_calls(s)) else { continue };
        if calls.len() < CALLS {
            continue;
        }
        for (index, param) in params.items.iter().enumerate() {
            let BindingPattern::ObjectPattern(pattern) = &param.pattern else { continue };
            if pattern.rest.is_some() {
                continue;
            }
            let declared_optional: BTreeSet<&str> = match param.type_annotation.as_ref().map(|a| &a.type_annotation) {
                Some(TSType::TSTypeLiteral(literal)) => literal
                    .members
                    .iter()
                    .filter_map(|m| match m {
                        TSSignature::TSPropertySignature(p) if p.optional => super::key_name(&p.key),
                        _ => None,
                    })
                    .collect(),
                _ => BTreeSet::new(),
            };
            // Every call passes nothing or a literal whose keys are all known.
            let mut passed = BTreeSet::new();
            let closed = calls.iter().all(|call| match call.arguments.get(index) {
                None => true,
                Some(Argument::ObjectExpression(object)) => object.properties.iter().all(|p| {
                    let key = match p {
                        ObjectPropertyKind::ObjectProperty(p) => super::key_name(&p.key),
                        ObjectPropertyKind::MethodProperty(m) => super::key_name(&m.key),
                        ObjectPropertyKind::SpreadProperty(_) => None,
                    };
                    key.map(|k| passed.insert(k)).is_some()
                }),
                Some(_) => false,
            });
            if !closed {
                continue;
            }
            for property in &pattern.properties {
                let Some(key) = super::key_name(&property.key) else { continue };
                let defaulted = matches!(property.value, BindingPattern::AssignmentPattern(_));
                if (defaulted || declared_optional.contains(key)) && !passed.contains(key) {
                    let message = format!("no call passes `{key}`, so it always takes its default");
                    let mut finding = cx.finding(&RULE, node.id(), message);
                    finding.span = cx.span(property.span.start, property.span.end);
                    finding.content = xxhash_rust::xxh3::xxh3_64(format!("{}\n{key}", finding.content).as_bytes());
                    for call in &calls {
                        let span = call.span();
                        finding.witness.push(Witness {
                            path: cx.path().clone(),
                            span: cx.span(span.start, span.end),
                            note: "a call".to_string(),
                        });
                    }
                    out.push(finding);
                }
            }
        }
    }
}
