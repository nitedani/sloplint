use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{FormalParameter, TSType};

pub static RULE: Rule = Rule {
    id: "stringly-typed-params",
    summary: "An exported function with three required parameters in a row that are all `string`, or all `number`",
    help: "take an object with named fields, or give the values types of their own, so a call cannot swap them",
    profile: None,
    priority: Priority::P3,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const RUN: usize = 3;
/// Numbers whose order is a convention every reader knows.
const ORDERED: &[&str] = &[
    "x", "y", "z", "w", "h", "width", "height", "depth", "top", "left", "right", "bottom", "r", "g", "b", "a", "lat", "lng", "lon", "min",
    "max", "start", "end", "from", "to", "row", "col", "column", "line",
];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() || cx.semantic.source_type().is_typescript_definition() {
        return;
    }
    let overloaded = cx.overloaded_names();
    for node in cx.functions() {
        let Some(params) = super::mixed_positional_options::own_params(&node.kind()) else { continue };
        if params.rest.is_some() || !cx.is_exported_function(node.id()) || cx.signature_is_imposed(node.id(), &overloaded) {
            continue;
        }
        let kinds: Vec<Option<&str>> = params.items.iter().map(kind).collect();
        let Some(start) = (0..kinds.len().saturating_sub(RUN - 1)).find(|i| {
            let run = &kinds[*i..*i + RUN];
            run[0].is_some() && run.iter().all(|k| *k == run[0])
        }) else {
            continue;
        };
        let run = &params.items[start..start + RUN];
        let names: Vec<&str> = run.iter().filter_map(|p| p.pattern.get_binding_identifier()).map(|id| id.name.as_str()).collect();
        if kinds[start] == Some("number") && names.iter().any(|n| ORDERED.contains(&n.to_ascii_lowercase().as_str())) {
            continue;
        }
        let ty = kinds[start].unwrap_or_default();
        let mut finding = cx.finding(
            &RULE,
            node.id(),
            format!("`{}` are all `{ty}`: a call can pass them in the wrong order unnoticed", names.join("`, `")),
        );
        finding.content = xxhash_rust::xxh3::xxh3_64(finding.anchor.as_bytes());
        finding.span = cx.span(run[0].span.start, run[RUN - 1].span.end);
        out.push(finding);
    }
}

/// `string` or `number` for a required, named parameter annotated so.
fn kind<'a>(param: &FormalParameter<'a>) -> Option<&'static str> {
    if param.optional || param.initializer.is_some() || param.accessibility.is_some() || param.pattern.get_binding_identifier().is_none() {
        return None;
    }
    match &param.type_annotation.as_ref()?.type_annotation {
        TSType::TSStringKeyword(_) => Some("string"),
        TSType::TSNumberKeyword(_) => Some("number"),
        _ => None,
    }
}
