use super::Cx;
use super::mixed_positional_options::own_params;
use crate::finding::Finding;
use crate::model::Profile;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{TSType, TSTypeName};
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "weak-boundary-type",
    summary: "An exported signature that takes or returns `Function`, `Object`, `{}` or `Record<string, any>`",
    help: "write the shape the function needs or gives: its fields, or its parameters and return type",
    profile: Some(Profile::Library),
    priority: Priority::P2,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &["any-type"],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() || cx.semantic.source_type().is_typescript_definition() {
        return;
    }
    for node in cx.functions() {
        let Some(params) = own_params(&node.kind()) else { continue };
        if !cx.is_exported_function(node.id()) {
            continue;
        }
        let returns = match node.kind() {
            AstKind::Function(f) => f.return_type.as_ref(),
            AstKind::ArrowFunctionExpression(f) => f.return_type.as_ref(),
            _ => None,
        };
        let annotations = params.items.iter().filter_map(|p| p.type_annotation.as_ref()).chain(returns);
        for annotation in annotations {
            let Some(name) = weak(&annotation.type_annotation) else { continue };
            let span = annotation.type_annotation.span();
            let mut finding = cx.finding(&RULE, node.id(), format!("`{name}` says nothing about what crosses this boundary"));
            finding.span = cx.span(span.start, span.end);
            finding.content = xxhash_rust::xxh3::xxh3_64(format!("{}\n{name}", finding.content).as_bytes());
            out.push(finding);
        }
    }
}

/// The weak type an annotation names (not `object`, which generic and reflective helpers need), itself or as a member of a union with `null` or `undefined`.
fn weak(ty: &TSType) -> Option<&'static str> {
    match ty {
        TSType::TSTypeLiteral(literal) if literal.members.is_empty() => Some("{}"),
        TSType::TSTypeReference(r) => {
            let TSTypeName::IdentifierReference(name) = &r.type_name else { return None };
            match name.name.as_str() {
                "Function" => Some("Function"),
                "Object" => Some("Object"),
                "Record" => {
                    let args = r.type_arguments.as_ref().map(|a| a.params.as_slice());
                    matches!(args, Some([TSType::TSStringKeyword(_), TSType::TSAnyKeyword(_)])).then_some("Record<string, any>")
                }
                _ => None,
            }
        }
        TSType::TSUnionType(union) => {
            let nullish = |t: &TSType| matches!(t, TSType::TSNullKeyword(_) | TSType::TSUndefinedKeyword(_));
            let rest: Vec<&TSType> = union.types.iter().filter(|t| !nullish(t)).collect();
            match rest.as_slice() {
                [only] => weak(only),
                _ => None,
            }
        }
        _ => None,
    }
}
