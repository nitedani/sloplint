use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{BindingPattern, FormalParameters};

pub static RULE: Rule = Rule {
    id: "mixed-positional-options",
    summary: "An options-object parameter followed by another parameter: `(a, { b }, c)`",
    help: "put every optional input in the options object, last",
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

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let overloaded = cx.overloaded_names();
    for node in cx.functions() {
        let Some(params) = own_params(&node.kind()) else { continue };
        let last = params.items.len().saturating_sub(1);
        let options_then_more = params.items.iter().enumerate().any(|(i, p)| {
            let is_object_param = matches!(p.pattern, BindingPattern::ObjectPattern(_));
            let is_optional_object = p.optional || p.initializer.is_some();
            is_object_param && (i > 0 || is_optional_object) && (i < last || params.rest.is_some())
        });
        if options_then_more && !cx.signature_is_imposed(node.id(), &overloaded) {
            let message = "an options object comes before another parameter".to_string();
            let mut finding = cx.finding(&RULE, node.id(), message);
            finding.content = xxhash_rust::xxh3::xxh3_64(finding.anchor.as_bytes());
            out.push(finding);
        }
    }
}

/// The parameters of a function with a body.
pub fn own_params<'a>(kind: &AstKind<'a>) -> Option<&'a FormalParameters<'a>> {
    match kind {
        AstKind::Function(f) if f.body.is_some() => Some(&f.params),
        AstKind::ArrowFunctionExpression(f) => Some(&f.params),
        _ => None,
    }
}
