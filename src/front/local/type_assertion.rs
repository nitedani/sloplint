use super::Cx;
use super::double_cast::{cast, inner_cast};
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{TSType, TSTypeName};

pub static RULE: Rule = Rule {
    id: "type-assertion",
    summary: "An `as T` cast other than `as const`: the compiler takes the author's word for the type",
    help: "narrow with a check, use `satisfies`, or type the source",
    profile: None,
    priority: Priority::P4,
    category: Category::Types,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    for node in cx.nodes() {
        let Some((expression, ty)) = cast(&node.kind()) else { continue };
        let is_const =
            matches!(ty, TSType::TSTypeReference(r) if matches!(&r.type_name, TSTypeName::IdentifierReference(n) if n.name == "const"));
        let double = matches!(ty, TSType::TSAnyKeyword(_) | TSType::TSNeverKeyword(_))
            || inner_cast(expression).is_some_and(|t| matches!(t, TSType::TSUnknownKeyword(_) | TSType::TSAnyKeyword(_)))
            || (matches!(ty, TSType::TSUnknownKeyword(_))
                && matches!(cx.parent(node.id()).1, AstKind::TSAsExpression(_) | AstKind::TSTypeAssertion(_)));
        if !is_const && !double {
            out.push(cx.finding(&RULE, node.id(), "this cast asserts a type the compiler cannot check".to_string()));
        }
    }
}
