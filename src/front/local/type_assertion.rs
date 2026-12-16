use super::Cx;
use super::double_cast::{cast, inner_cast};
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Expression, Statement, TSType, TSTypeName};
use oxc_span::GetSpan;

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
        let widening_unknown = matches!(ty, TSType::TSUnknownKeyword(_));
        let double = matches!(ty, TSType::TSAnyKeyword(_) | TSType::TSNeverKeyword(_))
            || inner_cast(expression).is_some_and(|t| matches!(t, TSType::TSUnknownKeyword(_) | TSType::TSAnyKeyword(_)));
        if !is_const && !widening_unknown && !double && !guarded_unknown_record(cx, node.id(), expression, ty) {
            out.push(cx.finding(&RULE, node.id(), "this cast asserts a type the compiler cannot check".to_string()));
        }
    }
}

fn guarded_unknown_record(cx: &Cx, node: oxc_semantic::NodeId, expr: &Expression, ty: &TSType) -> bool {
    let is_rec = matches!(ty, TSType::TSTypeReference(r)
    if matches!(&r.type_name, TSTypeName::IdentifierReference(n) if n.name == "Record")
        && matches!(
            r.type_arguments.as_ref().map(|a| a.params.as_slice()).unwrap_or_default(),
            [TSType::TSStringKeyword(_), TSType::TSUnknownKeyword(_)]
        ));
    if !is_rec {
        return false;
    }
    let Expression::Identifier(target_id) = expr.get_inner_expression() else { return false };
    let target_name = target_id.name.as_str();
    let at = cx.semantic.nodes().kind(node).span().start;
    let mentions_typeof_object = |test: &Expression| {
        let s = test.span().source_text(cx.text());
        s.contains("typeof") && s.contains(target_name) && s.contains("object")
    };
    cx.ancestors(node).any(|(_, kind)| match kind {
        AstKind::IfStatement(i) => mentions_typeof_object(&i.test),
        AstKind::ConditionalExpression(c) => mentions_typeof_object(&c.test),
        AstKind::LogicalExpression(l) => mentions_typeof_object(&l.left),
        AstKind::BlockStatement(b) => b
            .body
            .iter()
            .take_while(|s| s.span().end <= at)
            .any(|s| matches!(s, Statement::IfStatement(i) if mentions_typeof_object(&i.test))),
        AstKind::FunctionBody(b) => b
            .statements
            .iter()
            .take_while(|s| s.span().end <= at)
            .any(|s| matches!(s, Statement::IfStatement(i) if mentions_typeof_object(&i.test))),
        _ => false,
    })
}
