use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{Expression, TSType, TSTypeName};
use oxc_ast::{AstKind, AstType};
use oxc_span::{GetSpan, Span};
use oxc_syntax::operator::{LogicalOperator, UnaryOperator};

pub static RULE: Rule = Rule {
    id: "then-truthiness",
    summary: "`x.then` tested for truthiness to detect a promise, on a value whose type allows anything",
    help: "check `typeof x.then === 'function'`",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.of_kind(AstType::StaticMemberExpression) {
        let AstKind::StaticMemberExpression(member) = node.kind() else { continue };
        if member.property.name != "then" || !is_open_receiver(cx, &member.object) {
            continue;
        }
        let mut subject = node.id();
        let (mut parent_id, mut parent) = cx.parent(subject);
        while let AstKind::ChainExpression(_) = parent {
            subject = parent_id;
            (parent_id, parent) = cx.parent(subject);
        }
        let span = cx.semantic.nodes().kind(subject).span();
        let tested = match parent {
            AstKind::IfStatement(s) => is_within(&s.test, span),
            AstKind::WhileStatement(s) => is_within(&s.test, span),
            AstKind::DoWhileStatement(s) => is_within(&s.test, span),
            AstKind::ForStatement(s) => s.test.as_ref().is_some_and(|t| is_within(t, span)),
            AstKind::ConditionalExpression(e) => is_within(&e.test, span),
            AstKind::LogicalExpression(e) => e.operator != LogicalOperator::Coalesce,
            AstKind::UnaryExpression(e) => e.operator == UnaryOperator::LogicalNot,
            _ => false,
        };
        if tested {
            let message = "`.then` is tested for truthiness".to_string();
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}

/// A binding typed `any`, `unknown`, `object`, a type parameter, or a union with a promise, or one
/// with no annotation in a JavaScript file. A field named `then` on a declared type is not a check.
fn is_open_receiver(cx: &Cx, object: &Expression) -> bool {
    let Expression::Identifier(id) = object.get_inner_expression() else { return false };
    let scoping = cx.semantic.scoping();
    let Some(symbol) = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { return false };
    let annotation = match cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)) {
        AstKind::FormalParameter(p) => p.type_annotation.as_ref(),
        AstKind::VariableDeclarator(d) => d.type_annotation.as_ref(),
        _ => return false,
    };
    match annotation {
        Some(annotation) => is_open_type(cx, &annotation.type_annotation),
        None => cx.semantic.source_type().is_javascript(),
    }
}

fn is_open_type(cx: &Cx, ty: &TSType) -> bool {
    match ty {
        TSType::TSAnyKeyword(_) | TSType::TSUnknownKeyword(_) | TSType::TSObjectKeyword(_) => true,
        TSType::TSUnionType(union) => union.types.iter().any(|t| is_open_type(cx, t)),
        TSType::TSTypeReference(r) => match &r.type_name {
            TSTypeName::IdentifierReference(name) => {
                matches!(name.name.as_str(), "Promise" | "PromiseLike")
                    || name.reference_id.get().is_some_and(|r| {
                        let scoping = cx.semantic.scoping();
                        scoping.get_reference(r).symbol_id().is_some_and(|s| scoping.symbol_flags(s).is_type_parameter())
                    })
            }
            _ => false,
        },
        _ => false,
    }
}

fn is_within(test: &Expression, span: Span) -> bool {
    let test = test.span();
    test.start <= span.start && span.end <= test.end
}
