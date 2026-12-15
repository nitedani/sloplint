//! `if ('radius' in shape)` on a value typed with the repository's own types: the members are told
//! apart by which properties happen to exist. A discriminant (`kind: 'circle'`) says it outright,
//! and a `switch` on it is checked for every member.

use super::Cx;
use crate::finding::Finding;
use crate::model::FileKind;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{Expression, TSType, TSTypeAnnotation, TSTypeName};
use oxc_ast::{AstKind, AstType};
use oxc_semantic::NodeId;
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "in-narrowing",
    summary: "`'prop' in x` in a condition, where `x` is typed with a union or a type of this repository",
    help: "give the types a discriminant such as `kind`, and switch on it",
    profile: None,
    priority: Priority::P3,
    category: Category::Types,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.kind != FileKind::Source {
        return;
    }
    for node in cx.of_kind(AstType::BinaryExpression) {
        let AstKind::BinaryExpression(binary) = node.kind() else { continue };
        let (Expression::StringLiteral(property), Expression::Identifier(subject)) =
            (binary.left.get_inner_expression(), binary.right.get_inner_expression())
        else {
            continue;
        };
        if !binary.operator.is_in() || !in_condition(cx, node.id()) {
            continue;
        }
        let scoping = cx.semantic.scoping();
        let Some(symbol) = subject.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { continue };
        let annotation = match cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)) {
            AstKind::FormalParameter(p) => p.type_annotation.as_deref(),
            AstKind::VariableDeclarator(d) => d.type_annotation.as_deref(),
            _ => None,
        };
        let Some(typed) = annotation.and_then(|a| own_type(cx, a)) else { continue };
        let property = property.value.as_str().unwrap_or_default();
        let message = format!("`'{property}' in {}` tells {typed} apart by structure; switch on a discriminant instead", subject.name);
        out.push(cx.finding(&RULE, node.id(), message));
    }
}

/// The test of an `if` or a `?:`, through `!`, `&&` and `||`.
fn in_condition(cx: &Cx, node: NodeId) -> bool {
    let span = cx.semantic.nodes().kind(node).span();
    for (_, kind) in cx.ancestors(node) {
        let test = match kind {
            AstKind::LogicalExpression(_) | AstKind::UnaryExpression(_) | AstKind::ParenthesizedExpression(_) => continue,
            AstKind::IfStatement(s) => s.test.span(),
            AstKind::ConditionalExpression(c) => c.test.span(),
            _ => return false,
        };
        return test.start <= span.start && span.end <= test.end;
    }
    false
}

/// A union of the repository's types or of object types, or one type this file declares or
/// imports by a relative path; `unknown`, `object`, type parameters and outside types are left to `in`.
fn own_type(cx: &Cx, annotation: &TSTypeAnnotation) -> Option<String> {
    let typed = &annotation.type_annotation;
    let own = match typed {
        TSType::TSUnionType(union) => {
            let members: Vec<&TSType> =
                union.types.iter().filter(|t| !matches!(t, TSType::TSNullKeyword(_) | TSType::TSUndefinedKeyword(_))).collect();
            members.len() >= 2 && members.iter().all(|t| matches!(t, TSType::TSTypeLiteral(_)) || declared_here(cx, t))
        }
        t => declared_here(cx, t),
    };
    own.then(|| format!("`{}`", typed.span().source_text(cx.text())))
}

/// A type reference to an interface, alias or class of this file, or one imported by a relative path.
fn declared_here(cx: &Cx, t: &TSType) -> bool {
    let TSType::TSTypeReference(reference) = t else { return false };
    let TSTypeName::IdentifierReference(name) = &reference.type_name else { return false };
    let scoping = cx.semantic.scoping();
    let Some(symbol) = name.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { return false };
    let declaration = scoping.symbol_declaration(symbol);
    match cx.semantic.nodes().kind(declaration) {
        AstKind::TSTypeAliasDeclaration(_) | AstKind::TSInterfaceDeclaration(_) | AstKind::Class(_) => true,
        AstKind::ImportSpecifier(_) | AstKind::ImportDefaultSpecifier(_) => {
            cx.ancestors(declaration).any(|(_, kind)| matches!(kind, AstKind::ImportDeclaration(d) if d.source.value.starts_with('.')))
        }
        _ => false,
    }
}
