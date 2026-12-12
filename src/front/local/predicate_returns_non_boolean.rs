use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;

pub static RULE: Rule = Rule {
    id: "predicate-returns-non-boolean",
    summary: "A function named `is*`, `has*`, `can*` or `should*` that is declared or written to return something other than a boolean",
    help: "return a boolean, or name the function after the value it returns",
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
use super::is_function;
use oxc_ast::ast::{Expression, TSType};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        let kind = node.kind();
        if !is_function(&kind) {
            continue;
        }
        let Some(name) = cx.function_name(node.id()) else { continue };
        let predicate =
            ["is", "has", "can", "should"].iter().any(|p| name.strip_prefix(p).is_some_and(|rest| rest.starts_with(char::is_uppercase)));
        if !predicate {
            continue;
        }
        let annotation = match &kind {
            AstKind::Function(f) => f.return_type.as_ref(),
            AstKind::ArrowFunctionExpression(f) => f.return_type.as_ref(),
            _ => None,
        };
        let declared = annotation.map(|t| &t.type_annotation).is_some_and(non_boolean_type);
        let returned = cx.nodes().any(|n| {
            matches!(n.kind(), AstKind::ReturnStatement(r) if r.argument.as_ref().is_some_and(non_boolean_literal))
                && cx.enclosing_function(n.id()) == Some(node.id())
        });
        if declared || annotation.is_none() && returned {
            out.push(cx.finding(&RULE, node.id(), format!("`{name}` reads as a yes/no question but returns something else")));
        }
    }
}

fn non_boolean_type(ty: &TSType) -> bool {
    match ty {
        // `string | undefined`: no member a boolean, one a value.
        TSType::TSUnionType(u) => {
            u.types.iter().any(non_boolean_type)
                && u.types.iter().all(|t| non_boolean_type(t) || matches!(t, TSType::TSUndefinedKeyword(_) | TSType::TSNullKeyword(_)))
        }
        _ => matches!(
            ty,
            TSType::TSStringKeyword(_)
                | TSType::TSNumberKeyword(_)
                | TSType::TSObjectKeyword(_)
                | TSType::TSTypeLiteral(_)
                | TSType::TSArrayType(_)
                | TSType::TSTupleType(_)
        ),
    }
}

fn non_boolean_literal(e: &Expression) -> bool {
    matches!(
        e.get_inner_expression(),
        Expression::StringLiteral(_)
            | Expression::NumericLiteral(_)
            | Expression::ObjectExpression(_)
            | Expression::ArrayExpression(_)
            | Expression::TemplateLiteral(_)
    )
}
