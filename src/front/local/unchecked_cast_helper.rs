use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;

pub static RULE: Rule = Rule {
    id: "unchecked-cast-helper",
    summary: "A small helper that only returns its `unknown`, `any` or untyped parameter cast to a type, `(x: unknown) => x as T`: a type guarantee no check backs",
    help: "check the value before giving it the type (a type guard or a schema), or cast at the one place that knows",
    profile: None,
    priority: Priority::P2,
    category: Category::Types,
    lane: Lane::Local,
    shadows: &["unsafe-type-assertion", "type-assertion"],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};
use super::{function_statements, is_function};
use crate::model::FileKind;
use oxc_ast::ast::{ArrowFunctionBody, Expression, Statement, TSType};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.kind != FileKind::Source {
        return;
    }
    for node in cx.nodes() {
        let kind = node.kind();
        if !is_function(&kind) {
            continue;
        }
        let params = match kind {
            AstKind::Function(f) => &f.params,
            AstKind::ArrowFunctionExpression(f) => &f.params,
            _ => continue,
        };
        let returned = match (&kind, function_statements(&kind)) {
            (_, Some(statements)) => match statements {
                [.., Statement::ReturnStatement(r)]
                    if statements.len() <= 3
                        && statements[..statements.len() - 1].iter().all(|s| matches!(s, Statement::VariableDeclaration(_))) =>
                {
                    r.argument.as_ref()
                }
                _ => None,
            },
            (AstKind::ArrowFunctionExpression(f), None) => match &f.body {
                ArrowFunctionBody::FunctionBody(_) => None,
                body => body.as_expression(),
            },
            _ => None,
        };
        let Some(Expression::TSAsExpression(cast)) = returned.map(Expression::without_parentheses) else { continue };
        if matches!(cast.type_annotation, TSType::TSUnknownKeyword(_) | TSType::TSAnyKeyword(_)) {
            continue;
        }
        let mut subject = cast.expression.get_inner_expression();
        if let Expression::TSAsExpression(inner) = subject {
            subject = inner.expression.get_inner_expression();
        }
        let Expression::Identifier(id) = subject else { continue };
        // Only a parameter that promises nothing: narrowing a typed one is `unsafe-type-assertion`'s, with types.
        let untyped = params.items.iter().any(|p| {
            p.pattern.get_binding_identifier().is_some_and(|b| b.name == id.name)
                && p.type_annotation
                    .as_ref()
                    .is_none_or(|t| matches!(t.type_annotation, TSType::TSUnknownKeyword(_) | TSType::TSAnyKeyword(_)))
        });
        if untyped {
            let message = format!("`{}` is cast to a type without any check", id.name);
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}
