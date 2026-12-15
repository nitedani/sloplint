use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::{AstKind, AstType};

pub static RULE: Rule = Rule {
    id: "rethrow-only-catch",
    summary: "`catch (e) { throw e }` and nothing else: a handler that adds no context",
    help: "drop the `catch`, keep any `try`/`finally`, or add context with `{ cause }`",
    profile: None,
    priority: Priority::P4,
    category: Category::Errors,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};
use oxc_ast::ast::{Expression, Statement};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.of_kind(AstType::TryStatement) {
        let AstKind::TryStatement(t) = node.kind() else { continue };
        let Some(handler) = &t.handler else { continue };
        let Some(param) = handler.param.as_ref().and_then(|p| p.pattern.get_binding_identifier()) else { continue };
        let rethrows = matches!(handler.body.body.as_slice(), [Statement::ThrowStatement(s)] if matches!(s.argument.get_inner_expression(), Expression::Identifier(id) if id.name == param.name));
        if rethrows {
            let span = handler.span;
            out.push(cx.text_finding(&RULE, span.start, span.end, &param.name, "this `catch` only throws the error again".to_string()));
        }
    }
}
