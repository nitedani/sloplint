use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{Argument, BindingPattern, Expression, ObjectPropertyKind};
use oxc_ast::{AstKind, AstType};
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "dropped-error-cause",
    summary: "A `catch` throws a new error that neither carries `{ cause }` nor mentions the caught one",
    help: "pass the caught error as `{ cause }` so its stack and message survive",
    profile: None,
    priority: Priority::P2,
    category: Category::Errors,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.of_kind(AstType::ThrowStatement) {
        let AstKind::ThrowStatement(throw) = node.kind() else { continue };
        let Expression::NewExpression(new) = throw.argument.get_inner_expression() else { continue };
        let clause = cx.ancestors(node.id()).take_while(|(_, k)| !super::is_function(k)).find_map(|(_, k)| match k {
            AstKind::CatchClause(c) => Some(c),
            _ => None,
        });
        let Some(clause) = clause else { continue };
        if new.arguments.iter().any(has_cause) {
            continue;
        }
        let caught = match clause.param.as_ref().map(|p| &p.pattern) {
            Some(BindingPattern::BindingIdentifier(id)) => id.symbol_id.get(),
            Some(_) => continue,
            None => None,
        };
        let mentioned = caught.is_some_and(|symbol| {
            let scoping = cx.semantic.scoping();
            if scoping.get_resolved_references(symbol).any(|r| cx.within(r.node_id(), new.span)) {
                return true;
            }
            // Also recognize 1-hop locals initialized from `caught` inside the catch body
            // (e.g. `const detail = errorMessage(err); throw new CustomError(detail)`).
            cx.in_span(clause.body.span).any(|n| {
                let AstKind::VariableDeclarator(d) = n.kind() else { return false };
                let Some(init) = &d.init else { return false };
                let Some(local_sym) = d.id.get_binding_identifier().and_then(|id| id.symbol_id.get()) else { return false };
                scoping.get_resolved_references(symbol).any(|r| cx.within(r.node_id(), init.span()))
                    && scoping.get_resolved_references(local_sym).any(|r| cx.within(r.node_id(), new.span))
            })
        });
        if !mentioned {
            let message = "this error replaces the caught one without `{ cause }`".to_string();
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}

fn has_cause(argument: &Argument) -> bool {
    let Some(Expression::ObjectExpression(object)) = argument.as_expression().map(|e| e.get_inner_expression()) else {
        return false;
    };
    object.properties.iter().any(|p| match p {
        ObjectPropertyKind::ObjectProperty(p) => super::key_name(&p.key) == Some("cause"),
        ObjectPropertyKind::SpreadProperty(_) => true,
        ObjectPropertyKind::MethodProperty(_) => false,
    })
}
