use super::Cx;
use crate::finding::{Finding, Witness};
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{CatchClause, Expression, Statement};
use oxc_ast::{AstKind, AstType};
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "log-and-rethrow",
    summary: "A `catch` that only logs the error and throws it again, under a caller that logs it too",
    help: "let the error go up unlogged, or handle it here; one failure should give one log",
    profile: None,
    priority: Priority::P3,
    category: Category::Errors,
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
    let scoping = cx.semantic.scoping();
    for node in cx.of_kind(AstType::CatchClause) {
        let AstKind::CatchClause(clause) = node.kind() else { continue };
        if !logs_and_rethrows(clause) {
            continue;
        }
        let Some(function) = cx.enclosing_function(node.id()) else { continue };
        let Some(symbol) = cx.function_symbol(function) else { continue };
        // A call of this function inside a `try` whose `catch` logs again.
        let outer = scoping.get_resolved_references(symbol).find_map(|r| {
            let call = cx.semantic.nodes().kind(r.node_id()).span();
            cx.ancestors(r.node_id()).take_while(|(_, k)| !super::is_function(k)).find_map(|(_, kind)| match kind {
                AstKind::TryStatement(t) if t.block.span.contains_inclusive(call) => {
                    let handler = t.handler.as_ref()?;
                    handler.body.body.iter().find(|s| logs(s)).map(GetSpan::span)
                }
                _ => None,
            })
        });
        let Some(outer) = outer else { continue };
        let mut finding = cx.finding(&RULE, node.id(), "this logs the error and throws it on to a caller that logs it again".to_string());
        finding.witness.push(Witness {
            path: cx.path().clone(),
            span: cx.span(outer.start, outer.end),
            note: "logged again here".to_string(),
        });
        out.push(finding);
    }
}

/// `catch (e) { console.error(…e…); throw e }` and nothing else.
fn logs_and_rethrows(clause: &CatchClause) -> bool {
    let Some(name) = clause.param.as_ref().and_then(|p| p.pattern.get_binding_identifier()).map(|id| id.name.as_str()) else {
        return false;
    };
    let [log, Statement::ThrowStatement(throw)] = clause.body.body.as_slice() else { return false };
    let mentions = match log {
        Statement::ExpressionStatement(s) => match &s.expression {
            Expression::CallExpression(c) => {
                c.arguments.iter().any(|a| matches!(a.as_expression(), Some(Expression::Identifier(id)) if id.name == name))
            }
            _ => false,
        },
        _ => false,
    };
    logs(log) && mentions && matches!(&throw.argument, Expression::Identifier(id) if id.name == name)
}

/// `console.error(…)`, `console.warn(…)` or `console.log(…)` as a statement.
fn logs(statement: &Statement) -> bool {
    let Statement::ExpressionStatement(s) = statement else { return false };
    let Expression::CallExpression(call) = &s.expression else { return false };
    let Expression::StaticMemberExpression(m) = &call.callee else { return false };
    matches!(&m.object, Expression::Identifier(o) if o.name == "console") && matches!(m.property.name.as_str(), "error" | "warn" | "log")
}
