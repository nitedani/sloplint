use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;

pub static RULE: Rule = Rule {
    id: "constant-parameter",
    summary: "A parameter of a function the file alone calls, three or more times, that every call passes the same literal",
    help: "drop the parameter and use the value inside the function",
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
use oxc_ast::ast::Argument;
use oxc_span::GetSpan;

const MIN_CALLS: usize = 3;

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.kind != crate::model::FileKind::Source {
        return;
    }
    for node in cx.nodes() {
        let kind = node.kind();
        let params = match &kind {
            AstKind::Function(f) if f.body.is_some() => &f.params,
            AstKind::ArrowFunctionExpression(f) => &f.params,
            _ => continue,
        };
        let Some(symbol) = cx.function_symbol(node.id()) else { continue };
        let Some(calls) = cx.only_calls(symbol).filter(|c| c.len() >= MIN_CALLS) else { continue };
        for (index, param) in params.items.iter().enumerate() {
            let Some(name) = param.pattern.get_binding_identifier().map(|id| id.name.as_str()) else { continue };
            let literal = |argument: Option<&Argument>| {
                argument
                    .and_then(Argument::as_expression)
                    .filter(|e| e.get_inner_expression().is_literal())
                    .map(|e| e.span().source_text(cx.text()))
            };
            let first = literal(calls[0].arguments.get(index));
            if first.is_some() && calls.iter().all(|c| literal(c.arguments.get(index)) == first) {
                let message = format!("every call passes `{}` as `{name}`", first.unwrap_or_default());
                let span = param.span;
                out.push(cx.text_finding(&RULE, span.start, span.end, name, message));
            }
        }
    }
}
