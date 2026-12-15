use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::{AstKind, AstType};

pub static RULE: Rule = Rule {
    id: "local-symbol-key",
    summary: "A module-local `Symbol(…)` used as a key on `globalThis`, `window` or `global`: a second copy of the module makes its own symbol and misses the first one's value",
    help: "use `Symbol.for(…)` so every copy shares the key",
    profile: None,
    priority: Priority::P3,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};
use oxc_ast::ast::Expression;
use oxc_span::GetSpan;

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let scoping = cx.semantic.scoping();
    for node in cx.of_kind(AstType::ComputedMemberExpression) {
        let AstKind::ComputedMemberExpression(m) = node.kind() else { continue };
        let global = matches!(m.object.get_inner_expression(), Expression::Identifier(id) if matches!(id.name.as_str(), "globalThis" | "window" | "global" | "self" | "process"));
        let Expression::Identifier(key) = m.expression.get_inner_expression() else { continue };
        if !global {
            continue;
        }
        let Some(symbol) = key.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { continue };
        let local_symbol = matches!(cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)), AstKind::VariableDeclarator(d)
            if d.init.as_ref().is_some_and(|init| matches!(init.get_inner_expression(), Expression::CallExpression(c)
                if matches!(c.callee.get_inner_expression(), Expression::Identifier(s) if s.name == "Symbol"))));
        if local_symbol && !cx.is_exported(symbol) {
            let message = format!("`{}` is a new symbol in every copy of this module", key.name);
            out.push(cx.text_finding(&RULE, m.span.start, m.span.end, m.span().source_text(cx.text()), message));
        }
    }
}
