use super::Cx;
use crate::finding::{Finding, Level};
use crate::model::FileKind;
use crate::rules::{Category, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::Expression;

pub static RULE: Rule = Rule {
    id: "then-chain",
    summary: "A `.then(…)` or `.catch(…)` chain in source code (`[policy] async_style = \"await-only\"`)",
    help: "`await` the promise inside an `async` function, with `try`/`catch` for its failure",
    default: [Level::Off; 2],
    priority: Priority::P3,
    category: Category::Policy,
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
    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Some(method) = chained(&call.callee) else { continue };
        // A chain is reported once, at its last link.
        let continued = matches!(cx.parent(node.id()).1, AstKind::StaticMemberExpression(m) if is_link(&m.property.name));
        if !continued {
            out.push(cx.finding(&RULE, node.id(), format!("this `.{method}` chain could be an `await`")));
        }
    }
}

fn chained<'a>(callee: &Expression<'a>) -> Option<&'a str> {
    let Expression::StaticMemberExpression(m) = callee.get_inner_expression() else { return None };
    is_link(&m.property.name).then_some(m.property.name.as_str())
}

fn is_link(name: &str) -> bool {
    matches!(name, "then" | "catch")
}
