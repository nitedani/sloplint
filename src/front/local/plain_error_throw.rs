use super::Cx;
use crate::finding::{Finding, Level};
use crate::model::FileKind;
use crate::rules::{Category, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::Expression;

pub static RULE: Rule = Rule {
    id: "plain-error-throw",
    summary: "`throw new Error(…)` or `throw new TypeError(…)` in source code (`[policy] require_assert_usage`)",
    help: "state the invariant with the project's `assert`/`assertUsage` helpers",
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
        let AstKind::ThrowStatement(throw) = node.kind() else { continue };
        let Expression::NewExpression(new) = throw.argument.get_inner_expression() else { continue };
        let Expression::Identifier(class) = new.callee.get_inner_expression() else { continue };
        if matches!(class.name.as_str(), "Error" | "TypeError") {
            out.push(cx.finding(&RULE, node.id(), format!("this throws a plain `{}`", class.name)));
        }
    }
}
