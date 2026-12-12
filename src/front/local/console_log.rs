use super::Cx;
use crate::finding::{Finding, Level};
use crate::model::FileKind;
use crate::rules::{Category, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::Expression;

pub static RULE: Rule = Rule {
    id: "console-log",
    summary: "`console.log(…)` in source code (`[policy] no_console_log`)",
    help: "use the project's logger, or remove the debugging output",
    default: [Level::Off; 2],
    priority: Priority::P4,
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
        let Expression::StaticMemberExpression(callee) = call.callee.get_inner_expression() else { continue };
        if callee.property.name == "log"
            && matches!(callee.object.get_inner_expression(), Expression::Identifier(id) if id.name == "console")
        {
            out.push(cx.finding(&RULE, node.id(), "`console.log` in source code".to_string()));
        }
    }
}
