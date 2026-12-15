use super::Cx;
use crate::finding::Finding;
use crate::model::FileKind;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::Expression;
use oxc_ast::{AstKind, AstType};

pub static RULE: Rule = Rule {
    id: "console-log",
    summary: "`console.log(…)` in source code, outside scripts, command lines and examples",
    help: "use the project's logger, or remove the debugging output",
    profile: None,
    priority: Priority::P4,
    category: Category::Readability,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

/// Directories of programs whose output is the console: scripts, command lines, examples.
const CONSOLE_DIRS: &[&str] = &["scripts", "bin", "cli", "examples", "example", "demo", "demos"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let console_program = cx.text().starts_with("#!") || cx.path().as_str().split('/').rev().skip(1).any(|d| CONSOLE_DIRS.contains(&d));
    if cx.kind != FileKind::Source || console_program {
        return;
    }
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Expression::StaticMemberExpression(callee) = call.callee.get_inner_expression() else { continue };
        if callee.property.name == "log"
            && matches!(callee.object.get_inner_expression(), Expression::Identifier(id) if id.name == "console")
        {
            out.push(cx.finding(&RULE, node.id(), "`console.log` in source code".to_string()));
        }
    }
}
