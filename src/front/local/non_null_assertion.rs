use super::Cx;
use crate::finding::{Finding, Level};
use crate::rules::{Category, Priority, Rule, Run};
use oxc_ast::AstKind;

pub static RULE: Rule = Rule {
    id: "non-null-assertion",
    summary: "A non-null assertion `x!`: the compiler takes the author's word that it is present",
    help: "assert it with a message, or type it as present at its source",
    default: [Level::Warn; 2],
    priority: Priority::P3,
    category: Category::Types,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        if let AstKind::TSNonNullExpression(_) = node.kind() {
            out.push(cx.finding(&RULE, node.id(), "`!` asserts this is present without checking".to_string()));
        }
    }
}
