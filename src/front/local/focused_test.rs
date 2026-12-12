use super::Cx;
use crate::finding::{Finding, Level};
use crate::rules::{Category, Priority, Rule, Run};
use oxc_ast::AstKind;

pub static RULE: Rule = Rule {
    id: "focused-test",
    summary: "`.only` on a test or suite, which silently skips every other test",
    help: "remove `.only`",
    default: [Level::Error; 2],
    priority: Priority::P1,
    category: Category::Tests,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const BLOCKS: &[&str] = &["it", "test", "describe", "context", "suite"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        let AstKind::StaticMemberExpression(member) = node.kind() else { continue };
        if member.property.name == "only" && super::root_name(&member.object).is_some_and(|r| BLOCKS.contains(&r)) {
            out.push(cx.finding(&RULE, node.id(), "`.only` skips every other test".to_string()));
        }
    }
}
