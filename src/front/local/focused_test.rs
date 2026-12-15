use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::{AstKind, AstType};

pub static RULE: Rule = Rule {
    id: "focused-test",
    summary: "`.only` on a test or suite, which silently skips every other test",
    help: "remove `.only`",
    profile: None,
    priority: Priority::P1,
    category: Category::Tests,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const BLOCKS: &[&str] = &["it", "test", "describe", "context", "suite"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.of_kind(AstType::StaticMemberExpression) {
        let AstKind::StaticMemberExpression(member) = node.kind() else { continue };
        if member.property.name == "only" && super::root_name(&member.object).is_some_and(|r| BLOCKS.contains(&r)) {
            out.push(cx.finding(&RULE, node.id(), "`.only` skips every other test".to_string()));
        }
    }
}
