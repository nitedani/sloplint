use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::Expression;
use oxc_ast::{AstKind, AstType};
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "duplicate-store-factory",
    summary: "Two components in one file each building a store with the same `create*` factory inside `useMemo`",
    help: "create the store once, in the component that owns it, and pass it down",
    profile: None,
    priority: Priority::P2,
    category: Category::Duplication,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let mut seen: BTreeMap<&str, usize> = BTreeMap::new();
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Expression::Identifier(factory) = &call.callee else { continue };
        let is_factory = factory.name.strip_prefix("create").and_then(|r| r.chars().next()).is_some_and(char::is_uppercase);
        if !is_factory {
            continue;
        }
        let memo = cx
            .ancestors(node.id())
            .find(|(_, k)| matches!(k, AstKind::CallExpression(c) if super::callee_name(&c.callee) == Some("useMemo")));
        let Some((memo, _)) = memo else { continue };
        let Some(component) = cx.enclosing_function(memo) else { continue };
        match seen.get(factory.name.as_str()) {
            Some(first) if *first != component.index() => {
                let message = format!("another component in this file also builds a store with `{}`", factory.name);
                out.push(cx.finding(&RULE, node.id(), message));
            }
            Some(_) => {}
            None => {
                seen.insert(factory.name.as_str(), component.index());
            }
        }
    }
}
