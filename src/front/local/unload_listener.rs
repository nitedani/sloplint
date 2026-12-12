use super::Cx;
use crate::finding::Finding;
use crate::model::Profile;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{AssignmentTarget, Expression};

pub static RULE: Rule = Rule {
    id: "unload-listener",
    summary: "A `pagehide`, `beforeunload` or `unload` listener: a page-lifetime hook a library cannot own",
    help: "release resources where they are acquired; let the app own page lifecycle",
    profile: Some(Profile::Library),
    priority: Priority::P2,
    category: Category::Lifecycle,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const EVENTS: &[&str] = &["pagehide", "beforeunload", "unload"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        let event = match node.kind() {
            AstKind::CallExpression(call) if super::callee_name(&call.callee) == Some("addEventListener") => {
                match call.arguments.first().and_then(|a| a.as_expression()).map(|e| e.get_inner_expression()) {
                    Some(Expression::StringLiteral(s)) => s.value.as_str().filter(|e| EVENTS.contains(e)),
                    _ => None,
                }
            }
            AstKind::AssignmentExpression(e) => match &e.left {
                AssignmentTarget::StaticMemberExpression(m) => m.property.name.as_str().strip_prefix("on").filter(|e| EVENTS.contains(e)),
                _ => None,
            },
            _ => None,
        };
        if let Some(event) = event {
            out.push(cx.finding(&RULE, node.id(), format!("this listens for `{event}`")));
        }
    }
}
