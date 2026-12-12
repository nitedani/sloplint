use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_semantic::NodeId;

pub static RULE: Rule = Rule {
    id: "callback-pyramid",
    summary: "Function literals passed as arguments, nested three deep",
    help: "flatten it: name the inner steps, use `await`, or a plain `for` loop",
    profile: None,
    priority: Priority::P3,
    category: Category::Readability,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const DEPTH: usize = 3;
/// Test-framework blocks nest by design.
const STRUCTURE: &[&str] = &["describe", "it", "test", "suite", "context", "beforeEach", "afterEach", "beforeAll", "afterAll", "bench"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        if !super::is_function(&node.kind()) || !counts(cx, node.id()) {
            continue;
        }
        let outer = cx.ancestors(node.id()).filter(|(id, k)| super::is_function(k) && counts(cx, *id)).count();
        if outer + 1 == DEPTH {
            let message = format!("this callback is nested {DEPTH} deep in other callbacks");
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}

fn counts(cx: &Cx, function: NodeId) -> bool {
    match cx.parent(function).1 {
        AstKind::CallExpression(call) => {
            cx.is_callback(function) && !super::root_name(&call.callee).is_some_and(|n| STRUCTURE.contains(&n))
        }
        AstKind::NewExpression(_) => true,
        _ => false,
    }
}
