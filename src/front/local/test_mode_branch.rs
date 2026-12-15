use super::{Cx, is_env};
use crate::finding::Finding;
use crate::model::FileKind;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::Expression;
use oxc_ast::{AstKind, AstType};

pub static RULE: Rule = Rule {
    id: "test-mode-branch",
    summary: "Production code that asks whether it runs under a test: `NODE_ENV === 'test'`, `VITEST`, `JEST_WORKER_ID`, `PLAYWRIGHT`, `CYPRESS`, `IS_TEST`",
    help: "inject what the test needs (a clock, a client, a flag the caller passes) instead of behaving differently under test",
    profile: None,
    priority: Priority::P1,
    category: Category::Integrity,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

/// Variables only a test runner sets.
const RUNNER_VARIABLES: &[&str] = &["VITEST", "VITEST_WORKER_ID", "JEST_WORKER_ID", "PLAYWRIGHT", "PLAYWRIGHT_TEST", "CYPRESS", "IS_TEST"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.kind != FileKind::Source {
        return;
    }
    for node in cx.of_kind(AstType::StaticMemberExpression) {
        let AstKind::StaticMemberExpression(m) = node.kind() else { continue };
        if !is_env(&m.object) {
            continue;
        }
        let name = m.property.name.as_str();
        let test_mode = RUNNER_VARIABLES.contains(&name)
            || matches!(name, "NODE_ENV" | "MODE")
                && matches!(cx.parent(node.id()).1, AstKind::BinaryExpression(b) if b.operator.is_equality()
                    && [&b.left, &b.right].iter().any(|e| matches!(e.get_inner_expression(), Expression::StringLiteral(s) if s.value.as_str() == Some("test"))));
        if test_mode {
            out.push(cx.finding(&RULE, node.id(), format!("production code reads `{name}` to behave differently under test")));
        }
    }
}
