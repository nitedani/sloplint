use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::{AstKind, AstType};

pub static RULE: Rule = Rule {
    id: "skipped-test",
    summary: "A skipped test or suite: `it.skip`, `test.skip`, `describe.skip`, `xit`, `xdescribe`, `xtest`, `test.fixme`",
    help: "fix and run the test, or delete it",
    profile: None,
    priority: Priority::P2,
    category: Category::Tests,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};
use super::callee_chain;
use oxc_ast::ast::{Argument, Expression};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if !cx.is_test() {
        return;
    }
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let chain = callee_chain(&call.callee);
        let skipped = match chain.as_slice() {
            [first, ..] if matches!(*first, "xit" | "xtest" | "xdescribe") => true,
            [first, rest @ ..] if matches!(*first, "it" | "test" | "describe") => rest.iter().any(|m| matches!(*m, "skip" | "fixme")),
            _ => false,
        };
        // `test.skip(browserName === 'webkit')` inside a test skips at runtime on a condition.
        let declares = call.arguments.iter().any(|a| {
            matches!(
                a.as_expression().map(Expression::get_inner_expression),
                Some(Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_))
            )
        }) || matches!(call.arguments.first(), Some(Argument::StringLiteral(_) | Argument::TemplateLiteral(_)));
        if skipped && declares {
            out.push(cx.finding(&RULE, node.id(), "this test is skipped, so it checks nothing".to_string()));
        }
    }
}
