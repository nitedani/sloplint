use super::{Cx, callee_chain};
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::{AstKind, AstType};

pub static RULE: Rule = Rule {
    id: "unawaited-async-assertion",
    summary: "`expect(…).resolves`, `expect(…).rejects`, `expect.poll(…)`, a Playwright web-first matcher or `assert.rejects(…)` neither awaited nor returned: the test ends before it checks anything",
    help: "`await` the assertion, or return it from the test",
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

/// Playwright's web-first matchers: they retry against the page and return a promise.
const PLAYWRIGHT_MATCHERS: &[&str] = &[
    "toBeAttached",
    "toBeChecked",
    "toBeDisabled",
    "toBeEditable",
    "toBeEmpty",
    "toBeEnabled",
    "toBeFocused",
    "toBeHidden",
    "toBeInViewport",
    "toBeOK",
    "toBeVisible",
    "toContainClass",
    "toContainText",
    "toHaveAccessibleDescription",
    "toHaveAccessibleErrorMessage",
    "toHaveAccessibleName",
    "toHaveAttribute",
    "toHaveCSS",
    "toHaveClass",
    "toHaveCount",
    "toHaveId",
    "toHaveJSProperty",
    "toHaveRole",
    "toHaveScreenshot",
    "toHaveText",
    "toHaveTitle",
    "toHaveURL",
    "toHaveValue",
    "toHaveValues",
    "toMatchAriaSnapshot",
    "toPass",
];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if !cx.is_test() {
        return;
    }
    let playwright = cx.of_kind(AstType::ImportDeclaration).any(|n| {
        matches!(n.kind(), AstKind::ImportDeclaration(d)
            if matches!(d.source.value.as_str(), Some("@playwright/test" | "playwright/test")))
    });
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let chain = callee_chain(&call.callee);
        let asynchronous = match chain.first() {
            Some(&"expect") => {
                chain.iter().any(|m| matches!(*m, "resolves" | "rejects"))
                    || matches!(chain.get(1), Some(&("poll" | "element"))) && chain.len() > 2
                    || playwright && chain.len() > 1 && chain.last().is_some_and(|m| PLAYWRIGHT_MATCHERS.contains(m))
            }
            Some(&"assert") => matches!(chain.get(1), Some(&("rejects" | "doesNotReject"))) && chain.len() == 2,
            _ => false,
        };
        if asynchronous && matches!(cx.parent(node.id()).1, AstKind::ExpressionStatement(_)) {
            let message = "this asynchronous assertion is not awaited, so the test passes before it runs".to_string();
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}
