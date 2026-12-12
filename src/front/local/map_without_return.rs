use super::Cx;
use super::array_callback_return::callbacks;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::Statement;

pub static RULE: Rule = Rule {
    id: "map-without-return",
    summary: "A `.map`, `.filter`, `.find`, `.some`, `.every`, `.flatMap` or `.reduce` callback with a block body that returns nothing, or a `.map` whose result is thrown away",
    help: "return the value from the callback, or use `for…of` when nothing is built",
    profile: None,
    priority: Priority::P3,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for callback in callbacks(cx) {
        let method = callback.method;
        if matches!(method, "sort" | "toSorted") {
            continue;
        }
        if method == "map" && matches!(cx.parent(callback.call).1, AstKind::ExpressionStatement(_)) {
            let message = "the array this `.map` builds is thrown away".to_string();
            out.push(cx.finding(&RULE, callback.call, message));
            continue;
        }
        let Some(statements) = callback.body else { continue };
        if statements.is_empty() || matches!(statements.last(), Some(Statement::ThrowStatement(_))) {
            continue;
        }
        if callback.with_value + callback.bare == 0 {
            let message = format!("this `.{method}` callback returns nothing, so `.{method}` reads `undefined`");
            out.push(cx.finding(&RULE, callback.call, message));
        }
    }
}
