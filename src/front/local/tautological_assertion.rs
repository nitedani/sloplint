use super::{Cx, assertion};
use crate::finding::Finding;
use crate::front::fingerprint;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, Expression};
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "tautological-assertion",
    summary: "An assertion that cannot fail or cannot pass: `expect(x).toBe(x)`, or a literal against a literal",
    help: "assert the value the code under test produces",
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

const EQUALITY: &[&str] = &["toBe", "toEqual", "toStrictEqual"];
const ASSERT_EQUALITY: &[&str] = &["equal", "strictEqual", "deepEqual", "deepStrictEqual", "notEqual", "notStrictEqual"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let (subject, expected) = match assertion(call) {
            Some(a) if EQUALITY.contains(&a.matcher) => (a.subject, a.arguments.first().and_then(Argument::as_expression)),
            Some(a) if a.arguments.is_empty() => (a.subject.filter(|s| is_literal(s)), a.subject),
            Some(_) => continue,
            None => {
                let chain = super::callee_chain(&call.callee);
                if chain.first() != Some(&"assert") || !chain.last().is_some_and(|m| ASSERT_EQUALITY.contains(m)) {
                    continue;
                }
                (call.arguments.first().and_then(Argument::as_expression), call.arguments.get(1).and_then(Argument::as_expression))
            }
        };
        let (Some(subject), Some(expected)) = (subject, expected) else { continue };
        let same = is_literal(subject) && is_literal(expected) || same_expression(cx, subject, expected);
        if same {
            out.push(cx.finding(&RULE, node.id(), "this assertion compares a value with itself or a constant".to_string()));
        }
    }
}

fn is_literal(e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::TemplateLiteral(t) => t.expressions.is_empty(),
        e => e.is_literal() || e.is_undefined(),
    }
}

/// Two copies of the same code that reads a value: a call in it may return a fresh result each
/// time, so `expect(hash(x)).toBe(hash(x))` tests determinism.
fn same_expression(cx: &Cx, a: &Expression, b: &Expression) -> bool {
    let (a, b) = (a.get_inner_expression(), b.get_inner_expression());
    let invokes = || {
        cx.nodes().any(|n| {
            let invocation = matches!(
                n.kind(),
                AstKind::CallExpression(_)
                    | AstKind::NewExpression(_)
                    | AstKind::AwaitExpression(_)
                    | AstKind::YieldExpression(_)
                    | AstKind::TaggedTemplateExpression(_)
            );
            invocation && a.span().contains_inclusive(n.kind().span())
        })
    };
    a.span() != b.span() && fingerprint::content(cx.semantic, a.node_id()) == fingerprint::content(cx.semantic, b.node_id()) && !invokes()
}
