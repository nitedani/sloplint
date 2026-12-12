use super::{Cx, assertion};
use crate::finding::Finding;
use crate::front::fingerprint;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, Expression};
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "tautological-assertion",
    summary: "An assertion that cannot fail: `expect(x).toBe(x)`, or a literal against an equal literal",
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
        let passes = match assertion(call) {
            Some(a) if EQUALITY.contains(&a.matcher) => {
                always_passes(cx, a.subject, a.arguments.first().and_then(Argument::as_expression), a.negated)
            }
            Some(a) if a.arguments.is_empty() => a.subject.and_then(|s| passes_alone(a.matcher, s)) == Some(!a.negated),
            Some(_) => continue,
            None => {
                let chain = super::callee_chain(&call.callee);
                let Some(matcher) = chain.last().filter(|m| ASSERT_EQUALITY.contains(m)) else { continue };
                if chain.first() != Some(&"assert") {
                    continue;
                }
                let argument = |i: usize| call.arguments.get(i).and_then(Argument::as_expression);
                always_passes(cx, argument(0), argument(1), matcher.starts_with("not"))
            }
        };
        if passes {
            out.push(cx.finding(&RULE, node.id(), "this assertion compares a value with itself or a constant".to_string()));
        }
    }
}

/// Two different constants always fail, as a deliberate `expect('reached').toBe(false)` does.
fn always_passes(cx: &Cx, subject: Option<&Expression>, expected: Option<&Expression>, negated: bool) -> bool {
    let (Some(subject), Some(expected)) = (subject, expected) else { return false };
    let same = same_expression(cx, subject, expected);
    if is_literal(subject) && is_literal(expected) { same != negated } else { same && !negated }
}

/// Whether `expect(literal).matcher()` passes, for the matchers that read nothing but the subject.
fn passes_alone(matcher: &str, literal: &Expression) -> Option<bool> {
    let literal = literal.get_inner_expression();
    let truthy = match literal {
        Expression::BooleanLiteral(b) => b.value,
        Expression::NumericLiteral(n) => n.value != 0.0 && !n.value.is_nan(),
        Expression::StringLiteral(s) => s.value.as_str() != Some(""),
        Expression::NullLiteral(_) => false,
        e if e.is_undefined() => false,
        _ => return None,
    };
    match matcher {
        "toBeTruthy" => Some(truthy),
        "toBeFalsy" => Some(!truthy),
        "toBeNull" => Some(literal.is_null()),
        "toBeUndefined" => Some(literal.is_undefined()),
        "toBeDefined" => Some(!literal.is_undefined()),
        _ => None,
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
