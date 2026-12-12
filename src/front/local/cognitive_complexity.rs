//! Cognitive complexity: branches, loops and handlers weighted by how deeply they nest, one score
//! per function-like node. A nested function is scored on its own, starting one level deeper per
//! enclosing function, so nothing is counted twice.

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Expression, Statement};
use oxc_semantic::NodeId;
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "cognitive-complexity",
    summary: "A function whose cognitive complexity (branches, loops and handlers, weighted by nesting) is over `max`",
    help: "split it into named steps, return early, and flatten nested branches",
    profile: None,
    priority: Priority::P2,
    category: Category::Readability,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: Some(20),
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let max = cx.max(&RULE);
    for node in cx.nodes() {
        if !super::is_function(&node.kind()) || !has_body(&node.kind()) {
            continue;
        }
        let score = score(cx, node.id());
        if score > max {
            let mut finding = cx.finding(&RULE, node.id(), format!("cognitive complexity {score} is over {max}"));
            finding.content = xxhash_rust::xxh3::xxh3_64(finding.anchor.as_bytes());
            finding.measure = score;
            out.push(finding);
        }
    }
}

fn has_body(kind: &AstKind) -> bool {
    match kind {
        AstKind::Function(f) => f.body.is_some(),
        _ => true,
    }
}

/// The score of one function, not counting the functions nested in it.
pub fn score(cx: &Cx, function: NodeId) -> u32 {
    let nodes = cx.semantic.nodes();
    let base = cx.ancestors(function).filter(|(_, k)| super::is_function(k)).count() as u32;
    let own_name = cx.function_name(function);
    let first = function.index();
    let mut score = 0;
    for index in first + 1..nodes.len() {
        let id = NodeId::from_usize(index);
        if !nodes.ancestor_ids(id).any(|a| a == function) {
            break;
        }
        if nodes.ancestor_ids(id).take_while(|a| *a != function).any(|a| super::is_function(&nodes.kind(a))) {
            continue;
        }
        let kind = nodes.kind(id);
        let nested = || 1 + base + nesting(cx, id, function);
        score += match kind {
            AstKind::IfStatement(s) => {
                let else_if =
                    matches!(cx.parent(id).1, AstKind::IfStatement(p) if p.alternate.as_ref().is_some_and(|a| a.span() == s.span));
                let plain_else = matches!(&s.alternate, Some(a) if !matches!(a, Statement::IfStatement(_)));
                (if else_if { 1 } else { nested() }) + u32::from(plain_else)
            }
            AstKind::ConditionalExpression(_)
            | AstKind::SwitchStatement(_)
            | AstKind::ForStatement(_)
            | AstKind::ForInStatement(_)
            | AstKind::ForOfStatement(_)
            | AstKind::WhileStatement(_)
            | AstKind::DoWhileStatement(_)
            | AstKind::CatchClause(_) => nested(),
            AstKind::BreakStatement(s) => u32::from(s.label.is_some()),
            AstKind::ContinueStatement(s) => u32::from(s.label.is_some()),
            AstKind::LogicalExpression(e) if !e.operator.is_coalesce() => {
                let continues = matches!(cx.parent(id).1, AstKind::LogicalExpression(p) if p.operator == e.operator);
                u32::from(!continues)
            }
            AstKind::CallExpression(call) => {
                u32::from(matches!(&call.callee, Expression::Identifier(id) if Some(id.name.as_str()) == own_name))
            }
            _ => 0,
        };
    }
    score
}

/// How many branches, loops and handlers hold `node` inside `function`. An `else if` adds no
/// level beyond its own `if`.
fn nesting(cx: &Cx, node: NodeId, function: NodeId) -> u32 {
    let nodes = cx.semantic.nodes();
    let mut level = 0;
    let mut child = nodes.kind(node).span();
    for (id, kind) in cx.ancestors(node) {
        if id == function {
            break;
        }
        level += u32::from(match kind {
            AstKind::IfStatement(s) => {
                let else_if = matches!(&s.alternate, Some(Statement::IfStatement(a)) if a.span == child);
                s.test.span() != child && !else_if
            }
            AstKind::ConditionalExpression(e) => e.test.span() != child,
            AstKind::SwitchStatement(s) => s.discriminant.span() != child,
            AstKind::ForStatement(s) => s.body.span() == child,
            AstKind::ForInStatement(s) => s.body.span() == child,
            AstKind::ForOfStatement(s) => s.body.span() == child,
            AstKind::WhileStatement(s) => s.body.span() == child,
            AstKind::DoWhileStatement(s) => s.body.span() == child,
            AstKind::CatchClause(c) => c.body.span == child,
            _ => false,
        });
        child = kind.span();
    }
    level
}
