use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::Statement;
use oxc_semantic::NodeId;
use oxc_span::GetSpan;
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "deep-nesting",
    summary: "Loops, branches, `switch` and `try` nested five or more deep inside one function",
    help: "return early from the outer levels, or give the inner loop or branch a function of its own",
    profile: None,
    priority: Priority::P3,
    category: Category::Readability,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: Some(4),
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let max = cx.max(&RULE);
    // Per function, its deepest control statement and that depth.
    let mut deepest: BTreeMap<NodeId, (u32, NodeId)> = BTreeMap::new();
    for node in cx.nodes() {
        if !is_control(cx, node.id(), &node.kind()) || is_guard(&node.kind()) {
            continue;
        }
        let mut depth = 1;
        let mut function = None;
        for (id, kind) in cx.ancestors(node.id()) {
            if super::is_function(&kind) {
                function = Some(id);
                break;
            }
            depth += u32::from(is_control(cx, id, &kind));
        }
        let Some(function) = function else { continue };
        let entry = deepest.entry(function).or_insert((0, node.id()));
        if depth > entry.0 {
            *entry = (depth, node.id());
        }
    }
    for (depth, node) in deepest.into_values().filter(|(depth, _)| *depth > max) {
        let mut finding = cx.finding(&RULE, node, format!("this is control flow nested {depth} deep in one function"));
        finding.content = xxhash_rust::xxh3::xxh3_64(finding.anchor.as_bytes());
        finding.measure = depth;
        out.push(finding);
    }
}

/// A statement that nests a level: an `if` other than an `else if`, a loop, a `switch` or a `try`.
fn is_control(cx: &Cx, id: NodeId, kind: &AstKind) -> bool {
    match kind {
        AstKind::IfStatement(s) => {
            !matches!(cx.parent(id).1, AstKind::IfStatement(parent) if parent.alternate.as_ref().is_some_and(|a| a.span() == s.span))
        }
        AstKind::ForStatement(_)
        | AstKind::ForInStatement(_)
        | AstKind::ForOfStatement(_)
        | AstKind::WhileStatement(_)
        | AstKind::DoWhileStatement(_)
        | AstKind::SwitchStatement(_)
        | AstKind::TryStatement(_) => true,
        _ => false,
    }
}

/// `if (x) return`: a guard at the deepest level is the flat way out, not another level.
fn is_guard(kind: &AstKind) -> bool {
    let AstKind::IfStatement(s) = kind else { return false };
    let leaves = |s: &Statement| {
        matches!(
            s,
            Statement::ReturnStatement(_) | Statement::ThrowStatement(_) | Statement::BreakStatement(_) | Statement::ContinueStatement(_)
        )
    };
    s.alternate.is_none()
        && match &s.consequent {
            Statement::BlockStatement(b) => b.body.len() == 1 && leaves(&b.body[0]),
            other => leaves(other),
        }
}
