//! The same string written over and over in one file's code: `'pending-review'` five times. One
//! typo among the copies is a silent bug; one named constant is one place to change.

use super::Cx;
use crate::finding::{Finding, Witness};
use crate::model::FileKind;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{Expression, TSLiteral};
use oxc_ast::{AstKind, AstType};
use oxc_semantic::NodeId;
use oxc_span::GetSpan;
use oxc_syntax::operator::UnaryOperator;
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "repeated-literal",
    summary: "A string of eight or more characters written five or more times in one file's functions",
    help: "name it once as a constant, or make it a member of a union type",
    profile: None,
    priority: Priority::P4,
    category: Category::Readability,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const MIN_LENGTH: usize = 8;
const MIN_COPIES: usize = 5;

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.kind != FileKind::Source {
        return;
    }
    // A member of a literal union the file declares is already named, and the checker reads every copy.
    let typed: BTreeSet<&str> = cx
        .nodes()
        .filter_map(|n| match n.kind() {
            AstKind::TSLiteralType(t) => match &t.literal {
                TSLiteral::StringLiteral(s) => s.value.as_str(),
                _ => None,
            },
            _ => None,
        })
        .collect();
    let mut copies: BTreeMap<&str, Vec<NodeId>> = BTreeMap::new();
    for node in cx.of_kind(AstType::StringLiteral) {
        let AstKind::StringLiteral(literal) = node.kind() else { continue };
        let Some(value) = literal.value.as_str() else { continue };
        if value.chars().count() < MIN_LENGTH || value.contains('/') || value.trim().is_empty() || typed.contains(value) {
            continue;
        }
        if cx.enclosing_function(node.id()).is_none() || names_something(cx, node.id()) {
            continue;
        }
        copies.entry(value).or_default().push(node.id());
    }
    for (value, nodes) in copies.into_iter().filter(|(_, nodes)| nodes.len() >= MIN_COPIES) {
        let message = format!("`'{value}'` is written {} times in this file; name it once", nodes.len());
        let mut finding = cx.finding(&RULE, nodes[0], message);
        finding.measure = nodes.len() as u32;
        for &other in &nodes[1..] {
            let span = cx.semantic.nodes().kind(other).span();
            finding.witness.push(Witness {
                path: cx.path().clone(),
                span: cx.span(span.start, span.end),
                note: "another copy".to_string(),
            });
        }
        out.push(finding);
    }
}

/// A string that names something rather than being data: a module, a key, a type, a JSX
/// attribute, a `case` label, `typeof`'s answer, a directive.
fn names_something(cx: &Cx, node: NodeId) -> bool {
    let span = cx.semantic.nodes().kind(node).span();
    let is = |e: &Expression| e.get_inner_expression().span() == span;
    match cx.parent(node).1 {
        AstKind::ImportDeclaration(_)
        | AstKind::ExportNamedDeclaration(_)
        | AstKind::ExportAllDeclaration(_)
        | AstKind::ImportExpression(_)
        | AstKind::TSExternalModuleReference(_)
        | AstKind::TSLiteralType(_)
        | AstKind::JSXAttribute(_)
        | AstKind::Directive(_) => true,
        AstKind::ObjectProperty(p) => p.key.span() == span,
        AstKind::PropertyDefinition(p) => p.key.span() == span,
        AstKind::MethodDefinition(m) => m.key.span() == span,
        AstKind::TSPropertySignature(p) => p.key.span() == span,
        AstKind::SwitchCase(c) => c.test.as_ref().is_some_and(is),
        AstKind::ComputedMemberExpression(m) => is(&m.expression),
        AstKind::CallExpression(call) => super::callee_name(&call.callee) == Some("require"),
        AstKind::BinaryExpression(b) => {
            let typeof_check =
                |e: &Expression| matches!(e.get_inner_expression(), Expression::UnaryExpression(u) if u.operator == UnaryOperator::Typeof);
            b.operator.is_in() || typeof_check(&b.left) || typeof_check(&b.right)
        }
        _ => false,
    }
}
