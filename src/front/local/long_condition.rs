use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::{AstKind, AstType};
use oxc_span::GetSpan;
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "long-condition",
    summary: "An `if` test with more than three `&&` or `||` operators",
    help: "name the parts as `const` booleans, or split the branch",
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

const MAX_OPERATORS: usize = 3;

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let mut operators: BTreeMap<usize, (oxc_semantic::NodeId, usize)> = BTreeMap::new();
    for node in cx.of_kind(AstType::LogicalExpression) {
        let AstKind::LogicalExpression(e) = node.kind() else { continue };
        if e.operator.is_coalesce() {
            continue;
        }
        let statement = cx.ancestors(node.id()).find(|(_, k)| super::is_function(k) || is_statement(k));
        if let Some((id, AstKind::IfStatement(s))) = statement
            && s.test.span().contains_inclusive(e.span)
        {
            operators.entry(id.index()).or_insert((id, 0)).1 += 1;
        }
    }
    for (id, count) in operators.into_values().filter(|(_, n)| *n > MAX_OPERATORS) {
        let message = format!("this condition joins {} parts with `&&`/`||`", count + 1);
        out.push(cx.finding(&RULE, id, message));
    }
}

fn is_statement(kind: &AstKind) -> bool {
    matches!(
        kind,
        AstKind::IfStatement(_)
            | AstKind::ExpressionStatement(_)
            | AstKind::ReturnStatement(_)
            | AstKind::VariableDeclaration(_)
            | AstKind::WhileStatement(_)
            | AstKind::ForStatement(_)
            | AstKind::DoWhileStatement(_)
            | AstKind::ThrowStatement(_)
    )
}
