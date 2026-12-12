use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{AssignmentOperator, AssignmentTarget, Expression, Statement, VariableDeclarationKind};
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "early-let-mutation",
    summary: "`let x;` then `if (…) x = a; else x = b;`: a mutable binding for what is one expression",
    help: "declare it once: `const x = c ? a : b`, or a function that returns the value",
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

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let scoping = cx.semantic.scoping();
    for node in cx.nodes() {
        let AstKind::VariableDeclaration(declaration) = node.kind() else { continue };
        let [declarator] = declaration.declarations.as_slice() else { continue };
        if declaration.kind != VariableDeclarationKind::Let || declarator.init.is_some() {
            continue;
        }
        let Some(id) = declarator.id.get_binding_identifier() else { continue };
        let Some(symbol) = id.symbol_id.get() else { continue };
        let Some(siblings) = cx.sibling_statements(node.id()) else { continue };
        let Some(at) = siblings.iter().position(|s| s.span() == declaration.span) else { continue };
        let Some(Statement::IfStatement(branch)) = siblings.get(at + 1) else { continue };
        let Some(otherwise) = &branch.alternate else { continue };
        let name = id.name.as_str();
        let (Some(then), Some(other)) = (assigned(&branch.consequent, name), assigned(otherwise, name)) else { continue };
        let simple = [then, other].iter().all(|value| {
            let span = value.span();
            !matches!(value.without_parentheses(), Expression::ConditionalExpression(_))
                && !cx.nodes().any(|n| {
                    span.contains_inclusive(n.kind().span())
                        && (matches!(n.kind(), AstKind::AwaitExpression(_) | AstKind::YieldExpression(_))
                            || matches!(n.kind(), AstKind::IdentifierReference(r) if r.name == name))
                })
        });
        let home = cx.enclosing_function(node.id());
        let references: Vec<_> = scoping.get_resolved_references(symbol).collect();
        let writes = references.iter().filter(|r| r.is_write()).count();
        let read_after = references.iter().any(|r| r.is_read() && cx.semantic.nodes().kind(r.node_id()).span().start > branch.span.end);
        let captured = references.iter().any(|r| cx.enclosing_function(r.node_id()) != home);
        if simple && writes == 2 && read_after && !captured {
            let message = format!("`{name}` is assigned once in each branch of the `if` below and never again");
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}

/// The value of `name = value` when that is the branch's only statement.
fn assigned<'b, 'a>(branch: &'b Statement<'a>, name: &str) -> Option<&'b Expression<'a>> {
    let statement = match branch {
        Statement::BlockStatement(b) if b.body.len() == 1 => &b.body[0],
        Statement::BlockStatement(_) => return None,
        other => other,
    };
    let Statement::ExpressionStatement(s) = statement else { return None };
    let Expression::AssignmentExpression(a) = &s.expression else { return None };
    let AssignmentTarget::AssignmentTargetIdentifier(target) = &a.left else { return None };
    (a.operator == AssignmentOperator::Assign && target.name == name).then_some(&a.right)
}
