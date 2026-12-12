use super::Cx;
use crate::finding::{Finding, Level};
use crate::rules::{Category, Priority, Rule, Run};
use oxc_ast::AstKind;

pub static RULE: Rule = Rule {
    id: "single-use-alias",
    summary: "`const result = expr; return result`: a name that only carries the value to the next line",
    help: "return the expression itself",
    default: [Level::Warn; 2],
    priority: Priority::P4,
    category: Category::Readability,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};
use oxc_ast::ast::{BindingPattern, Expression, Statement, VariableDeclarationKind};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let scoping = cx.semantic.scoping();
    for node in cx.nodes() {
        let statements: &[Statement] = match node.kind() {
            AstKind::BlockStatement(b) => &b.body,
            AstKind::FunctionBody(b) => &b.statements,
            _ => continue,
        };
        for pair in statements.windows(2) {
            let [Statement::VariableDeclaration(d), Statement::ReturnStatement(r)] = pair else { continue };
            let [declarator] = d.declarations.as_slice() else { continue };
            let BindingPattern::BindingIdentifier(id) = &declarator.id else { continue };
            let returned =
                matches!(r.argument.as_ref().map(Expression::get_inner_expression), Some(Expression::Identifier(x)) if x.name == id.name);
            let once = id.symbol_id.get().is_some_and(|s| scoping.get_resolved_references(s).count() == 1);
            if d.kind == VariableDeclarationKind::Const
                && declarator.type_annotation.is_none()
                && declarator.init.is_some()
                && returned
                && once
            {
                let message = format!("`{}` is returned on the next line and nowhere else", id.name);
                out.push(cx.text_finding(&RULE, d.span.start, d.span.end, &id.name, message));
            }
        }
    }
}
