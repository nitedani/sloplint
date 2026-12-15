use super::{Cx, words};
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{Argument, Expression};
use oxc_ast::{AstKind, AstType};
use oxc_semantic::SymbolId;

pub static RULE: Rule = Rule {
    id: "rollback-array",
    summary: "An `undo`/`rollback`/`cleanups` array of closures replayed in a `catch`",
    help: "give the resource one owner that releases it (`using`, or one `try`/`finally`)",
    profile: None,
    priority: Priority::P3,
    category: Category::Errors,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const NAMES: &[&str] = &["undo", "undos", "rollback", "rollbacks", "unsend", "cleanups", "compensations"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.of_kind(AstType::VariableDeclarator) {
        let AstKind::VariableDeclarator(d) = node.kind() else { continue };
        let Some(id) = d.id.get_binding_identifier() else { continue };
        let is_array = matches!(d.init.as_ref().map(|e| e.get_inner_expression()), Some(Expression::ArrayExpression(_)));
        if !is_array || !words(&id.name).iter().any(|w| NAMES.contains(&w.as_str())) {
            continue;
        }
        let Some(symbol) = id.symbol_id.get() else { continue };
        if receives_closures(cx, symbol) && replayed_in_catch(cx, symbol) {
            out.push(cx.finding(&RULE, node.id(), format!("`{}` collects closures to replay on failure", id.name)));
        }
    }
}

fn member_use<'c, 'a>(cx: &'c Cx<'_, 'a>, symbol: SymbolId) -> impl Iterator<Item = (oxc_semantic::NodeId, AstKind<'a>)> + 'c {
    cx.semantic.scoping().get_resolved_references(symbol).map(move |r| (r.node_id(), cx.parent(r.node_id()).1))
}

fn receives_closures(cx: &Cx, symbol: SymbolId) -> bool {
    member_use(cx, symbol).any(|(id, parent)| {
        let AstKind::StaticMemberExpression(m) = parent else { return false };
        let (_, AstKind::CallExpression(call)) = cx.parent(cx.parent(id).0) else { return false };
        m.property.name == "push"
            && call.arguments.iter().any(|a| matches!(a, Argument::ArrowFunctionExpression(_) | Argument::FunctionExpression(_)))
    })
}

fn replayed_in_catch(cx: &Cx, symbol: SymbolId) -> bool {
    cx.semantic.scoping().get_resolved_references(symbol).any(|r| {
        let replayed = match cx.parent(r.node_id()).1 {
            AstKind::ForOfStatement(_) => true,
            AstKind::StaticMemberExpression(m) => matches!(m.property.name.as_str(), "forEach" | "reverse" | "map" | "splice"),
            _ => false,
        };
        replayed && cx.ancestors(r.node_id()).any(|(_, k)| matches!(k, AstKind::CatchClause(_)))
    })
}
