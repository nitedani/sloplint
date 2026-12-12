use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;

pub static RULE: Rule = Rule {
    id: "hoistable-inner-function",
    summary: "A named function of five or more lines declared inside another function, using nothing of it: it is rebuilt on every call and hides a reusable piece",
    help: "move it to module level",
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
use oxc_span::GetSpan;

const MIN_LINES: u32 = 5;

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let scoping = cx.semantic.scoping();
    for node in cx.nodes() {
        let AstKind::Function(f) = node.kind() else { continue };
        let (Some(id), Some(scope)) = (&f.id, f.scope_id.get()) else { continue };
        if !f.is_declaration() || cx.enclosing_function(node.id()).is_none() {
            continue;
        }
        let lines = cx.span(f.span.end, f.span.end).line - cx.span(f.span.start, f.span.start).line + 1;
        if lines < MIN_LINES {
            continue;
        }
        let captures = cx.nodes().any(|n| {
            if !f.span.contains_inclusive(n.kind().span()) {
                return false;
            }
            match n.kind() {
                AstKind::ThisExpression(_) => true,
                AstKind::IdentifierReference(r) => {
                    if r.name == "arguments" {
                        return true;
                    }
                    let Some(symbol) = r.reference_id.get().and_then(|rid| scoping.get_reference(rid).symbol_id()) else { return false };
                    let declared = scoping.symbol_scope_id(symbol);
                    declared != scoping.root_scope_id() && !scoping.scope_ancestors(declared).any(|s| s == scope)
                }
                _ => false,
            }
        });
        if !captures {
            out.push(cx.finding(&RULE, node.id(), format!("`{}` uses nothing of the function around it", id.name)));
        }
    }
}
