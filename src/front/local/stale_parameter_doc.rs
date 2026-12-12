use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;

pub static RULE: Rule = Rule {
    id: "stale-parameter-doc",
    summary: "A JSDoc `@param` naming a parameter the function no longer has",
    help: "rename the tag to the parameter it documents, or remove it",
    profile: None,
    priority: Priority::P4,
    category: Category::Comments,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};
use super::is_function;

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for (comment, body) in cx.comments() {
        if !comment.is_jsdoc() {
            continue;
        }
        let Some(documented) = cx.commented_node(comment) else { continue };
        let Some(function) = descendants(cx, documented).find(|(_, k)| is_function(k)).map(|(id, _)| id) else { continue };
        let params = match cx.semantic.nodes().kind(function) {
            AstKind::Function(f) => &f.params,
            AstKind::ArrowFunctionExpression(f) => &f.params,
            _ => continue,
        };
        let names: Option<Vec<&str>> = params.items.iter().map(|p| p.pattern.get_binding_identifier().map(|id| id.name.as_str())).collect();
        let Some(mut names) = names else { continue };
        names.extend(params.rest.as_ref().and_then(|r| r.rest.argument.get_binding_identifier()).map(|id| id.name.as_str()));
        for tag in body.split("@param").skip(1) {
            let mut words = tag.split_whitespace();
            let mut name = words.next().unwrap_or("");
            if name.starts_with('{') {
                name = tag[tag.find('}').map_or(0, |i| i + 1)..].split_whitespace().next().unwrap_or("");
            }
            let name = name.trim_start_matches('[').trim_end_matches(']').split(['=', '.']).next().unwrap_or("").trim_start_matches("...");
            if !name.is_empty() && name.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '$') && !names.contains(&name) {
                let message = format!("`@param {name}` documents a parameter this function does not have");
                out.push(cx.comment_finding(&RULE, comment, message));
                break;
            }
        }
    }
}

/// A node and the nodes inside it: the node a JSDoc block sits on may hold the function, `export const f = () => …`.
fn descendants<'s, 'a>(cx: &'s Cx<'s, 'a>, node: oxc_semantic::NodeId) -> impl Iterator<Item = (oxc_semantic::NodeId, AstKind<'a>)> + 's {
    let span = oxc_span::GetSpan::span(&cx.semantic.nodes().kind(node));
    cx.nodes().filter(move |n| span.contains_inclusive(oxc_span::GetSpan::span(&n.kind()))).map(|n| (n.id(), n.kind()))
}
