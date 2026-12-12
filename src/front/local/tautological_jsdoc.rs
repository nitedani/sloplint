use super::{Cx, comment_lines, words};
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;

pub static RULE: Rule = Rule {
    id: "tautological-jsdoc",
    summary: "A JSDoc `@param` or `@returns` whose description only repeats the name",
    help: "delete the tag, or say what the name cannot: units, ranges, who owns it",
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

const FILLER: &[&str] = &["the", "a", "an", "of", "to", "for", "given", "be", "is", "that", "this"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for (comment, body) in cx.comments() {
        if !comment.is_jsdoc() {
            continue;
        }
        let function = cx.commented_node(comment).and_then(|n| documented_name(cx, n));
        let tags: Vec<String> = comment_lines(body)
            .into_iter()
            .filter_map(|line| {
                let (tag, rest) = line.split_once(char::is_whitespace).unwrap_or((line, ""));
                let (name, description) = match tag {
                    "@param" | "@arg" | "@argument" => param(rest)?,
                    "@returns" | "@return" => (function?, strip_type(rest)),
                    _ => return None,
                };
                repeats(name, description).then(|| tag.to_string())
            })
            .collect();
        if !tags.is_empty() {
            let message = format!("this JSDoc's {} only repeats the name", tags.join(", "));
            out.push(cx.comment_finding(&RULE, comment, message));
        }
    }
}

/// `{T} name - description` → (`name`, `description`).
fn param(rest: &str) -> Option<(&str, &str)> {
    let rest = strip_type(rest);
    let (name, description) = rest.split_once(char::is_whitespace)?;
    let name = name.trim_matches(|c| c == '[' || c == ']').split('=').next()?;
    Some((name.rsplit('.').next()?, description.trim_start_matches(['-', ' '])))
}

fn strip_type(rest: &str) -> &str {
    let rest = rest.trim();
    if !rest.starts_with('{') {
        return rest;
    }
    let mut depth = 0;
    for (i, c) in rest.char_indices() {
        match c {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    return rest[i + 1..].trim();
                }
            }
            _ => {}
        }
    }
    ""
}

fn repeats(name: &str, description: &str) -> bool {
    let named: Vec<String> = words(name).into_iter().map(singular).collect();
    let said: Vec<String> = words(description).into_iter().filter(|w| !FILLER.contains(&w.as_str())).map(singular).collect();
    !said.is_empty() && said.iter().all(|w| named.contains(w))
}

fn singular(word: String) -> String {
    match word.strip_suffix('s') {
        Some(stem) if stem.len() > 2 => stem.to_string(),
        _ => word,
    }
}

fn documented_name<'a>(cx: &Cx<'_, 'a>, node: oxc_semantic::NodeId) -> Option<&'a str> {
    let span = oxc_span::GetSpan::span(&cx.semantic.nodes().kind(node));
    cx.nodes().filter(|n| cx.within(n.id(), span)).find_map(|n| match n.kind() {
        AstKind::Function(_) | AstKind::ArrowFunctionExpression(_) => cx.function_name(n.id()),
        _ => None,
    })
}
