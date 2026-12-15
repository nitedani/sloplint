//! `'Hello ${name}'` in quotes: a template literal written with the wrong quotes, so the text
//! keeps `${name}` instead of the value.

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::{AstKind, AstType};

pub static RULE: Rule = Rule {
    id: "template-curly-in-string",
    summary: "`'Hello ${name}'` in single or double quotes where `name` is a variable in scope: the string keeps the placeholder text instead of the value",
    help: "use backticks: `Hello ${name}`",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let scoping = cx.semantic.scoping();
    let nodes = cx.semantic.nodes();
    for node in cx.of_kind(AstType::StringLiteral) {
        let AstKind::StringLiteral(literal) = node.kind() else { continue };
        let raw = literal.span.source_text(cx.text());
        if !raw.starts_with(['\'', '"']) {
            continue;
        }
        let scope = nodes.get_node(node.id()).scope_id();
        let Some(name) = placeholders(raw).find(|(_, root)| scoping.find_binding(scope, (*root).into()).is_some()).map(|(name, _)| name)
        else {
            continue;
        };
        let message = format!("`${{{name}}}` sits in a quoted string, so it stays as text; use backticks to insert `{name}`");
        out.push(cx.finding(&RULE, node.id(), message));
    }
}

/// Each unescaped `${name}` or `${name.field}` with the variable it starts from; `${ENV_VAR}`
/// names aside, which shell and config strings expand themselves.
fn placeholders(raw: &str) -> impl Iterator<Item = (&str, &str)> {
    raw.match_indices("${").filter_map(move |(at, _)| {
        if raw[..at].ends_with('\\') {
            return None;
        }
        let rest = &raw[at + 2..];
        let end = rest.find('}')?;
        let inner = &rest[..end];
        let root = inner.split('.').next()?;
        let identifier = root.chars().next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_' || c == '$')
            && root.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$')
            && inner.split('.').all(|part| !part.is_empty() && part.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$'));
        let shouting = root.chars().all(|c| !c.is_ascii_lowercase());
        (identifier && !shouting).then_some((inner, root))
    })
}
