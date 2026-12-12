//! Reads `sloplint-ignore` directives from line, block, JSDoc and JSX comments, and finds the node
//! each one attaches to.

use super::fingerprint;
use super::local::Cx;
use crate::finding::MODULE_ANCHOR;
use crate::model::Suppression;
use oxc_ast::AstKind;
use oxc_ast::ast::Comment;
use oxc_semantic::NodeId;
use oxc_span::GetSpan;

const DIRECTIVE: &str = "sloplint-ignore";

pub fn directives(cx: &Cx) -> Vec<Suppression> {
    let text = cx.semantic.source_text();
    let mut out = Vec::new();
    for comment in cx.semantic.comments() {
        let body = comment.content_span().source_text(text);
        let Some((rules, reason)) = parse(body) else { continue };
        let target = target(cx, comment);
        let covers = match target {
            Some(node) => cx.semantic.nodes().kind(node).span(),
            None => comment.span,
        };
        out.push(Suppression {
            span: cx.span(comment.span.start, comment.span.end),
            rules,
            reason,
            covers: cx.span(covers.start, covers.end),
            anchor: target.map_or_else(|| MODULE_ANCHOR.to_string(), |n| fingerprint::anchor(cx.semantic, n)),
            text: body.trim().to_string(),
        });
    }
    out
}

/// `sloplint-ignore a, b: reason words` → (`[a, b]`, reason when it has two or more words).
fn parse(body: &str) -> Option<(Vec<String>, Option<String>)> {
    let body = body.trim_start_matches(|c: char| c == '*' || c.is_whitespace());
    let rest = body.strip_prefix(DIRECTIVE)?;
    if rest.chars().next().is_some_and(|c| !c.is_whitespace() && c != ':') {
        return None;
    }
    let (ids, reason) = match rest.split_once(':') {
        Some((ids, reason)) => (ids, Some(reason)),
        None => (rest, None),
    };
    let rules = ids.split(|c: char| c == ',' || c.is_whitespace()).filter(|s| !s.is_empty()).map(String::from).collect();
    let reason = reason
        .map(|r| r.split_whitespace().filter(|w| *w != "*").collect::<Vec<_>>())
        .filter(|words| words.len() >= 2)
        .map(|words| words.join(" "));
    Some((rules, reason))
}

/// A comment after code on its line covers the outermost node ending where that code ends; any
/// other comment covers the outermost node starting at the next token, after `}` in JSX.
fn target(cx: &Cx, comment: &Comment) -> Option<NodeId> {
    let text = cx.semantic.source_text();
    let line_start = text[..comment.span.start as usize].rfind('\n').map_or(0, |i| i + 1);
    let before = text[line_start..comment.span.start as usize].trim();
    let nodes = cx.semantic.nodes();
    let candidates = nodes.iter().filter(|n| !matches!(n.kind(), AstKind::Program(_)));
    if !before.is_empty() && before != "{" {
        let end = comment.attached_to;
        return candidates
            .filter(|n| n.kind().span().end == end)
            .min_by_key(|n| (n.kind().span().start, n.id()))
            .map(|n| n.id());
    }
    let mut next = comment.attached_to as usize;
    if before == "{" && text[next..].starts_with('}') {
        next += 1;
        next += text[next..].len() - text[next..].trim_start().len();
    }
    candidates
        .filter(|n| n.kind().span().start as usize == next)
        .max_by_key(|n| (n.kind().span().end, std::cmp::Reverse(n.id())))
        .map(|n| n.id())
}

#[cfg(test)]
mod tests {
    use super::parse;

    #[test]
    fn parses_rules_and_reason() {
        let (rules, reason) = parse(" sloplint-ignore a-rule, b-rule: the SDK lacks types").unwrap();
        assert_eq!(rules, ["a-rule", "b-rule"]);
        assert_eq!(reason.as_deref(), Some("the SDK lacks types"));
        assert_eq!(parse("* sloplint-ignore a-rule: one").unwrap().1, None);
        assert_eq!(parse(" sloplint-ignore a-rule").unwrap().1, None);
        assert!(parse(" sloplint-ignored a-rule: x y").is_none());
        assert!(parse(" see sloplint-ignore docs").is_none());
    }
}
