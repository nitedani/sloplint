//! Rules that pattern-match one file's syntax, and the context they share.

pub mod side_effect_ternary;
pub mod swallowed_error;
pub mod then_truthiness;
pub mod unused_binding;

use super::fingerprint;
use crate::finding::{Finding, RuleId, Span};
use crate::model::{JsxRuntime, RepoPath};
use crate::rules::Rule;
use oxc_ast::AstKind;
use oxc_semantic::{AstNode, NodeId, Semantic};
use oxc_span::GetSpan;

pub type LocalCheck = fn(&Cx<'_, '_>, &mut Vec<Finding>);

pub struct Cx<'s, 'a> {
    pub semantic: &'s Semantic<'a>,
    path: &'s RepoPath,
    lines: &'s LineIndex<'s>,
    pub jsx: JsxRuntime,
}

impl<'s, 'a> Cx<'s, 'a> {
    pub fn new(semantic: &'s Semantic<'a>, path: &'s RepoPath, lines: &'s LineIndex<'s>, jsx: JsxRuntime) -> Self {
        Cx { semantic, path, lines, jsx }
    }

    pub fn nodes(&self) -> impl Iterator<Item = &'s AstNode<'a>> {
        self.semantic.nodes().iter()
    }

    /// The nearest ancestor that is not a parenthesized expression.
    pub fn parent(&self, node: NodeId) -> (NodeId, AstKind<'a>) {
        let nodes = self.semantic.nodes();
        let mut id = nodes.parent_id(node);
        while let AstKind::ParenthesizedExpression(_) = nodes.kind(id) {
            id = nodes.parent_id(id);
        }
        (id, nodes.kind(id))
    }

    pub fn span(&self, start: u32, end: u32) -> Span {
        self.lines.span(start, end)
    }

    pub fn finding(&self, rule: &'static Rule, node: NodeId, message: String) -> Finding {
        let span = self.semantic.nodes().kind(node).span();
        Finding {
            rule: RuleId::of(rule),
            path: self.path.clone(),
            span: self.span(span.start, span.end),
            anchor: fingerprint::anchor(self.semantic, node),
            content: fingerprint::content(self.semantic, node),
            measure: 1,
            message,
            witness: Vec::new(),
        }
    }
}

/// Byte offset to 1-based line and column, columns counted in characters.
pub struct LineIndex<'t> {
    text: &'t str,
    starts: Vec<u32>,
}

impl<'t> LineIndex<'t> {
    pub fn new(text: &'t str) -> Self {
        let starts = std::iter::once(0)
            .chain(text.match_indices('\n').map(|(i, _)| i as u32 + 1))
            .collect();
        LineIndex { text, starts }
    }

    pub fn span(&self, start: u32, end: u32) -> Span {
        let line = self.starts.partition_point(|s| *s <= start);
        let line_start = self.starts[line - 1] as usize;
        let column = self.text.get(line_start..start as usize).map_or(0, |s| s.chars().count()) + 1;
        Span { start, end, line: line as u32, column: column as u32 }
    }
}
