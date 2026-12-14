//! Synthesize verified transaction-ID session fallbacks for `transaction-id-lost`.

use super::{RewriteCandidate, TextReplacement, valid_after_edits};
use crate::model::{FileId, Program, TxRewriteSite};

/// Synthesize a `param ?? this.<txField>` (or `this.<txField>` for literal `undefined`) fallback
/// at the session's query sink and confirm the edited source parses cleanly.
pub fn synthesize_fallback(program: &Program, file: FileId, site: &TxRewriteSite, tx_field: &str) -> Option<RewriteCandidate> {
    if tx_field.is_empty() {
        return None;
    }
    let path = &program.files[file].path;
    let text = program.snapshot.text(path)?;
    let start = site.start as usize;
    let end = site.end as usize;
    if start > end || end > text.len() || !text.is_char_boundary(start) || !text.is_char_boundary(end) {
        return None;
    }

    let this_expr = format!("this.{tx_field}");
    let expr = site.expr_text.trim();
    let value = if expr.is_empty() { this_expr.clone() } else { format!("{expr} ?? {this_expr}") };
    let replacement = match &site.shorthand_prop {
        Some(key) => format!("{key}: {value}"),
        None => value.clone(),
    };

    if !valid_after_edits(path, text, &[(site.start, site.end, &replacement)]) {
        return None;
    }

    Some(RewriteCandidate {
        strategy: "transaction-id-session-fallback",
        step: format!("Fall back to `{this_expr}` via `{value}` so transaction-scoped queries keep their transaction ID"),
        edits: vec![TextReplacement { file, start: site.start, end: site.end, text: replacement }],
        text: Some(value),
        cascading: false,
    })
}
