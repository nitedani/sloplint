//! Synthesize verified maximal lossless-prefix upper-bound guards for `wire-identity-truncation-collision`.

use super::{RewriteCandidate, TextReplacement, valid_after_edits};
use crate::model::{FileId, GuardRewriteKind, GuardRewriteSite, Program};

/// Synthesize a crisp upper-bound guard insertion (`|| x > 0xffff` / `&& x <= 0xffff` for 16-bit,
/// or `|| x > 0xff` / `&& x <= 0xff` for 8-bit) and confirm the edited source parses cleanly.
pub fn synthesize_guard(program: &Program, file: FileId, site: &GuardRewriteSite, width_bits: u8) -> Option<RewriteCandidate> {
    let hex_bound = match width_bits {
        8 => "0xff",
        16 => "0xffff",
        _ => return None,
    };
    let expr = site.value_expr.trim();
    if expr.is_empty() {
        return None;
    }
    let path = &program.files[file].path;
    let text = program.snapshot.text(path)?;
    if (site.insert_at as usize) > text.len() || !text.is_char_boundary(site.insert_at as usize) {
        return None;
    }

    let (insertion, bound_label) = match site.kind {
        GuardRewriteKind::RejectOr => (format!(" || {expr} > {hex_bound}"), format!("{expr} > {hex_bound}")),
        GuardRewriteKind::AcceptAnd => (format!(" && {expr} <= {hex_bound}"), format!("{expr} <= {hex_bound}")),
    };

    if !valid_after_edits(path, text, &[(site.insert_at, site.insert_at, &insertion)]) {
        return None;
    }

    Some(RewriteCandidate {
        strategy: "wire-identity-lossless-prefix-guard",
        step: format!("Enforce `{bound_label}` at admission before {width_bits}-bit wire encoding"),
        edits: vec![TextReplacement { file, start: site.insert_at, end: site.insert_at, text: insertion.clone() }],
        text: Some(insertion),
        cascading: false,
    })
}
