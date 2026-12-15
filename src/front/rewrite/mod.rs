#![allow(dead_code, reason = "shared synthesis helpers consumed across rewrite submodules")]

//! Front-end semantic rewrite synthesis boundary.
//!
//! Only modules under `src/front/` may import `oxc_*` or `tsrs_*`. Everything returned from this
//! module is plain data (`RewriteCandidate` / `TextReplacement`) consumed by `src/plan/`.

pub mod arch;
pub mod async_ops;
pub mod batch_remove;
pub mod constructor_projection;
pub mod delivery;
pub mod expr_prune;
pub mod generated_encoder;
pub mod import_emission;
pub mod index_policy;
pub mod issue_path;
pub mod length_unit;
pub mod listener_dispatch;
pub mod literal_catalog;
pub mod regexp_language;
pub mod registry_contract;
pub mod response_encoding;
pub mod retry_protocol;
pub mod retry_snapshot;
pub mod safety;
pub mod sig_flow;
pub mod stable_sort;
pub mod transaction;
pub mod types;
pub mod wire_identity;

use crate::model::{FileFacts, FileId, RepoPath};
use oxc_allocator::Allocator;
use oxc_ast::ast::Program as AstProgram;
use oxc_semantic::{Semantic, SemanticBuilder};
use std::collections::BTreeSet;

/// One exact byte-range replacement in a single file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TextReplacement {
    pub file: FileId,
    pub start: u32,
    pub end: u32,
    pub text: String,
}

/// One candidate semantic fix synthesized from AST + whole-program intent.
#[derive(Clone, Debug)]
pub struct RewriteCandidate {
    /// Human-readable strategy identifier (used in `Proof::Semantic`).
    pub strategy: &'static str,
    /// Concise imperative headline shown in reports and HTML `Refactors`.
    pub step: String,
    /// Non-overlapping replacements (may span multiple files).
    pub edits: Vec<TextReplacement>,
    /// Optional synthesized snippet (e.g. extracted helper or union type).
    pub text: Option<String>,
    /// True when this rewrite can unlock downstream moves (e.g. `async-without-await`, `any-type`).
    pub cascading: bool,
}

/// Per-file read-only inputs passed from `src/plan/` into `src/front/rewrite/*`.
pub struct FileRewriteCx<'a> {
    pub file: FileId,
    pub path: &'a RepoPath,
    pub text: &'a str,
    pub facts: &'a FileFacts,
}

/// Parse one source file, build its Oxc `Semantic` table, and invoke `f` with both.
pub(super) fn with_semantic<R>(path: &RepoPath, text: &str, f: impl for<'a> FnOnce(&AstProgram<'a>, &Semantic<'a>) -> R) -> Option<R> {
    let allocator = Allocator::default();
    let parsed = crate::front::parse(&allocator, path, text);
    if !parsed.diagnostics.is_empty() {
        return None;
    }
    let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
    Some(f(&parsed.program, &semantic))
}

/// Apply non-overlapping byte replacements to `text` and verify the result parses with 0 Oxc errors.
pub(super) fn valid_after_edits(path: &RepoPath, text: &str, edits: &[(u32, u32, &str)]) -> bool {
    let Some(edited) = apply_edits(text, edits) else {
        return false;
    };
    if edited == text {
        return false;
    }
    let allocator = Allocator::default();
    crate::front::parse(&allocator, path, &edited).diagnostics.is_empty()
}

/// Apply non-overlapping byte edits to `text`, returning `None` if any range is out of bounds or overlaps.
pub(super) fn apply_edits(text: &str, edits: &[(u32, u32, &str)]) -> Option<String> {
    let mut sorted: Vec<(usize, usize, &str)> = edits.iter().map(|&(s, e, t)| (s as usize, e as usize, t)).collect();
    sorted.sort_by_key(|&(s, e, _)| (s, e));
    let mut out = String::with_capacity(text.len());
    let mut cursor = 0usize;
    for (start, end, replacement) in sorted {
        if start < cursor || start > end || end > text.len() || !text.is_char_boundary(start) || !text.is_char_boundary(end) {
            return None;
        }
        out.push_str(&text[cursor..start]);
        out.push_str(replacement);
        cursor = end;
    }
    out.push_str(&text[cursor..]);
    Some(out)
}

/// Leading whitespace indentation on the line containing `offset`.
pub(super) fn line_indent(text: &str, offset: usize) -> &str {
    let offset = offset.min(text.len());
    let line_start = text[..offset].rfind('\n').map_or(0, |i| i + 1);
    let rest = &text[line_start..];
    let len = rest.bytes().take_while(|b| *b == b' ' || *b == b'\t').count();
    &rest[..len]
}

/// Start of the line containing `offset`.
pub(super) fn line_start(text: &str, offset: usize) -> usize {
    let offset = offset.min(text.len());
    text[..offset].rfind('\n').map_or(0, |i| i + 1)
}

/// Expand a statement span to include its leading indentation and trailing newline for clean deletion.
pub(super) fn statement_deletion_bounds(text: &str, start: usize, end: usize) -> (usize, usize) {
    let ls = line_start(text, start);
    let prefix_blank = text[ls..start].bytes().all(|b| b == b' ' || b == b'\t');
    let mut del_end = end.min(text.len());
    while del_end < text.len() && matches!(text.as_bytes()[del_end], b' ' | b'\t' | b';') {
        del_end += 1;
    }
    if del_end < text.len() && text.as_bytes()[del_end] == b'\r' {
        del_end += 1;
    }
    if del_end < text.len() && text.as_bytes()[del_end] == b'\n' {
        del_end += 1;
        if prefix_blank {
            return (ls, del_end);
        }
    }
    (start, end.min(text.len()))
}

/// Safe module-top insertion offset after shebang, directives (`'use strict'`), and static imports.
pub(super) fn header_insert_offset(text: &str) -> usize {
    let mut offset = 0usize;
    for line in text.split_inclusive('\n') {
        let trimmed = line.trim();
        let keep = trimmed.is_empty()
            || trimmed.starts_with("#!")
            || trimmed.starts_with("'use ")
            || trimmed.starts_with("\"use ")
            || trimmed.starts_with("//")
            || trimmed.starts_with("/*")
            || trimmed.starts_with('*')
            || trimmed.starts_with("import ");
        if keep {
            offset += line.len();
        } else {
            break;
        }
    }
    offset
}

/// Synthesize a collision-free identifier not present in `used` or `text`.
pub(super) fn fresh_ident(used: &BTreeSet<String>, text: &str, base: &str) -> String {
    if !used.contains(base) && !contains_ident(text, base) {
        return base.to_string();
    }
    for n in 2..=999 {
        let cand = format!("{base}{n}");
        if !used.contains(&cand) && !contains_ident(text, &cand) {
            return cand;
        }
    }
    format!("{base}_slopzero")
}

/// Check whether `ident` appears as a whole identifier token in `text`.
pub(super) fn contains_ident(text: &str, ident: &str) -> bool {
    let bytes = text.as_bytes();
    let is_id = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'$';
    for (idx, _) in text.match_indices(ident) {
        let left_ok = idx == 0 || !is_id(bytes[idx - 1]);
        let right = idx + ident.len();
        let right_ok = right == bytes.len() || !is_id(bytes[right]);
        if left_ok && right_ok {
            return true;
        }
    }
    false
}

/// Detect dominant newline convention in `text`.
pub(super) fn newline(text: &str) -> &'static str {
    if text.contains("\r\n") { "\r\n" } else { "\n" }
}
