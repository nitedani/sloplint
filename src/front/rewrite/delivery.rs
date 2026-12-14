//! Front-end auto-reorder synthesizer for `stale-snapshot-before-mutation`.
//!
//! Consumes the proven `ReorderPlan` from `front::local::delivery` and emits a byte-exact
//! `RewriteCandidate` moving the snapshot statement(s) immediately after the last mutation
//! statement while preserving indentation and surrounding comments.

use super::{FileRewriteCx, RewriteCandidate, TextReplacement, line_start, newline, valid_after_edits, with_semantic};
use crate::front::local::delivery::{ReorderPlan, StaleSnapshot, analyze_program};

/// Plain-data target identifying one reported `stale-snapshot-before-mutation` finding.
#[derive(Clone, Copy, Debug)]
pub struct DeliveryTarget {
    pub start: u32,
    pub end: u32,
}

/// Synthesize verified reorder candidates for all targeted findings in `cx`.
pub fn synthesize_file(cx: &FileRewriteCx<'_>, targets: &[DeliveryTarget]) -> Vec<Option<RewriteCandidate>> {
    if targets.is_empty() {
        return Vec::new();
    }
    with_semantic(cx.path, cx.text, |_prog, sem| {
        let hits = analyze_program(sem, cx.text);
        targets
            .iter()
            .map(|target| {
                let hit = hits.iter().find(|h| h.finding_span.start == target.start && h.finding_span.end == target.end)?;
                synthesize_one(cx, hit)
            })
            .collect()
    })
    .unwrap_or_else(|| vec![None; targets.len()])
}

fn synthesize_one(cx: &FileRewriteCx<'_>, hit: &StaleSnapshot) -> Option<RewriteCandidate> {
    let plan = hit.reorder.as_ref()?;
    let (start, end, replacement) = build_reorder_edit(cx.text, plan)?;
    if !valid_after_edits(cx.path, cx.text, &[(start, end, &replacement)]) {
        return None;
    }
    let step = format!("move `{}` snapshot of `{}` after `{}`", hit.dst_name, hit.src_display, hit.mutation_desc);
    Some(RewriteCandidate {
        strategy: "reorder-snapshot-after-mutation",
        step,
        edits: vec![TextReplacement { file: cx.file, start, end, text: replacement }],
        text: None,
        cascading: false,
    })
}

fn build_reorder_edit(text: &str, plan: &ReorderPlan) -> Option<(u32, u32, String)> {
    let move_start = plan.move_start as usize;
    let move_end = plan.move_end as usize;
    let intervening_start = plan.intervening_start as usize;
    let last_mut_end = plan.last_mut_end as usize;
    if move_start >= move_end || move_end > intervening_start || intervening_start >= last_mut_end || last_mut_end > text.len() {
        return None;
    }

    let ls = line_start(text, move_start);
    let prefix_blank = text[ls..move_start].bytes().all(|b| b == b' ' || b == b'\t');
    let move_line_end = line_end_inclusive(text, move_end);
    let last_mut_line_end = line_end_inclusive(text, last_mut_end);

    let next_limit = plan.next_stmt_start.map_or(text.len(), |n| n as usize);
    let line_oriented = prefix_blank && move_line_end <= intervening_start && last_mut_line_end <= next_limit;

    if line_oriented {
        let moved_chunk = &text[ls..move_line_end];
        let mut intervening_chunk = &text[move_line_end..last_mut_line_end];
        // Avoid leaving a redundant leading blank line directly after an opening `{`.
        if text[..ls].trim_end_matches([' ', '\t', '\r', '\n']).ends_with('{') {
            intervening_chunk = trim_leading_blank_lines(intervening_chunk);
        }
        let nl = newline(text);
        let replacement = if intervening_chunk.ends_with('\n') {
            format!("{intervening_chunk}{moved_chunk}")
        } else {
            let moved_trimmed = moved_chunk.trim_end_matches(['\r', '\n']);
            format!("{intervening_chunk}{nl}{moved_trimmed}")
        };
        return Some((ls as u32, last_mut_line_end as u32, replacement));
    }

    // Inline / single-line fallback (e.g. `const out = [...src]; src.push(1); return out;`).
    let move_semi_end = advance_past_semicolon(text, move_end, intervening_start);
    let last_mut_semi_end = advance_past_semicolon(text, last_mut_end, next_limit);
    let moved_raw = text[move_start..move_semi_end].trim();
    let intervening_raw = text[move_semi_end..last_mut_semi_end].trim();
    if moved_raw.is_empty() || intervening_raw.is_empty() {
        return None;
    }
    let sep = if intervening_raw.ends_with(';') || intervening_raw.ends_with('}') { " " } else { "; " };
    let replacement = format!("{intervening_raw}{sep}{moved_raw}");
    Some((move_start as u32, last_mut_semi_end as u32, replacement))
}

fn line_end_inclusive(text: &str, offset: usize) -> usize {
    let offset = offset.min(text.len());
    match text[offset..].find('\n') {
        Some(rel) => offset + rel + 1,
        None => text.len(),
    }
}

fn trim_leading_blank_lines(mut s: &str) -> &str {
    loop {
        if let Some(rest) = s.strip_prefix("\r\n") {
            s = rest;
        } else if let Some(rest) = s.strip_prefix('\n') {
            s = rest;
        } else {
            break;
        }
    }
    s
}

fn advance_past_semicolon(text: &str, mut end: usize, limit: usize) -> usize {
    let limit = limit.min(text.len());
    while end < limit && matches!(text.as_bytes()[end], b' ' | b'\t') {
        end += 1;
    }
    if end < limit && text.as_bytes()[end] == b';' {
        end += 1;
    }
    end
}
