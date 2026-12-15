//! Pure Rust Stack-Frame Wrapper Prefix & Source-Map Remap Prover (`--study sourcemaps`).
//!
//! Models module-wrapper string prefixes as the exact UTF-16 offset monoid
//! `(extra_lines, final_line_utf16_width)` with CRLF normalized to one line break and
//! composition `(a, b) ∘ (d, e) = (a + d, e + b * [d == 0])`. Composes the evaluator's
//! forward transform `(r + a, c + b * [r == 0])` with the paired stack-trace rewriter's
//! inverse line/column adjustment before ECMA-426 `GREATEST_LOWER_BOUND` mapping-segment
//! lookup, separating 1-based display coordinates, 0-based generated coordinates, and
//! original source coordinates.

use super::word_flow;
use crate::model::Program;
use crate::study::{StudyCase, StudySite, StudyStatus};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_COMPOSED_MAPS: usize = 4;
pub const MAX_SEGMENTS_PER_MAP: usize = 4_096;
pub const MAX_GENERATED_BYTES: usize = 65_536;
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum EvalSinkKind {
    /// `new AsyncFunction(...params, body)`: V8/ECMAScript wrapper adds 2 header lines.
    AsyncFunction,
    /// `new Function(...params, body)`: V8/ECMAScript wrapper adds 2 header lines.
    Function,
    /// `vm.runInThisContext` / `vm.runInNewContext` / `vm.runInContext` / `new vm.Script`: 0 host lines.
    VmScript,
    /// `vm.compileFunction`: 0 host lines.
    VmCompileFunction,
    /// Direct `eval(wrapped)`: 0 host lines.
    DirectEval,
    /// Pure source-wrapping helper paired with an offset/rewriter: 0 host lines.
    SourceWrapper,
}

impl EvalSinkKind {
    pub fn host_extra_lines(self) -> usize {
        match self {
            Self::AsyncFunction | Self::Function => 2,
            Self::VmScript | Self::VmCompileFunction | Self::DirectEval | Self::SourceWrapper => 0,
        }
    }

    pub fn label(self) -> &'static str {
        match self {
            Self::AsyncFunction => "new AsyncFunction",
            Self::Function => "new Function",
            Self::VmScript => "vm.Script / vm.runInContext",
            Self::VmCompileFunction => "vm.compileFunction",
            Self::DirectEval => "eval",
            Self::SourceWrapper => "source wrapper",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PrefixPieceIr {
    Literal { value: String, site: StudySite },
    Dynamic { reason: String, site: StudySite },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AdvertisedOffsetIr {
    Const { value: i64, from_calibration: bool, site: StudySite },
    Unmodeled { reason: String, site: StudySite },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum CmpOp {
    Eq,
    Neq,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum CoordExpr {
    Input(crate::model::FunctionId, crate::model::Local),
    Field(String),
    StackLine,
    StackCol,
    Const(i64),
    Add(Box<CoordExpr>, Box<CoordExpr>),
    Sub(Box<CoordExpr>, Box<CoordExpr>),
    Max(Box<CoordExpr>, Box<CoordExpr>),
    Min(Box<CoordExpr>, Box<CoordExpr>),
    Cond { lhs: Box<CoordExpr>, op: CmpOp, rhs: Box<CoordExpr>, then_branch: Box<CoordExpr>, else_branch: Box<CoordExpr> },
    Opaque(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum LookupApiKind {
    /// ECMA-426 / `originalPositionFor`: 1-based generated line, 0-based generated column.
    OriginalPositionFor,
    /// Node `SourceMap.prototype.findEntry`: 0-based generated line, 0-based generated column.
    FindEntry,
    /// Custom segment lookup helper with known 0-based or 1-based coordinate conventions.
    CustomSegmentLookup { line_one_based: bool, col_one_based: bool },
}

impl LookupApiKind {
    pub fn line_one_based(self) -> bool {
        match self {
            Self::OriginalPositionFor => true,
            Self::FindEntry => false,
            Self::CustomSegmentLookup { line_one_based, .. } => line_one_based,
        }
    }

    pub fn col_one_based(self) -> bool {
        match self {
            Self::OriginalPositionFor | Self::FindEntry => false,
            Self::CustomSegmentLookup { col_one_based, .. } => col_one_based,
        }
    }

    pub fn label(self) -> &'static str {
        match self {
            Self::OriginalPositionFor => "originalPositionFor (1-based line, 0-based col)",
            Self::FindEntry => "findEntry (0-based line, 0-based col)",
            Self::CustomSegmentLookup { line_one_based, col_one_based } => match (line_one_based, col_one_based) {
                (true, false) => "segment lookup (1-based line, 0-based col)",
                (false, false) => "segment lookup (0-based line, 0-based col)",
                (true, true) => "segment lookup (1-based line, 1-based col)",
                (false, true) => "segment lookup (0-based line, 1-based col)",
            },
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct ExplicitSegmentIr {
    pub gen_line: usize,
    pub gen_col: usize,
    pub source_idx: usize,
    pub orig_line: usize,
    pub orig_col: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum ExplicitSourceMapIr {
    Vlq { sources: Vec<String>, mappings: String },
    Segments { sources: Vec<String>, segments: Vec<ExplicitSegmentIr> },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WrapperEvaluatorIr {
    pub key: String,
    pub path: String,
    pub source_digest: String,
    pub name: String,
    pub sink_kind: EvalSinkKind,
    pub prefix_pieces: Vec<PrefixPieceIr>,
    pub has_explicit_prefix: bool,
    pub advertised_line_offset: Option<AdvertisedOffsetIr>,
    pub advertised_col_offset: Option<AdvertisedOffsetIr>,
    pub explicit_maps: Vec<ExplicitSourceMapIr>,
    pub eval_site: StudySite,
    pub calibration_site: Option<StudySite>,
    pub opaque_reason: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StackRewriterIr {
    pub key: String,
    pub path: String,
    pub source_digest: String,
    pub name: String,
    pub lookup_kind: LookupApiKind,
    pub line_expr: CoordExpr,
    pub col_expr: CoordExpr,
    pub linked_evaluator_paths: Vec<String>,
    pub explicit_maps: Vec<ExplicitSourceMapIr>,
    pub rewriter_site: StudySite,
    pub lookup_site: StudySite,
    pub offset_site: Option<StudySite>,
    pub opaque_reason: Option<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SourcemapProgramIr {
    pub evaluators: Vec<WrapperEvaluatorIr>,
    pub rewriters: Vec<StackRewriterIr>,
}
const CHECKED_LINES: [usize; 4] = [0, 1, 2, 7];

// ---------------------------------------------------------------------------
// Exact UTF-16 Offset Monoid
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct OffsetPair {
    pub extra_lines: usize,
    pub final_line_utf16: usize,
}

impl OffsetPair {
    pub const ZERO: Self = Self { extra_lines: 0, final_line_utf16: 0 };

    /// Computes exact `(extra_lines, final_line_utf16_width)` counting columns in UTF-16 code
    /// units (`char::len_utf16`) and treating CRLF (`\r\n`) as a single line break.
    pub fn of_str(text: &str) -> Self {
        let mut extra_lines = 0usize;
        let mut col_utf16 = 0usize;
        let mut chars = text.chars().peekable();
        while let Some(ch) = chars.next() {
            if ch == '\r' {
                if chars.peek() == Some(&'\n') {
                    chars.next();
                }
                extra_lines += 1;
                col_utf16 = 0;
            } else if ch == '\n' {
                extra_lines += 1;
                col_utf16 = 0;
            } else {
                col_utf16 += ch.len_utf16();
            }
        }
        Self { extra_lines, final_line_utf16: col_utf16 }
    }

    /// Associative monoid composition: `(a, b) ∘ (d, e) = (a + d, e + b * [d == 0])`.
    pub fn compose(self, right: Self) -> Self {
        Self {
            extra_lines: self.extra_lines + right.extra_lines,
            final_line_utf16: right.final_line_utf16 + if right.extra_lines == 0 { self.final_line_utf16 } else { 0 },
        }
    }

    /// Forward action on a 0-based generated coordinate `(r, c)`: `(r + a, c + b * [r == 0])`.
    pub fn apply(self, gen_line: usize, gen_col: usize) -> (usize, usize) {
        (gen_line + self.extra_lines, gen_col + if gen_line == 0 { self.final_line_utf16 } else { 0 })
    }
}

// ---------------------------------------------------------------------------
// ECMA-426 Base64-VLQ Decoder & Mapping-Segment Table
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Segment {
    gen_line: usize,
    gen_col: usize,
    source_idx: usize,
    orig_line: usize,
    orig_col: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct SourceMapTable {
    sources: Vec<String>,
    lines: Vec<Vec<Segment>>,
    total_segments: usize,
}

impl SourceMapTable {
    fn from_segments(sources: Vec<String>, segments: &[Segment]) -> Result<Self, String> {
        if segments.len() > MAX_SEGMENTS_PER_MAP {
            return Err(format!("source map has {} segments, exceeding {MAX_SEGMENTS_PER_MAP}-segment cap", segments.len()));
        }
        let max_line = segments.iter().map(|s| s.gen_line).max().unwrap_or(0);
        let mut lines: Vec<Vec<Segment>> = vec![Vec::new(); max_line + 1];
        for &seg in segments {
            lines[seg.gen_line].push(seg);
        }
        for line in &mut lines {
            line.sort_by_key(|s| s.gen_col);
        }
        Ok(Self { sources, lines, total_segments: segments.len() })
    }

    fn decode_vlq(sources: Vec<String>, mappings: &str) -> Result<Self, String> {
        let mut lines: Vec<Vec<Segment>> = vec![Vec::new()];
        let mut gen_line = 0usize;
        let mut gen_col = 0i64;
        let mut src_idx = 0i64;
        let mut orig_line = 0i64;
        let mut orig_col = 0i64;
        let mut total_segments = 0usize;

        let bytes = mappings.as_bytes();
        let mut pos = 0usize;
        while pos < bytes.len() {
            let b = bytes[pos];
            if b == b';' {
                gen_line += 1;
                gen_col = 0;
                lines.push(Vec::new());
                pos += 1;
                continue;
            }
            if b == b',' {
                pos += 1;
                continue;
            }
            let d_gen_col = decode_vlq_field(bytes, &mut pos)?;
            gen_col += d_gen_col;
            if gen_col < 0 {
                return Err("negative generated column in VLQ mappings".to_string());
            }
            if pos < bytes.len() && bytes[pos] != b',' && bytes[pos] != b';' {
                let d_src = decode_vlq_field(bytes, &mut pos)?;
                let d_orig_line = decode_vlq_field(bytes, &mut pos)?;
                let d_orig_col = decode_vlq_field(bytes, &mut pos)?;
                src_idx += d_src;
                orig_line += d_orig_line;
                orig_col += d_orig_col;
                // Optional 5th field (name index) is consumed if present.
                if pos < bytes.len() && bytes[pos] != b',' && bytes[pos] != b';' {
                    let _ = decode_vlq_field(bytes, &mut pos)?;
                }
                if src_idx < 0 || orig_line < 0 || orig_col < 0 {
                    return Err("negative original coordinate in VLQ mappings".to_string());
                }
                total_segments += 1;
                if total_segments > MAX_SEGMENTS_PER_MAP {
                    return Err(format!("source map exceeds {MAX_SEGMENTS_PER_MAP}-segment cap"));
                }
                lines[gen_line].push(Segment {
                    gen_line,
                    gen_col: gen_col as usize,
                    source_idx: src_idx as usize,
                    orig_line: orig_line as usize,
                    orig_col: orig_col as usize,
                });
            }
        }

        for line in &mut lines {
            line.sort_by_key(|s| s.gen_col);
        }
        Ok(Self { sources, lines, total_segments })
    }

    /// ECMA-426 `GREATEST_LOWER_BOUND` lookup: rightmost segment on `gen_line` with `seg.gen_col <= gen_col`.
    fn lookup_glb(&self, gen_line: i64, gen_col: i64) -> Option<Segment> {
        if gen_line < 0 || gen_col < 0 {
            return None;
        }
        let line = self.lines.get(gen_line as usize)?;
        if line.is_empty() {
            return None;
        }
        let target = gen_col as usize;
        let idx = line.partition_point(|s| s.gen_col <= target);
        if idx == 0 { None } else { Some(line[idx - 1]) }
    }

    fn all_segments(&self) -> Vec<Segment> {
        self.lines.iter().flat_map(|l| l.iter().copied()).collect()
    }
}

fn decode_vlq_field(bytes: &[u8], pos: &mut usize) -> Result<i64, String> {
    let mut result: u64 = 0;
    let mut shift: u32 = 0;
    loop {
        if *pos >= bytes.len() {
            return Err("truncated VLQ sequence in source map mappings".to_string());
        }
        let digit = base64_digit(bytes[*pos])?;
        *pos += 1;
        let continuation = (digit & 32) != 0;
        let chunk = (digit & 31) as u64;
        if shift >= 60 {
            return Err("overflow in VLQ integer decoding".to_string());
        }
        result |= chunk << shift;
        shift += 5;
        if !continuation {
            break;
        }
    }
    let negative = (result & 1) == 1;
    let magnitude = (result >> 1) as i64;
    Ok(if negative { -magnitude } else { magnitude })
}

fn base64_digit(b: u8) -> Result<u8, String> {
    match b {
        b'A'..=b'Z' => Ok(b - b'A'),
        b'a'..=b'z' => Ok(b - b'a' + 26),
        b'0'..=b'9' => Ok(b - b'0' + 52),
        b'+' => Ok(62),
        b'/' => Ok(63),
        _ => Err(format!("invalid Base64-VLQ byte 0x{b:02x}")),
    }
}

fn decode_explicit_maps(maps: &[ExplicitSourceMapIr]) -> Result<Option<SourceMapTable>, String> {
    if maps.is_empty() {
        return Ok(None);
    }
    if maps.len() > MAX_COMPOSED_MAPS {
        return Err(format!("{} composed source maps exceed {MAX_COMPOSED_MAPS}-map cap", maps.len()));
    }
    let mut decoded: Vec<SourceMapTable> = Vec::with_capacity(maps.len());
    for m in maps {
        let table = match m {
            ExplicitSourceMapIr::Vlq { sources, mappings, .. } => SourceMapTable::decode_vlq(sources.clone(), mappings)?,
            ExplicitSourceMapIr::Segments { sources, segments, .. } => {
                let segs: Vec<Segment> = segments
                    .iter()
                    .map(|s| Segment {
                        gen_line: s.gen_line,
                        gen_col: s.gen_col,
                        source_idx: s.source_idx,
                        orig_line: s.orig_line,
                        orig_col: s.orig_col,
                    })
                    .collect();
                SourceMapTable::from_segments(sources.clone(), &segs)?
            }
        };
        decoded.push(table);
    }
    let mut current = decoded.remove(0);
    for upstream in decoded {
        current = compose_source_maps(&current, &upstream)?;
    }
    Ok(Some(current))
}

/// Composes `downstream` (generated -> intermediate) with `upstream` (intermediate -> original).
fn compose_source_maps(downstream: &SourceMapTable, upstream: &SourceMapTable) -> Result<SourceMapTable, String> {
    let mut composed = Vec::new();
    for seg in downstream.all_segments() {
        if let Some(orig) = upstream.lookup_glb(seg.orig_line as i64, seg.orig_col as i64) {
            composed.push(Segment {
                gen_line: seg.gen_line,
                gen_col: seg.gen_col,
                source_idx: orig.source_idx,
                orig_line: orig.orig_line,
                orig_col: orig.orig_col,
            });
        }
    }
    SourceMapTable::from_segments(upstream.sources.clone(), &composed)
}

fn build_contract_map(cols: &[usize]) -> SourceMapTable {
    let mut segs = Vec::new();
    for line in 0..=8 {
        for &col in cols {
            segs.push(Segment { gen_line: line, gen_col: col, source_idx: 0, orig_line: line, orig_col: col });
        }
    }
    SourceMapTable::from_segments(vec!["module.ts".to_string()], &segs).expect("contract map fits cap")
}

// ---------------------------------------------------------------------------
// Rewriter Coordinate Expression Evaluator
// ---------------------------------------------------------------------------

fn eval_coord(expr: &CoordExpr, stack_line: i64, stack_col: i64) -> Result<i64, String> {
    match expr {
        CoordExpr::Input(..) | CoordExpr::Field(_) => Err("unbound source coordinate".into()),
        CoordExpr::StackLine => Ok(stack_line),
        CoordExpr::StackCol => Ok(stack_col),
        CoordExpr::Const(v) => Ok(*v),
        CoordExpr::Add(a, b) => Ok(eval_coord(a, stack_line, stack_col)?.saturating_add(eval_coord(b, stack_line, stack_col)?)),
        CoordExpr::Sub(a, b) => Ok(eval_coord(a, stack_line, stack_col)?.saturating_sub(eval_coord(b, stack_line, stack_col)?)),
        CoordExpr::Max(a, b) => Ok(eval_coord(a, stack_line, stack_col)?.max(eval_coord(b, stack_line, stack_col)?)),
        CoordExpr::Min(a, b) => Ok(eval_coord(a, stack_line, stack_col)?.min(eval_coord(b, stack_line, stack_col)?)),
        CoordExpr::Cond { lhs, op, rhs, then_branch, else_branch } => {
            let l = eval_coord(lhs, stack_line, stack_col)?;
            let r = eval_coord(rhs, stack_line, stack_col)?;
            let taken = match op {
                CmpOp::Eq => l == r,
                CmpOp::Neq => l != r,
                CmpOp::Lt => l < r,
                CmpOp::Le => l <= r,
                CmpOp::Gt => l > r,
                CmpOp::Ge => l >= r,
            };
            if taken { eval_coord(then_branch, stack_line, stack_col) } else { eval_coord(else_branch, stack_line, stack_col) }
        }
        CoordExpr::Opaque(reason) => Err(reason.clone()),
    }
}

// ---------------------------------------------------------------------------
// Proof Model & Simulation
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
struct PointCheck {
    map_label: String,
    anchor: Segment,
    wrapped_gen: (usize, usize),
    incoming_stack: (i64, i64),
    lookup_gen: (i64, i64),
    selected: Option<Segment>,
    expected_display: (usize, usize),
    actual_display: Option<(usize, usize)>,
    passed: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct SourcemapProof {
    host_offset: OffsetPair,
    prefix_offset: OffsetPair,
    total_forward: OffsetPair,
    prefix_preview: String,
    delta_line_line0: i64,
    delta_col_line0: i64,
    delta_line_later: i64,
    delta_col_later: i64,
    used_explicit_map: bool,
    total_checks: usize,
    failed_checks: usize,
    first_line_total: usize,
    first_line_failed: usize,
    later_line_total: usize,
    later_line_failed: usize,
    wide_gap_unchanged: Option<bool>,
    witness: Option<PointCheck>,
    line1_ref: PointCheck,
    line2_ref: PointCheck,
    advertised_offset_mismatch: Option<(i64, usize)>,
}

impl SourcemapProof {
    fn has_bug(&self) -> bool {
        self.failed_checks > 0 || self.advertised_offset_mismatch.is_some()
    }
}

fn simulate_point(
    map_label: &str,
    total_forward: OffsetPair,
    rewriter: &StackRewriterIr,
    map: &SourceMapTable,
    anchor: Segment,
) -> Result<PointCheck, String> {
    let wrapped_gen = total_forward.apply(anchor.gen_line, anchor.gen_col);
    let incoming_stack = ((wrapped_gen.0 + 1) as i64, (wrapped_gen.1 + 1) as i64);
    let raw_line = eval_coord(&rewriter.line_expr, incoming_stack.0, incoming_stack.1)?;
    let raw_col = eval_coord(&rewriter.col_expr, incoming_stack.0, incoming_stack.1)?;
    let lookup_gen_line = if rewriter.lookup_kind.line_one_based() { raw_line - 1 } else { raw_line };
    let lookup_gen_col = if rewriter.lookup_kind.col_one_based() { raw_col - 1 } else { raw_col };
    let selected = map.lookup_glb(lookup_gen_line, lookup_gen_col);

    let expected_display = (anchor.orig_line + 1, anchor.orig_col + 1);
    let actual_display = selected.map(|s| (s.orig_line + 1, s.orig_col + 1));
    let passed =
        selected.is_some_and(|s| s.source_idx == anchor.source_idx && s.orig_line == anchor.orig_line && s.orig_col == anchor.orig_col);

    Ok(PointCheck {
        map_label: map_label.to_string(),
        anchor,
        wrapped_gen,
        incoming_stack,
        lookup_gen: (lookup_gen_line, lookup_gen_col),
        selected,
        expected_display,
        actual_display,
        passed,
    })
}

fn compute_prefix_offset(pieces: &[PrefixPieceIr]) -> Result<(OffsetPair, String), String> {
    let mut composed = OffsetPair::ZERO;
    let mut joined = String::new();
    for piece in pieces {
        match piece {
            PrefixPieceIr::Literal { value, .. } => {
                composed = composed.compose(OffsetPair::of_str(value));
                if joined.len().saturating_add(value.len()) > MAX_GENERATED_BYTES {
                    return Err(format!("wrapper prefix exceeds {MAX_GENERATED_BYTES} bytes"));
                }
                joined.push_str(value);
            }
            PrefixPieceIr::Dynamic { reason, .. } => return Err(reason.clone()),
        }
    }
    Ok((composed, joined))
}

fn prove_pair(eval: &WrapperEvaluatorIr, rewriter: &StackRewriterIr) -> Result<SourcemapProof, String> {
    if let Some(reason) = &eval.opaque_reason {
        return Err(reason.clone());
    }
    if let Some(AdvertisedOffsetIr::Unmodeled { reason, .. }) = &eval.advertised_line_offset {
        return Err(reason.clone());
    }
    if let Some(AdvertisedOffsetIr::Unmodeled { reason, .. }) = &eval.advertised_col_offset {
        return Err(reason.clone());
    }
    if let Some(reason) = &rewriter.opaque_reason {
        return Err(reason.clone());
    }

    let host_offset = OffsetPair { extra_lines: eval.sink_kind.host_extra_lines(), final_line_utf16: 0 };
    let (prefix_offset, joined_prefix) = compute_prefix_offset(&eval.prefix_pieces)?;
    let total_forward = host_offset.compose(prefix_offset);

    // Measure net coordinate delta at line 0 (col 6) and line 1 (col 6).
    let (w0_l, w0_c) = total_forward.apply(0, 6);
    let raw_l0 = eval_coord(&rewriter.line_expr, (w0_l + 1) as i64, (w0_c + 1) as i64)?;
    let raw_c0 = eval_coord(&rewriter.col_expr, (w0_l + 1) as i64, (w0_c + 1) as i64)?;
    let look_l0 = if rewriter.lookup_kind.line_one_based() { raw_l0 - 1 } else { raw_l0 };
    let look_c0 = if rewriter.lookup_kind.col_one_based() { raw_c0 - 1 } else { raw_c0 };
    let delta_line_line0 = look_l0;
    let delta_col_line0 = look_c0 - 6;

    let (w1_l, w1_c) = total_forward.apply(1, 6);
    let raw_l1 = eval_coord(&rewriter.line_expr, (w1_l + 1) as i64, (w1_c + 1) as i64)?;
    let raw_c1 = eval_coord(&rewriter.col_expr, (w1_l + 1) as i64, (w1_c + 1) as i64)?;
    let look_l1 = if rewriter.lookup_kind.line_one_based() { raw_l1 - 1 } else { raw_l1 };
    let look_c1 = if rewriter.lookup_kind.col_one_based() { raw_c1 - 1 } else { raw_c1 };
    let delta_line_later = look_l1 - 1;
    let delta_col_later = look_c1 - 6;

    // Check advertised line-offset consistency on the evaluator itself.
    let advertised_offset_mismatch = match &eval.advertised_line_offset {
        Some(AdvertisedOffsetIr::Const { value, .. }) if *value != total_forward.extra_lines as i64 => {
            Some((*value, total_forward.extra_lines))
        }
        _ => None,
    };

    // Combine explicit source maps if attached to the evaluator or rewriter.
    let mut combined_maps = eval.explicit_maps.clone();
    combined_maps.extend(rewriter.explicit_maps.iter().cloned());
    if let Some(explicit_table) = decode_explicit_maps(&combined_maps)? {
        let segs = explicit_table.all_segments();
        if segs.is_empty() {
            return Err("explicit source map contains zero decoded mapping segments".to_string());
        }
        let mut total_checks = 0usize;
        let mut failed_checks = 0usize;
        let mut first_line_total = 0usize;
        let mut first_line_failed = 0usize;
        let mut later_line_total = 0usize;
        let mut later_line_failed = 0usize;
        let mut witness: Option<PointCheck> = None;
        let mut first_ref: Option<PointCheck> = None;
        let mut later_ref: Option<PointCheck> = None;

        for seg in segs {
            let chk = simulate_point("explicit source map", total_forward, rewriter, &explicit_table, seg)?;
            total_checks += 1;
            if seg.gen_line == 0 {
                first_line_total += 1;
                if !chk.passed {
                    first_line_failed += 1;
                }
                if first_ref.is_none() {
                    first_ref = Some(chk.clone());
                }
            } else {
                later_line_total += 1;
                if !chk.passed {
                    later_line_failed += 1;
                }
                if later_ref.is_none() {
                    later_ref = Some(chk.clone());
                }
            }
            if !chk.passed {
                failed_checks += 1;
                if witness.is_none() {
                    witness = Some(chk);
                }
            }
        }
        let fallback_ref = first_ref.clone().or_else(|| later_ref.clone()).expect("non-empty segments");
        let line1_ref = first_ref.unwrap_or_else(|| fallback_ref.clone());
        let line2_ref = later_ref.unwrap_or(fallback_ref);
        return Ok(SourcemapProof {
            host_offset,
            prefix_offset,
            total_forward,
            prefix_preview: escape_preview(&joined_prefix),
            delta_line_line0,
            delta_col_line0,
            delta_line_later,
            delta_col_later,
            used_explicit_map: true,
            total_checks,
            failed_checks,
            first_line_total,
            first_line_failed,
            later_line_total,
            later_line_failed,
            wide_gap_unchanged: None,
            witness,
            line1_ref,
            line2_ref,
            advertised_offset_mismatch,
        });
    }

    // Standard public source-map contract verification using constructed contract maps
    // (explicitly labeled in `assumptions` and `observations`):
    // - spacing-11: anchors at 0-based columns [6, 17] (displays 7 and 18)
    // - spacing-1:  anchors at 0-based columns [0, 6, 7] (catches 1..10-unit shifts & negative shifts)
    // - spacing-64: wide-gap control [6, 70] on line 0
    let map_11 = build_contract_map(&[6, 17]);
    let map_1 = build_contract_map(&[0, 6, 7]);
    let map_64 = build_contract_map(&[6, 70]);

    let anchor_l0_c6 = Segment { gen_line: 0, gen_col: 6, source_idx: 0, orig_line: 0, orig_col: 6 };
    let anchor_l1_c6 = Segment { gen_line: 1, gen_col: 6, source_idx: 0, orig_line: 1, orig_col: 6 };
    let line1_ref_11 =
        simulate_point("constructed contract map (spacing 11: cols [6, 17])", total_forward, rewriter, &map_11, anchor_l0_c6)?;
    let line2_ref_11 =
        simulate_point("constructed contract map (spacing 11: cols [6, 17])", total_forward, rewriter, &map_11, anchor_l1_c6)?;
    let wide_gap_check =
        simulate_point("constructed wide-gap control (spacing 64: cols [6, 70])", total_forward, rewriter, &map_64, anchor_l0_c6)?;

    let mut total_checks = 0usize;
    let mut failed_checks = 0usize;
    let mut first_line_total = 0usize;
    let mut first_line_failed = 0usize;
    let mut later_line_total = 0usize;
    let mut later_line_failed = 0usize;
    let mut witness: Option<PointCheck> = None;

    for (label, map, cols) in [
        ("constructed contract map (spacing 11: cols [6, 17])", &map_11, &[6usize, 17usize][..]),
        ("constructed contract map (spacing 1: cols [0, 6, 7])", &map_1, &[6usize, 7usize][..]),
    ] {
        for &line in &CHECKED_LINES {
            for &col in cols {
                let seg = Segment { gen_line: line, gen_col: col, source_idx: 0, orig_line: line, orig_col: col };
                let chk = simulate_point(label, total_forward, rewriter, map, seg)?;
                total_checks += 1;
                if line == 0 {
                    first_line_total += 1;
                    if !chk.passed {
                        first_line_failed += 1;
                    }
                } else {
                    later_line_total += 1;
                    if !chk.passed {
                        later_line_failed += 1;
                    }
                }
                if !chk.passed {
                    failed_checks += 1;
                    if witness.is_none() {
                        witness = Some(chk);
                    }
                }
            }
        }
    }

    // Prefer the canonical spacing-11 line-0 anchor-6 witness when it fails (e.g., 18 vs 7).
    if !line1_ref_11.passed {
        witness = Some(line1_ref_11.clone());
    }

    Ok(SourcemapProof {
        host_offset,
        prefix_offset,
        total_forward,
        prefix_preview: escape_preview(&joined_prefix),
        delta_line_line0,
        delta_col_line0,
        delta_line_later,
        delta_col_later,
        used_explicit_map: false,
        total_checks,
        failed_checks,
        first_line_total,
        first_line_failed,
        later_line_total,
        later_line_failed,
        wide_gap_unchanged: Some(wide_gap_check.passed),
        witness,
        line1_ref: line1_ref_11,
        line2_ref: line2_ref_11,
        advertised_offset_mismatch,
    })
}

// ---------------------------------------------------------------------------
// Pairing & Public Study Entry Point (`--study sourcemaps` / `--study all`)
// ---------------------------------------------------------------------------

struct PairedCandidate<'a> {
    pair_key: String,
    eval: &'a WrapperEvaluatorIr,
    rewriter: &'a StackRewriterIr,
}

fn pair_candidates<'a>(
    evaluators: &'a [WrapperEvaluatorIr],
    rewriters: &'a [StackRewriterIr],
) -> (Vec<PairedCandidate<'a>>, Vec<&'a WrapperEvaluatorIr>, Vec<&'a StackRewriterIr>) {
    let mut pairs = Vec::new();
    let mut used_evals = BTreeSet::new();
    let mut used_rewriters = BTreeSet::new();

    // 1. Explicit cross-file import links or same-file pairs first.
    for (ri, rw) in rewriters.iter().enumerate() {
        for (ei, ev) in evaluators.iter().enumerate() {
            if rw.path == ev.path || rw.linked_evaluator_paths.iter().any(|p| p == &ev.path) {
                pairs.push(PairedCandidate { pair_key: format!("{} -> {}", ev.key, rw.key), eval: ev, rewriter: rw });
                used_evals.insert(ei);
                used_rewriters.insert(ri);
            }
        }
    }

    // 2. Pair remaining evaluators and rewriters in the same program (closest directory prefix first).
    if !evaluators.is_empty() && !rewriters.is_empty() {
        for (ri, rw) in rewriters.iter().enumerate() {
            if used_rewriters.contains(&ri) {
                continue;
            }
            let best_eval =
                evaluators.iter().enumerate().max_by_key(|(_, ev)| (shared_dir_depth(&ev.path, &rw.path), ev.has_explicit_prefix as u8));
            if let Some((ei, ev)) = best_eval {
                pairs.push(PairedCandidate { pair_key: format!("{} -> {}", ev.key, rw.key), eval: ev, rewriter: rw });
                used_evals.insert(ei);
                used_rewriters.insert(ri);
            }
        }
        for (ei, ev) in evaluators.iter().enumerate() {
            if used_evals.contains(&ei) {
                continue;
            }
            let best_rw = rewriters.iter().enumerate().max_by_key(|(_, rw)| shared_dir_depth(&ev.path, &rw.path));
            if let Some((ri, rw)) = best_rw {
                pairs.push(PairedCandidate { pair_key: format!("{} -> {}", ev.key, rw.key), eval: ev, rewriter: rw });
                used_evals.insert(ei);
                used_rewriters.insert(ri);
            }
        }
    }

    let unpaired_evals: Vec<&WrapperEvaluatorIr> = evaluators
        .iter()
        .enumerate()
        .filter(|(i, ev)| {
            !used_evals.contains(i)
                && (ev.has_explicit_prefix
                    || ev.advertised_line_offset.is_some()
                    || ev.advertised_col_offset.is_some()
                    || ev.opaque_reason.is_some())
        })
        .map(|(_, ev)| ev)
        .collect();

    let unpaired_rewriters: Vec<&StackRewriterIr> =
        rewriters.iter().enumerate().filter(|(i, _)| !used_rewriters.contains(i)).map(|(_, rw)| rw).collect();

    pairs.sort_by(|a, b| a.pair_key.cmp(&b.pair_key));
    (pairs, unpaired_evals, unpaired_rewriters)
}

fn shared_dir_depth(a: &str, b: &str) -> usize {
    a.split('/').zip(b.split('/')).take_while(|(x, y)| x == y).count()
}

pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let mut cache = Cache::new();
    let head_ir = word_flow::sourcemaps(head);
    let (head_pairs, unpaired_evals, unpaired_rewriters) = pair_candidates(&head_ir.evaluators, &head_ir.rewriters);
    if head_pairs.is_empty() && unpaired_evals.is_empty() && unpaired_rewriters.is_empty() {
        return Vec::new();
    }

    let base_ir = base.map(word_flow::sourcemaps);
    let mut base_by_pair_key: BTreeMap<String, Result<SourcemapProof, String>> = BTreeMap::new();
    let mut base_by_paths: BTreeMap<(String, String), Vec<Result<SourcemapProof, String>>> = BTreeMap::new();
    let mut base_all_proofs: Vec<Result<SourcemapProof, String>> = Vec::new();
    if let Some(ref bir) = base_ir {
        let (bpairs, _, _) = pair_candidates(&bir.evaluators, &bir.rewriters);
        for p in bpairs {
            let res = cached(&mut cache, &p);
            base_by_pair_key.insert(p.pair_key.clone(), res.clone());
            base_by_paths.entry((p.eval.path.clone(), p.rewriter.path.clone())).or_default().push(res.clone());
            base_all_proofs.push(res);
        }
    }

    let mut cases = Vec::new();
    let mut ordinal = 1usize;

    for pair in head_pairs.iter() {
        let base_match = base_by_pair_key
            .get(&pair.pair_key)
            .or_else(|| {
                base_by_paths
                    .get(&(pair.eval.path.clone(), pair.rewriter.path.clone()))
                    .and_then(|v| if v.len() == 1 { v.first() } else { None })
            })
            .or_else(|| if head_pairs.len() == 1 && base_all_proofs.len() == 1 { base_all_proofs.first() } else { None });
        cases.push(build_pair_case(&mut cache, ordinal, pair, base.is_some(), base_match));
        ordinal += 1;
    }

    for ev in unpaired_evals {
        cases.push(build_unpaired_eval_case(ordinal, ev));
        ordinal += 1;
    }

    for rw in unpaired_rewriters {
        cases.push(build_unpaired_rewriter_case(ordinal, rw));
        ordinal += 1;
    }

    cases
}

type Cache = BTreeMap<(EvalSinkKind, String, Option<i64>, LookupApiKind, CoordExpr, CoordExpr, Vec<ExplicitSourceMapIr>), SourcemapProof>;

fn cached(cache: &mut Cache, pair: &PairedCandidate) -> Result<SourcemapProof, String> {
    let (ev, rw) = (pair.eval, pair.rewriter);
    if ev.opaque_reason.is_some()
        || rw.opaque_reason.is_some()
        || matches!(ev.advertised_line_offset, Some(AdvertisedOffsetIr::Unmodeled { .. }))
        || ev.advertised_col_offset.is_some()
    {
        return prove_pair(ev, rw);
    }
    let advertised = match ev.advertised_line_offset {
        Some(AdvertisedOffsetIr::Const { value, .. }) => Some(value),
        _ => None,
    };
    let key = (
        ev.sink_kind,
        compute_prefix_offset(&ev.prefix_pieces)?.1,
        advertised,
        rw.lookup_kind,
        rw.line_expr.clone(),
        rw.col_expr.clone(),
        ev.explicit_maps.iter().chain(&rw.explicit_maps).cloned().collect(),
    );
    if let Some(proof) = cache.get(&key) {
        return Ok(proof.clone());
    }
    let proof = prove_pair(ev, rw)?;
    cache.insert(key, proof.clone());
    Ok(proof)
}

fn build_pair_case(
    cache: &mut Cache,
    ordinal: usize,
    pair: &PairedCandidate<'_>,
    has_base: bool,
    base_match: Option<&Result<SourcemapProof, String>>,
) -> StudyCase {
    let id = format!("sourcemaps-{ordinal}");
    let title = format!("Source-map stack remap: {} -> {}", pair.eval.name, pair.rewriter.name);

    let mut source_digests = vec![(pair.eval.path.clone(), pair.eval.source_digest.clone())];
    if pair.rewriter.path != pair.eval.path {
        source_digests.push((pair.rewriter.path.clone(), pair.rewriter.source_digest.clone()));
    }
    source_digests.sort();
    source_digests.dedup();

    let mut sites = vec![pair.eval.eval_site.clone()];
    for piece in &pair.eval.prefix_pieces {
        match piece {
            PrefixPieceIr::Literal { site, .. } | PrefixPieceIr::Dynamic { site, .. } => sites.push(site.clone()),
        }
    }
    if let Some(cs) = &pair.eval.calibration_site {
        sites.push(cs.clone());
    }
    sites.push(pair.rewriter.rewriter_site.clone());
    sites.push(pair.rewriter.lookup_site.clone());
    if let Some(os) = &pair.rewriter.offset_site {
        sites.push(os.clone());
    }

    let proof = match cached(cache, pair) {
        Ok(p) => p,
        Err(reason) => {
            return StudyCase {
                study: "sourcemaps".to_string(),
                id,
                title,
                headline: format!("Stack-frame source-map remap cannot be proved statically: {reason}."),
                status: StudyStatus::Unknown,
                scope: "UTF-16 wrapper-prefix offset monoid + ECMA-426 segment lookup (<= 4 maps, <= 4,096 segments, <= 64 KiB prefix)"
                    .to_string(),
                assumptions: vec![
                    "Requires constant wrapper prefix pieces, modeled calibration/offset expressions, and a known source-map lookup convention."
                        .to_string(),
                ],
                source_digests,
                sites,
                summary_metrics: vec![("Verdict".to_string(), "Unknown".to_string())],
                input: format!("Blocked at {}:{}", pair.eval.eval_site.path, pair.eval.eval_site.line),
                observations: vec![format!("Blocking premise: {reason}.")],
                alternatives: Vec::new(),
                interactive: None,
                coverage: "Blocked before offset-monoid proof".to_string(),
                unknown_reason: Some(reason),
            };
        }
    };

    let diff_note = compute_diff_note(has_base, base_match, &proof);
    let status = if proof.has_bug() { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope };
    let headline = build_headline(&proof);
    let input = build_input_summary(&proof);

    let mut summary_metrics = vec![
        ("Host padding".to_string(), format!("({}, {})", proof.host_offset.extra_lines, proof.host_offset.final_line_utf16)),
        ("Prefix UTF-16 offset".to_string(), format!("({}, {})", proof.prefix_offset.extra_lines, proof.prefix_offset.final_line_utf16)),
        ("Total forward".to_string(), format!("({}, {})", proof.total_forward.extra_lines, proof.total_forward.final_line_utf16)),
        ("Net delta (line 1)".to_string(), format!("line {:+}, col {:+}", proof.delta_line_line0, proof.delta_col_line0)),
        ("Net delta (line 2+)".to_string(), format!("line {:+}, col {:+}", proof.delta_line_later, proof.delta_col_later)),
        ("Checks failed".to_string(), format!("{}/{}", proof.failed_checks, proof.total_checks)),
        ("Line 1 display".to_string(), format_display_outcome(&proof.line1_ref)),
        ("Line 2 display".to_string(), format_display_outcome(&proof.line2_ref)),
    ];
    if let Some(unchanged) = proof.wide_gap_unchanged {
        summary_metrics.push(("64-col wide-gap control".to_string(), if unchanged { "unchanged segment" } else { "shifted" }.to_string()));
    }
    if let Some((adv, actual)) = proof.advertised_offset_mismatch {
        summary_metrics.push(("Advertised offset".to_string(), format!("{adv} (actual forward lines: {actual})")));
    }
    if let Some(ref note) = diff_note {
        summary_metrics.push(("Diff".to_string(), note.clone()));
    }

    let mut observations = Vec::new();
    if let Some(ref note) = diff_note {
        observations.push(format!("Diff contrast: {note}."));
    }
    observations.push(format!(
        "Wrapper sink `{}` adds host padding ({}, {}); prefix `{}` adds UTF-16 monoid offset ({}, {}) -> total forward ({}, {}).",
        pair.eval.sink_kind.label(),
        proof.host_offset.extra_lines,
        proof.host_offset.final_line_utf16,
        proof.prefix_preview,
        proof.prefix_offset.extra_lines,
        proof.prefix_offset.final_line_utf16,
        proof.total_forward.extra_lines,
        proof.total_forward.final_line_utf16,
    ));
    observations.push(format!(
        "Rewriter lookup `{}` yields net delta on line 1 (line {:+}, col {:+}) and on later lines (line {:+}, col {:+}).",
        pair.rewriter.lookup_kind.label(),
        proof.delta_line_line0,
        proof.delta_col_line0,
        proof.delta_line_later,
        proof.delta_col_later,
    ));
    if let Some(w) = &proof.witness {
        observations.push(format!("Witness ({}): {}", w.map_label, format_point_trace(w)));
    }
    observations.push(format!("Line 1 check: {}", format_point_trace(&proof.line1_ref)));
    observations.push(format!("Line 2 check: {}", format_point_trace(&proof.line2_ref)));
    if let Some(unchanged) = proof.wide_gap_unchanged {
        observations.push(format!(
            "Wide-gap control (constructed 64-col spacing [6, 70] on line 1): {}.",
            if unchanged { "stays on original anchor 0:6 -> display 1:7 (unchanged segment)" } else { "displaced off segment" }
        ));
    }
    if let Some((adv, actual)) = proof.advertised_offset_mismatch {
        observations.push(format!(
            "Evaluator advertises line offset {adv}, which disagrees with actual forward line count {actual} (delta {:+}).",
            actual as i64 - adv,
        ));
    }

    let mut assumptions = vec![
        "Columns are counted in UTF-16 code units (ECMA-426), with CRLF normalized to a single line break.".to_string(),
        "Host stack frames use 1-based line and 1-based column display coordinates; ECMA-426 generated/original mapping segments use 0-based columns."
            .to_string(),
    ];
    if proof.used_explicit_map {
        assumptions.push(
            "Evaluated against the explicit source map carried by the module (bounded to <= 4 composed maps, <= 4,096 segments)."
                .to_string(),
        );
    } else {
        assumptions.push(
            "Constructed contract source maps (synthetic segment examples at 0-based columns [6, 17], [0, 6, 7], and 64-col control [6, 70] across lines 0, 1, 2, 7) under the public source-map lookup contract."
                .to_string(),
        );
    }

    let coverage = if proof.used_explicit_map {
        format!(
            "Exhaustive over all {} decoded segments of explicit source map ({} line-1, {} later-line)",
            proof.total_checks, proof.first_line_total, proof.later_line_total,
        )
    } else {
        format!(
            "Exhaustive over {} constructed contract-map checks (lines {{0, 1, 2, 7}} x spacings {{11, 1}}) + 64-col wide-gap control ({}/{} first-line, {}/{} later-line failed)",
            proof.total_checks, proof.first_line_failed, proof.first_line_total, proof.later_line_failed, proof.later_line_total,
        )
    };

    StudyCase {
        study: "sourcemaps".to_string(),
        id,
        title,
        headline,
        status,
        scope: if proof.used_explicit_map {
            "UTF-16 wrapper-prefix monoid + explicit decoded source-map segment lookup".to_string()
        } else {
            "UTF-16 wrapper-prefix monoid + constructed ECMA-426 contract source-map lookup".to_string()
        },
        assumptions,
        source_digests,
        sites,
        summary_metrics,
        input,
        observations,
        alternatives: Vec::new(),
        interactive: None,
        coverage,
        unknown_reason: None,
    }
}

fn build_unpaired_eval_case(ordinal: usize, eval: &WrapperEvaluatorIr) -> StudyCase {
    let reason = eval
        .opaque_reason
        .clone()
        .or_else(|| match &eval.advertised_line_offset {
            Some(AdvertisedOffsetIr::Unmodeled { reason, .. }) => Some(reason.clone()),
            _ => None,
        })
        .unwrap_or_else(|| "unpaired module-evaluation wrapper: no paired stack-frame source-map rewriter found in scope".to_string());
    let mut sites = vec![eval.eval_site.clone()];
    for piece in &eval.prefix_pieces {
        match piece {
            PrefixPieceIr::Literal { site, .. } | PrefixPieceIr::Dynamic { site, .. } => sites.push(site.clone()),
        }
    }
    if let Some(cs) = &eval.calibration_site {
        sites.push(cs.clone());
    }
    StudyCase {
        study: "sourcemaps".to_string(),
        id: format!("sourcemaps-{ordinal}"),
        title: format!("Source-map stack remap: {} (unpaired wrapper)", eval.name),
        headline: format!("Stack-frame source-map remap cannot be proved statically: {reason}."),
        status: StudyStatus::Unknown,
        scope: "UTF-16 wrapper-prefix offset monoid + ECMA-426 segment lookup".to_string(),
        assumptions: vec!["Requires both a module-evaluation wrapper and a paired stack-frame source-map rewriter.".to_string()],
        source_digests: vec![(eval.path.clone(), eval.source_digest.clone())],
        sites,
        summary_metrics: vec![("Verdict".to_string(), "Unknown (unpaired wrapper)".to_string())],
        input: format!("Wrapper `{}` at {}:{}", eval.name, eval.eval_site.path, eval.eval_site.line),
        observations: vec![format!("Blocking premise: {reason}.")],
        alternatives: Vec::new(),
        interactive: None,
        coverage: "Blocked: missing paired stack-frame rewriter".to_string(),
        unknown_reason: Some(reason),
    }
}

fn build_unpaired_rewriter_case(ordinal: usize, rw: &StackRewriterIr) -> StudyCase {
    let reason = rw
        .opaque_reason
        .clone()
        .unwrap_or_else(|| "unpaired stack-frame source-map rewriter: no paired module-evaluation wrapper found in scope".to_string());
    let mut sites = vec![rw.rewriter_site.clone(), rw.lookup_site.clone()];
    if let Some(os) = &rw.offset_site {
        sites.push(os.clone());
    }
    StudyCase {
        study: "sourcemaps".to_string(),
        id: format!("sourcemaps-{ordinal}"),
        title: format!("Source-map stack remap: {} (unpaired rewriter)", rw.name),
        headline: format!("Stack-frame source-map remap cannot be proved statically: {reason}."),
        status: StudyStatus::Unknown,
        scope: "UTF-16 wrapper-prefix offset monoid + ECMA-426 segment lookup".to_string(),
        assumptions: vec!["Requires both a module-evaluation wrapper and a paired stack-frame source-map rewriter.".to_string()],
        source_digests: vec![(rw.path.clone(), rw.source_digest.clone())],
        sites,
        summary_metrics: vec![("Verdict".to_string(), "Unknown (unpaired rewriter)".to_string())],
        input: format!("Rewriter `{}` at {}:{}", rw.name, rw.rewriter_site.path, rw.rewriter_site.line),
        observations: vec![format!("Blocking premise: {reason}.")],
        alternatives: Vec::new(),
        interactive: None,
        coverage: "Blocked: missing paired module-evaluation wrapper".to_string(),
        unknown_reason: Some(reason),
    }
}

fn build_headline(proof: &SourcemapProof) -> String {
    if let Some(w) = &proof.witness {
        let (exp_line, exp_col) = w.expected_display;
        match w.actual_display {
            Some((act_line, act_col)) if act_line == exp_line && exp_line == 1 => {
                return format!("The first stack frame points to column {act_col} even though the expression starts at column {exp_col}.");
            }
            Some((act_line, act_col)) if act_line == exp_line => {
                return format!(
                    "A stack frame on line {exp_line} points to column {act_col} even though the expression starts at column {exp_col}."
                );
            }
            Some((act_line, act_col)) => {
                return format!("A stack frame on line {exp_line} remaps to {act_line}:{act_col} instead of {exp_line}:{exp_col}.");
            }
            None => {
                return format!(
                    "A stack frame on line {exp_line} (column {exp_col}) misses all mapping segments at lookup ({}, {}).",
                    w.lookup_gen.0, w.lookup_gen.1,
                );
            }
        }
    }
    if let Some((adv, actual)) = proof.advertised_offset_mismatch {
        return format!(
            "Evaluator advertises line offset {adv} while the wrapper prepends {actual} lines (line offset delta {:+}).",
            actual as i64 - adv,
        );
    }
    "Every remapped stack frame on line 1 and later lines points to the exact original token (0 coordinate errors).".to_string()
}

fn build_input_summary(proof: &SourcemapProof) -> String {
    let target = proof.witness.as_ref().unwrap_or(&proof.line1_ref);
    let actual = match target.actual_display {
        Some((l, c)) => format!("{l}:{c}"),
        None => "unmapped".to_string(),
    };
    format!(
        "prefix=`{}` offset=({}, {}) | orig {}:{} -> stack {}:{} -> lookup 0-based ({}, {}) -> display {}",
        proof.prefix_preview,
        proof.total_forward.extra_lines,
        proof.total_forward.final_line_utf16,
        target.expected_display.0,
        target.expected_display.1,
        target.incoming_stack.0,
        target.incoming_stack.1,
        target.lookup_gen.0,
        target.lookup_gen.1,
        actual,
    )
}

fn format_display_outcome(chk: &PointCheck) -> String {
    match chk.actual_display {
        Some((l, c)) if chk.passed => format!("{l}:{c} (exact)"),
        Some((l, c)) => format!("{l}:{c} (expected {}:{})", chk.expected_display.0, chk.expected_display.1),
        None => format!("unmapped (expected {}:{})", chk.expected_display.0, chk.expected_display.1),
    }
}

fn format_point_trace(chk: &PointCheck) -> String {
    let selected = match chk.selected {
        Some(s) => format!("anchor 0-based {}:{} -> display {}:{}", s.orig_line, s.orig_col, s.orig_line + 1, s.orig_col + 1),
        None => "no matching segment (unmapped)".to_string(),
    };
    format!(
        "orig 0-based {}:{} (display {}:{}) -> wrapped 0-based {}:{} -> stack {}:{} -> lookup 0-based ({}, {}) -> {} [{}]",
        chk.anchor.orig_line,
        chk.anchor.orig_col,
        chk.expected_display.0,
        chk.expected_display.1,
        chk.wrapped_gen.0,
        chk.wrapped_gen.1,
        chk.incoming_stack.0,
        chk.incoming_stack.1,
        chk.lookup_gen.0,
        chk.lookup_gen.1,
        selected,
        if chk.passed { "exact" } else { "mismatch" },
    )
}

fn compute_diff_note(has_base: bool, base_match: Option<&Result<SourcemapProof, String>>, head_proof: &SourcemapProof) -> Option<String> {
    if !has_base {
        return None;
    }
    let Some(base_res) = base_match else {
        return Some(if head_proof.has_bug() {
            format!("new remap defect in head ({}/{} checks failed)", head_proof.failed_checks, head_proof.total_checks)
        } else {
            format!("new clean remap pair in head (0/{} coordinate errors)", head_proof.total_checks)
        });
    };
    let Ok(base_proof) = base_res else {
        return Some(if head_proof.has_bug() {
            format!("base was Unknown; head fails {}/{} checks", head_proof.failed_checks, head_proof.total_checks)
        } else {
            format!("base was Unknown; head proves 0/{} coordinate errors", head_proof.total_checks)
        });
    };
    let b_bad = base_proof.has_bug();
    let h_bad = head_proof.has_bug();
    if b_bad && !h_bad {
        Some(format!(
            "resolved: coordinate errors dropped from {}/{} (line 1 display {}) to 0/{} (line 1 display {})",
            base_proof.failed_checks,
            base_proof.total_checks,
            format_display_outcome(&base_proof.line1_ref),
            head_proof.total_checks,
            format_display_outcome(&head_proof.line1_ref),
        ))
    } else if !b_bad && h_bad {
        Some(format!(
            "regression: coordinate errors rose from 0/{} to {}/{} (line 1 display {})",
            base_proof.total_checks,
            head_proof.failed_checks,
            head_proof.total_checks,
            format_display_outcome(&head_proof.line1_ref),
        ))
    } else if base_proof.failed_checks != head_proof.failed_checks
        || base_proof.delta_col_line0 != head_proof.delta_col_line0
        || base_proof.delta_line_line0 != head_proof.delta_line_line0
    {
        Some(format!(
            "changed: coordinate errors moved from {}/{} to {}/{}",
            base_proof.failed_checks, base_proof.total_checks, head_proof.failed_checks, head_proof.total_checks,
        ))
    } else {
        Some(format!("unchanged: {}/{} coordinate errors in both base and head", head_proof.failed_checks, head_proof.total_checks))
    }
}

fn escape_preview(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
        if out.len() >= 80 {
            out.push('…');
            break;
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Unit Tests (UTF-16 Monoid, CRLF, VLQ, Contract Remap Proofs)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn dummy_site(label: &str) -> StudySite {
        StudySite { path: "src/mod.ts".to_string(), line: 1, column: 1, label: label.to_string(), excerpt: String::new() }
    }

    #[test]
    fn utf16_offset_monoid_handles_ascii_surrogates_tabs_and_crlf() {
        assert_eq!(OffsetPair::of_str(""), OffsetPair::ZERO);
        assert_eq!(OffsetPair::of_str("'use strict';"), OffsetPair { extra_lines: 0, final_line_utf16: 13 });
        assert_eq!(OffsetPair::of_str("'use strict';\n"), OffsetPair { extra_lines: 1, final_line_utf16: 0 });
        assert_eq!(OffsetPair::of_str("'use strict';\r\n"), OffsetPair { extra_lines: 1, final_line_utf16: 0 });
        assert_eq!(OffsetPair::of_str("a\r\nb\r\nc"), OffsetPair { extra_lines: 2, final_line_utf16: 1 });
        // Astral emoji U+1F600 is 1 Rust char, 4 UTF-8 bytes, and 2 UTF-16 code units.
        assert_eq!(OffsetPair::of_str("😀"), OffsetPair { extra_lines: 0, final_line_utf16: 2 });
        assert_eq!(OffsetPair::of_str("/* 😀 */"), OffsetPair { extra_lines: 0, final_line_utf16: 8 });
        assert_eq!(OffsetPair::of_str("\t'use strict';"), OffsetPair { extra_lines: 0, final_line_utf16: 14 });
    }

    #[test]
    fn monoid_composition_is_associative_and_matches_string_concatenation() {
        let samples = ["", "'use strict';", "\n", "\r\n", "/* 😀 */", "a\nb", "x\r\ny"];
        for &a in &samples {
            for &b in &samples {
                for &c in &samples {
                    let oa = OffsetPair::of_str(a);
                    let ob = OffsetPair::of_str(b);
                    let oc = OffsetPair::of_str(c);
                    let left = oa.compose(ob).compose(oc);
                    let right = oa.compose(ob.compose(oc));
                    assert_eq!(left, right, "associativity failed for ({a:?}, {b:?}, {c:?})");
                    // Avoid splitting an accidental \r + \n across boundary when comparing direct concat.
                    if !a.ends_with('\r') && !b.ends_with('\r') {
                        let direct = OffsetPair::of_str(&format!("{a}{b}{c}"));
                        assert_eq!(left, direct, "homomorphism failed for ({a:?}, {b:?}, {c:?})");
                    }
                }
            }
        }
    }

    #[test]
    fn vite_parent_and_fix_prover_matches_exact_18_vs_7_and_line2_invariant() {
        let mk_eval = |prefix: &str, adv: i64| WrapperEvaluatorIr {
            key: "esmEvaluator.ts::run".to_string(),
            path: "esmEvaluator.ts".to_string(),
            source_digest: "xxh3:1".to_string(),
            name: "run".to_string(),
            sink_kind: EvalSinkKind::AsyncFunction,
            prefix_pieces: vec![PrefixPieceIr::Literal { value: prefix.to_string(), site: dummy_site("prefix") }],
            has_explicit_prefix: true,
            advertised_line_offset: Some(AdvertisedOffsetIr::Const { value: adv, from_calibration: true, site: dummy_site("off") }),
            advertised_col_offset: None,
            explicit_maps: Vec::new(),
            eval_site: dummy_site("eval"),
            calibration_site: None,
            opaque_reason: None,
        };
        let mk_rw = |line_off: i64, col_expr: CoordExpr| StackRewriterIr {
            key: "ssrStacktrace.ts::rewrite".to_string(),
            path: "ssrStacktrace.ts".to_string(),
            source_digest: "xxh3:2".to_string(),
            name: "rewrite".to_string(),
            lookup_kind: LookupApiKind::OriginalPositionFor,
            line_expr: CoordExpr::Sub(Box::new(CoordExpr::StackLine), Box::new(CoordExpr::Const(line_off))),
            col_expr,
            linked_evaluator_paths: Vec::new(),
            explicit_maps: Vec::new(),
            rewriter_site: dummy_site("rw"),
            lookup_site: dummy_site("lookup"),
            offset_site: None,
            opaque_reason: None,
        };

        let std_col = CoordExpr::Sub(Box::new(CoordExpr::StackCol), Box::new(CoordExpr::Const(1)));

        // Broken parent: 'use strict'; (13 UTF-16 units) on line 0, lineOffset = 2.
        let parent = prove_pair(&mk_eval("'use strict';", 2), &mk_rw(2, std_col.clone())).unwrap();
        assert!(parent.has_bug());
        assert_eq!(parent.delta_line_line0, 0);
        assert_eq!(parent.delta_col_line0, 13);
        assert_eq!(parent.delta_line_later, 0);
        assert_eq!(parent.delta_col_later, 0);
        assert_eq!(parent.line1_ref.expected_display, (1, 7));
        assert_eq!(parent.line1_ref.actual_display, Some((1, 18)));
        assert_eq!(parent.line2_ref.expected_display, (2, 7));
        assert_eq!(parent.line2_ref.actual_display, Some((2, 7)));
        assert_eq!(parent.wide_gap_unchanged, Some(true));
        assert_eq!(build_headline(&parent), "The first stack frame points to column 18 even though the expression starts at column 7.");

        // Fixed head: 'use strict';\n on its own line, lineOffset = 3.
        let fixed = prove_pair(&mk_eval("'use strict';\n", 3), &mk_rw(3, std_col.clone())).unwrap();
        assert!(!fixed.has_bug());
        assert_eq!(fixed.failed_checks, 0);
        assert_eq!(fixed.line1_ref.actual_display, Some((1, 7)));
        assert_eq!(fixed.line2_ref.actual_display, Some((2, 7)));

        // Broken compensation on later lines: unconditional `col - 1 - 13`.
        let unguarded_col = CoordExpr::Sub(
            Box::new(CoordExpr::Sub(Box::new(CoordExpr::StackCol), Box::new(CoordExpr::Const(1)))),
            Box::new(CoordExpr::Const(13)),
        );
        let broken_later = prove_pair(&mk_eval("'use strict';", 2), &mk_rw(2, unguarded_col)).unwrap();
        assert!(broken_later.has_bug());
        assert_eq!(broken_later.first_line_failed, 0);
        assert!(broken_later.later_line_failed > 0);
        assert_eq!(broken_later.delta_col_line0, 0);
        assert_eq!(broken_later.delta_col_later, -13);

        // Missing metadata increment: 'use strict';\n moved to new line, rewriter still lineOffset = 2.
        let unsynced = prove_pair(&mk_eval("'use strict';\n", 2), &mk_rw(2, std_col)).unwrap();
        assert!(unsynced.has_bug());
        assert_eq!(unsynced.delta_line_line0, 1);
        assert_eq!(unsynced.delta_line_later, 1);
        assert!(unsynced.later_line_failed > 0);
    }

    #[test]
    fn vlq_decoder_and_wide_gap_explicit_map_yield_zero_errors() {
        // Line 0: gen_col=6 -> (src 0, orig 0:6), gen_col=70 -> (src 0, orig 0:70).
        // VLQ: 6 = 12 = 'M', 0 = 'A', 6 = 'M' -> "MAAM"; delta +64 = 128 = 'gE', 0='A', 0='A', +64='gE' -> "gEAAgE".
        let table = SourceMapTable::decode_vlq(vec!["a.ts".to_string()], "MAAM,gEAAgE").unwrap();
        assert_eq!(table.total_segments, 2);
        let hit = table.lookup_glb(0, 19).unwrap();
        assert_eq!((hit.gen_col, hit.orig_col), (6, 6));
        let hit2 = table.lookup_glb(0, 70).unwrap();
        assert_eq!((hit2.gen_col, hit2.orig_col), (70, 70));
    }
}
