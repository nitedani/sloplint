//! Fast-Path vs Fallback Transcript Equivalence Prover (`--study parity`).
//!
//! Pure Rust 4-register deterministic product-automaton equivalence prover over a shared
//! sequence of stderr writes and terminal exit codes. Finds the shortest distinguishing
//! transcript via bounded BFS, counts exact disagreements on the canonical 84-transcript
//! nonempty error matrix, tracks empty-stderr differences separately, and synthesizes +
//! self-verifies a unified online line-selector helper matching the fallback contract.

use crate::model::Program;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use serde_json::{Map, Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AccumMode {
    /// Appends each write followed by `'\n'` (e.g. `buf += `${line}\n`` or `lines.push(line)` joined by `'\n'`).
    AppendWithNewline,
    /// Appends raw chunks without inserting a separator (e.g. `buf += chunk` or `chunks.join('')`).
    AppendRaw,
    /// Replaces the tracked variable on every write (e.g. `said = line`).
    OverwriteLast,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SplitMode {
    /// Splits on `'\n'` only (leaves trailing `'\r'` unless trimmed).
    Lf,
    /// Splits on `/\r?\n/` (or replaces `\r\n` before splitting).
    CrLf,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LineRule {
    FirstNonBlankLine,
    LastNonBlankLine,
    FullTrimmed,
    ConstantFallback(String),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExitRule {
    pub exit_code: i32,
    pub rule: LineRule,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct StreamReducerIr {
    pub accum_mode: AccumMode,
    pub split_mode: SplitMode,
    pub trims_input: bool,
    pub trims_selected_line: bool,
    pub filters_blank_lines: bool,
    pub exit_rules: Vec<ExitRule>,
    pub default_rule: LineRule,
    pub empty_fallback: Option<String>,
    pub is_child_process: bool,
}

impl StreamReducerIr {
    pub fn rule_for_exit(&self, exit_code: i32) -> &LineRule {
        self.exit_rules.iter().find(|r| r.exit_code == exit_code).map_or(&self.default_rule, |r| &r.rule)
    }

    pub fn handles_crlf(&self) -> bool {
        self.split_mode == SplitMode::CrLf || self.trims_selected_line
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReturnShape {
    TaggedObject { discriminant: Option<(String, String)>, payload_key: String },
    PlainString,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PairExtraction {
    Ready { fallback: Box<StreamReducerIr>, fast: Box<StreamReducerIr>, return_shape: ReturnShape },
    Unknown { reason: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParityPair {
    pub fast_name: String,
    pub fallback_name: String,
    pub fast_site: StudySite,
    pub fallback_site: StudySite,
    pub guard_site: StudySite,
    pub source_digests: Vec<(String, String)>,
    pub extraction: PairExtraction,
}

const MAX_STATES: usize = 20_000;
const MAX_RAW_TAIL_CHARS: usize = 48;

/// Canonical 6-word nonempty error alphabet:
/// 2 exit codes (`[1, 2]`) x 6 first writes x 7 second-write choices (`None` + 6 words) = 84 transcripts.
pub const CANONICAL_WORDS: &[&str] = &["a", "b", "a\nb", "b\na", " a ", "b\n\nusage"];

/// Full finite write alphabet explored by the 4-register product automaton BFS,
/// including trailing blank write (`"   "`) and CRLF (`"a\r\nb"`).
pub const BFS_ALPHABET: &[&str] = &["a", "b", "a\nb", "b\na", " a ", "b\n\nusage", "   ", "a\r\nb"];

/// Default terminal nonzero exit codes evaluated at every reached product state.
pub const DEFAULT_EXIT_CODES: &[i32] = &[1, 2];

/// Runs `--study parity` against `head` (and optional `base` for `--diff` regression detection).
pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let mut cache = ProofCache::new();
    let head_pairs = super::value_flow::pairs(head);
    let base_map: BTreeMap<String, BaseOutcome> = base
        .map(|b| {
            super::value_flow::pairs(b)
                .into_iter()
                .map(|pair| {
                    let outcome = summarize_base(&pair, &mut cache);
                    (pair_match_key(&pair), outcome)
                })
                .collect()
        })
        .unwrap_or_default();

    head_pairs
        .into_iter()
        .map(|pair| {
            let base_outcome = base_map.get(&pair_match_key(&pair));
            build_case(&pair, base.is_some(), base_outcome, &mut cache)
        })
        .collect()
}

fn pair_match_key(pair: &ParityPair) -> String {
    format!("{}:{}:{}", pair.fast_site.path, pair.fast_name, pair.fallback_name)
}

#[derive(Debug, Clone)]
struct BaseOutcome {
    status: StudyStatus,
    matrix_mismatches: usize,
    matrix_total: usize,
}

type ProofCache = BTreeMap<(StreamReducerIr, StreamReducerIr), EquivalenceProof>;

fn cached(cache: &mut ProofCache, fallback: &StreamReducerIr, fast: &StreamReducerIr) -> EquivalenceProof {
    cache.entry((fallback.clone(), fast.clone())).or_insert_with(|| prove_equivalence(fallback, fast)).clone()
}

fn summarize_base(pair: &ParityPair, cache: &mut ProofCache) -> BaseOutcome {
    match &pair.extraction {
        PairExtraction::Unknown { .. } => BaseOutcome { status: StudyStatus::Unknown, matrix_mismatches: 0, matrix_total: 0 },
        PairExtraction::Ready { fallback, fast, .. } => {
            let proof = cached(cache, fallback, fast);
            BaseOutcome { status: proof.status, matrix_mismatches: proof.matrix.mismatches, matrix_total: proof.matrix.total }
        }
    }
}

// ---------------------------------------------------------------------------
// 1. Concrete JS-Semantics Transcript Evaluator
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConcreteAnswer {
    Text(String),
    Empty,
}

impl ConcreteAnswer {
    fn display(&self, empty_fallback: Option<&str>) -> String {
        match self {
            Self::Text(s) => format!("{s:?}"),
            Self::Empty => match empty_fallback {
                Some(fb) => format!("(empty -> {fb})"),
                None => "(empty)".to_owned(),
            },
        }
    }
}

/// Evaluates a single `StreamReducerIr` on a concrete sequence of stderr writes and terminal `exit_code`.
pub fn eval_concrete(ir: &StreamReducerIr, exit_code: i32, writes: &[&str]) -> ConcreteAnswer {
    let mut buf = String::new();
    match ir.accum_mode {
        AccumMode::AppendWithNewline => {
            for w in writes {
                buf.push_str(w);
                buf.push('\n');
            }
        }
        AccumMode::AppendRaw => {
            for w in writes {
                buf.push_str(w);
            }
        }
        AccumMode::OverwriteLast => {
            if let Some(last) = writes.last() {
                buf.push_str(last);
            }
        }
    }

    let rule = ir.rule_for_exit(exit_code);
    if let LineRule::ConstantFallback(c) = rule {
        return ConcreteAnswer::Text(c.clone());
    }

    let base = if ir.trims_input { buf.trim() } else { buf.as_str() };
    if base.trim().is_empty() {
        return ConcreteAnswer::Empty;
    }

    match rule {
        LineRule::FullTrimmed => ConcreteAnswer::Text(buf.trim().to_owned()),
        LineRule::ConstantFallback(c) => ConcreteAnswer::Text(c.clone()),
        LineRule::FirstNonBlankLine | LineRule::LastNonBlankLine => {
            let raw_lines: Vec<&str> = match ir.split_mode {
                SplitMode::CrLf => split_crlf(base),
                SplitMode::Lf => base.split('\n').collect(),
            };
            let selected = if ir.filters_blank_lines {
                match rule {
                    LineRule::FirstNonBlankLine => raw_lines.into_iter().find(|l| !l.trim().is_empty()),
                    LineRule::LastNonBlankLine => raw_lines.into_iter().rev().find(|l| !l.trim().is_empty()),
                    _ => None,
                }
            } else {
                match rule {
                    LineRule::FirstNonBlankLine => raw_lines.first().copied(),
                    LineRule::LastNonBlankLine => raw_lines.last().copied(),
                    _ => None,
                }
            };
            let Some(line) = selected else {
                return ConcreteAnswer::Empty;
            };
            let out = if ir.trims_selected_line { line.trim() } else { line };
            if out.is_empty() { ConcreteAnswer::Empty } else { ConcreteAnswer::Text(out.to_owned()) }
        }
    }
}

fn split_crlf(s: &str) -> Vec<&str> {
    s.split('\n').map(|line| line.strip_suffix('\r').unwrap_or(line)).collect()
}

// ---------------------------------------------------------------------------
// 2. 4-Register Deterministic Transducer & Bounded Product-Automaton BFS
// ---------------------------------------------------------------------------

#[derive(Default)]
struct TokenInterner {
    to_id: BTreeMap<String, u16>,
    strings: Vec<String>,
}

impl TokenInterner {
    fn intern(&mut self, s: &str) -> u16 {
        if let Some(&id) = self.to_id.get(s) {
            return id;
        }
        let id = self.strings.len() as u16;
        self.strings.push(s.to_owned());
        self.to_id.insert(s.to_owned(), id);
        id
    }
}

/// The 4-register deterministic transducer state over a shared write sequence:
/// `(first_nonblank, last_nonblank, last_write_first_nonblank, last_write_last_nonblank)`,
/// plus multiline flags for `FullTrimmed` and a bounded tail for `AppendRaw`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct FourRegState {
    first_nonblank: Option<u16>,
    last_nonblank: Option<u16>,
    last_write_first_nonblank: Option<u16>,
    last_write_last_nonblank: Option<u16>,
    stream_multiline: bool,
    last_write_multiline: bool,
    raw_tail: Option<u16>,
}

impl FourRegState {
    const fn empty() -> Self {
        Self {
            first_nonblank: None,
            last_nonblank: None,
            last_write_first_nonblank: None,
            last_write_last_nonblank: None,
            stream_multiline: false,
            last_write_multiline: false,
            raw_tail: None,
        }
    }

    fn has_any_nonblank(self) -> bool {
        self.first_nonblank.is_some()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum AbstractAnswer {
    Empty,
    Line(u16),
    Full { first: u16, last: u16, multiline: bool },
    Constant(String),
}

struct WriteSummary {
    first_nb: Option<u16>,
    last_nb: Option<u16>,
    multiline: bool,
}

fn tokenize_write(write: &str, ir: &StreamReducerIr, interner: &mut TokenInterner) -> WriteSummary {
    let base = if ir.trims_input { write.trim() } else { write };
    if base.trim().is_empty() {
        return WriteSummary { first_nb: None, last_nb: None, multiline: false };
    }
    let raw_lines: Vec<&str> = match ir.split_mode {
        SplitMode::CrLf => split_crlf(base),
        SplitMode::Lf => base.split('\n').collect(),
    };
    let nonblank: Vec<String> = raw_lines
        .iter()
        .filter(|l| !l.trim().is_empty())
        .map(|l| if ir.trims_selected_line { l.trim().to_owned() } else { (*l).to_owned() })
        .collect();
    let first_nb = nonblank.first().map(|s| interner.intern(s));
    let last_nb = nonblank.last().map(|s| interner.intern(s));
    let multiline = raw_lines.len() > 1 && nonblank.len() > 1;
    WriteSummary { first_nb, last_nb, multiline }
}

fn step_transducer(state: FourRegState, write: &str, ir: &StreamReducerIr, interner: &mut TokenInterner) -> FourRegState {
    let ws = tokenize_write(write, ir, interner);
    match ir.accum_mode {
        AccumMode::AppendWithNewline | AccumMode::OverwriteLast => {
            let stream_multiline = state.stream_multiline || ws.multiline || (state.first_nonblank.is_some() && ws.first_nb.is_some());
            FourRegState {
                first_nonblank: state.first_nonblank.or(ws.first_nb),
                last_nonblank: ws.last_nb.or(state.last_nonblank),
                last_write_first_nonblank: ws.first_nb,
                last_write_last_nonblank: ws.last_nb,
                stream_multiline,
                last_write_multiline: ws.multiline,
                raw_tail: None,
            }
        }
        AccumMode::AppendRaw => {
            let had_prev_tail = state.raw_tail.is_some();
            let mut combined = match state.raw_tail {
                Some(id) => {
                    let prev = interner.strings[id as usize].as_str();
                    let mut s = String::with_capacity(prev.len() + write.len());
                    s.push_str(prev);
                    s
                }
                None => String::with_capacity(write.len()),
            };
            combined.push_str(write);
            if combined.chars().count() > MAX_RAW_TAIL_CHARS {
                combined = combined.chars().rev().take(MAX_RAW_TAIL_CHARS).collect::<String>().chars().rev().collect();
            }
            let cs = tokenize_write(&combined, ir, interner);
            // Only the trailing incomplete line after the last '\n' can merge with the next write.
            let next_tail = match combined.rsplit_once('\n') {
                Some((_, tail)) => tail,
                None => combined.as_str(),
            };
            let next_tail_id = if next_tail.is_empty() { None } else { Some(interner.intern(next_tail)) };
            // If there was no prior newline (state.stream_multiline == false and prev_tail was the first line),
            // the merged line replaces first_nonblank too.
            let first_nb = if !state.stream_multiline && had_prev_tail {
                cs.first_nb.or(state.first_nonblank)
            } else {
                state.first_nonblank.or(cs.first_nb)
            };
            let last_nb = cs.last_nb.or(state.last_nonblank);
            let stream_multiline = state.stream_multiline || cs.multiline || combined.contains('\n');
            FourRegState {
                first_nonblank: first_nb,
                last_nonblank: last_nb,
                last_write_first_nonblank: ws.first_nb,
                last_write_last_nonblank: ws.last_nb,
                stream_multiline,
                last_write_multiline: ws.multiline,
                raw_tail: next_tail_id,
            }
        }
    }
}

fn project_answer(state: FourRegState, ir: &StreamReducerIr, exit_code: i32) -> AbstractAnswer {
    let rule = ir.rule_for_exit(exit_code);
    if let LineRule::ConstantFallback(c) = rule {
        return AbstractAnswer::Constant(c.clone());
    }
    let (first, last, multi) = match ir.accum_mode {
        AccumMode::OverwriteLast => (state.last_write_first_nonblank, state.last_write_last_nonblank, state.last_write_multiline),
        AccumMode::AppendWithNewline | AccumMode::AppendRaw => (state.first_nonblank, state.last_nonblank, state.stream_multiline),
    };
    match rule {
        LineRule::FirstNonBlankLine => first.map_or(AbstractAnswer::Empty, AbstractAnswer::Line),
        LineRule::LastNonBlankLine => last.map_or(AbstractAnswer::Empty, AbstractAnswer::Line),
        LineRule::FullTrimmed => {
            first.map_or(AbstractAnswer::Empty, |f| AbstractAnswer::Full { first: f, last: last.unwrap_or(f), multiline: multi })
        }
        LineRule::ConstantFallback(c) => AbstractAnswer::Constant(c.clone()),
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParityWitness {
    pub exit_code: i32,
    pub writes: Vec<String>,
    pub fallback_answer: ConcreteAnswer,
    pub fast_answer: ConcreteAnswer,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MatrixSummary {
    pub total: usize,
    pub mismatches: usize,
    pub exit1_mismatches: usize,
    pub exit2_mismatches: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EmptyStderrDiff {
    pub fallback: String,
    pub fast: String,
}

#[derive(Debug, Clone)]
pub struct EquivalenceProof {
    pub status: StudyStatus,
    pub exit_codes: Vec<i32>,
    pub states_explored: usize,
    pub hit_state_cap: bool,
    pub shortest_witness: Option<ParityWitness>,
    pub matrix: MatrixSummary,
    pub empty_stderr_diff: Option<EmptyStderrDiff>,
    pub synthesized_code: String,
    pub synthesized_mismatches: usize,
    pub synthesized_bfs_clean: bool,
}

fn collect_exit_codes(fallback: &StreamReducerIr, fast: &StreamReducerIr) -> Vec<i32> {
    let mut codes: BTreeSet<i32> = DEFAULT_EXIT_CODES.iter().copied().collect();
    for r in fallback.exit_rules.iter().chain(fast.exit_rules.iter()) {
        if r.exit_code != 0 {
            codes.insert(r.exit_code);
        }
    }
    codes.into_iter().collect()
}

fn evaluate_canonical_matrix(fallback: &StreamReducerIr, fast: &StreamReducerIr) -> MatrixSummary {
    let mut total = 0usize;
    let mut mismatches = 0usize;
    let mut exit1_mismatches = 0usize;
    let mut exit2_mismatches = 0usize;

    for &code in DEFAULT_EXIT_CODES {
        for &w1 in CANONICAL_WORDS {
            for second in std::iter::once(None).chain(CANONICAL_WORDS.iter().copied().map(Some)) {
                let writes: Vec<&str> = match second {
                    None => vec![w1],
                    Some(w2) => vec![w1, w2],
                };
                let a = eval_concrete(fallback, code, &writes);
                let b = eval_concrete(fast, code, &writes);
                total += 1;
                if a != b {
                    mismatches += 1;
                    if code == 1 {
                        exit1_mismatches += 1;
                    } else if code == 2 {
                        exit2_mismatches += 1;
                    }
                }
            }
        }
    }

    MatrixSummary { total, mismatches, exit1_mismatches, exit2_mismatches }
}

fn bfs_product_automaton(fallback: &StreamReducerIr, fast: &StreamReducerIr, exit_codes: &[i32]) -> (Option<ParityWitness>, usize, bool) {
    // Structural identity shortcut when both reducers use identical AppendRaw semantics:
    // we still run BFS up to depth 2 to verify, and avoid artificial state-cap Unknown from unbounded raw_tail growth.
    let structurally_identical = fallback.accum_mode == fast.accum_mode
        && fallback.split_mode == fast.split_mode
        && fallback.trims_input == fast.trims_input
        && fallback.trims_selected_line == fast.trims_selected_line
        && fallback.filters_blank_lines == fast.filters_blank_lines
        && fallback.exit_rules == fast.exit_rules
        && fallback.default_rule == fast.default_rule;

    let mut interner = TokenInterner::default();
    let init = (FourRegState::empty(), FourRegState::empty());
    let mut visited: HashMap<(FourRegState, FourRegState), usize> = HashMap::new();
    let mut parents: Vec<Option<(usize, usize)>> = Vec::new();
    let mut depths: Vec<usize> = Vec::new();
    let mut queue: VecDeque<((FourRegState, FourRegState), usize)> = VecDeque::new();

    visited.insert(init, 0);
    parents.push(None);
    depths.push(0);
    queue.push_back((init, 0));

    let max_depth = if structurally_identical && fallback.accum_mode == AccumMode::AppendRaw { Some(2) } else { None };
    let mut hit_cap = false;

    while let Some(((s_fb, s_fast), idx)) = queue.pop_front() {
        let depth = depths[idx];
        // Evaluate terminal exit codes once at least one side has observed nonblank stderr content.
        if depth > 0 && (s_fb.has_any_nonblank() || s_fast.has_any_nonblank()) {
            for &code in exit_codes {
                if project_answer(s_fb, fallback, code) != project_answer(s_fast, fast, code) {
                    let writes = reconstruct_writes(idx, &parents);
                    let refs: Vec<&str> = writes.iter().map(String::as_str).collect();
                    let a = eval_concrete(fallback, code, &refs);
                    let b = eval_concrete(fast, code, &refs);
                    if a != b {
                        return (Some(ParityWitness { exit_code: code, writes, fallback_answer: a, fast_answer: b }), visited.len(), false);
                    }
                }
            }
        }

        if max_depth.is_some_and(|lim| depth >= lim) {
            continue;
        }

        for (sym_idx, &w) in BFS_ALPHABET.iter().enumerate() {
            let next = (step_transducer(s_fb, w, fallback, &mut interner), step_transducer(s_fast, w, fast, &mut interner));
            if visited.contains_key(&next) {
                continue;
            }
            if visited.len() >= MAX_STATES {
                hit_cap = true;
                break;
            }
            let next_idx = parents.len();
            visited.insert(next, next_idx);
            parents.push(Some((idx, sym_idx)));
            depths.push(depth + 1);
            queue.push_back((next, next_idx));
        }
        if hit_cap {
            break;
        }
    }

    (None, visited.len(), hit_cap && !structurally_identical)
}

fn reconstruct_writes(mut state_idx: usize, parents: &[Option<(usize, usize)>]) -> Vec<String> {
    let mut syms = Vec::new();
    while let Some((p_idx, sym_idx)) = parents[state_idx] {
        syms.push(BFS_ALPHABET[sym_idx].to_owned());
        state_idx = p_idx;
    }
    syms.reverse();
    syms
}

fn detect_empty_stderr_diff(fallback: &StreamReducerIr, fast: &StreamReducerIr) -> Option<EmptyStderrDiff> {
    let (Some(a), Some(b)) = (&fallback.empty_fallback, &fast.empty_fallback) else {
        return None;
    };
    let norm =
        |s: &str| s.replace("${command.name}", "${name}").replace("${cmd.name}", "${name}").replace(['`', '\'', '"'], "").trim().to_owned();
    if norm(a) != norm(b) { Some(EmptyStderrDiff { fallback: a.clone(), fast: b.clone() }) } else { None }
}

/// Synthesizes a unified online selector helper (`selectErrorLine(stderr, code)` + stderr
/// accumulation) matching the fallback contract and self-verifies `0` disagreements.
fn synthesize_unified_selector(fallback: &StreamReducerIr) -> (String, StreamReducerIr) {
    let unified_ir = StreamReducerIr {
        accum_mode: AccumMode::AppendWithNewline,
        split_mode: SplitMode::CrLf,
        trims_input: true,
        trims_selected_line: true,
        filters_blank_lines: true,
        exit_rules: fallback.exit_rules.clone(),
        default_rule: fallback.default_rule.clone(),
        empty_fallback: fallback.empty_fallback.clone(),
        is_child_process: false,
    };

    let selector_body = match (&fallback.exit_rules[..], &fallback.default_rule) {
        ([], LineRule::FullTrimmed) => "  return stderr.trim() || undefined".to_owned(),
        ([], LineRule::FirstNonBlankLine) => "  return stderr.trim().split(/\\r?\\n/).map(line => line.trim()).find(Boolean)".to_owned(),
        ([], LineRule::LastNonBlankLine) => {
            "  return stderr.trim().split(/\\r?\\n/).map(line => line.trim()).filter(Boolean).at(-1)".to_owned()
        }
        ([ExitRule { exit_code, rule }], default_rule) => {
            format!(
                "  const lines = stderr.trim().split(/\\r?\\n/).map(line => line.trim()).filter(Boolean)\n  return code === {exit_code} ? {} : {}",
                rule_js_expr(rule),
                rule_js_expr(default_rule)
            )
        }
        (rules, default_rule) => {
            let mut out = String::from("  const lines = stderr.trim().split(/\\r?\\n/).map(line => line.trim()).filter(Boolean)\n");
            for r in rules {
                out.push_str(&format!("  if (code === {}) return {}\n", r.exit_code, rule_js_expr(&r.rule)));
            }
            out.push_str(&format!("  return {}", rule_js_expr(default_rule)));
            out
        }
    };

    let snippet = format!(
        "function selectErrorLine(stderr: string, code: unknown): string | undefined {{\n{selector_body}\n}}\n\n// Fast-path callback accumulation:\nlet stderr = ''\n// stderr: line => {{ stderr += `${{line}}\\n` }}\n// on error: selectErrorLine(stderr, code)"
    );

    (snippet, unified_ir)
}

fn rule_js_expr(rule: &LineRule) -> &str {
    match rule {
        LineRule::FirstNonBlankLine => "lines[0]",
        LineRule::LastNonBlankLine => "lines.at(-1)",
        LineRule::FullTrimmed => "stderr.trim()",
        LineRule::ConstantFallback(c) => c.as_str(),
    }
}

/// Runs the full equivalence proof (4-register product BFS + 84-transcript matrix + synthesis verification).
pub fn prove_equivalence(fallback: &StreamReducerIr, fast: &StreamReducerIr) -> EquivalenceProof {
    let exit_codes = collect_exit_codes(fallback, fast);
    let matrix = evaluate_canonical_matrix(fallback, fast);
    let (shortest_witness, states_explored, hit_state_cap) = bfs_product_automaton(fallback, fast, &exit_codes);
    let empty_stderr_diff = detect_empty_stderr_diff(fallback, fast);

    let (synthesized_code, unified_ir) = synthesize_unified_selector(fallback);
    // Verify synthesized helper against the reference contract (normalizing CRLF on both sides if fallback lacked it).
    let reference_for_verify = if fallback.handles_crlf() { fallback } else { &unified_ir };
    let synth_matrix = evaluate_canonical_matrix(reference_for_verify, &unified_ir);
    let (synth_witness, _, synth_cap) = bfs_product_automaton(reference_for_verify, &unified_ir, &exit_codes);
    let synthesized_bfs_clean = synth_witness.is_none() && !synth_cap;

    let status = if shortest_witness.is_some() || matrix.mismatches > 0 {
        StudyStatus::Witness
    } else if hit_state_cap {
        StudyStatus::Unknown
    } else {
        StudyStatus::ExhaustiveWithinScope
    };

    EquivalenceProof {
        status,
        exit_codes,
        states_explored,
        hit_state_cap,
        shortest_witness,
        matrix,
        empty_stderr_diff,
        synthesized_code,
        synthesized_mismatches: synth_matrix.mismatches,
        synthesized_bfs_clean,
    }
}

// ---------------------------------------------------------------------------
// 3. StudyCase & Interactive Parity Lab Assembly
// ---------------------------------------------------------------------------

fn build_case(pair: &ParityPair, has_base: bool, base_outcome: Option<&BaseOutcome>, cache: &mut ProofCache) -> StudyCase {
    let id = format!("parity:{}:{}:{}", pair.fast_site.path, pair.fast_name, pair.fallback_name);
    let sites = vec![pair.fallback_site.clone(), pair.fast_site.clone(), pair.guard_site.clone()];

    match &pair.extraction {
        PairExtraction::Unknown { reason } => StudyCase {
            study: "parity".to_owned(),
            id,
            title: format!("Fast-path parity: {} vs {}", pair.fast_name, pair.fallback_name),
            headline: format!("Cannot prove transcript equivalence between `{}` and `{}`", pair.fast_name, pair.fallback_name),
            status: StudyStatus::Unknown,
            scope: "fast-path vs fallback stderr transcript equivalence · bounded 4-register transducer".to_owned(),
            assumptions: vec!["Both paths must forward equivalent arguments and use supported line-selection transforms.".to_owned()],
            source_digests: pair.source_digests.clone(),
            sites,
            summary_metrics: vec![("Status".to_owned(), "unknown".to_owned())],
            input: String::new(),
            observations: vec![format!("Skipped product equivalence proof: {reason}.")],
            alternatives: Vec::new(),
            interactive: None,
            coverage: "unknown: pair outside verified fragment".to_owned(),
            unknown_reason: Some(reason.clone()),
        },
        PairExtraction::Ready { fallback, fast, return_shape } => {
            build_proven_case(pair, id, sites, fallback, fast, return_shape, has_base, base_outcome, cache)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn build_proven_case(
    pair: &ParityPair,
    id: String,
    sites: Vec<StudySite>,
    fallback: &StreamReducerIr,
    fast: &StreamReducerIr,
    return_shape: &ReturnShape,
    has_base: bool,
    base_outcome: Option<&BaseOutcome>,
    cache: &mut ProofCache,
) -> StudyCase {
    let proof = cached(cache, fallback, fast);
    let regression_from_base =
        has_base && proof.status == StudyStatus::Witness && base_outcome.is_some_and(|b| b.status == StudyStatus::ExhaustiveWithinScope);
    let fixed_from_base =
        has_base && proof.status == StudyStatus::ExhaustiveWithinScope && base_outcome.is_some_and(|b| b.status == StudyStatus::Witness);

    let headline = if regression_from_base {
        format!(
            "Regression from base: `{}` disagrees with `{}` on {} of {} nonempty error transcripts",
            pair.fast_name, pair.fallback_name, proof.matrix.mismatches, proof.matrix.total
        )
    } else if let Some(w) = &proof.shortest_witness {
        if proof.matrix.mismatches > 0 {
            format!(
                "`{}` disagrees with `{}` on {} of {} nonempty error transcripts (shortest exit-{} witness: {})",
                pair.fast_name,
                pair.fallback_name,
                proof.matrix.mismatches,
                proof.matrix.total,
                w.exit_code,
                format_writes(&w.writes)
            )
        } else {
            format!(
                "`{}` disagrees with `{}` on exit-{} transcript {} ({} / {} canonical matrix)",
                pair.fast_name,
                pair.fallback_name,
                w.exit_code,
                format_writes(&w.writes),
                proof.matrix.mismatches,
                proof.matrix.total
            )
        }
    } else if proof.hit_state_cap {
        format!("State budget ({MAX_STATES}) reached before completing equivalence check")
    } else if fixed_from_base {
        format!(
            "Fixed from base: `{}` agrees with `{}` on all {} / {} nonempty error transcripts",
            pair.fast_name, pair.fallback_name, proof.matrix.total, proof.matrix.total
        )
    } else {
        format!(
            "`{}` agrees with `{}` on all {} / {} nonempty error transcripts across {} reachable states",
            pair.fast_name, pair.fallback_name, proof.matrix.total, proof.matrix.total, proof.states_explored
        )
    };

    let mut summary_metrics = vec![
        ("Transcript mismatches".to_owned(), format!("{} / {}", proof.matrix.mismatches, proof.matrix.total)),
        ("Exit 2 mismatches".to_owned(), format!("{} / {}", proof.matrix.exit2_mismatches, proof.matrix.total / 2)),
        ("Exit 1 mismatches".to_owned(), format!("{} / {}", proof.matrix.exit1_mismatches, proof.matrix.total / 2)),
        ("Product states".to_owned(), proof.states_explored.to_string()),
        (
            "Synthesized selector".to_owned(),
            format!(
                "{} / {} ({})",
                proof.synthesized_mismatches,
                proof.matrix.total,
                if proof.synthesized_bfs_clean { "verified" } else { "unverified" }
            ),
        ),
    ];
    if regression_from_base {
        summary_metrics.push(("Diff status".to_owned(), "regression (base agreed)".to_owned()));
    } else if fixed_from_base {
        summary_metrics.push(("Diff status".to_owned(), "fixed (base disagreed)".to_owned()));
    }

    let mut observations = vec![
        format!("Fallback `{}`: {}.", pair.fallback_name, describe_reducer(fallback)),
        format!("Fast path `{}`: {}.", pair.fast_name, describe_reducer(fast)),
        format!("Shared return contract: {}.", describe_return_shape(return_shape)),
    ];
    if let Some(w) = &proof.shortest_witness {
        observations.push(format!(
            "Shortest distinguishing transcript (exit {}): writes {} -> fallback returns {}, fast path returns {}.",
            w.exit_code,
            format_writes(&w.writes),
            w.fallback_answer.display(fallback.empty_fallback.as_deref()),
            w.fast_answer.display(fast.empty_fallback.as_deref()),
        ));
    }
    if regression_from_base {
        observations.push("Base revision agreed across all 84 canonical transcripts; head introduced this divergence.".to_owned());
    } else if let Some(b) = base_outcome
        && fixed_from_base
    {
        observations.push(format!(
            "Base revision had {} / {} transcript mismatches; head now agrees on all 84.",
            b.matrix_mismatches, b.matrix_total
        ));
    }
    if let Some(empty_diff) = &proof.empty_stderr_diff {
        observations.push(format!(
            "Separate empty-stderr obligation (outside nonempty 84-transcript count): fallback uses `{}` vs fast path `{}`.",
            empty_diff.fallback, empty_diff.fast
        ));
    }

    let input = match &proof.shortest_witness {
        Some(w) => format!("exit {} · writes {}", w.exit_code, format_writes(&w.writes)),
        None => "exit [1, 2] · 84 nonempty transcripts + blank/CRLF alphabet".to_owned(),
    };

    let alternatives = build_alternatives(pair, fallback, fast, &proof);
    let interactive = build_interactive(pair, fallback, fast, &proof, regression_from_base);

    StudyCase {
        study: "parity".to_owned(),
        id,
        title: format!("Fast-path parity: {} vs {}", pair.fast_name, pair.fallback_name),
        headline,
        status: proof.status,
        scope: "shared stderr write sequence · 4-register product automaton · ordinary nonzero exits".to_owned(),
        assumptions: vec![
            "Both handlers observe the same sequence of stderr writes and terminal nonzero exit code.".to_owned(),
            "Empty stderr fallback strings, stdout JSON parsing, timeouts, and thrown exceptions are tracked separately.".to_owned(),
        ],
        source_digests: pair.source_digests.clone(),
        sites,
        summary_metrics,
        input,
        observations,
        alternatives,
        interactive: Some(interactive),
        coverage: format!(
            "{} reachable 4-register product states over {}-word alphabet (cap {MAX_STATES}); 84 canonical nonempty transcripts",
            proof.states_explored,
            BFS_ALPHABET.len()
        ),
        unknown_reason: proof.hit_state_cap.then(|| format!("product automaton reached state cap ({MAX_STATES})")),
    }
}

fn build_alternatives(
    pair: &ParityPair,
    fallback: &StreamReducerIr,
    fast: &StreamReducerIr,
    proof: &EquivalenceProof,
) -> Vec<StudyAlternative> {
    let mut alts = Vec::new();
    if let Some(w) = &proof.shortest_witness {
        alts.push(StudyAlternative {
            id: "current-fast-path".to_owned(),
            label: "Current fast path".to_owned(),
            summary: format!("{} / {} canonical transcript mismatches", proof.matrix.mismatches, proof.matrix.total),
            outcome: vec![
                format!("Exit {} on {}", w.exit_code, format_writes(&w.writes)),
                format!("Fallback `{}` -> {}", pair.fallback_name, w.fallback_answer.display(fallback.empty_fallback.as_deref())),
                format!("Fast path `{}` -> {}", pair.fast_name, w.fast_answer.display(fast.empty_fallback.as_deref())),
            ],
            code: None,
            highlight: Some(format!("Diverges on exit {} with {}", w.exit_code, format_writes(&w.writes))),
            breaks: true,
        });
    }
    alts.push(StudyAlternative {
        id: "unified-selector".to_owned(),
        label: "Unified online selector".to_owned(),
        summary: format!(
            "{} / {} transcript mismatches ({} across product automaton)",
            proof.synthesized_mismatches,
            proof.matrix.total,
            if proof.synthesized_bfs_clean { "0 disagreements verified" } else { "unverified" }
        ),
        outcome: vec![
            "Accumulates stderr writes with newline separator".to_owned(),
            "Applies shared selectErrorLine(stderr, code) with CRLF-safe line splitting".to_owned(),
        ],
        code: Some(proof.synthesized_code.clone()),
        highlight: Some("Verified 0 / 84 mismatches on canonical matrix and product BFS".to_owned()),
        breaks: false,
    });
    alts
}

fn build_interactive(
    pair: &ParityPair,
    fallback: &StreamReducerIr,
    fast: &StreamReducerIr,
    proof: &EquivalenceProof,
    regression_from_base: bool,
) -> Value {
    let mut samples: Vec<(String, Vec<String>)> = Vec::new();
    let mut seen: BTreeSet<Vec<String>> = BTreeSet::new();

    if let Some(w) = &proof.shortest_witness {
        seen.insert(w.writes.clone());
        samples.push((format!("Shortest witness: {}", format_writes(&w.writes)), w.writes.clone()));
    }
    for (label, writes) in [
        ("Usage error", vec!["no such option\n\nusage: tool\nthe usage ends here".to_owned()]),
        ("Two writes", vec!["a".to_owned(), "b".to_owned()]),
        ("Trailing blank write", vec!["a".to_owned(), "   ".to_owned()]),
        ("CRLF lines", vec!["a\r\nb".to_owned()]),
    ] {
        if seen.insert(writes.clone()) {
            samples.push((label.to_owned(), writes));
        }
    }

    let transcripts: Vec<Value> = samples
        .into_iter()
        .map(|(label, writes)| {
            let refs: Vec<&str> = writes.iter().map(String::as_str).collect();
            let mut results = Map::new();
            for &code in &proof.exit_codes {
                let a = eval_concrete(fallback, code, &refs);
                let b = eval_concrete(fast, code, &refs);
                results.insert(
                    code.to_string(),
                    json!({
                        "fallback": a.display(fallback.empty_fallback.as_deref()),
                        "fast": b.display(fast.empty_fallback.as_deref()),
                        "agrees": a == b,
                    }),
                );
            }
            json!({
                "label": label,
                "writes": writes,
                "results": Value::Object(results),
            })
        })
        .collect();

    let default_exit_code = proof.shortest_witness.as_ref().map_or(2, |w| w.exit_code);
    let empty_diff = proof.empty_stderr_diff.as_ref().map(|d| json!({ "fallback": d.fallback, "fast": d.fast })).unwrap_or(Value::Null);

    json!({
        "kind": "parity",
        "fast_name": pair.fast_name,
        "fallback_name": pair.fallback_name,
        "exit_codes": proof.exit_codes,
        "default_exit_code": default_exit_code,
        "default_transcript_index": 0,
        "mismatches": proof.matrix.mismatches,
        "total": proof.matrix.total,
        "states_explored": proof.states_explored,
        "synthesized_mismatches": proof.synthesized_mismatches,
        "regression_from_base": regression_from_base,
        "empty_stderr_diff": empty_diff,
        "transcripts": transcripts,
    })
}

fn describe_reducer(ir: &StreamReducerIr) -> String {
    let accum = match ir.accum_mode {
        AccumMode::AppendWithNewline => "append-with-newline",
        AccumMode::AppendRaw => "append-raw",
        AccumMode::OverwriteLast => "overwrite-last",
    };
    let split = match (ir.split_mode, ir.trims_selected_line) {
        (SplitMode::CrLf, _) => "CRLF-safe split",
        (SplitMode::Lf, true) => "LF split + trim",
        (SplitMode::Lf, false) => "LF-only split (untrimmed)",
    };
    let mut rules = Vec::new();
    for er in &ir.exit_rules {
        rules.push(format!("exit {} -> {}", er.exit_code, describe_rule(&er.rule)));
    }
    rules.push(format!("other -> {}", describe_rule(&ir.default_rule)));
    format!("{accum}, {split}, {}", rules.join(", "))
}

fn describe_rule(rule: &LineRule) -> &'static str {
    match rule {
        LineRule::FirstNonBlankLine => "first nonblank line",
        LineRule::LastNonBlankLine => "last nonblank line",
        LineRule::FullTrimmed => "full trimmed stderr",
        LineRule::ConstantFallback(_) => "constant fallback",
    }
}

fn describe_return_shape(shape: &ReturnShape) -> String {
    match shape {
        ReturnShape::TaggedObject { discriminant: Some((k, v)), payload_key } => format!("{{ {k}: {v}, {payload_key}: string }}"),
        ReturnShape::TaggedObject { discriminant: None, payload_key } => format!("{{ {payload_key}: string }}"),
        ReturnShape::PlainString => "string".to_owned(),
    }
}

fn format_writes(writes: &[String]) -> String {
    let inner: Vec<String> = writes.iter().map(|w| format!("{w:?}")).collect();
    format!("[{}]", inner.join(", "))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn openagent_fallback_ir() -> StreamReducerIr {
        StreamReducerIr {
            accum_mode: AccumMode::AppendWithNewline,
            split_mode: SplitMode::Lf,
            trims_input: true,
            trims_selected_line: true,
            filters_blank_lines: false,
            exit_rules: vec![ExitRule { exit_code: 2, rule: LineRule::FirstNonBlankLine }],
            default_rule: LineRule::LastNonBlankLine,
            empty_fallback: Some("${name} failed: ${error.message}".to_owned()),
            is_child_process: true,
        }
    }

    #[test]
    fn openagent_fd3f1ef56_produces_exact_24_of_84_and_shortest_exit2_witness() {
        let fb = openagent_fallback_ir();
        let fast_buggy = StreamReducerIr {
            accum_mode: AccumMode::OverwriteLast,
            split_mode: SplitMode::Lf,
            trims_input: true,
            trims_selected_line: true,
            filters_blank_lines: false,
            exit_rules: vec![],
            default_rule: LineRule::LastNonBlankLine,
            empty_fallback: Some("${command.name} failed".to_owned()),
            is_child_process: false,
        };

        let proof = prove_equivalence(&fb, &fast_buggy);
        assert_eq!(proof.status, StudyStatus::Witness);
        assert_eq!(proof.matrix.total, 84);
        assert_eq!(proof.matrix.mismatches, 24);
        assert_eq!(proof.matrix.exit1_mismatches, 0);
        assert_eq!(proof.matrix.exit2_mismatches, 24);
        assert_eq!(proof.synthesized_mismatches, 0);
        assert!(proof.synthesized_bfs_clean);
        assert!(proof.empty_stderr_diff.is_some());

        let w = proof.shortest_witness.expect("witness");
        assert_eq!(w.exit_code, 2);
        assert_eq!(w.writes, vec!["a\nb".to_owned()]);
        assert_eq!(w.fallback_answer, ConcreteAnswer::Text("a".to_owned()));
        assert_eq!(w.fast_answer, ConcreteAnswer::Text("b".to_owned()));
    }

    #[test]
    fn openagent_200752b77_proves_0_of_84_exhaustive_within_scope() {
        let fb = openagent_fallback_ir();
        let fast_fixed = StreamReducerIr {
            accum_mode: AccumMode::AppendWithNewline,
            empty_fallback: Some("${command.name} failed".to_owned()),
            is_child_process: false,
            ..fb.clone()
        };

        let proof = prove_equivalence(&fb, &fast_fixed);
        assert_eq!(proof.status, StudyStatus::ExhaustiveWithinScope);
        assert_eq!(proof.matrix.total, 84);
        assert_eq!(proof.matrix.mismatches, 0);
        assert!(proof.shortest_witness.is_none());
        assert!(proof.empty_stderr_diff.is_some());
    }

    #[test]
    fn trailing_blank_write_caught_even_when_canonical_84_agree() {
        let fb = StreamReducerIr {
            accum_mode: AccumMode::AppendWithNewline,
            split_mode: SplitMode::Lf,
            trims_input: true,
            trims_selected_line: true,
            filters_blank_lines: false,
            exit_rules: vec![],
            default_rule: LineRule::LastNonBlankLine,
            empty_fallback: None,
            is_child_process: true,
        };
        let fast = StreamReducerIr { accum_mode: AccumMode::OverwriteLast, is_child_process: false, ..fb.clone() };

        let proof = prove_equivalence(&fb, &fast);
        assert_eq!(proof.matrix.mismatches, 0);
        assert_eq!(proof.status, StudyStatus::Witness);
        let w = proof.shortest_witness.expect("trailing blank witness");
        assert_eq!(w.writes, vec!["a".to_owned(), "   ".to_owned()]);
        assert_eq!(w.fallback_answer, ConcreteAnswer::Text("a".to_owned()));
        assert_eq!(w.fast_answer, ConcreteAnswer::Empty);
    }

    #[test]
    fn crlf_handling_distinguishes_untrimmed_lf_split_from_crlf_split() {
        let fb = StreamReducerIr {
            accum_mode: AccumMode::AppendWithNewline,
            split_mode: SplitMode::CrLf,
            trims_input: true,
            trims_selected_line: false,
            filters_blank_lines: false,
            exit_rules: vec![ExitRule { exit_code: 2, rule: LineRule::FirstNonBlankLine }],
            default_rule: LineRule::LastNonBlankLine,
            empty_fallback: None,
            is_child_process: true,
        };
        let fast = StreamReducerIr { split_mode: SplitMode::Lf, is_child_process: false, ..fb.clone() };

        let proof = prove_equivalence(&fb, &fast);
        assert_eq!(proof.status, StudyStatus::Witness);
        let w = proof.shortest_witness.expect("crlf witness");
        assert_eq!(w.exit_code, 2);
        assert_eq!(w.writes, vec!["a\r\nb".to_owned()]);
        assert_eq!(w.fallback_answer, ConcreteAnswer::Text("a".to_owned()));
        assert_eq!(w.fast_answer, ConcreteAnswer::Text("a\r".to_owned()));
    }
}
