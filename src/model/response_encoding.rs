//! Plain-data facts, exact UTF-8 BOM preservation oracle, and pure-Rust symbolic
//! trace-equivalence algebra for `repeated-response-encoding`.
//!
//! Proves UTF-8 BOM byte-preservation across all `3,906` words of length `0..=5` over
//! `{'a', '\0', 'é', '🍀', '\u{FEFF}'}` (`781` failures per BOM-stripping site, shortest
//! witness single `U+FEFF` / `EF BB BF` -> `""`), and models exact per-branch operation
//! traces across Boolean choices and read outcomes for independent equivalence verification.

use crate::finding::Span;

/// Maximum number of response-encoding handlers consolidated in one family.
pub const MAX_RESPONSE_ENCODING_HANDLERS: usize = 8;

/// Maximum number of packages spanned by one response-encoding clone family.
pub const MAX_RESPONSE_ENCODING_PACKAGES: usize = 4;

/// Maximum number of expanded symbolic paths per handler.
pub const MAX_RESPONSE_ENCODING_PATHS: usize = 64;

/// Exact 5-scalar alphabet used by the UTF-8 BOM preservation oracle.
pub const BOM_ALPHABET: [char; 5] = ['a', '\0', 'é', '🍀', '\u{FEFF}'];

/// Maximum word length in Unicode scalars (`0..=5`).
pub const BOM_MAX_LEN: usize = 5;

/// Exact number of words enumerated per site: `1 + 5 + 25 + 125 + 625 + 3,125 = 3,906`.
pub const BOM_WORDS_PER_SITE: usize = 3_906;

/// Exact number of words starting with U+FEFF per site: `1 + 5 + 25 + 125 + 625 = 781`.
pub const BOM_STRIPPED_PER_SITE: usize = 781;

/// UTF-8 encoding of U+FEFF (Byte Order Mark).
pub const UTF8_BOM_BYTES: [u8; 3] = [0xEF, 0xBB, 0xBF];

/// How a conditional HTTP response adapter decodes a text response body.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TextDecodeMode {
    /// Fetch `Body.text()` — WHATWG UTF-8 decode strips a leading UTF-8 BOM (`EF BB BF`).
    FetchText,
    /// `new TextDecoder(label, { ignoreBOM })` on a complete `ArrayBuffer`.
    TextDecoder { ignore_bom: bool },
}

impl TextDecodeMode {
    pub fn preserves_utf8_bom(self) -> bool {
        matches!(self, Self::TextDecoder { ignore_bom: true })
    }

    pub fn label(self) -> &'static str {
        match self {
            Self::FetchText => "res.text()",
            Self::TextDecoder { ignore_bom: false } => "TextDecoder(ignoreBOM: false)",
            Self::TextDecoder { ignore_bom: true } => "TextDecoder(ignoreBOM: true)",
        }
    }
}

/// Result of exhaustive 0–5 scalar UTF-8 BOM preservation checking on one decode site.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BomCheckResult {
    pub checked: usize,
    pub stripped_bom: usize,
    pub shortest_counterexample: Option<String>,
}

/// Non-stateful regular expression literal `(pattern, flags)` extracted from a media/encoding predicate.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RegexSpec {
    pub pattern: String,
    pub flags: String,
}

impl RegexSpec {
    pub fn is_stateful(&self) -> bool {
        self.flags.contains('g') || self.flags.contains('y')
    }

    pub fn render_literal(&self) -> String {
        format!("/{}/{}", self.pattern, self.flags)
    }
}

/// One occurrence of a non-stateful media/encoding regex in a response-adapter file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SharedRegexUse {
    pub spec: RegexSpec,
    /// Byte span `[start, end)` of the regex literal itself.
    pub literal_span: (u32, u32),
    /// If defined as a top-level non-exported `const NAME = /.../`, its `(name, stmt_span)`.
    pub local_const: Option<(String, (u32, u32))>,
}

/// Syntax form of a conditional binary-vs-text response-body encoder site.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EncoderBranchForm {
    /// `cond ? binFn(await res.arrayBuffer()) : <textDecode(await res.arrayBuffer() | res.text())>`
    TernaryInlineAwait {
        inverted: bool,
        /// Span of the enclosing statement (`const body = ...` or `body = ...` or `return ...`)
        /// so standalone local nullable-decoder insertion can preserve exact indentation.
        stmt_span: (u32, u32),
    },
    /// `const buf = await res.arrayBuffer(); ... cond ? binFn(buf) : new TextDecoder(...).decode(buf)`
    TernaryBuffered { buffer_ident: String, inverted: bool, stmt_span: (u32, u32) },
    /// `if (cond) { target = binFn(await res.arrayBuffer()) } else { target = ... }`
    IfElseAssign { target_ident: String, inverted: bool },
}

/// One extracted conditional response-body encoding site in a source file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResponseEncodingSite {
    pub span: Span,
    /// Byte span `[start, end)` of the expression or statement replaced by the refactor.
    pub rewrite_span: (u32, u32),
    /// Byte span `[start, end)` of the enclosing async handler function.
    pub fn_span: (u32, u32),
    /// Name of the enclosing function (or `<anonymous>`), used only in diagnostics.
    pub fn_name: String,
    /// Exact trimmed source text of the Boolean condition deciding binary vs text.
    pub condition_source: String,
    /// Exact trimmed source text of the binary encoder callee (e.g. `encodeBase64`).
    pub binary_encoder_source: String,
    /// Exact trimmed source text of the response object receiver (e.g. `res`).
    pub response_source: String,
    /// Exact trimmed source text of the buffer expression (e.g. `await res.arrayBuffer()` or `buffer`).
    pub buffer_expr_source: String,
    /// Exact UTF-8 decoding mode on the text branch.
    pub decode_mode: TextDecodeMode,
    /// Normalized UTF-8 label passed to `TextDecoder` (default `"utf-8"`).
    pub decoder_label: String,
    /// Branch syntax form.
    pub form: EncoderBranchForm,
    /// True when the site already uses a local nullable-decoder selector before the single `await`
    /// (prevents re-flagging standalone sibling packages after consolidation).
    pub uses_local_selector: bool,
    /// Ordered list of response header reads in the enclosing function (`unconditional:<name>` or `conditional:<name>`).
    pub header_reads: Vec<String>,
    /// Non-stateful media/encoding regex uses in this file.
    pub regexes: Vec<SharedRegexUse>,
    /// Import indices (into `FileFacts::imports`) referenced by this site's proof path.
    pub proof_imports: Vec<usize>,
    /// Exact bounded UTF-8 BOM preservation proof across all 3,906 0–5 scalar words.
    pub bom_check: BomCheckResult,
}

/// All extracted response-encoding sites and safety hazards in one source file.
#[derive(Clone, Debug, Default)]
pub struct ResponseEncodingFacts {
    pub sites: Vec<ResponseEncodingSite>,
    /// Import indices whose namespace binding is enumerated or escaped.
    pub namespace_enumerated_imports: Vec<usize>,
    /// True when the file shadows/mutates intrinsics, uses `eval`/`with`, has stateful `g`/`y` regexes,
    /// reuses a module/class `TextDecoder`, or reflects on predicate/handler source.
    pub has_hazard: bool,
    /// Count of candidate sites explicitly blocked by hazards (reused decoder, non-UTF-8 label, etc.).
    pub blocked_sites: usize,
}

/// Read outcome of `await res.arrayBuffer()` during symbolic trace expansion.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ReadOutcome {
    ResolveBytes,
    RejectRead,
}

/// One observable operation in an expanded response-encoding execution trace.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TraceOp {
    /// Response header lookup (order + conditionality preserved).
    ReadHeader(String),
    /// Evaluating a non-stateful media/encoding regex.
    TestRegex { pattern: String, flags: String },
    /// Selecting the binary encoder function prior to buffer consumption.
    SelectBinaryEncoder(String),
    /// Constructing a fresh `TextDecoder(label, { ignoreBOM })` and capturing its `.decode` receiver.
    ConstructTextDecoder { label: String, ignore_bom: bool },
    /// Single `await <response>.arrayBuffer()` suspension boundary.
    AwaitArrayBuffer(String),
    /// Rejecting with the original `arrayBuffer()` read error without invoking the encoder/decoder.
    PropagateRejection,
    /// Consuming resolved opaque bytes with the selected binary encoder.
    ConsumeBytesBinary { callee: String },
    /// Consuming resolved opaque bytes with the bound `TextDecoder.decode`.
    ConsumeBytesText { label: String, ignore_bom: bool },
}

/// Expanded operation sequence for one `(is_binary, read_outcome)` path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BranchTrace {
    pub is_binary: bool,
    pub read_outcome: ReadOutcome,
    pub ops: Vec<TraceOp>,
}

/// Complete expanded symbolic trace summary for one response-encoding call site.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallerTraceSummary {
    pub branches: Vec<BranchTrace>,
    pub await_count_per_branch: usize,
}

/// Finite 3,906-word UTF-8 BOM disagreement summary between two text decode modes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BomDisagreement {
    pub total_words: usize,
    pub failing_words: usize,
    pub shortest_counterexample: String,
    pub first_witness_hex: String,
}

/// Enumerate all `3,906` words of length `0..=5` over `BOM_ALPHABET` in shortest-first order.
pub fn enumerate_bom_words() -> Vec<String> {
    let mut words = Vec::with_capacity(BOM_WORDS_PER_SITE);
    words.push(String::new());
    let mut prev_start = 0usize;
    for _len in 1..=BOM_MAX_LEN {
        let prev_end = words.len();
        for idx in prev_start..prev_end {
            let base = words[idx].clone();
            for &ch in &BOM_ALPHABET {
                let mut next = String::with_capacity(base.len() + ch.len_utf8());
                next.push_str(&base);
                next.push(ch);
                words.push(next);
            }
        }
        prev_start = prev_end;
    }
    words
}

/// Decode valid UTF-8 `bytes` according to `mode` and return the resulting decoded string.
pub fn simulate_utf8_decode(bytes: &[u8], mode: TextDecodeMode) -> String {
    let effective = if mode.preserves_utf8_bom() { bytes } else { bytes.strip_prefix(&UTF8_BOM_BYTES).unwrap_or(bytes) };
    String::from_utf8_lossy(effective).into_owned()
}

/// Prove UTF-8 BOM byte-preservation for `mode` across all `3,906` 0–5 scalar words over `BOM_ALPHABET`.
pub fn prove_utf8_bom_preservation(mode: TextDecodeMode) -> BomCheckResult {
    let words = enumerate_bom_words();
    let mut stripped_bom = 0usize;
    let mut shortest_counterexample: Option<String> = None;

    for word in &words {
        let orig_bytes = word.as_bytes();
        let decoded = simulate_utf8_decode(orig_bytes, mode);
        if decoded.as_bytes() != orig_bytes {
            stripped_bom += 1;
            if shortest_counterexample.is_none() {
                shortest_counterexample = Some(word.clone());
            }
        }
    }

    BomCheckResult { checked: words.len(), stripped_bom, shortest_counterexample }
}

/// Compare two text decode modes across all `3,906` words, returning exact mismatch counts
/// and shortest hex witness (`"EF BB BF"`) when they disagree.
pub fn find_bom_disagreement(expected: TextDecodeMode, actual: TextDecodeMode) -> Option<BomDisagreement> {
    if expected.preserves_utf8_bom() == actual.preserves_utf8_bom() {
        return None;
    }
    let words = enumerate_bom_words();
    let mut failing = 0usize;
    let mut first: Option<String> = None;
    for word in &words {
        let orig_bytes = word.as_bytes();
        let exp = simulate_utf8_decode(orig_bytes, expected);
        let act = simulate_utf8_decode(orig_bytes, actual);
        if exp != act {
            failing += 1;
            if first.is_none() {
                first = Some(word.clone());
            }
        }
    }
    first.map(|shortest_counterexample| {
        let first_witness_hex = shortest_counterexample.as_bytes().iter().map(|b| format!("{b:02X}")).collect::<Vec<_>>().join(" ");
        BomDisagreement { total_words: words.len(), failing_words: failing, shortest_counterexample, first_witness_hex }
    })
}

/// Expand all `(is_binary, read_outcome)` combinations (`4` paths, capped well below `MAX_RESPONSE_ENCODING_PATHS`)
/// into exact ordered operation traces for independent equivalence checking.
pub fn expand_caller_trace(
    header_reads: &[String],
    regexes: &[RegexSpec],
    binary_encoder: &str,
    response_receiver: &str,
    decoder_label: &str,
    decode_mode: TextDecodeMode,
    await_count: usize,
) -> CallerTraceSummary {
    let mut branches = Vec::with_capacity(4);
    for is_binary in [true, false] {
        for read_outcome in [ReadOutcome::ResolveBytes, ReadOutcome::RejectRead] {
            let mut ops = Vec::with_capacity(header_reads.len() + regexes.len() + 4);
            for h in header_reads {
                ops.push(TraceOp::ReadHeader(h.clone()));
            }
            for rx in regexes {
                ops.push(TraceOp::TestRegex { pattern: rx.pattern.clone(), flags: rx.flags.clone() });
            }
            if is_binary {
                ops.push(TraceOp::SelectBinaryEncoder(binary_encoder.to_string()));
            } else if let TextDecodeMode::TextDecoder { ignore_bom } = decode_mode {
                ops.push(TraceOp::ConstructTextDecoder { label: decoder_label.to_string(), ignore_bom });
            }
            for _ in 0..await_count {
                ops.push(TraceOp::AwaitArrayBuffer(response_receiver.to_string()));
            }
            match read_outcome {
                ReadOutcome::RejectRead => ops.push(TraceOp::PropagateRejection),
                ReadOutcome::ResolveBytes => {
                    if is_binary {
                        ops.push(TraceOp::ConsumeBytesBinary { callee: binary_encoder.to_string() });
                    } else {
                        let ignore_bom = decode_mode.preserves_utf8_bom();
                        ops.push(TraceOp::ConsumeBytesText { label: decoder_label.to_string(), ignore_bom });
                    }
                }
            }
            branches.push(BranchTrace { is_binary, read_outcome, ops });
        }
    }
    CallerTraceSummary { branches, await_count_per_branch: await_count }
}

/// Normalize a `TextDecoder` encoding label if it denotes UTF-8 per WHATWG Encoding Standard,
/// returning `None` for non-UTF-8 encodings (which must abstain).
pub fn normalize_utf8_label(raw: &str) -> Option<&'static str> {
    match raw.trim().to_ascii_lowercase().as_str() {
        "" | "utf-8" | "utf8" | "unicode-1-1-utf-8" | "unicode11utf8" | "unicode20utf8" | "x-unicode20utf8" => Some("utf-8"),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bom_alphabet_enumerates_exact_3906_words_in_shortest_first_order() {
        let words = enumerate_bom_words();
        assert_eq!(words.len(), BOM_WORDS_PER_SITE);
        assert_eq!(words[0], "");
        assert_eq!(words[1], "a");
        assert_eq!(words[2], "\0");
        assert_eq!(words[3], "é");
        assert_eq!(words[4], "🍀");
        assert_eq!(words[5], "\u{FEFF}");
        assert_eq!(words[6], "aa");
    }

    #[test]
    fn fetch_text_and_default_decoder_strip_exact_781_of_3906_and_3124_across_4_sites() {
        let fetch_res = prove_utf8_bom_preservation(TextDecodeMode::FetchText);
        assert_eq!(fetch_res.checked, 3_906);
        assert_eq!(fetch_res.stripped_bom, 781);
        assert_eq!(fetch_res.shortest_counterexample.as_deref(), Some("\u{FEFF}"));
        assert_eq!(simulate_utf8_decode("\u{FEFF}".as_bytes(), TextDecodeMode::FetchText), "");

        let default_dec = prove_utf8_bom_preservation(TextDecodeMode::TextDecoder { ignore_bom: false });
        assert_eq!(default_dec.checked, 3_906);
        assert_eq!(default_dec.stripped_bom, 781);
        assert_eq!(default_dec.shortest_counterexample.as_deref(), Some("\u{FEFF}"));

        // 4 Hono adapter sites: 3,124 / 15,624 -> 0
        assert_eq!(fetch_res.stripped_bom * 4, 3_124);
        assert_eq!(fetch_res.checked * 4, 15_624);

        let safe_dec = prove_utf8_bom_preservation(TextDecodeMode::TextDecoder { ignore_bom: true });
        assert_eq!(safe_dec.checked, 3_906);
        assert_eq!(safe_dec.stripped_bom, 0);
        assert_eq!(safe_dec.shortest_counterexample, None);
    }

    #[test]
    fn flipped_ignore_bom_disagrees_on_exact_781_per_site_1562_across_two_callers() {
        let good = TextDecodeMode::TextDecoder { ignore_bom: true };
        let bad = TextDecodeMode::TextDecoder { ignore_bom: false };
        assert_eq!(find_bom_disagreement(good, good), None);
        let diff = find_bom_disagreement(good, bad).expect("ignoreBOM: false must disagree with ignoreBOM: true");
        assert_eq!(diff.total_words, 3_906);
        assert_eq!(diff.failing_words, 781);
        assert_eq!(diff.failing_words * 2, 1_562);
        assert_eq!(diff.shortest_counterexample, "\u{FEFF}");
        assert_eq!(diff.first_witness_hex, "EF BB BF");
    }

    #[test]
    fn non_utf8_labels_abstain() {
        assert_eq!(normalize_utf8_label("utf-8"), Some("utf-8"));
        assert_eq!(normalize_utf8_label("UTF8"), Some("utf-8"));
        assert_eq!(normalize_utf8_label("iso-8859-1"), None);
        assert_eq!(normalize_utf8_label("utf-16le"), None);
        assert_eq!(normalize_utf8_label("latin1"), None);
    }
}
