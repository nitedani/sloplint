//! Exact WHATWG UTF-8 byte-stream transducer and exhaustive chunk-boundary partition solver.

use std::collections::{BTreeMap, BTreeSet};

pub const JSON_LINE_FIXTURE: &str = "\"é💡\"\n";
pub const TEXT_STREAM_FIXTURE: &str = "A💡Z";

/// Stateful WHATWG UTF-8 streaming decoder matching `TextDecoder('utf-8')` and Node's
/// `Buffer.toString('utf8')` / `StringDecoder('utf8')` maximal-subpart replacement semantics.
#[derive(Debug, Clone)]
pub struct Utf8StreamDecoder {
    code_point: u32,
    bytes_seen: u8,
    bytes_needed: u8,
    lower_boundary: u8,
    upper_boundary: u8,
}

impl Default for Utf8StreamDecoder {
    fn default() -> Self {
        Self::new()
    }
}

impl Utf8StreamDecoder {
    pub fn new() -> Self {
        Self { code_point: 0, bytes_seen: 0, bytes_needed: 0, lower_boundary: 0x80, upper_boundary: 0xBF }
    }

    /// Number of buffered bytes from an incomplete multibyte scalar (at most 3).
    pub fn pending_len(&self) -> usize {
        if self.bytes_needed == 0 { 0 } else { 1 + self.bytes_seen as usize }
    }

    fn reset(&mut self) {
        self.code_point = 0;
        self.bytes_seen = 0;
        self.bytes_needed = 0;
        self.lower_boundary = 0x80;
        self.upper_boundary = 0xBF;
    }

    pub fn push(&mut self, bytes: &[u8], out: &mut String) {
        let mut idx = 0;
        while idx < bytes.len() {
            let b = bytes[idx];
            if self.bytes_needed == 0 {
                match b {
                    0x00..=0x7F => out.push(b as char),
                    0xC2..=0xDF => {
                        self.bytes_needed = 1;
                        self.code_point = u32::from(b & 0x1F);
                    }
                    0xE0..=0xEF => {
                        if b == 0xE0 {
                            self.lower_boundary = 0xA0;
                        } else if b == 0xED {
                            self.upper_boundary = 0x9F;
                        }
                        self.bytes_needed = 2;
                        self.code_point = u32::from(b & 0x0F);
                    }
                    0xF0..=0xF4 => {
                        if b == 0xF0 {
                            self.lower_boundary = 0x90;
                        } else if b == 0xF4 {
                            self.upper_boundary = 0x8F;
                        }
                        self.bytes_needed = 3;
                        self.code_point = u32::from(b & 0x07);
                    }
                    _ => out.push('\u{FFFD}'),
                }
                idx += 1;
            } else if b < self.lower_boundary || b > self.upper_boundary {
                self.reset();
                out.push('\u{FFFD}');
                // Reprocess `b` in the ground state without advancing `idx`.
            } else {
                self.lower_boundary = 0x80;
                self.upper_boundary = 0xBF;
                self.code_point = (self.code_point << 6) | u32::from(b & 0x3F);
                self.bytes_seen += 1;
                idx += 1;
                if self.bytes_seen == self.bytes_needed {
                    let ch = char::from_u32(self.code_point).unwrap_or('\u{FFFD}');
                    self.reset();
                    out.push(ch);
                }
            }
        }
    }

    pub fn finish(&mut self, out: &mut String) {
        if self.bytes_needed != 0 {
            self.reset();
            out.push('\u{FFFD}');
        }
    }
}

/// Calls `f` for each contiguous chunk slice defined by `cut_mask`, where bit `i`
/// marks a boundary after byte `i + 1`.
fn for_each_chunk<'a>(bytes: &'a [u8], cut_mask: u64, mut f: impl FnMut(&'a [u8])) {
    if bytes.is_empty() {
        return;
    }
    let mut start = 0usize;
    let gaps = bytes.len() - 1;
    for gap in 0..gaps {
        if gap < 64 && (cut_mask & (1u64 << gap)) != 0 {
            f(&bytes[start..=gap]);
            start = gap + 1;
        }
    }
    f(&bytes[start..]);
}

/// Decodes each chunk independently with a fresh UTF-8 decoder, matching
/// `chunk.toString('utf8')` and `new TextDecoder().decode(chunk)` / `.decode(chunk)`.
pub fn decode_fresh_per_chunk(bytes: &[u8], cut_mask: u64) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for_each_chunk(bytes, cut_mask, |chunk| {
        let mut decoder = Utf8StreamDecoder::new();
        decoder.push(chunk, &mut out);
        decoder.finish(&mut out);
    });
    out
}

/// Decodes all chunks through one persistent streaming UTF-8 decoder, flushing only
/// at final EOF (matching `StringDecoder` and `TextDecoder.decode(chunk, { stream: true })`).
pub fn decode_persistent_stream(bytes: &[u8], cut_mask: u64) -> String {
    let mut out = String::with_capacity(bytes.len());
    let mut decoder = Utf8StreamDecoder::new();
    for_each_chunk(bytes, cut_mask, |chunk| {
        decoder.push(chunk, &mut out);
    });
    decoder.finish(&mut out);
    out
}

/// 1-based byte offsets after which a single cut splits inside a multibyte UTF-8 scalar.
pub fn interior_bad_cuts(bytes: &[u8]) -> Vec<usize> {
    bytes.iter().enumerate().skip(1).filter_map(|(idx, &b)| ((b & 0xC0) == 0x80).then_some(idx)).collect()
}

/// Exact analytical `(total, identical, changed)` partition counts for nonempty valid UTF-8
/// up to 128 bytes: `2^(n-1)` total, `2^(m-1)` identical where `m` is the scalar count.
pub fn closed_form_valid_utf8_counts(text: &str) -> Option<(u128, u128, u128)> {
    let n = text.len();
    if n == 0 || n > 128 {
        return None;
    }
    let m = text.chars().count();
    let total = 1u128 << (n - 1);
    let identical = 1u128 << (m - 1);
    Some((total, identical, total - identical))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SingleCutOutcome {
    pub decoded: String,
    pub json_valid: bool,
    pub changed: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PartitionAnalysis {
    pub single_read: String,
    pub bytes: Vec<u8>,
    pub expect_json: bool,
    pub total: u64,
    pub parsed_valid_json: u64,
    pub identical: u64,
    pub changed: u64,
    pub persistent_preserved: u64,
    pub max_pending_bytes: usize,
    pub distinct_outputs: usize,
    pub bad_cuts: Vec<usize>,
    pub single_cuts: BTreeMap<String, SingleCutOutcome>,
}

/// Exhaustively solves all `2^(n-1)` byte-boundary partitions of `fixture` (requiring `1 <= n <= 16`).
pub fn analyze_fixture(fixture: &str, expect_json: bool) -> PartitionAnalysis {
    let bytes = fixture.as_bytes();
    assert!(!bytes.is_empty() && bytes.len() <= 16, "exhaustive solver fixture must be 1..=16 bytes");
    let total = 1u64 << (bytes.len() - 1);
    let single_read = decode_fresh_per_chunk(bytes, 0);
    let baseline_json = expect_json.then(|| serde_json::from_str::<serde_json::Value>(single_read.trim()).ok()).flatten();

    let mut parsed_valid_json = 0u64;
    let mut identical = 0u64;
    let mut changed = 0u64;
    let mut persistent_preserved = 0u64;
    let mut distinct = BTreeSet::new();

    for mask in 0..total {
        let decoded = decode_fresh_per_chunk(bytes, mask);
        let is_changed = decoded != single_read;
        if is_changed {
            changed += 1;
        } else {
            identical += 1;
        }
        if decode_persistent_stream(bytes, mask) == single_read {
            persistent_preserved += 1;
        }
        if expect_json && let Ok(val) = serde_json::from_str::<serde_json::Value>(decoded.trim()) {
            parsed_valid_json += 1;
            debug_assert!(!is_changed || baseline_json.as_ref() != Some(&val));
        }
        distinct.insert(decoded);
    }

    if let Some((cf_total, cf_identical, cf_changed)) = closed_form_valid_utf8_counts(fixture) {
        debug_assert_eq!(cf_total, u128::from(total));
        debug_assert_eq!(cf_identical, u128::from(identical));
        debug_assert_eq!(cf_changed, u128::from(changed));
    }

    let mut max_pending_bytes = 0usize;
    let mut probe_decoder = Utf8StreamDecoder::new();
    let mut probe_out = String::with_capacity(bytes.len());
    for &b in bytes {
        probe_decoder.push(&[b], &mut probe_out);
        max_pending_bytes = max_pending_bytes.max(probe_decoder.pending_len());
    }
    probe_decoder.finish(&mut probe_out);

    let mut single_cuts = BTreeMap::new();
    for cut in 1..bytes.len() {
        let mask = 1u64 << (cut - 1);
        let decoded = decode_fresh_per_chunk(bytes, mask);
        let is_changed = decoded != single_read;
        let json_valid = expect_json && serde_json::from_str::<serde_json::Value>(decoded.trim()).is_ok();
        single_cuts.insert(cut.to_string(), SingleCutOutcome { decoded, json_valid, changed: is_changed });
    }

    PartitionAnalysis {
        single_read,
        bytes: bytes.to_vec(),
        expect_json,
        total,
        parsed_valid_json,
        identical,
        changed,
        persistent_preserved,
        max_pending_bytes,
        distinct_outputs: distinct.len(),
        bad_cuts: interior_bad_cuts(bytes),
        single_cuts,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn json_line_fixture_exact_counts_and_single_cuts() {
        let res = analyze_fixture(JSON_LINE_FIXTURE, true);
        assert_eq!(res.bytes, vec![34, 195, 169, 240, 159, 146, 161, 34, 10]);
        assert_eq!(res.total, 256);
        assert_eq!(res.parsed_valid_json, 256);
        assert_eq!(res.identical, 16);
        assert_eq!(res.changed, 240);
        assert_eq!(res.distinct_outputs, 8);
        assert_eq!(res.bad_cuts, vec![2, 4, 5, 6]);
        assert_eq!(closed_form_valid_utf8_counts(JSON_LINE_FIXTURE), Some((256, 16, 240)));

        let cut2 = &res.single_cuts["2"];
        assert_eq!(cut2.decoded, "\"\u{FFFD}\u{FFFD}💡\"\n");
        assert!(cut2.json_valid);
        assert!(cut2.changed);

        let cut4 = &res.single_cuts["4"];
        assert_eq!(cut4.decoded, "\"é\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}\"\n");
        assert!(cut4.json_valid);
        assert!(cut4.changed);

        let cut5 = &res.single_cuts["5"];
        assert_eq!(cut5.decoded, "\"é\u{FFFD}\u{FFFD}\u{FFFD}\"\n");
        assert!(cut5.json_valid);
        assert!(cut5.changed);

        let cut6 = &res.single_cuts["6"];
        assert_eq!(cut6.decoded, "\"é\u{FFFD}\u{FFFD}\"\n");
        assert!(cut6.json_valid);
        assert!(cut6.changed);

        for safe in ["1", "3", "7", "8"] {
            let s = &res.single_cuts[safe];
            assert_eq!(s.decoded, JSON_LINE_FIXTURE);
            assert!(s.json_valid);
            assert!(!s.changed);
        }
    }

    #[test]
    fn text_stream_fixture_exact_counts_and_persistent_stream_preserves_all() {
        let res = analyze_fixture(TEXT_STREAM_FIXTURE, false);
        assert_eq!(res.bytes, vec![65, 240, 159, 146, 161, 90]);
        assert_eq!(res.total, 32);
        assert_eq!(res.identical, 4);
        assert_eq!(res.changed, 28);
        assert_eq!(res.bad_cuts, vec![2, 3, 4]);
        assert_eq!(closed_form_valid_utf8_counts(TEXT_STREAM_FIXTURE), Some((32, 4, 28)));

        for fixture in ["OK", "é", TEXT_STREAM_FIXTURE, "é☃💡", JSON_LINE_FIXTURE] {
            let bytes = fixture.as_bytes();
            let total = 1u64 << (bytes.len() - 1);
            for mask in 0..total {
                assert_eq!(decode_persistent_stream(bytes, mask), fixture, "fixture={fixture:?} mask={mask}");
            }
        }
    }

    #[test]
    fn streaming_decoder_buffers_at_most_three_pending_bytes() {
        let bytes = "💡".as_bytes();
        let mut decoder = Utf8StreamDecoder::new();
        let mut out = String::new();
        for (i, &b) in bytes.iter().enumerate() {
            decoder.push(&[b], &mut out);
            let expected_pending = if i < 3 { i + 1 } else { 0 };
            assert_eq!(decoder.pending_len(), expected_pending);
        }
        decoder.finish(&mut out);
        assert_eq!(out, "💡");
        assert_eq!(decoder.pending_len(), 0);
    }
}
