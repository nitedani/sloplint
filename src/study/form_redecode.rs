//! Pure-Rust Exact WHATWG `application/x-www-form-urlencoded` + `decodeURIComponent` Prover
//! (`form-value-redecode`).
//!
//! Composes the following operations on values traced by the word flow analysis.
//! 1. Exact WHATWG URL Standard §5.1 `application/x-www-form-urlencoded` serializer (`URLSearchParams.toString`),
//! 2. Exact WHATWG URL Standard §5.1 `application/x-www-form-urlencoded` parser (`new URLSearchParams(str).entries()`),
//! 3. Exact ECMAScript §19.2.6 `encodeURIComponent` / `decodeURIComponent` (returning `Err(UriError)` on
//!    malformed `%` sequences or invalid UTF-8 byte sequences),
//!
//! across the exact finite word lattice of lengths `0..=4` over ordered alphabet
//! `['%', '4', '0', 'F', 'a', '+', 'x', ' ']`, skipping nonempty all-digit strings (`4,651` words)
//! × 2 observation shapes (`SingleField` `q=<wire>`, `RepeatedKey` `q=x&q=<wire>`) = `9,302`
//! decisions.
//!
//! Reports:
//! - `StudyStatus::Witness` with the shortest-word-first witness (`"%44"` -> `"D"` for conditional
//!   `/%[0-9A-Fa-f]{2}/`, `"%"` / `q=%25` -> `URIError` for unconditional `decodeURIComponent`),
//! - `StudyStatus::ExhaustiveWithinScope` when all `9,302` decisions round-trip identically (`0` failures),
//! - `StudyStatus::Unknown` on soundness blockers (silent in default CLI).

use super::word_flow;
use crate::model::Program;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use std::collections::BTreeMap;

pub const ALPHABET: [char; 8] = ['%', '4', '0', 'F', 'a', '+', 'x', ' '];
pub const MAX_WORD_LEN: usize = 4;
pub const WORDS_PER_SHAPE: usize = 4_651;
pub const TOTAL_DECISIONS: usize = 9_302;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Decoder {
    Component,
    Uri,
}

impl Decoder {
    fn name(self) -> &'static str {
        match self {
            Self::Component => "decodeURIComponent",
            Self::Uri => "decodeURI",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum SecondDecodeMode {
    /// No `decodeURIComponent` is called on `URLSearchParams` entry values.
    None,
    /// `decodeURIComponent(v)` is guarded by a `/%[0-9A-Fa-f]{2}/` predicate (inline or helper).
    ConditionalPercentHex,
    /// `decodeURIComponent(v)` is called unconditionally on every `URLSearchParams` entry value.
    Unconditional,
    /// `decodeURIComponent(encodeURIComponent(v))` is called — an exact identity no-op.
    EncodeThenDecode,
}

impl SecondDecodeMode {
    pub const fn label(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::ConditionalPercentHex => "conditional-percent-hex",
            Self::Unconditional => "unconditional",
            Self::EncodeThenDecode => "encode-then-decode",
        }
    }

    pub const fn description(self) -> &'static str {
        match self {
            Self::None => "single form decode",
            Self::ConditionalPercentHex => "conditional URI decode guarded by /%[0-9A-Fa-f]{2}/",
            Self::Unconditional => "unconditional second URI decode on form values",
            Self::EncodeThenDecode => "safe decodeURIComponent(encodeURIComponent(v)) identity",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FormCodecPairIr {
    pub path: String,
    pub name: String,
    pub source_digests: Vec<(String, String)>,
    pub mode: SecondDecodeMode,
    pub decoder: Decoder,
    pub form_data: bool,
    pub catches_uri_error: bool,
    pub sites: Vec<StudySite>,
    pub unknown_reasons: Vec<String>,
}

// ---------------------------------------------------------------------------
// Exact WHATWG `application/x-www-form-urlencoded` & ECMAScript URI Codecs
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UriError {
    MalformedEscape,
    InvalidUtf8,
}

impl UriError {
    pub const fn label(self) -> &'static str {
        match self {
            Self::MalformedEscape => "URIError: malformed URI sequence",
            Self::InvalidUtf8 => "URIError: invalid UTF-8 sequence",
        }
    }
}

/// Exact WHATWG URL Standard §5.1 `application/x-www-form-urlencoded` byte serializer.
pub fn form_urlencode_component(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    for &b in input.as_bytes() {
        match b {
            b' ' => out.push('+'),
            b'*' | b'-' | b'.' | b'0'..=b'9' | b'A'..=b'Z' | b'_' | b'a'..=b'z' => out.push(b as char),
            _ => {
                out.push('%');
                out.push(hex_upper(b >> 4));
                out.push(hex_upper(b & 0x0F));
            }
        }
    }
    out
}

/// Serializes `(name, value)` pairs with exact WHATWG `URLSearchParams.prototype.toString()` semantics.
pub fn form_urlencode_pairs(pairs: &[(&str, &str)]) -> String {
    let mut out = String::new();
    for (idx, (k, v)) in pairs.iter().enumerate() {
        if idx > 0 {
            out.push('&');
        }
        out.push_str(&form_urlencode_component(k));
        out.push('=');
        out.push_str(&form_urlencode_component(v));
    }
    out
}

/// Parses an `application/x-www-form-urlencoded` string with exact WHATWG `new URLSearchParams(str)` semantics.
pub fn form_urldecode_pairs(input: &str) -> Vec<(String, String)> {
    let stripped = input.strip_prefix('?').unwrap_or(input);
    let mut out = Vec::new();
    for segment in stripped.split('&') {
        if segment.is_empty() {
            continue;
        }
        let (raw_name, raw_value) = match segment.find('=') {
            Some(eq) => (&segment[..eq], &segment[eq + 1..]),
            None => (segment, ""),
        };
        out.push((form_urldecode_component(raw_name), form_urldecode_component(raw_value)));
    }
    out
}

fn form_urldecode_component(input: &str) -> String {
    let bytes = input.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'+' => {
                out.push(b' ');
                i += 1;
            }
            b'%' if i + 2 < bytes.len() => {
                if let (Some(hi), Some(lo)) = (hex_val(bytes[i + 1]), hex_val(bytes[i + 2])) {
                    out.push((hi << 4) | lo);
                    i += 3;
                } else {
                    out.push(b'%');
                    i += 1;
                }
            }
            b => {
                out.push(b);
                i += 1;
            }
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

/// Exact ECMAScript §19.2.6.5 `encodeURIComponent`.
pub fn encode_uri_component(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    for &b in input.as_bytes() {
        if matches!(
            b,
            b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'-' | b'_' | b'.' | b'!' | b'~' | b'*' | b'\'' | b'(' | b')'
        ) {
            out.push(b as char);
        } else {
            out.push('%');
            out.push(hex_upper(b >> 4));
            out.push(hex_upper(b & 0x0F));
        }
    }
    out
}

/// Exact ECMAScript §19.2.6.2 `decodeURIComponent`, returning `Err(UriError)` on malformed
/// percent-escapes or invalid UTF-8 sequences (overlong encodings, lone continuations, surrogates,
/// or out-of-range code points).
pub fn decode_uri_component(input: &str) -> Result<String, UriError> {
    decode(input, Decoder::Component)
}

fn decode(input: &str, decoder: Decoder) -> Result<String, UriError> {
    let bytes = input.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] != b'%' {
            out.push(bytes[i]);
            i += 1;
            continue;
        }
        let b0 = parse_pct_byte(bytes, i)?;
        if b0 & 0x80 == 0 {
            if decoder == Decoder::Uri && b";/?:@&=+$,#".contains(&b0) {
                out.extend_from_slice(&bytes[i..i + 3]);
            } else {
                out.push(b0);
            }
            i += 3;
            continue;
        }
        let seq_len = b0.leading_ones() as usize;
        if !(2..=4).contains(&seq_len) {
            return Err(UriError::InvalidUtf8);
        }
        let mut seq = [0u8; 4];
        seq[0] = b0;
        for slot in seq.iter_mut().take(seq_len).skip(1) {
            i += 3;
            let cont = parse_pct_byte(bytes, i)?;
            if (cont & 0xC0) != 0x80 {
                return Err(UriError::InvalidUtf8);
            }
            *slot = cont;
        }
        if std::str::from_utf8(&seq[..seq_len]).is_err() {
            return Err(UriError::InvalidUtf8);
        }
        out.extend_from_slice(&seq[..seq_len]);
        i += 3;
    }
    String::from_utf8(out).map_err(|_| UriError::InvalidUtf8)
}

fn parse_pct_byte(bytes: &[u8], pos: usize) -> Result<u8, UriError> {
    if pos + 2 >= bytes.len() || bytes[pos] != b'%' {
        return Err(UriError::MalformedEscape);
    }
    let hi = hex_val(bytes[pos + 1]).ok_or(UriError::MalformedEscape)?;
    let lo = hex_val(bytes[pos + 2]).ok_or(UriError::MalformedEscape)?;
    Ok((hi << 4) | lo)
}

const fn hex_upper(nibble: u8) -> char {
    match nibble {
        0..=9 => (b'0' + nibble) as char,
        10..=15 => (b'A' + (nibble - 10)) as char,
        _ => '0',
    }
}

const fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

/// Exact `/%[0-9A-Fa-f]{2}/` predicate.
pub fn has_percent_hex(s: &str) -> bool {
    s.as_bytes().windows(3).any(|w| w[0] == b'%' && w[1].is_ascii_hexdigit() && w[2].is_ascii_hexdigit())
}

// ---------------------------------------------------------------------------
// Finite Word Lattice & Exact Prover
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ObservationShape {
    SingleField,
    RepeatedKey,
}

impl ObservationShape {
    pub const ALL: [Self; 2] = [Self::SingleField, Self::RepeatedKey];

    pub const fn label(self) -> &'static str {
        match self {
            Self::SingleField => "single-field",
            Self::RepeatedKey => "repeated-key",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RedecodeOutcome {
    WrongReturn(String),
    UriError(UriError),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FormRedecodeWitness {
    pub shape: ObservationShape,
    pub input: String,
    pub wire: String,
    pub after_form_parse: String,
    pub outcome: RedecodeOutcome,
}

impl FormRedecodeWitness {
    fn summary_line(&self, source: &str, decoder: &str) -> String {
        let sender = match self.shape {
            ObservationShape::SingleField => format!("{{ q: {:?} }}", self.input),
            ObservationShape::RepeatedKey => format!("{{ q: [\"x\", {:?}] }}", self.input),
        };
        match &self.outcome {
            RedecodeOutcome::WrongReturn(actual) => format!(
                "{sender} -> wire {:?} -> {source} returns {:?} -> {decoder} returns {:?} (expected {:?})",
                self.wire, self.after_form_parse, actual, self.input,
            ),
            RedecodeOutcome::UriError(err) => format!(
                "{sender} -> wire {:?} -> {source} returns {:?} -> {decoder} throws {} (expected {:?})",
                self.wire,
                self.after_form_parse,
                err.label(),
                self.input,
            ),
        }
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ShapeCounts {
    pub total: usize,
    pub wrong_returns: usize,
    pub uri_errors: usize,
}

impl ShapeCounts {
    pub const fn failures(self) -> usize {
        self.wrong_returns + self.uri_errors
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FormRedecodeProof {
    pub total_decisions: usize,
    pub words_per_shape: usize,
    pub single_field: ShapeCounts,
    pub repeated_key: ShapeCounts,
    pub shortest_witness: Option<FormRedecodeWitness>,
}

impl FormRedecodeProof {
    pub const fn failing_decisions(&self) -> usize {
        self.single_field.failures() + self.repeated_key.failures()
    }
}

pub fn prove_pair(pair: &FormCodecPairIr) -> Result<FormRedecodeProof, String> {
    if let Some(reason) = pair.unknown_reasons.first() {
        return Err(reason.clone());
    }
    Ok(prove(pair.mode, pair.catches_uri_error, pair.decoder))
}

/// Evaluates all `9,302` decisions (`4,651` non-numeric words of lengths `0..=4` over
/// `['%', '4', '0', 'F', 'a', '+', 'x', ' ']` × 2 observation shapes) for `(mode, catches_uri_error)`.
pub fn prove_mode(mode: SecondDecodeMode, catches_uri_error: bool) -> FormRedecodeProof {
    prove(mode, catches_uri_error, Decoder::Component)
}

fn prove(mode: SecondDecodeMode, catches_uri_error: bool, decoder: Decoder) -> FormRedecodeProof {
    let mut proof = FormRedecodeProof {
        total_decisions: 0,
        words_per_shape: 0,
        single_field: ShapeCounts::default(),
        repeated_key: ShapeCounts::default(),
        shortest_witness: None,
    };

    let mut word_buf = String::with_capacity(MAX_WORD_LEN);
    let base = ALPHABET.len();

    for len in 0..=MAX_WORD_LEN {
        let count = base.pow(len as u32);
        for mut code in 0..count {
            word_buf.clear();
            let mut digits = [0usize; MAX_WORD_LEN];
            for slot in digits[..len].iter_mut().rev() {
                *slot = code % base;
                code /= base;
            }
            for &d in &digits[..len] {
                word_buf.push(ALPHABET[d]);
            }

            if !word_buf.is_empty() && word_buf.bytes().all(|b| b.is_ascii_digit()) {
                continue;
            }

            proof.words_per_shape += 1;

            for shape in ObservationShape::ALL {
                let (wire, after_form_parse) = match shape {
                    ObservationShape::SingleField => {
                        let wire = form_urlencode_pairs(&[("q", &word_buf)]);
                        let parsed = form_urldecode_pairs(&wire);
                        let val = parsed.into_iter().next().map_or_else(String::new, |(_, v)| v);
                        (wire, val)
                    }
                    ObservationShape::RepeatedKey => {
                        let wire = form_urlencode_pairs(&[("q", "x"), ("q", &word_buf)]);
                        let parsed = form_urldecode_pairs(&wire);
                        let val = parsed.into_iter().nth(1).map_or_else(String::new, |(_, v)| v);
                        (wire, val)
                    }
                };

                let decoded = apply_second_decode(&after_form_parse, mode, catches_uri_error, decoder);
                proof.total_decisions += 1;
                let counts = match shape {
                    ObservationShape::SingleField => &mut proof.single_field,
                    ObservationShape::RepeatedKey => &mut proof.repeated_key,
                };
                counts.total += 1;

                match decoded {
                    Ok(actual) if actual == word_buf => {}
                    Ok(actual) => {
                        counts.wrong_returns += 1;
                        if proof.shortest_witness.is_none() {
                            proof.shortest_witness = Some(FormRedecodeWitness {
                                shape,
                                input: word_buf.clone(),
                                wire,
                                after_form_parse,
                                outcome: RedecodeOutcome::WrongReturn(actual),
                            });
                        }
                    }
                    Err(err) => {
                        counts.uri_errors += 1;
                        if proof.shortest_witness.is_none() {
                            proof.shortest_witness = Some(FormRedecodeWitness {
                                shape,
                                input: word_buf.clone(),
                                wire,
                                after_form_parse,
                                outcome: RedecodeOutcome::UriError(err),
                            });
                        }
                    }
                }
            }
        }
    }

    proof
}

fn apply_second_decode(
    after_form_parse: &str,
    mode: SecondDecodeMode,
    catches_uri_error: bool,
    decoder: Decoder,
) -> Result<String, UriError> {
    let res = match mode {
        SecondDecodeMode::None => Ok(after_form_parse.to_string()),
        SecondDecodeMode::EncodeThenDecode => decode_uri_component(&encode_uri_component(after_form_parse)),
        SecondDecodeMode::ConditionalPercentHex => {
            if has_percent_hex(after_form_parse) {
                decode(after_form_parse, decoder)
            } else {
                decode_uri_component(&encode_uri_component(after_form_parse))
            }
        }
        SecondDecodeMode::Unconditional => decode(after_form_parse, decoder),
    };
    match res {
        Err(_) if catches_uri_error => Ok(after_form_parse.to_string()),
        other => other,
    }
}

// ---------------------------------------------------------------------------
// StudyCase Builder & `--diff` Contrast
// ---------------------------------------------------------------------------

fn format_usize(n: usize) -> String {
    let s = n.to_string();
    let bytes = s.as_bytes();
    let mut out = String::with_capacity(s.len() + s.len() / 3);
    for (idx, &b) in bytes.iter().enumerate() {
        if idx > 0 && (bytes.len() - idx).is_multiple_of(3) {
            out.push(',');
        }
        out.push(b as char);
    }
    out
}

type Cache = BTreeMap<(SecondDecodeMode, bool, Decoder), FormRedecodeProof>;

fn cached(cache: &mut Cache, pair: &FormCodecPairIr) -> Result<FormRedecodeProof, String> {
    if let Some(reason) = pair.unknown_reasons.first() {
        return Err(reason.clone());
    }
    Ok(cache
        .entry((pair.mode, pair.catches_uri_error, pair.decoder))
        .or_insert_with(|| prove(pair.mode, pair.catches_uri_error, pair.decoder))
        .clone())
}

fn build_case(cache: &mut Cache, pair: &FormCodecPairIr, base_pair: Option<&FormCodecPairIr>, id: String) -> StudyCase {
    let decoder = pair.decoder.name();
    let source = if pair.form_data { "FormData" } else { "URLSearchParams" };
    let scope = format!(
        "all {} non-numeric words of lengths 0..={MAX_WORD_LEN} over ['%', '4', '0', 'F', 'a', '+', 'x', ' '] × 2 observation shapes (single field `q=<wire>`, repeated key `q=x&q=<wire>`) = {} exact form parse + ECMA-262 {decoder} decisions",
        format_usize(WORDS_PER_SHAPE),
        format_usize(TOTAL_DECISIONS),
    );
    let assumptions = vec![
        format!("Standard {source} form values with unmodified prototypes."),
        format!("Standard ECMAScript {decoder} and encodeURIComponent semantics."),
        "The sender supplies plain form values without an extra encoding layer and the decoder preserves non-boolean non-numeric strings."
            .to_string(),
    ];
    let sites = pair.sites.clone();
    let base_proof = base_pair.and_then(|bp| cached(cache, bp).ok());

    match cached(cache, pair) {
        Err(reason) => {
            let interactive = serde_json::json!({
                "status": "unknown",
                "mode": pair.mode.label(),
                "catches_uri_error": pair.catches_uri_error,
                "unknown_reason": reason,
            });
            StudyCase {
                study: "form-redecode".to_string(),
                id,
                title: format!("{} ({})", pair.name, pair.path),
                headline: format!("`{}` could not be proved within scope: {reason}", pair.name),
                status: StudyStatus::Unknown,
                scope,
                assumptions,
                source_digests: pair.source_digests.clone(),
                sites,
                summary_metrics: vec![("mode".to_string(), pair.mode.label().to_string()), ("status".to_string(), "unknown".to_string())],
                input: String::new(),
                observations: vec![format!("Soundness blocker: {reason}")],
                alternatives: Vec::new(),
                interactive: Some(interactive),
                coverage: format!("0 / {} decisions evaluated (soundness blocker)", format_usize(TOTAL_DECISIONS)),
                unknown_reason: Some(reason),
            }
        }
        Ok(proof) => {
            let failing = proof.failing_decisions();
            let mut summary_metrics = vec![
                ("decisions".to_string(), format_usize(proof.total_decisions)),
                ("failures".to_string(), format_usize(failing)),
                (
                    "single_field".to_string(),
                    format!(
                        "{} wrong + {} URIError / {}",
                        format_usize(proof.single_field.wrong_returns),
                        format_usize(proof.single_field.uri_errors),
                        format_usize(proof.single_field.total),
                    ),
                ),
                (
                    "repeated_key".to_string(),
                    format!(
                        "{} wrong + {} URIError / {}",
                        format_usize(proof.repeated_key.wrong_returns),
                        format_usize(proof.repeated_key.uri_errors),
                        format_usize(proof.repeated_key.total),
                    ),
                ),
                ("mode".to_string(), pair.mode.label().to_string()),
            ];

            let mut observations = Vec::new();
            let diff_contrast = base_proof.as_ref().map(|bp| {
                let text = format!(
                    "diff contrast vs base: {} / {} -> {} / {} failing decisions (single field {} -> {}, repeated key {} -> {})",
                    format_usize(bp.failing_decisions()),
                    format_usize(bp.total_decisions),
                    format_usize(failing),
                    format_usize(proof.total_decisions),
                    format_usize(bp.single_field.failures()),
                    format_usize(proof.single_field.failures()),
                    format_usize(bp.repeated_key.failures()),
                    format_usize(proof.repeated_key.failures()),
                );
                summary_metrics.push((
                    "base_failures".to_string(),
                    format!("{} / {}", format_usize(bp.failing_decisions()), format_usize(bp.total_decisions)),
                ));
                serde_json::json!({
                    "base_failures": bp.failing_decisions(),
                    "head_failures": failing,
                    "base_single_field_failures": bp.single_field.failures(),
                    "head_single_field_failures": proof.single_field.failures(),
                    "base_repeated_key_failures": bp.repeated_key.failures(),
                    "head_repeated_key_failures": proof.repeated_key.failures(),
                    "summary": text,
                })
            });

            if let Some(w) = &proof.shortest_witness {
                let input = w.summary_line(source, decoder);
                let headline = format!(
                    "`{}` runs `{decoder}` on already-decoded `{source}` entry values ({} / {} failing decisions: single field {} wrong + {} URIError, repeated key {} wrong + {} URIError)",
                    pair.name,
                    format_usize(failing),
                    format_usize(proof.total_decisions),
                    format_usize(proof.single_field.wrong_returns),
                    format_usize(proof.single_field.uri_errors),
                    format_usize(proof.repeated_key.wrong_returns),
                    format_usize(proof.repeated_key.uri_errors),
                );
                if let Some(dc) = &diff_contrast
                    && let Some(s) = dc["summary"].as_str()
                {
                    observations.push(s.to_string());
                }
                observations.push(format!("Second-decode mode: {}", pair.mode.description()));
                observations.push(input.clone());

                let (outcome_kind, actual_json) = match &w.outcome {
                    RedecodeOutcome::WrongReturn(actual) => ("wrong-return", serde_json::Value::String(actual.clone())),
                    RedecodeOutcome::UriError(err) => ("uri-error", serde_json::Value::String(err.label().to_string())),
                };

                let alternatives = vec![
                    StudyAlternative {
                        id: "current".to_string(),
                        label: format!("Current ({})", pair.mode.label()),
                        summary: format!(
                            "{} / {} decisions fail (single field {} wrong + {} URIError, repeated key {} wrong + {} URIError)",
                            format_usize(failing),
                            format_usize(proof.total_decisions),
                            format_usize(proof.single_field.wrong_returns),
                            format_usize(proof.single_field.uri_errors),
                            format_usize(proof.repeated_key.wrong_returns),
                            format_usize(proof.repeated_key.uri_errors),
                        ),
                        outcome: vec![input.clone()],
                        code: None,
                        highlight: None,
                        breaks: true,
                    },
                    StudyAlternative {
                        id: "remove-redecode".to_string(),
                        label: format!("Use the decoded {source} entry directly"),
                        summary: format!(
                            "0 / {} failures (0 wrong returns, 0 URIError exceptions): the form reader already supplies the original string",
                            format_usize(proof.total_decisions),
                        ),
                        outcome: vec![format!(
                            "{{ q: {:?} }} -> wire {:?} -> {source} returns {:?} (exact round-trip)",
                            w.input, w.wire, w.input,
                        )],
                        code: None,
                        highlight: None,
                        breaks: false,
                    },
                ];

                let mut interactive = serde_json::json!({
                    "status": "witness",
                    "mode": pair.mode.label(),
                    "catches_uri_error": pair.catches_uri_error,
                    "total_decisions": proof.total_decisions,
                    "words_per_shape": proof.words_per_shape,
                    "failing_decisions": failing,
                    "single_field": {
                        "total": proof.single_field.total,
                        "wrong_returns": proof.single_field.wrong_returns,
                        "uri_errors": proof.single_field.uri_errors,
                        "failures": proof.single_field.failures(),
                    },
                    "repeated_key": {
                        "total": proof.repeated_key.total,
                        "wrong_returns": proof.repeated_key.wrong_returns,
                        "uri_errors": proof.repeated_key.uri_errors,
                        "failures": proof.repeated_key.failures(),
                    },
                    "witness": {
                        "shape": w.shape.label(),
                        "key": "q",
                        "input": w.input,
                        "wire": w.wire,
                        "after_form_parse": w.after_form_parse,
                        "outcome": outcome_kind,
                        "actual": actual_json,
                        "expected": w.input,
                    },
                });
                if let Some(dc) = diff_contrast {
                    interactive["diff_contrast"] = dc;
                }

                StudyCase {
                    study: "form-redecode".to_string(),
                    id,
                    title: format!("{} ({})", pair.name, pair.path),
                    headline,
                    status: StudyStatus::Witness,
                    scope,
                    assumptions,
                    source_digests: pair.source_digests.clone(),
                    sites,
                    summary_metrics,
                    input,
                    observations,
                    alternatives,
                    interactive: Some(interactive),
                    coverage: format!(
                        "{} / {} decisions fail (single field {} wrong + {} URIError, repeated key {} wrong + {} URIError)",
                        format_usize(failing),
                        format_usize(proof.total_decisions),
                        format_usize(proof.single_field.wrong_returns),
                        format_usize(proof.single_field.uri_errors),
                        format_usize(proof.repeated_key.wrong_returns),
                        format_usize(proof.repeated_key.uri_errors),
                    ),
                    unknown_reason: None,
                }
            } else {
                if let Some(dc) = &diff_contrast
                    && let Some(s) = dc["summary"].as_str()
                {
                    observations.push(s.to_string());
                }
                observations.push(format!(
                    "Second-decode mode: {} — all {} decisions round-trip identically",
                    pair.mode.description(),
                    format_usize(proof.total_decisions),
                ));

                let mut interactive = serde_json::json!({
                    "status": "exhaustive_within_scope",
                    "mode": pair.mode.label(),
                    "catches_uri_error": pair.catches_uri_error,
                    "total_decisions": proof.total_decisions,
                    "words_per_shape": proof.words_per_shape,
                    "failing_decisions": 0usize,
                    "single_field": {
                        "total": proof.single_field.total,
                        "wrong_returns": 0usize,
                        "uri_errors": 0usize,
                        "failures": 0usize,
                    },
                    "repeated_key": {
                        "total": proof.repeated_key.total,
                        "wrong_returns": 0usize,
                        "uri_errors": 0usize,
                        "failures": 0usize,
                    },
                });
                if let Some(dc) = diff_contrast {
                    interactive["diff_contrast"] = dc;
                }

                StudyCase {
                    study: "form-redecode".to_string(),
                    id,
                    title: format!("{} ({})", pair.name, pair.path),
                    headline: format!(
                        "`{}` preserves all {} form-urlencoded string values without double decoding (0 failures)",
                        pair.name,
                        format_usize(proof.total_decisions),
                    ),
                    status: StudyStatus::ExhaustiveWithinScope,
                    scope,
                    assumptions,
                    source_digests: pair.source_digests.clone(),
                    sites,
                    summary_metrics,
                    input: String::new(),
                    observations,
                    alternatives: Vec::new(),
                    interactive: Some(interactive),
                    coverage: format!(
                        "0 / {} decisions fail (exact round-trip across single field and repeated key)",
                        format_usize(proof.total_decisions)
                    ),
                    unknown_reason: None,
                }
            }
        }
    }
}

/// Runs the exact WHATWG `URLSearchParams` form-value re-decode prover over `program` (with optional
/// `before` program for `--diff` comparison).
pub fn run(program: &Program, before: Option<&Program>) -> Vec<StudyCase> {
    let mut cache = Cache::new();
    let base_map: BTreeMap<(String, String), FormCodecPairIr> =
        before.map(word_flow::forms).map(|ir| ir.into_iter().map(|p| ((p.path.clone(), p.name.clone()), p)).collect()).unwrap_or_default();

    let mut id_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut cases = Vec::new();
    for pair in &word_flow::forms(program) {
        let base_id = format!("form-redecode:{}:{}", pair.path, pair.name);
        let count = id_counts.entry(base_id.clone()).or_insert(0);
        *count += 1;
        let id = if *count == 1 {
            base_id
        } else {
            let line = pair.sites.first().map_or(1, |s| s.line);
            format!("{base_id}:L{line}")
        };
        let base_pair = base_map.get(&(pair.path.clone(), pair.name.clone()));
        cases.push(build_case(&mut cache, pair, base_pair, id));
    }
    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    cases
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_counts_match_tanstack_router_parent_fix_safe_noop_and_unconditional_mutation() {
        // 1. TanStack Router parent (`hasUriEncodedChars(mix) ? decodeURIComponent(mix) : ...`).
        let parent = prove_mode(SecondDecodeMode::ConditionalPercentHex, false);
        assert_eq!(parent.words_per_shape, 4_651);
        assert_eq!(parent.total_decisions, 9_302);
        assert_eq!(parent.failing_decisions(), 544);
        assert_eq!(parent.single_field, ShapeCounts { total: 4_651, wrong_returns: 120, uri_errors: 152 });
        assert_eq!(parent.repeated_key, ShapeCounts { total: 4_651, wrong_returns: 120, uri_errors: 152 });
        let pw = parent.shortest_witness.as_ref().unwrap();
        assert_eq!(pw.shape, ObservationShape::SingleField);
        assert_eq!(pw.input, "%44");
        assert_eq!(pw.wire, "q=%2544");
        assert_eq!(pw.after_form_parse, "%44");
        assert_eq!(pw.outcome, RedecodeOutcome::WrongReturn("D".to_string()));

        // 2. TanStack Router fix (no second `decodeURIComponent`).
        let fixed = prove_mode(SecondDecodeMode::None, false);
        assert_eq!(fixed.total_decisions, 9_302);
        assert_eq!(fixed.failing_decisions(), 0);
        assert!(fixed.shortest_witness.is_none());

        // 3. Safe `decodeURIComponent(encodeURIComponent(v))` control.
        let safe = prove_mode(SecondDecodeMode::EncodeThenDecode, false);
        assert_eq!(safe.total_decisions, 9_302);
        assert_eq!(safe.failing_decisions(), 0);
        assert!(safe.shortest_witness.is_none());

        // 4. Unconditional `decodeURIComponent(v)` mutation.
        let uncond = prove_mode(SecondDecodeMode::Unconditional, false);
        assert_eq!(uncond.total_decisions, 9_302);
        assert_eq!(uncond.failing_decisions(), 3_760);
        assert_eq!(uncond.single_field, ShapeCounts { total: 4_651, wrong_returns: 120, uri_errors: 1_760 });
        assert_eq!(uncond.repeated_key, ShapeCounts { total: 4_651, wrong_returns: 120, uri_errors: 1_760 });
        let uw = uncond.shortest_witness.as_ref().unwrap();
        assert_eq!(uw.shape, ObservationShape::SingleField);
        assert_eq!(uw.input, "%");
        assert_eq!(uw.wire, "q=%25");
        assert_eq!(uw.after_form_parse, "%");
        assert_eq!(uw.outcome, RedecodeOutcome::UriError(UriError::MalformedEscape));
    }

    #[test]
    fn decode_uri_component_validates_utf8_and_percent_escapes() {
        assert_eq!(decode_uri_component("%40"), Ok("@".to_string()));
        assert_eq!(decode_uri_component("%44"), Ok("D".to_string()));
        assert_eq!(decode_uri_component("%C3%A9"), Ok("é".to_string()));
        assert_eq!(decode_uri_component("%F0%9F%98%80"), Ok("😀".to_string()));
        assert_eq!(decode_uri_component("%"), Err(UriError::MalformedEscape));
        assert_eq!(decode_uri_component("%4"), Err(UriError::MalformedEscape));
        assert_eq!(decode_uri_component("%ZZ"), Err(UriError::MalformedEscape));
        assert_eq!(decode_uri_component("%F4"), Err(UriError::MalformedEscape));
        assert_eq!(decode_uri_component("%a0"), Err(UriError::InvalidUtf8));
        assert_eq!(decode_uri_component("%C0%AF"), Err(UriError::InvalidUtf8));
        assert_eq!(decode_uri_component("%ED%A0%80"), Err(UriError::InvalidUtf8));
    }
}
