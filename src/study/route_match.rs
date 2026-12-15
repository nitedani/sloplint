//! Pure Rust Route vs Active-State Hook Pathname Parity Prover (`--study route-match`).
//!
//! For each pair of simultaneous pathname readers
//! sharing a location source and resolved matcher:
//! 1. Validates bounds (<= 4 literal segments + 1 parameter, <= 256 bytes/path,
//!    <= 4,096 generated paths) and checks for opaque decoders, custom malformed UTF-8
//!    escape handlers, ambiguous branch ranking, nested overrides, or unsupported case rules.
//! 2. Enumerates the 135-input matrix for `/art/:id` (or the shared literal pattern):
//!    5 first-segment spellings (`art`, `ART`, `%61rt`, `a%72t`, `arts`) ×
//!    9 IDs (`q`, `a+b`, `%41`, `a%20b`, `%C3%A9`, `x%2Fy`, `x%2fy`, `%25`, `%2520`) ×
//!    3 trailing-slash counts (`0..=2`).
//! 3. Executes both lowered pipelines (`None` vs `Some(id)`), classifies lost matches,
//!    changed captures, equal hits (including the uppercase `x%2Fy` control), and equal
//!    nonmatches, shrinks shortest differing inputs by component and escape, and
//!    contrasts `--diff base..head` with witness replay.

use super::word_flow;
use crate::model::Program;
use crate::study::{StudyCase, StudySite, StudyStatus};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_LITERAL_SEGMENTS: usize = 4;
pub const MAX_PARAMS: usize = 1;
pub const MAX_PATH_BYTES: usize = 256;
pub const MAX_GENERATED_PATHS: usize = 4_096;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum SegmentOp {
    DecodeUriComponent,
    DecodeUri,
    /// Replaces decoded `/` with a placeholder (e.g. `"%2F"`) to protect segment boundaries.
    ProtectSlash {
        replacement: String,
    },
    /// Restores encoded slash back to `"/"`.
    RestoreSlash {
        target: String,
        case_insensitive: bool,
    },
    ToLowerCase,
    ToUpperCase,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PathOp {
    /// `s.split("/").map(v => <segment_ops>).join("/")`
    SplitMapJoin {
        segment_ops: Vec<SegmentOp>,
    },
    /// Whole-string `decodeURIComponent(s)` without segment splitting first.
    WholeDecodeUriComponent,
    /// Whole-string `decodeURI(s)` without segment splitting first.
    WholeDecodeUri,
    /// Whole-string `.replace(/\//g, replacement)`.
    WholeProtectSlash {
        replacement: String,
    },
    /// Whole-string `.replace(/%2F/g, "/")`.
    WholeRestoreSlash {
        target: String,
        case_insensitive: bool,
    },
    WholeToLowerCase,
    WholeToUpperCase,
    TrimTrailingSlashes,
    /// Unmodeled or custom decoder/transformation that yields `Unknown`.
    Opaque {
        name: String,
        reason: String,
    },
}

impl PathOp {
    pub fn label(&self) -> String {
        match self {
            Self::SplitMapJoin { segment_ops } => {
                let inner: Vec<String> = segment_ops
                    .iter()
                    .map(|op| match op {
                        SegmentOp::DecodeUriComponent => "decodeURIComponent".to_string(),
                        SegmentOp::DecodeUri => "decodeURI".to_string(),
                        SegmentOp::ProtectSlash { replacement } => format!("protect('/' -> '{replacement}')"),
                        SegmentOp::RestoreSlash { target, case_insensitive } => {
                            if *case_insensitive {
                                format!("restore('{target}'/i -> '/')")
                            } else {
                                format!("restore('{target}' -> '/')")
                            }
                        }
                        SegmentOp::ToLowerCase => "toLowerCase".to_string(),
                        SegmentOp::ToUpperCase => "toUpperCase".to_string(),
                    })
                    .collect();
                format!("split('/') -> [{}] -> join('/')", inner.join(" -> "))
            }
            Self::WholeDecodeUriComponent => "decodeURIComponent(path)".to_string(),
            Self::WholeDecodeUri => "decodeURI(path)".to_string(),
            Self::WholeProtectSlash { replacement } => format!("protect('/' -> '{replacement}')"),
            Self::WholeRestoreSlash { target, case_insensitive } => {
                if *case_insensitive {
                    format!("restore('{target}'/i -> '/')")
                } else {
                    format!("restore('{target}' -> '/')")
                }
            }
            Self::WholeToLowerCase => "toLowerCase".to_string(),
            Self::WholeToUpperCase => "toUpperCase".to_string(),
            Self::TrimTrailingSlashes => "trimTrailingSlashes".to_string(),
            Self::Opaque { name, .. } => format!("opaque({name})"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum MalformedHandler {
    None,
    /// `try { ... } catch { return value; }` — identity fallback on URIError.
    FallbackIdentity,
    /// Unguarded decode or `catch { throw e }` — throws on malformed escapes.
    Throws,
    /// Custom non-identity malformed-escape recovery (`catch { return "/" }`, helper, etc.).
    Custom {
        reason: String,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum TrailingSlashMode {
    /// `\/*$` — ignores 0 or more trailing slashes.
    Any,
    /// `\/?$` — allows at most 1 trailing slash.
    AtMostOne,
    /// `$` — requires exact trailing slash match.
    Exact,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum CaptureRestore {
    Identity,
    /// `.replace(/%2F/g, "/")` or `.replaceAll("%2F", "/")` (uppercase `%2F` only).
    ReplaceUpperPercent2F,
    /// `.replace(/%2F/gi, "/")` (both `%2F` and `%2f`).
    ReplaceAnyCasePercent2F,
    /// `.replace(/%2f/g, "/")` (lowercase `%2f` only).
    ReplaceLowerPercent2f,
    /// `decodeURIComponent(capture)`
    DecodeUriComponent,
    /// Unmodeled capture transformation.
    Opaque {
        reason: String,
    },
}

impl CaptureRestore {
    pub fn label(&self) -> String {
        match self {
            Self::Identity => "identity".to_string(),
            Self::ReplaceUpperPercent2F => "replace(/%2F/g, '/')".to_string(),
            Self::ReplaceAnyCasePercent2F => "replace(/%2F/gi, '/')".to_string(),
            Self::ReplaceLowerPercent2f => "replace(/%2f/g, '/')".to_string(),
            Self::DecodeUriComponent => "decodeURIComponent(capture)".to_string(),
            Self::Opaque { reason } => format!("opaque ({reason})"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MatcherSpec {
    pub file: String,
    pub fn_name: String,
    pub case_sensitive: bool,
    pub end: bool,
    pub trailing_slash: TrailingSlashMode,
    pub capture_restore: CaptureRestore,
    pub unsupported_case_rule: Option<String>,
    pub site: StudySite,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum LocationSourceId {
    LocalFn { file: String, name: String },
    ExternalFn { specifier: String, name: String },
    ContextVar { file: String, name: String },
    WindowLocation,
    UnresolvedLocal { file: String, name: String },
}

impl LocationSourceId {
    pub fn label(&self) -> String {
        match self {
            Self::LocalFn { name, .. } | Self::ExternalFn { name, .. } | Self::UnresolvedLocal { name, .. } => format!("{name}()"),
            Self::ContextVar { name, .. } => format!("useContext({name})"),
            Self::WindowLocation => "window.location".to_string(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ReaderRole {
    /// Route-tree matcher (calls a multi-route wrapper such as `matchRoutes`).
    RouteSelection,
    /// Direct pattern hook/reader (calls the underlying pattern matcher directly).
    DirectHook,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PathnameReaderIr {
    pub package: String,
    pub file: String,
    pub fn_name: String,
    pub role: ReaderRole,
    pub location_source: LocationSourceId,
    pub matcher: MatcherSpec,
    /// Combined preprocessing ops applied to pathname before the regex match
    /// (caller-side ops followed by callee-side ops).
    pub ops: Vec<PathOp>,
    pub malformed: MalformedHandler,
    /// Optional concrete route pattern literal if passed directly at the call site.
    pub literal_pattern: Option<String>,
    /// Non-empty when a non-root basename or unconditional prefix/location override applies.
    pub nested_override: Option<String>,
    /// Non-empty when the route-tree matcher sorts branches ambiguously.
    pub ambiguous_branch_ranking: Option<String>,
    pub unknown_reasons: Vec<String>,
    pub reader_site: StudySite,
    pub extra_sites: Vec<StudySite>,
    pub source_digests: Vec<(String, String)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReaderPairIr {
    pub package: String,
    pub location_source: LocationSourceId,
    pub route_reader: PathnameReaderIr,
    pub hook_reader: PathnameReaderIr,
    pub source_digests: Vec<(String, String)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnpairedReaderIr {
    pub package: String,
    pub primary: PathnameReaderIr,
    pub sibling: PathnameReaderIr,
    pub reason: String,
    pub source_digests: Vec<(String, String)>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RouteMatchProgramIr {
    pub pairs: Vec<ReaderPairIr>,
    pub unpaired: Vec<UnpairedReaderIr>,
}

const PARAM_TEST_VALUES: [&str; 9] = ["q", "a+b", "%41", "a%20b", "%C3%A9", "x%2Fy", "x%2fy", "%25", "%2520"];
const TRAILING_SLASHES: [&str; 3] = ["", "/", "//"];

// ---------------------------------------------------------------------------
// Route Pattern Model & Bounded Path Matrix
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PatternSegment {
    Literal(String),
    Param(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RoutePattern {
    pub raw: String,
    pub segments: Vec<PatternSegment>,
}

impl RoutePattern {
    pub fn canonical_art_id() -> Self {
        Self {
            raw: "/art/:id".to_string(),
            segments: vec![PatternSegment::Literal("art".to_string()), PatternSegment::Param("id".to_string())],
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        let trimmed = raw.trim();
        if trimmed.is_empty() || trimmed == "/" {
            return Err("root-only pattern `/` has no parameter segment to check".to_string());
        }
        if has_malformed_percent_escape(trimmed) {
            return Err(format!("literal pattern `{trimmed}` contains a malformed percent escape"));
        }
        let mut segments = Vec::new();
        let mut literals = 0usize;
        let mut params = 0usize;
        for seg in trimmed.trim_matches('/').split('/') {
            if seg.is_empty() {
                continue;
            }
            if seg == "*" || seg.ends_with('*') {
                return Err(format!("splat pattern `{trimmed}` is outside bounded literal+param scope"));
            }
            if let Some(name) = seg.strip_prefix(':') {
                if name.ends_with('?') {
                    return Err(format!("optional param segment `{seg}` is outside required-segment scope"));
                }
                params += 1;
                segments.push(PatternSegment::Param(name.to_string()));
            } else {
                literals += 1;
                segments.push(PatternSegment::Literal(seg.to_string()));
            }
        }
        if literals == 0 || literals > MAX_LITERAL_SEGMENTS {
            return Err(format!("pattern `{trimmed}` has {literals} literal segment(s) (supported: 1..={MAX_LITERAL_SEGMENTS})"));
        }
        if params != MAX_PARAMS {
            return Err(format!("pattern `{trimmed}` has {params} parameter(s) (supported: {MAX_PARAMS})"));
        }
        Ok(Self { raw: trimmed.to_string(), segments })
    }
}

fn has_malformed_percent_escape(s: &str) -> bool {
    decode_uri_component_strict(s).is_none()
}

/// Generates the 5 representative spellings of a literal segment:
/// lowercase, uppercase, first-byte percent-encoded, second-byte percent-encoded, and non-matching extension.
/// For `"art"`, this produces the exact 5 spellings: `["art", "ART", "%61rt", "a%72t", "arts"]`.
pub fn literal_spellings(lit: &str) -> Vec<String> {
    let lower = lit.to_ascii_lowercase();
    let upper = lit.to_ascii_uppercase();
    let bytes = lower.as_bytes();
    let enc_first = if !bytes.is_empty() { format!("%{:02x}{}", bytes[0], &lower[1..]) } else { lower.clone() };
    let enc_second = if bytes.len() >= 2 {
        format!("{}%{:02x}{}", &lower[..1], bytes[1], &lower[2..])
    } else {
        format!("%{:02x}", bytes.first().copied().unwrap_or(b'a'))
    };
    let nonmatch = if lower.ends_with('s') { format!("{lower}x") } else { format!("{lower}s") };
    vec![lower, upper, enc_first, enc_second, nonmatch]
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct GeneratedPath {
    path: String,
    first_literal_spelling: String,
    param_value: String,
    trailing_slashes: usize,
}

fn generate_path_matrix(pattern: &RoutePattern) -> Result<Vec<GeneratedPath>, String> {
    let first_lit_idx = pattern
        .segments
        .iter()
        .position(|s| matches!(s, PatternSegment::Literal(_)))
        .ok_or_else(|| "pattern has no literal segment".to_string())?;
    let PatternSegment::Literal(first_lit) = &pattern.segments[first_lit_idx] else {
        unreachable!();
    };
    let spellings = literal_spellings(first_lit);
    let total = spellings.len() * PARAM_TEST_VALUES.len() * TRAILING_SLASHES.len();
    if total > MAX_GENERATED_PATHS {
        return Err(format!("generated path count {total} exceeds bound {MAX_GENERATED_PATHS}"));
    }

    let mut out = Vec::with_capacity(total);
    for spelling in &spellings {
        for &param in &PARAM_TEST_VALUES {
            for (slash_count, &suffix) in TRAILING_SLASHES.iter().enumerate() {
                let mut path = String::new();
                for (idx, seg) in pattern.segments.iter().enumerate() {
                    path.push('/');
                    match seg {
                        PatternSegment::Literal(l) => {
                            if idx == first_lit_idx {
                                path.push_str(spelling);
                            } else {
                                path.push_str(l);
                            }
                        }
                        PatternSegment::Param(_) => path.push_str(param),
                    }
                }
                path.push_str(suffix);
                if path.len() > MAX_PATH_BYTES {
                    return Err(format!("generated path `{path}` ({} bytes) exceeds {MAX_PATH_BYTES}-byte bound", path.len()));
                }
                out.push(GeneratedPath {
                    path,
                    first_literal_spelling: spelling.clone(),
                    param_value: param.to_string(),
                    trailing_slashes: slash_count,
                });
            }
        }
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// Pure-Rust Pathname Pipeline & Pattern Matcher Evaluator
// ---------------------------------------------------------------------------

/// Decodes a UTF-8 percent-encoded string per ECMAScript `decodeURIComponent`
/// (leaves `+` intact; returns `None` on incomplete hex or invalid UTF-8).
pub fn decode_uri_component_strict(s: &str) -> Option<String> {
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            if i + 2 >= bytes.len() {
                return None;
            }
            let hi = (bytes[i + 1] as char).to_digit(16)?;
            let lo = (bytes[i + 2] as char).to_digit(16)?;
            out.push(((hi << 4) | lo) as u8);
            i += 3;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    String::from_utf8(out).ok()
}

/// Decodes a UTF-8 percent-encoded string per ECMAScript `decodeURI`
/// (preserves reserved URI characters `;,/?:@&=+$#`).
pub fn decode_uri_strict(s: &str) -> Option<String> {
    const RESERVED: &[u8] = b";,/?:@&=+$#";
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            if i + 2 >= bytes.len() {
                return None;
            }
            let hi = (bytes[i + 1] as char).to_digit(16)?;
            let lo = (bytes[i + 2] as char).to_digit(16)?;
            let b = ((hi << 4) | lo) as u8;
            if RESERVED.contains(&b) {
                out.extend_from_slice(&bytes[i..i + 3]);
            } else {
                out.push(b);
            }
            i += 3;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    String::from_utf8(out).ok()
}

fn replace_ascii_case_insensitive(s: &str, needle: &str, replacement: &str) -> String {
    if needle.is_empty() {
        return s.to_string();
    }
    let sb = s.as_bytes();
    let nb = needle.as_bytes();
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    while i < sb.len() {
        if i + nb.len() <= sb.len() && sb[i..i + nb.len()].eq_ignore_ascii_case(nb) {
            out.push_str(replacement);
            i += nb.len();
        } else {
            let ch = s[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

fn apply_segment_ops(seg: &str, ops: &[SegmentOp]) -> Option<String> {
    let mut cur = seg.to_string();
    for op in ops {
        cur = match op {
            SegmentOp::DecodeUriComponent => decode_uri_component_strict(&cur)?,
            SegmentOp::DecodeUri => decode_uri_strict(&cur)?,
            SegmentOp::ProtectSlash { replacement } => cur.replace('/', replacement),
            SegmentOp::RestoreSlash { target, case_insensitive } => {
                if *case_insensitive {
                    replace_ascii_case_insensitive(&cur, target, "/")
                } else {
                    cur.replace(target.as_str(), "/")
                }
            }
            SegmentOp::ToLowerCase => cur.to_ascii_lowercase(),
            SegmentOp::ToUpperCase => cur.to_ascii_uppercase(),
        };
    }
    Some(cur)
}

fn apply_path_ops(path: &str, ops: &[PathOp], malformed: &MalformedHandler) -> Result<String, String> {
    let mut cur = path.to_string();
    for op in ops {
        let step_result: Option<String> = match op {
            PathOp::SplitMapJoin { segment_ops } => {
                let mut parts = Vec::new();
                let mut err = false;
                for seg in cur.split('/') {
                    match apply_segment_ops(seg, segment_ops) {
                        Some(s) => parts.push(s),
                        None => {
                            err = true;
                            break;
                        }
                    }
                }
                if err { None } else { Some(parts.join("/")) }
            }
            PathOp::WholeDecodeUriComponent => decode_uri_component_strict(&cur),
            PathOp::WholeDecodeUri => decode_uri_strict(&cur),
            PathOp::WholeProtectSlash { replacement } => Some(cur.replace('/', replacement)),
            PathOp::WholeRestoreSlash { target, case_insensitive } => {
                Some(if *case_insensitive { replace_ascii_case_insensitive(&cur, target, "/") } else { cur.replace(target.as_str(), "/") })
            }
            PathOp::WholeToLowerCase => Some(cur.to_ascii_lowercase()),
            PathOp::WholeToUpperCase => Some(cur.to_ascii_uppercase()),
            PathOp::TrimTrailingSlashes => {
                let t = cur.trim_end_matches('/');
                Some(if t.is_empty() { "/".to_string() } else { t.to_string() })
            }
            PathOp::Opaque { reason, .. } => return Err(reason.clone()),
        };

        match step_result {
            Some(next) => cur = next,
            None => match malformed {
                MalformedHandler::FallbackIdentity | MalformedHandler::None => {}
                MalformedHandler::Throws => return Err("malformed UTF-8 escape throws URIError".to_string()),
                MalformedHandler::Custom { reason } => return Err(reason.clone()),
            },
        }
    }
    Ok(cur)
}

fn apply_capture_restore(captured: &str, restore: &CaptureRestore) -> Result<String, String> {
    match restore {
        CaptureRestore::Identity => Ok(captured.to_string()),
        CaptureRestore::ReplaceUpperPercent2F => Ok(captured.replace("%2F", "/")),
        CaptureRestore::ReplaceAnyCasePercent2F => Ok(replace_ascii_case_insensitive(captured, "%2F", "/")),
        CaptureRestore::ReplaceLowerPercent2f => Ok(captured.replace("%2f", "/")),
        CaptureRestore::DecodeUriComponent => {
            decode_uri_component_strict(captured).ok_or_else(|| "malformed UTF-8 escape during capture decode".to_string())
        }
        CaptureRestore::Opaque { reason } => Err(reason.clone()),
    }
}

/// Evaluates one lowered pathname reader pipeline (`ops` -> `match` -> `capture_restore`)
/// against `path` and `pattern`, returning `Ok(None)` on non-match or `Ok(Some(captured_param))` on match.
pub fn eval_pipeline(
    path: &str,
    ops: &[PathOp],
    malformed: &MalformedHandler,
    spec: &MatcherSpec,
    pattern: &RoutePattern,
) -> Result<Option<String>, String> {
    let preprocessed = apply_path_ops(path, ops, malformed)?;
    if !preprocessed.starts_with('/') {
        return Ok(None);
    }

    let stripped = match spec.trailing_slash {
        TrailingSlashMode::Any if spec.end => preprocessed.trim_end_matches('/'),
        TrailingSlashMode::AtMostOne if spec.end => preprocessed.strip_suffix('/').unwrap_or(&preprocessed),
        TrailingSlashMode::Exact | TrailingSlashMode::Any | TrailingSlashMode::AtMostOne => &preprocessed,
    };

    let mut iter = stripped.split('/');
    if iter.next() != Some("") {
        return Ok(None);
    }
    let parts: Vec<&str> = iter.collect();
    if spec.end {
        if parts.len() != pattern.segments.len() {
            return Ok(None);
        }
    } else if parts.len() < pattern.segments.len() {
        return Ok(None);
    }

    let mut captured: Option<String> = None;
    for (pat_seg, &actual) in pattern.segments.iter().zip(parts.iter()) {
        match pat_seg {
            PatternSegment::Literal(lit) => {
                let matches = if spec.case_sensitive { actual == lit.as_str() } else { actual.eq_ignore_ascii_case(lit) };
                if !matches {
                    return Ok(None);
                }
            }
            PatternSegment::Param(_) => {
                if actual.is_empty() {
                    return Ok(None);
                }
                captured = Some(apply_capture_restore(actual, &spec.capture_restore)?);
            }
        }
    }
    Ok(captured)
}

// ---------------------------------------------------------------------------
// Parity Proof & Component-and-Escape Witness Shrinking
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DisagreementWitness {
    pub path: String,
    pub route_out: Option<String>,
    pub hook_out: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RouteMatchProof {
    pub pattern: String,
    pub total_paths: usize,
    pub disagreements: usize,
    pub lost_matches: usize,
    pub changed_captures: usize,
    pub equal_hits: usize,
    pub equal_nonmatches: usize,
    /// Number of `x%2Fy` paths where both pipelines agreed (e.g. `6/6` for matching art/ART × 3 slashes,
    /// plus `3/3` shared misses on `arts`, or `15/15` when fixed).
    pub upper_pct2f_matching_agreed: usize,
    pub upper_pct2f_matching_total: usize,
    /// Shortest lost-match witness (shrunk by component and escape, e.g. `/%61rt/q`).
    pub shortest_lost_match: Option<DisagreementWitness>,
    /// Shortest changed-capture witness (shrunk by component and escape, e.g. `/art/%25` or `/art/%41`).
    pub shortest_changed_capture: Option<DisagreementWitness>,
    /// Representative space-encoding changed-capture witness (`/art/a%20b` when it differs).
    pub space_changed_capture: Option<DisagreementWitness>,
    /// Concrete uppercase `x%2Fy` agreement observation (e.g. `/art/x%2Fy -> Some("x/y")`).
    pub upper_pct2f_example: Option<(String, Option<String>)>,
    /// Concrete lowercase `x%2fy` observation (shows case-sensitivity difference when present).
    pub lower_pct2f_example: Option<(String, Option<String>, Option<String>)>,
}

impl RouteMatchProof {
    pub fn has_bug(&self) -> bool {
        self.disagreements > 0
    }
}

fn check_pair_preconditions(pair: &ReaderPairIr) -> Result<RoutePattern, String> {
    for (role_label, reader) in [("route reader", &pair.route_reader), ("hook reader", &pair.hook_reader)] {
        if let Some(reason) = &reader.ambiguous_branch_ranking {
            return Err(format!("ambiguous branch ranking in {role_label} `{}`: {reason}", reader.fn_name));
        }
        if let Some(reason) = &reader.nested_override {
            return Err(format!("nested override in {role_label} `{}`: {reason}", reader.fn_name));
        }
        if let Some(reason) = &reader.matcher.unsupported_case_rule {
            return Err(format!("unsupported case rule in `{}`: {reason}", reader.matcher.fn_name));
        }
        if let CaptureRestore::Opaque { reason } = &reader.matcher.capture_restore {
            return Err(format!("custom opaque capture restoration in `{}`: {reason}", reader.matcher.fn_name));
        }
        for op in &reader.ops {
            if let PathOp::Opaque { reason, .. } = op {
                return Err(format!("custom opaque decoder in {role_label} `{}`: {reason}", reader.fn_name));
            }
        }
        if let MalformedHandler::Custom { reason } = &reader.malformed {
            return Err(format!("malformed UTF-8 escape handler in {role_label} `{}`: {reason}", reader.fn_name));
        }
        if let Some(reason) = reader.unknown_reasons.first() {
            return Err(reason.clone());
        }
    }

    // Determine pattern: if both readers specify the same concrete pattern, use it;
    // if one specifies a concrete literal pattern and the other is generic (e.g. `routes`), use that literal;
    // if both specify DIFFERENT concrete literal patterns, emit Unknown;
    // if both are generic (e.g. React Router library `useMatch` + `useRoutesImpl`), use canonical `/art/:id`.
    match (&pair.route_reader.literal_pattern, &pair.hook_reader.literal_pattern) {
        (Some(a), Some(b)) if a != b => Err(format!("readers target different literal patterns (`{a}` vs `{b}`)")),
        (Some(p), _) | (_, Some(p)) => RoutePattern::parse(p),
        (None, None) => Ok(RoutePattern::canonical_art_id()),
    }
}

pub fn prove_pair(pair: &ReaderPairIr) -> Result<RouteMatchProof, String> {
    let pattern = check_pair_preconditions(pair)?;
    let matrix = generate_path_matrix(&pattern)?;

    let mut lost_matches = 0usize;
    let mut changed_captures = 0usize;
    let mut equal_hits = 0usize;
    let mut equal_nonmatches = 0usize;
    let mut upper_pct2f_matching_agreed = 0usize;
    let mut upper_pct2f_matching_total = 0usize;

    let mut lost_candidates: Vec<DisagreementWitness> = Vec::new();
    let mut capture_candidates: Vec<DisagreementWitness> = Vec::new();
    let mut space_changed_capture: Option<DisagreementWitness> = None;
    let mut upper_pct2f_example: Option<(String, Option<String>)> = None;
    let mut lower_pct2f_example: Option<(String, Option<String>, Option<String>)> = None;

    for gp in &matrix {
        let route_out =
            eval_pipeline(&gp.path, &pair.route_reader.ops, &pair.route_reader.malformed, &pair.route_reader.matcher, &pattern)?;
        let hook_out = eval_pipeline(&gp.path, &pair.hook_reader.ops, &pair.hook_reader.malformed, &pair.hook_reader.matcher, &pattern)?;

        if gp.param_value == "x%2Fy" && route_out.is_some() && hook_out.is_some() {
            upper_pct2f_matching_total += 1;
            if route_out == hook_out {
                upper_pct2f_matching_agreed += 1;
                if gp.trailing_slashes == 0 && upper_pct2f_example.is_none() {
                    upper_pct2f_example = Some((gp.path.clone(), route_out.clone()));
                }
            }
        }
        if gp.param_value == "x%2fy" && gp.trailing_slashes == 0 && lower_pct2f_example.is_none() && route_out.is_some() {
            lower_pct2f_example = Some((gp.path.clone(), route_out.clone(), hook_out.clone()));
        }

        match (&route_out, &hook_out) {
            (Some(_), None) | (None, Some(_)) => {
                lost_matches += 1;
                lost_candidates.push(DisagreementWitness { path: gp.path.clone(), route_out, hook_out });
            }
            (Some(a), Some(b)) if a != b => {
                changed_captures += 1;
                if gp.param_value == "a%20b" && gp.trailing_slashes == 0 && space_changed_capture.is_none() {
                    space_changed_capture =
                        Some(DisagreementWitness { path: gp.path.clone(), route_out: route_out.clone(), hook_out: hook_out.clone() });
                }
                capture_candidates.push(DisagreementWitness { path: gp.path.clone(), route_out, hook_out });
            }
            (Some(_), Some(_)) => {
                equal_hits += 1;
            }
            (None, None) => {
                equal_nonmatches += 1;
            }
        }
    }

    let disagreements = lost_matches + changed_captures;

    // If both paths decode and agreed on all valid UTF-8 inputs, verify their malformed UTF-8
    // escape handlers also agree before claiming `ExhaustiveWithinScope`.
    if disagreements == 0
        && pair.route_reader.malformed != pair.hook_reader.malformed
        && pair.route_reader.malformed != MalformedHandler::None
        && pair.hook_reader.malformed != MalformedHandler::None
    {
        return Err(format!(
            "readers agree on valid UTF-8 escapes but differ on malformed UTF-8 escape handling ({:?} vs {:?})",
            pair.route_reader.malformed, pair.hook_reader.malformed
        ));
    }

    let shortest_lost_match = shrink_witnesses(&lost_candidates, |r, h| r.is_some() != h.is_some(), pair, &pattern);
    let shortest_changed_capture =
        shrink_witnesses(&capture_candidates, |r, h| matches!((r, h), (Some(a), Some(b)) if a != b), pair, &pattern);

    Ok(RouteMatchProof {
        pattern: pattern.raw,
        total_paths: matrix.len(),
        disagreements,
        lost_matches,
        changed_captures,
        equal_hits,
        equal_nonmatches,
        upper_pct2f_matching_agreed,
        upper_pct2f_matching_total,
        shortest_lost_match,
        shortest_changed_capture,
        space_changed_capture,
        upper_pct2f_example,
        lower_pct2f_example,
    })
}

/// Shrinks differing paths by component (stripping trailing slashes, simplifying parameter
/// segment to `q`) and by escape (replacing individual `%XX` escapes with decoded ASCII)
/// while retaining the predicate `diff_holds(route_out, hook_out)`.
fn shrink_witnesses(
    candidates: &[DisagreementWitness],
    diff_holds: impl Fn(&Option<String>, &Option<String>) -> bool,
    pair: &ReaderPairIr,
    pattern: &RoutePattern,
) -> Option<DisagreementWitness> {
    if candidates.is_empty() {
        return None;
    }
    let eval_pair = |candidate: &str| -> Option<(Option<String>, Option<String>)> {
        let r = eval_pipeline(candidate, &pair.route_reader.ops, &pair.route_reader.malformed, &pair.route_reader.matcher, pattern).ok()?;
        let h = eval_pipeline(candidate, &pair.hook_reader.ops, &pair.hook_reader.malformed, &pair.hook_reader.matcher, pattern).ok()?;
        diff_holds(&r, &h).then_some((r, h))
    };

    // Start from the shortest raw candidate by (len, escape_count, uppercase_count, path).
    let mut best =
        candidates.iter().min_by_key(|w| (w.path.len(), count_escapes(&w.path), count_ascii_upper(&w.path), w.path.clone()))?.clone();

    // Step 1: Strip trailing slashes.
    while best.path.ends_with('/') && best.path.len() > 1 {
        let trimmed = best.path[..best.path.len() - 1].to_string();
        if let Some((r, h)) = eval_pair(&trimmed) {
            best = DisagreementWitness { path: trimmed, route_out: r, hook_out: h };
        } else {
            break;
        }
    }

    // Step 2: Simplify parameter segment to `"q"` if the difference still holds (e.g. lost matches).
    let segs: Vec<String> = best.path.trim_start_matches('/').split('/').map(String::from).collect();
    if segs.len() == pattern.segments.len() {
        for (i, ps) in pattern.segments.iter().enumerate() {
            if matches!(ps, PatternSegment::Param(_)) && segs[i] != "q" {
                let mut trial = segs.clone();
                trial[i] = "q".to_string();
                let trial_path = format!("/{}", trial.join("/"));
                if trial_path.len() <= best.path.len()
                    && let Some((r, h)) = eval_pair(&trial_path)
                {
                    best = DisagreementWitness { path: trial_path, route_out: r, hook_out: h };
                }
            }
        }
    }

    // Step 3: Simplify unneeded `%XX` escapes back to plain ASCII characters while preserving difference.
    let mut improved = true;
    while improved {
        improved = false;
        let bytes = best.path.as_bytes();
        let mut i = 0;
        while i + 2 < bytes.len() {
            if bytes[i] == b'%'
                && let (Some(hi), Some(lo)) = ((bytes[i + 1] as char).to_digit(16), (bytes[i + 2] as char).to_digit(16))
            {
                let b = ((hi << 4) | lo) as u8;
                if b.is_ascii_alphanumeric() {
                    let mut trial = String::with_capacity(best.path.len() - 2);
                    trial.push_str(&best.path[..i]);
                    trial.push(b as char);
                    trial.push_str(&best.path[i + 3..]);
                    if let Some((r, h)) = eval_pair(&trial) {
                        best = DisagreementWitness { path: trial, route_out: r, hook_out: h };
                        improved = true;
                        break;
                    }
                }
            }
            i += 1;
        }
    }

    Some(best)
}

fn count_escapes(s: &str) -> usize {
    s.bytes().filter(|&b| b == b'%').count()
}

fn count_ascii_upper(s: &str) -> usize {
    s.bytes().filter(u8::is_ascii_uppercase).count()
}

// ---------------------------------------------------------------------------
// Top-Level Study Entry Point & `--diff` Contrast
// ---------------------------------------------------------------------------

pub(super) fn pair_readers(readers: Vec<PathnameReaderIr>) -> RouteMatchProgramIr {
    let mut pairs = Vec::new();
    let mut paired_indices: BTreeSet<usize> = BTreeSet::new();

    // Group readers that share BOTH `location_source` AND resolved matcher `(file, fn_name)`.
    let mut groups: BTreeMap<(LocationSourceId, String, String), Vec<usize>> = BTreeMap::new();
    for (idx, r) in readers.iter().enumerate() {
        let key = (r.location_source.clone(), r.matcher.file.clone(), r.matcher.fn_name.clone());
        groups.entry(key).or_default().push(idx);
    }

    for ((loc_src, _, _), idxs) in groups {
        if idxs.len() < 2 {
            continue;
        }
        // Prefer pairing each RouteSelection reader with each DirectHook reader;
        // if all readers have the same role, pair adjacent distinct readers deterministically.
        let route_idxs: Vec<usize> = idxs.iter().copied().filter(|&i| readers[i].role == ReaderRole::RouteSelection).collect();
        let hook_idxs: Vec<usize> = idxs.iter().copied().filter(|&i| readers[i].role == ReaderRole::DirectHook).collect();

        if !route_idxs.is_empty() && !hook_idxs.is_empty() {
            for &ri in &route_idxs {
                for &hi in &hook_idxs {
                    paired_indices.insert(ri);
                    paired_indices.insert(hi);
                    pairs.push(make_reader_pair(loc_src.clone(), readers[ri].clone(), readers[hi].clone()));
                }
            }
        } else {
            let first = idxs[0];
            for &other in &idxs[1..] {
                paired_indices.insert(first);
                paired_indices.insert(other);
                pairs.push(make_reader_pair(loc_src.clone(), readers[first].clone(), readers[other].clone()));
            }
        }
    }

    // Check remaining unpaired readers: emit `UnpairedReaderIr` ONLY when >= 2 pathname-matching
    // readers exist in the same package and share ONE axis (same matcher with differing location
    // sources, OR same location source with differing matchers). A single standalone matcher reader
    // stays completely clean (0 cases).
    let mut unpaired = Vec::new();
    for i in 0..readers.len() {
        if paired_indices.contains(&i) {
            continue;
        }
        for j in (i + 1)..readers.len() {
            if paired_indices.contains(&j) {
                continue;
            }
            if readers[i].package != readers[j].package {
                continue;
            }
            let same_matcher =
                readers[i].matcher.file == readers[j].matcher.file && readers[i].matcher.fn_name == readers[j].matcher.fn_name;
            let same_location = readers[i].location_source == readers[j].location_source;
            if same_matcher == same_location {
                continue;
            }
            let reason = if same_matcher {
                format!(
                    "unpaired readers: `{}` reads `{}` while `{}` reads `{}` before calling `{}`",
                    readers[i].fn_name,
                    readers[i].location_source.label(),
                    readers[j].fn_name,
                    readers[j].location_source.label(),
                    readers[i].matcher.fn_name
                )
            } else {
                format!(
                    "unpaired readers: `{}` calls `{}` while `{}` calls `{}` on shared location `{}`",
                    readers[i].fn_name,
                    readers[i].matcher.fn_name,
                    readers[j].fn_name,
                    readers[j].matcher.fn_name,
                    readers[i].location_source.label()
                )
            };
            let mut digests = readers[i].source_digests.clone();
            digests.extend(readers[j].source_digests.iter().cloned());
            digests.sort();
            digests.dedup();
            unpaired.push(UnpairedReaderIr {
                package: readers[i].package.clone(),
                primary: readers[i].clone(),
                sibling: readers[j].clone(),
                reason,
                source_digests: digests,
            });
        }
    }

    pairs.sort_by(|a, b| {
        a.route_reader
            .file
            .cmp(&b.route_reader.file)
            .then_with(|| a.route_reader.fn_name.cmp(&b.route_reader.fn_name))
            .then_with(|| a.hook_reader.file.cmp(&b.hook_reader.file))
            .then_with(|| a.hook_reader.fn_name.cmp(&b.hook_reader.fn_name))
    });
    unpaired.sort_by(|a, b| {
        a.primary
            .file
            .cmp(&b.primary.file)
            .then_with(|| a.primary.fn_name.cmp(&b.primary.fn_name))
            .then_with(|| a.sibling.fn_name.cmp(&b.sibling.fn_name))
    });

    RouteMatchProgramIr { pairs, unpaired }
}

fn make_reader_pair(loc_src: LocationSourceId, route_reader: PathnameReaderIr, hook_reader: PathnameReaderIr) -> ReaderPairIr {
    let mut digests = route_reader.source_digests.clone();
    digests.extend(hook_reader.source_digests.iter().cloned());
    digests.sort();
    digests.dedup();
    ReaderPairIr { package: route_reader.package.clone(), location_source: loc_src, route_reader, hook_reader, source_digests: digests }
}

type PairDiffKey = (String, String, String);
type BasePairResult<'a> = (&'a ReaderPairIr, Result<RouteMatchProof, String>);

pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let mut proofs = BTreeMap::new();
    let mut prove = |pair: &ReaderPairIr| {
        let pattern = check_pair_preconditions(pair)?;
        let pipeline = |r: &PathnameReaderIr| {
            let m = &r.matcher;
            (r.ops.clone(), r.malformed.clone(), m.case_sensitive, m.end, m.trailing_slash, m.capture_restore.clone())
        };
        let key = (pattern.raw, pipeline(&pair.route_reader), pipeline(&pair.hook_reader));
        proofs.entry(key).or_insert_with(|| prove_pair(pair)).clone()
    };
    let head_ir = word_flow::route_match(head);
    let base_ir = base.map(word_flow::route_match);

    // Index base pairs by canonical identity `(matcher_fn, route_fn, hook_fn)` for `--diff` contrast.
    let mut base_results: BTreeMap<PairDiffKey, BasePairResult<'_>> = BTreeMap::new();
    if let Some(ref b_ir) = base_ir {
        for bp in &b_ir.pairs {
            let key = pair_diff_key(bp);
            base_results.insert(key, (bp, prove(bp)));
        }
    }

    let mut cases = Vec::new();
    for pair in &head_ir.pairs {
        let base_match = base_results.get(&pair_diff_key(pair));
        cases.push(build_pair_case(pair, prove(pair), base.is_some(), base_match));
    }

    for up in &head_ir.unpaired {
        cases.push(build_unpaired_case(up));
    }

    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    cases
}

fn pair_diff_key(pair: &ReaderPairIr) -> (String, String, String) {
    (pair.route_reader.matcher.fn_name.clone(), pair.route_reader.fn_name.clone(), pair.hook_reader.fn_name.clone())
}

fn build_pair_case(
    pair: &ReaderPairIr,
    result: Result<RouteMatchProof, String>,
    has_base: bool,
    base_match: Option<&(&ReaderPairIr, Result<RouteMatchProof, String>)>,
) -> StudyCase {
    let id = format!("route-match:{}:{}:{}", pair.route_reader.matcher.fn_name, pair.route_reader.fn_name, pair.hook_reader.fn_name);
    let title = format!(
        "Pathname parity: `{}` vs `{}` via `{}`",
        pair.route_reader.fn_name, pair.hook_reader.fn_name, pair.route_reader.matcher.fn_name
    );
    let sites = collect_pair_sites(pair);

    match result {
        Err(reason) => build_unknown_case(id, title, pair, reason, sites),
        Ok(proof) => build_proved_case(id, title, pair, &proof, has_base, base_match, sites),
    }
}

fn build_proved_case(
    id: String,
    title: String,
    pair: &ReaderPairIr,
    proof: &RouteMatchProof,
    has_base: bool,
    base_match: Option<&(&ReaderPairIr, Result<RouteMatchProof, String>)>,
    sites: Vec<StudySite>,
) -> StudyCase {
    let status = if proof.has_bug() { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope };
    let route_pipe_desc = describe_pipeline(&pair.route_reader);
    let hook_pipe_desc = describe_pipeline(&pair.hook_reader);
    let (diff_note, replay_note) = compute_diff_contrast(has_base, base_match, pair, proof);

    let headline = if proof.has_bug() {
        format!(
            "`{}` and `{}` disagree on {}/{} paths ({} lost matches, {} changed captures) on `{}` via `{}`.",
            pair.route_reader.fn_name,
            pair.hook_reader.fn_name,
            proof.disagreements,
            proof.total_paths,
            proof.lost_matches,
            proof.changed_captures,
            proof.pattern,
            pair.route_reader.matcher.fn_name,
        )
    } else {
        format!(
            "`{}` and `{}` agree on all {}/{} paths ({} matching hits, {} matching nonmatches, 0 disagreements) on `{}`.",
            pair.route_reader.fn_name,
            pair.hook_reader.fn_name,
            proof.total_paths,
            proof.total_paths,
            proof.equal_hits,
            proof.equal_nonmatches,
            proof.pattern,
        )
    };

    let upper_control_text =
        if proof.upper_pct2f_matching_total > 0 && proof.upper_pct2f_matching_agreed == proof.upper_pct2f_matching_total {
            format!("x%2Fy agrees on both ({}/{})", proof.upper_pct2f_matching_agreed, proof.upper_pct2f_matching_total)
        } else {
            format!("x%2Fy disagrees ({}/{} agreed)", proof.upper_pct2f_matching_agreed, proof.upper_pct2f_matching_total)
        };

    let mut summary_metrics = vec![
        ("Disagreements".to_string(), format!("{}/{}", proof.disagreements, proof.total_paths)),
        ("Lost matches".to_string(), proof.lost_matches.to_string()),
        ("Changed captures".to_string(), proof.changed_captures.to_string()),
        ("Matching hits".to_string(), proof.equal_hits.to_string()),
        ("Matching nonmatches".to_string(), proof.equal_nonmatches.to_string()),
        ("Uppercase %2F control".to_string(), upper_control_text),
        ("Location source".to_string(), pair.location_source.label()),
        ("Route pipeline".to_string(), route_pipe_desc.clone()),
        ("Hook pipeline".to_string(), hook_pipe_desc.clone()),
    ];
    if let Some(note) = &diff_note {
        summary_metrics.push(("Diff contrast".to_string(), note.clone()));
    }

    let input = if proof.has_bug() {
        let mut parts = vec![format!("pattern `{}`", proof.pattern)];
        if let Some(w) = &proof.shortest_lost_match {
            parts.push(format!("lost match `{}`", w.path));
        }
        if let Some(w) = &proof.space_changed_capture {
            parts.push(format!("changed capture `{}`", w.path));
        } else if let Some(w) = &proof.shortest_changed_capture {
            parts.push(format!("changed capture `{}`", w.path));
        }
        parts.join(" · ")
    } else {
        format!(
            "pattern `{}` · 5 first-segment spellings × 9 parameter IDs × 3 trailing-slash counts = {} paths",
            proof.pattern, proof.total_paths
        )
    };

    let mut observations = Vec::new();
    if let Some(w) = &proof.shortest_lost_match {
        observations.push(format!(
            "Lost match witness `{}`: `{}` returns {} while `{}` returns {}.",
            w.path,
            pair.route_reader.fn_name,
            fmt_opt(&w.route_out),
            pair.hook_reader.fn_name,
            fmt_opt(&w.hook_out),
        ));
    }
    if let Some(w) = &proof.space_changed_capture {
        observations.push(format!(
            "Changed capture witness `{}`: `{}` captures {} while `{}` captures {}.",
            w.path,
            pair.route_reader.fn_name,
            fmt_opt(&w.route_out),
            pair.hook_reader.fn_name,
            fmt_opt(&w.hook_out),
        ));
    }
    if let Some(w) = &proof.shortest_changed_capture
        && proof.space_changed_capture.as_ref().map(|s| s.path.as_str()) != Some(w.path.as_str())
    {
        observations.push(format!(
            "Shortest changed capture `{}`: `{}` captures {} while `{}` captures {}.",
            w.path,
            pair.route_reader.fn_name,
            fmt_opt(&w.route_out),
            pair.hook_reader.fn_name,
            fmt_opt(&w.hook_out),
        ));
    }
    if let Some((path, val)) = &proof.upper_pct2f_example {
        observations.push(format!(
            "Uppercase `%2F` control `{path}`: both paths agree on {} because capture restoration handles uppercase `%2F`.",
            fmt_opt(val)
        ));
    }
    if let Some((path, r_val, h_val)) = &proof.lower_pct2f_example
        && r_val != h_val
    {
        observations.push(format!(
            "Lowercase `%2f` contrast `{path}`: `{}` captures {} while `{}` captures {}.",
            pair.route_reader.fn_name,
            fmt_opt(r_val),
            pair.hook_reader.fn_name,
            fmt_opt(h_val),
        ));
    }
    observations.push(format!(
        "Matrix totals ({} paths on `{}`): {} disagreements ({} lost matches + {} changed captures), {} matching hits, {} matching nonmatches.",
        proof.total_paths,
        proof.pattern,
        proof.disagreements,
        proof.lost_matches,
        proof.changed_captures,
        proof.equal_hits,
        proof.equal_nonmatches,
    ));
    if let Some(note) = &diff_note {
        observations.push(format!("Diff contrast vs base: {note}."));
    }
    if let Some(replay) = &replay_note {
        observations.push(replay.clone());
    }

    let assumptions = vec![
        "Shared location source with root basename `/`, single root route, and no location override.".to_string(),
        format!(
            "Pattern matcher `{}`: caseSensitive = {}, end = {}, trailing slashes = {:?}, capture restore = {}.",
            pair.route_reader.matcher.fn_name,
            pair.route_reader.matcher.case_sensitive,
            pair.route_reader.matcher.end,
            pair.route_reader.matcher.trailing_slash,
            pair.route_reader.matcher.capture_restore.label(),
        ),
        "Valid complete UTF-8 percent-escapes only; malformed escape handling is checked separately.".to_string(),
    ];

    let coverage = format!(
        "exhaustive across {} generated paths (5 segment spellings × 9 IDs × 3 trailing-slash counts; bounds: <= {MAX_LITERAL_SEGMENTS} literal segments + {MAX_PARAMS} param, <= {MAX_PATH_BYTES} bytes/path, <= {MAX_GENERATED_PATHS} paths)",
        proof.total_paths
    );

    StudyCase {
        study: "route-match".to_string(),
        id,
        title,
        headline,
        status,
        scope: format!(
            "root route `/` · <= {MAX_LITERAL_SEGMENTS} literal segments + {MAX_PARAMS} param · <= {MAX_PATH_BYTES} bytes/path · <= {MAX_GENERATED_PATHS} paths"
        ),
        assumptions,
        source_digests: pair.source_digests.clone(),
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

fn build_unknown_case(id: String, title: String, pair: &ReaderPairIr, reason: String, sites: Vec<StudySite>) -> StudyCase {
    StudyCase {
        study: "route-match".to_string(),
        id,
        title,
        headline: format!(
            "Pathname parity between `{}` and `{}` is unknown: {reason}.",
            pair.route_reader.fn_name, pair.hook_reader.fn_name
        ),
        status: StudyStatus::Unknown,
        scope: format!(
            "root route `/` · <= {MAX_LITERAL_SEGMENTS} literal segments + {MAX_PARAMS} param · <= {MAX_PATH_BYTES} bytes/path · <= {MAX_GENERATED_PATHS} paths"
        ),
        assumptions: vec![
            "Parity proof requires lowerable preprocessing pipelines, deterministic branch ranking, and valid UTF-8 escape handling."
                .to_string(),
        ],
        source_digests: pair.source_digests.clone(),
        sites,
        summary_metrics: vec![
            ("Status".to_string(), "unknown".to_string()),
            ("Location source".to_string(), pair.location_source.label()),
            ("Route pipeline".to_string(), describe_pipeline(&pair.route_reader)),
            ("Hook pipeline".to_string(), describe_pipeline(&pair.hook_reader)),
        ],
        input: String::new(),
        observations: vec![format!("Parity proof blocked: {reason}.")],
        alternatives: Vec::new(),
        interactive: None,
        coverage: "unknown (precondition or scope bound unsatisfied)".to_string(),
        unknown_reason: Some(reason),
    }
}

fn build_unpaired_case(up: &UnpairedReaderIr) -> StudyCase {
    let id = format!("route-match:unpaired:{}:{}", up.primary.fn_name, up.sibling.fn_name);
    let title = format!("Unpaired pathname readers: `{}` vs `{}`", up.primary.fn_name, up.sibling.fn_name);
    let mut sites = vec![up.primary.reader_site.clone(), up.sibling.reader_site.clone()];
    for s in up.primary.extra_sites.iter().chain(&up.sibling.extra_sites).take(6) {
        push_unique_study_site(&mut sites, s.clone());
    }
    StudyCase {
        study: "route-match".to_string(),
        id,
        title,
        headline: format!(
            "Pathname readers `{}` and `{}` could not be joined into a shared route/hook pair.",
            up.primary.fn_name, up.sibling.fn_name
        ),
        status: StudyStatus::Unknown,
        scope: format!(
            "root route `/` · <= {MAX_LITERAL_SEGMENTS} literal segments + {MAX_PARAMS} param · <= {MAX_PATH_BYTES} bytes/path · <= {MAX_GENERATED_PATHS} paths"
        ),
        assumptions: vec!["Parity proof requires both readers to share both a location source and a resolved matcher.".to_string()],
        source_digests: up.source_digests.clone(),
        sites,
        summary_metrics: vec![
            ("Status".to_string(), "unknown (unpaired readers)".to_string()),
            (
                "Primary reader".to_string(),
                format!("{} ({} -> {})", up.primary.fn_name, up.primary.location_source.label(), up.primary.matcher.fn_name),
            ),
            (
                "Sibling reader".to_string(),
                format!("{} ({} -> {})", up.sibling.fn_name, up.sibling.location_source.label(), up.sibling.matcher.fn_name),
            ),
        ],
        input: String::new(),
        observations: vec![up.reason.clone()],
        alternatives: Vec::new(),
        interactive: None,
        coverage: "unknown (unpaired readers)".to_string(),
        unknown_reason: Some(up.reason.clone()),
    }
}

fn compute_diff_contrast(
    has_base: bool,
    base_match: Option<&(&ReaderPairIr, Result<RouteMatchProof, String>)>,
    head_pair: &ReaderPairIr,
    head_proof: &RouteMatchProof,
) -> (Option<String>, Option<String>) {
    if !has_base {
        return (None, None);
    }
    let Some((_, base_res)) = base_match else {
        let note = if head_proof.has_bug() {
            format!(
                "new parity discrepancy in head ({}/{} disagreements: {} lost matches, {} changed captures)",
                head_proof.disagreements, head_proof.total_paths, head_proof.lost_matches, head_proof.changed_captures
            )
        } else {
            format!("new parity-clean pair in head (0/{} disagreements, {} matching hits)", head_proof.total_paths, head_proof.equal_hits)
        };
        return (Some(note), None);
    };
    let Ok(base_proof) = base_res else {
        return (Some("base pair was unknown; head is now within proved scope".to_string()), None);
    };

    let b = base_proof.disagreements;
    let h = head_proof.disagreements;
    let tot = head_proof.total_paths;
    let note = if b > 0 && h == 0 {
        format!(
            "resolved: disagreements dropped from {b}/{tot} ({} lost matches, {} changed captures) to 0/{tot} ({} matching hits, {} matching nonmatches)",
            base_proof.lost_matches, base_proof.changed_captures, head_proof.equal_hits, head_proof.equal_nonmatches
        )
    } else if b == 0 && h > 0 {
        format!(
            "regression: disagreements increased from 0/{tot} to {h}/{tot} ({} lost matches, {} changed captures)",
            head_proof.lost_matches, head_proof.changed_captures
        )
    } else if b != h {
        format!("changed: disagreements moved from {b}/{tot} to {h}/{tot}")
    } else {
        format!("unchanged: {h}/{tot} disagreements in both base and head")
    };

    // Replay base witness inputs on head pipelines over the shared pattern.
    let mut replays = Vec::new();
    if let Ok(pat) = RoutePattern::parse(&head_proof.pattern) {
        let mut replay_paths = Vec::new();
        if let Some(w) = &base_proof.shortest_lost_match {
            replay_paths.push(w.path.as_str());
        }
        if let Some(w) = &base_proof.space_changed_capture {
            replay_paths.push(w.path.as_str());
        } else if let Some(w) = &base_proof.shortest_changed_capture {
            replay_paths.push(w.path.as_str());
        }
        for p in replay_paths {
            if let (Ok(r), Ok(hk)) = (
                eval_pipeline(p, &head_pair.route_reader.ops, &head_pair.route_reader.malformed, &head_pair.route_reader.matcher, &pat),
                eval_pipeline(p, &head_pair.hook_reader.ops, &head_pair.hook_reader.malformed, &head_pair.hook_reader.matcher, &pat),
            ) {
                if r == hk {
                    replays.push(format!("`{p}` -> both {}", fmt_opt(&r)));
                } else {
                    replays.push(format!("`{p}` -> {} vs {}", fmt_opt(&r), fmt_opt(&hk)));
                }
            }
        }
    }
    let replay_note = (!replays.is_empty()).then(|| format!("Replayed base witnesses on head: {}.", replays.join("; ")));

    (Some(note), replay_note)
}

fn describe_pipeline(reader: &PathnameReaderIr) -> String {
    let pre = if reader.ops.is_empty() {
        "raw pathname".to_string()
    } else {
        reader.ops.iter().map(PathOp::label).collect::<Vec<_>>().join(" -> ")
    };
    format!("{pre} -> match -> {}", reader.matcher.capture_restore.label())
}

fn fmt_opt(val: &Option<String>) -> String {
    match val {
        Some(s) => format!("Some(\"{s}\")"),
        None => "None".to_string(),
    }
}

fn collect_pair_sites(pair: &ReaderPairIr) -> Vec<StudySite> {
    let mut sites = Vec::new();
    push_unique_study_site(&mut sites, pair.route_reader.reader_site.clone());
    push_unique_study_site(&mut sites, pair.hook_reader.reader_site.clone());
    for s in &pair.route_reader.extra_sites {
        push_unique_study_site(&mut sites, s.clone());
    }
    for s in &pair.hook_reader.extra_sites {
        push_unique_study_site(&mut sites, s.clone());
    }
    sites
}

fn push_unique_study_site(list: &mut Vec<StudySite>, site: StudySite) {
    if !list.iter().any(|s| s.path == site.path && s.line == site.line && s.column == site.column && s.label == site.label) {
        list.push(site);
    }
}

// ---------------------------------------------------------------------------
// Pure-Rust Unit Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_site(label: &str) -> StudySite {
        StudySite { path: "src/router.ts".to_string(), line: 10, column: 2, label: label.to_string(), excerpt: label.to_string() }
    }

    fn mk_matcher(restore: CaptureRestore) -> MatcherSpec {
        MatcherSpec {
            file: "src/utils.ts".to_string(),
            fn_name: "matchPath".to_string(),
            case_sensitive: false,
            end: true,
            trailing_slash: TrailingSlashMode::Any,
            capture_restore: restore,
            unsupported_case_rule: None,
            site: mk_site("matchPath"),
        }
    }

    fn decode_path_ops() -> Vec<PathOp> {
        vec![PathOp::SplitMapJoin {
            segment_ops: vec![SegmentOp::DecodeUriComponent, SegmentOp::ProtectSlash { replacement: "%2F".to_string() }],
        }]
    }

    fn mk_pair(route_ops: Vec<PathOp>, route_mf: MalformedHandler, hook_ops: Vec<PathOp>, hook_mf: MalformedHandler) -> ReaderPairIr {
        let loc = LocationSourceId::LocalFn { file: "src/hooks.tsx".to_string(), name: "useLocation".to_string() };
        let matcher = mk_matcher(CaptureRestore::ReplaceUpperPercent2F);
        ReaderPairIr {
            package: String::new(),
            location_source: loc.clone(),
            route_reader: PathnameReaderIr {
                package: String::new(),
                file: "src/hooks.tsx".to_string(),
                fn_name: "useRoutesImpl".to_string(),
                role: ReaderRole::RouteSelection,
                location_source: loc.clone(),
                matcher: matcher.clone(),
                ops: route_ops,
                malformed: route_mf,
                literal_pattern: None,
                nested_override: None,
                ambiguous_branch_ranking: None,
                unknown_reasons: Vec::new(),
                reader_site: mk_site("useRoutesImpl"),
                extra_sites: Vec::new(),
                source_digests: vec![("src/hooks.tsx".to_string(), "fnv1a:0".to_string())],
            },
            hook_reader: PathnameReaderIr {
                package: String::new(),
                file: "src/hooks.tsx".to_string(),
                fn_name: "useMatch".to_string(),
                role: ReaderRole::DirectHook,
                location_source: loc,
                matcher,
                ops: hook_ops,
                malformed: hook_mf,
                literal_pattern: None,
                nested_override: None,
                ambiguous_branch_ranking: None,
                unknown_reasons: Vec::new(),
                reader_site: mk_site("useMatch"),
                extra_sites: Vec::new(),
                source_digests: vec![("src/hooks.tsx".to_string(), "fnv1a:0".to_string())],
            },
            source_digests: vec![("src/hooks.tsx".to_string(), "fnv1a:0".to_string())],
        }
    }

    #[test]
    fn raw_hook_vs_decoded_route_proves_exact_90_of_135_and_upper_2f_agrees() {
        let pair = mk_pair(decode_path_ops(), MalformedHandler::FallbackIdentity, Vec::new(), MalformedHandler::None);
        let proof = prove_pair(&pair).unwrap();
        assert!(proof.has_bug());
        assert_eq!(proof.total_paths, 135);
        assert_eq!(proof.disagreements, 90);
        assert_eq!(proof.lost_matches, 54);
        assert_eq!(proof.changed_captures, 36);
        assert_eq!(proof.equal_hits, 18);
        assert_eq!(proof.equal_nonmatches, 27);
        assert_eq!(proof.upper_pct2f_matching_agreed, 6);
        assert_eq!(proof.upper_pct2f_matching_total, 6);

        let lost = proof.shortest_lost_match.unwrap();
        assert_eq!(lost.path, "/%61rt/q");
        assert_eq!(lost.route_out.as_deref(), Some("q"));
        assert_eq!(lost.hook_out, None);

        let space = proof.space_changed_capture.unwrap();
        assert_eq!(space.path, "/art/a%20b");
        assert_eq!(space.route_out.as_deref(), Some("a b"));
        assert_eq!(space.hook_out.as_deref(), Some("a%20b"));

        let (u_path, u_val) = proof.upper_pct2f_example.unwrap();
        assert_eq!(u_path, "/art/x%2Fy");
        assert_eq!(u_val.as_deref(), Some("x/y"));

        let (l_path, l_route, l_hook) = proof.lower_pct2f_example.unwrap();
        assert_eq!(l_path, "/art/x%2fy");
        assert_eq!(l_route.as_deref(), Some("x/y"));
        assert_eq!(l_hook.as_deref(), Some("x%2fy"));
    }

    #[test]
    fn decoded_hook_vs_decoded_route_proves_0_of_135_exhaustive_within_scope() {
        let pair = mk_pair(decode_path_ops(), MalformedHandler::FallbackIdentity, decode_path_ops(), MalformedHandler::FallbackIdentity);
        let proof = prove_pair(&pair).unwrap();
        assert!(!proof.has_bug());
        assert_eq!(proof.total_paths, 135);
        assert_eq!(proof.disagreements, 0);
        assert_eq!(proof.lost_matches, 0);
        assert_eq!(proof.changed_captures, 0);
        assert_eq!(proof.equal_hits, 108);
        assert_eq!(proof.equal_nonmatches, 27);
        assert_eq!(proof.upper_pct2f_matching_agreed, 12);
        assert_eq!(proof.upper_pct2f_matching_total, 12);
    }

    #[test]
    fn whole_path_decode_without_slash_protection_loses_encoded_slash_matches() {
        let pair = mk_pair(
            decode_path_ops(),
            MalformedHandler::FallbackIdentity,
            vec![PathOp::WholeDecodeUriComponent],
            MalformedHandler::FallbackIdentity,
        );
        let proof = prove_pair(&pair).unwrap();
        assert!(proof.has_bug());
        // All 4 matching literal spellings × 2 slash-encoded IDs (x%2Fy, x%2fy) × 3 trailing slashes = 24 lost matches.
        assert_eq!(proof.lost_matches, 24);
        assert_eq!(proof.changed_captures, 0);
        assert_eq!(proof.disagreements, 24);
    }

    #[test]
    fn double_decode_changes_double_encoded_captures() {
        let mut double = decode_path_ops();
        double.extend(decode_path_ops());
        let pair = mk_pair(decode_path_ops(), MalformedHandler::FallbackIdentity, double, MalformedHandler::FallbackIdentity);
        let proof = prove_pair(&pair).unwrap();
        assert!(proof.has_bug());
        // `%2520` decodes to `%20` once vs ` ` twice (4 matching literal spellings × 3 slashes = 12 changed captures).
        assert_eq!(proof.lost_matches, 0);
        assert_eq!(proof.changed_captures, 12);
    }

    #[test]
    fn unknown_conditions_return_err() {
        // Custom malformed UTF-8 escape handler
        let bad_mf = mk_pair(
            decode_path_ops(),
            MalformedHandler::Custom { reason: "returns `/` on malformed escape".to_string() },
            decode_path_ops(),
            MalformedHandler::FallbackIdentity,
        );
        assert!(prove_pair(&bad_mf).is_err());

        // Custom opaque decoder
        let opaque = mk_pair(
            decode_path_ops(),
            MalformedHandler::FallbackIdentity,
            vec![PathOp::Opaque { name: "customDecode".to_string(), reason: "unmodeled".to_string() }],
            MalformedHandler::None,
        );
        assert!(prove_pair(&opaque).is_err());

        // Ambiguous branch ranking
        let mut amb = mk_pair(decode_path_ops(), MalformedHandler::FallbackIdentity, decode_path_ops(), MalformedHandler::FallbackIdentity);
        amb.route_reader.ambiguous_branch_ranking = Some("tie-less sort".to_string());
        assert!(prove_pair(&amb).is_err());

        // Pattern exceeding 4 literal segments bound
        assert!(RoutePattern::parse("/a/b/c/d/e/:id").is_err());
        assert!(RoutePattern::parse("/a/b/c/d/:id").is_ok());
    }
}
