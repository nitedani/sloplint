//! Pure-Rust exact ECMAScript `GetSubstitution` prover (`replacement-template-drift`).
//!
//! Evaluates exact ECMA-262 GetSubstitution semantics
//! (`$$`, `$&`, `` $` ``, `$'`, `$n`/`$nn`, `$<name>`) across the bounded 3,906-path lattice
//! (`"/"` plus all nonempty words of length `1..=5` over `{'$', '&', '\'', 'a', '1'}` surrounded
//! by slashes, generated shortest-first) against the consumer host initializer, comparing actual
//! replacement output against exact literal splice.

use super::word_flow;
use crate::model::Program;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use std::collections::BTreeMap;

pub const ALPHABET: [char; 5] = ['$', '&', '\'', 'a', '1'];
pub const MAX_WORD_LEN: usize = 5;
pub const TOTAL_LATTICE_PATHS: usize = 3_906;

pub const MAX_WORDS: usize = 4_096;
pub const MAX_SUBSTITUTIONS: usize = 8;
pub const MAX_OUTPUT_BYTES: usize = 65_536;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PreTransform {
    /// `s.split(needle).join(replacement)` — exact literal split/join.
    SplitJoin { needle: String, replacement: String },
    /// `s.replace(pat, rep)` or `s.replaceAll(pat, rep)` with a literal string or simple literal regex.
    Replace { needle: String, replacement: String, global: bool, replacement_is_callback: bool },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ReplacementKind {
    /// Raw serialized string passed directly (e.g., `JSON.stringify(val)`).
    RawString,
    /// Serialized string with explicit string pre-transforms (e.g., `.replace(...)` or `.split().join()`).
    TransformedString,
    /// Factory returns a callback `() => serialized`, but caller eagerly invokes it (`rep()` or `factory(val)()`).
    EagerFactoryCall,
    /// Safe callback `() => serialized`, `function() { return serialized; }`, or un-invoked factory returning one.
    SafeCallback,
}

impl ReplacementKind {
    pub const fn label(self) -> &'static str {
        match self {
            Self::RawString => "raw-string",
            Self::TransformedString => "transformed-string",
            Self::EagerFactoryCall => "eager-factory-call",
            Self::SafeCallback => "callback",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ValueDomain {
    /// Path or general string domain admitting `$`, `&`, `'`, `a`, `1`, `/`.
    PathString,
    /// Statically guaranteed not to contain `$` (numeric, boolean, dollar-free constant, `encodeURIComponent`, or `$` guard).
    DollarFree,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplaceTemplateCaseIr {
    pub path: String,
    pub source_digest: String,
    pub consumer_digest: Option<(String, String)>,
    pub serialize_digest: Option<(String, String)>,
    pub token: String,
    pub host: String,
    pub global: bool,
    pub kind: ReplacementKind,
    pub pre_transforms: Vec<PreTransform>,
    pub domain: ValueDomain,
    pub serialized: bool,
    pub replace_site: StudySite,
    pub consumer_site: Option<StudySite>,
    pub serialize_site: Option<StudySite>,
    pub unknown_reasons: Vec<String>,
}

// ---------------------------------------------------------------------------
// Exact ECMA-262 §22.1.3.18.1 GetSubstitution
// ---------------------------------------------------------------------------

/// Evaluates ECMA-262 `GetSubstitution(matched, str, position, captures, namedCaptures, replacementTemplate)`.
pub fn get_substitution(
    matched: &str,
    host: &str,
    position: usize,
    captures: &[Option<&str>],
    named_captures: Option<&BTreeMap<String, Option<String>>>,
    replacement_template: &str,
    max_output_bytes: usize,
) -> Result<String, String> {
    let prefix = host.get(..position).ok_or_else(|| "match position out of bounds".to_string())?;
    let tail_pos = position.checked_add(matched.len()).ok_or_else(|| "match end overflow".to_string())?;
    let suffix = host.get(tail_pos..).ok_or_else(|| "match tail out of bounds".to_string())?;

    let mut out = String::with_capacity(replacement_template.len());
    let bytes = replacement_template.as_bytes();
    let mut i = 0usize;

    while i < bytes.len() {
        if bytes[i] != b'$' {
            let ch = replacement_template[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
            if out.len() > max_output_bytes {
                return Err(format!("emitted output exceeded {max_output_bytes}-byte bound"));
            }
            continue;
        }

        if i + 1 >= bytes.len() {
            out.push('$');
            i += 1;
            continue;
        }

        match bytes[i + 1] {
            b'$' => {
                out.push('$');
                i += 2;
            }
            b'&' => {
                out.push_str(matched);
                i += 2;
            }
            b'`' => {
                out.push_str(prefix);
                i += 2;
            }
            b'\'' => {
                out.push_str(suffix);
                i += 2;
            }
            b'<' => {
                if let Some(named) = named_captures {
                    if let Some(rel_end) = bytes[i + 2..].iter().position(|&b| b == b'>') {
                        let name = &replacement_template[i + 2..i + 2 + rel_end];
                        if let Some(Some(val)) = named.get(name) {
                            out.push_str(val);
                        }
                        i = i + 2 + rel_end + 1;
                    } else {
                        out.push_str("$<");
                        i += 2;
                    }
                } else {
                    out.push('$');
                    i += 1;
                }
            }
            d1 if d1.is_ascii_digit() && !captures.is_empty() => {
                let d1_val = (d1 - b'0') as usize;
                let mut consumed = 0usize;
                if i + 2 < bytes.len() && bytes[i + 2].is_ascii_digit() {
                    let nn = d1_val * 10 + (bytes[i + 2] - b'0') as usize;
                    if nn >= 1 && nn <= captures.len() {
                        if let Some(cap) = captures[nn - 1] {
                            out.push_str(cap);
                        }
                        consumed = 3;
                    }
                }
                if consumed == 0 {
                    if d1_val >= 1 && d1_val <= captures.len() {
                        if let Some(cap) = captures[d1_val - 1] {
                            out.push_str(cap);
                        }
                        consumed = 2;
                    } else {
                        out.push('$');
                        consumed = 1;
                    }
                }
                i += consumed;
            }
            _ => {
                out.push('$');
                i += 1;
            }
        }

        if out.len() > max_output_bytes {
            return Err(format!("emitted output exceeded {max_output_bytes}-byte bound"));
        }
    }

    Ok(out)
}

/// Applies `String.prototype.replace` / `replaceAll` for a literal needle with exact `GetSubstitution`
/// semantics (when `!is_callback`) or verbatim literal insertion (when `is_callback`).
pub fn apply_string_replace(
    host: &str,
    needle: &str,
    replacement: &str,
    global: bool,
    is_callback: bool,
    max_substitutions: Option<usize>,
    max_output_bytes: usize,
) -> Result<(String, usize), String> {
    if needle.is_empty() {
        return Err("empty replacement pattern is outside literal-token scope".to_string());
    }
    let mut out = String::with_capacity(host.len());
    let mut last = 0usize;
    let mut count = 0usize;

    while let Some(rel) = host[last..].find(needle) {
        let pos = last + rel;
        count += 1;
        if let Some(limit) = max_substitutions
            && count > limit
        {
            return Err(format!("substitution count {count} exceeded {limit}-substitution bound"));
        }
        out.push_str(&host[last..pos]);
        if is_callback {
            out.push_str(replacement);
        } else {
            let remaining = max_output_bytes.saturating_sub(out.len());
            let sub = get_substitution(needle, host, pos, &[], None, replacement, remaining)?;
            out.push_str(&sub);
        }
        if out.len() > max_output_bytes {
            return Err(format!("emitted output exceeded {max_output_bytes}-byte bound"));
        }
        last = pos + needle.len();
        if !global {
            break;
        }
    }

    out.push_str(&host[last..]);
    if out.len() > max_output_bytes {
        return Err(format!("emitted output exceeded {max_output_bytes}-byte bound"));
    }
    Ok((out, count))
}

/// Applies a sequence of JS string pre-transforms (`.split().join()`, `.replace()`, `.replaceAll()`)
/// to a serialized string before it reaches the outer `.replace` call.
pub fn apply_pre_transforms(input: &str, transforms: &[PreTransform], max_output_bytes: usize) -> Result<String, String> {
    let mut cur = input.to_string();
    for tf in transforms {
        cur = match tf {
            PreTransform::SplitJoin { needle, replacement } => {
                if needle.is_empty() {
                    return Err("empty split delimiter is outside literal pre-transform scope".to_string());
                }
                let joined = cur.split(needle.as_str()).collect::<Vec<_>>().join(replacement);
                if joined.len() > max_output_bytes {
                    return Err(format!("pre-transform output exceeded {max_output_bytes}-byte bound"));
                }
                joined
            }
            PreTransform::Replace { needle, replacement, global, replacement_is_callback } => {
                apply_string_replace(&cur, needle, replacement, *global, *replacement_is_callback, None, max_output_bytes)?.0
            }
        };
    }
    Ok(cur)
}

// ---------------------------------------------------------------------------
// Bounded Shortest-First Path Lattice & Proof Engine
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplaceWitness {
    pub input_path: String,
    pub json_value: String,
    pub template_arg: String,
    pub actual_output: String,
    pub expected_output: String,
    pub bucket: &'static str,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplaceTemplateProof {
    pub total_paths: usize,
    pub corrupted_paths: usize,
    pub dollar_pair_failures: usize,
    pub match_directive_failures: usize,
    pub remaining_directive_failures: usize,
    pub substitutions_per_path: usize,
    pub shortest_witness: Option<ReplaceWitness>,
}

impl ReplaceTemplateProof {
    pub fn has_bug(&self) -> bool {
        self.corrupted_paths > 0
    }
}

/// Generates `"/"` plus all nonempty words of length `1..=max_len` over `ALPHABET` surrounded by
/// slashes, in shortest-first lexicographical order.
pub fn generate_path_lattice(max_len: usize) -> Result<Vec<String>, String> {
    let mut out = Vec::with_capacity(TOTAL_LATTICE_PATHS);
    out.push("/".to_string());
    let base = ALPHABET.len();
    for len in 1..=max_len {
        let count = base.checked_pow(len as u32).ok_or_else(|| "word lattice overflow".to_string())?;
        if out.len().saturating_add(count) > MAX_WORDS {
            return Err(format!("word lattice exceeded {MAX_WORDS}-word bound"));
        }
        let mut digits = vec![0usize; len];
        for _ in 0..count {
            let mut path = String::with_capacity(len + 2);
            path.push('/');
            for &d in &digits {
                path.push(ALPHABET[d]);
            }
            path.push('/');
            out.push(path);
            for pos in (0..len).rev() {
                digits[pos] += 1;
                if digits[pos] < base {
                    break;
                }
                digits[pos] = 0;
            }
        }
    }
    Ok(out)
}

fn classify_failure_bucket(path: &str) -> &'static str {
    if path.contains("$$") {
        "dollar-pair"
    } else if path.contains("$&") {
        "match-directive"
    } else {
        "remaining-directive"
    }
}

/// Proves an extracted `ReplaceTemplateCaseIr` over the 3,906-path lattice, returning `Err(reason)`
/// when any soundness blocker or resource bound applies.
pub fn prove_case(case: &ReplaceTemplateCaseIr) -> Result<ReplaceTemplateProof, String> {
    if let Some(reason) = case.unknown_reasons.first() {
        return Err(reason.clone());
    }
    if case.token.is_empty() {
        return Err("replacement token could not be resolved to a non-empty literal".to_string());
    }
    if !case.host.contains(&case.token) {
        return Err(format!("host initializer does not contain literal token `{}`", case.token));
    }
    if case.host.len() > MAX_OUTPUT_BYTES {
        return Err(format!("host initializer length {} bytes exceeds {MAX_OUTPUT_BYTES}-byte bound", case.host.len()));
    }
    if case.pre_transforms.len() > MAX_SUBSTITUTIONS {
        return Err(format!("pre-transform chain length {} exceeds {MAX_SUBSTITUTIONS}-substitution bound", case.pre_transforms.len()));
    }

    let paths = generate_path_lattice(MAX_WORD_LEN)?;

    if case.domain == ValueDomain::DollarFree {
        let (_, subs) =
            apply_string_replace(&case.host, &case.token, "\"/a/\"", case.global, true, Some(MAX_SUBSTITUTIONS), MAX_OUTPUT_BYTES)?;
        return Ok(ReplaceTemplateProof {
            total_paths: paths.len(),
            corrupted_paths: 0,
            dollar_pair_failures: 0,
            match_directive_failures: 0,
            remaining_directive_failures: 0,
            substitutions_per_path: subs,
            shortest_witness: None,
        });
    }

    let is_callback = case.kind == ReplacementKind::SafeCallback;
    let mut proof = ReplaceTemplateProof {
        total_paths: paths.len(),
        corrupted_paths: 0,
        dollar_pair_failures: 0,
        match_directive_failures: 0,
        remaining_directive_failures: 0,
        substitutions_per_path: 0,
        shortest_witness: None,
    };

    for path in &paths {
        let json_value =
            if case.serialized { serde_json::to_string(path).map_err(|e| format!("JSON serialization error: {e}"))? } else { path.clone() };
        let (expected_output, subs) =
            apply_string_replace(&case.host, &case.token, &json_value, case.global, true, Some(MAX_SUBSTITUTIONS), MAX_OUTPUT_BYTES)?;
        proof.substitutions_per_path = subs;

        let template_arg = apply_pre_transforms(&json_value, &case.pre_transforms, MAX_OUTPUT_BYTES)?;
        let (actual_output, _) = apply_string_replace(
            &case.host,
            &case.token,
            &template_arg,
            case.global,
            is_callback,
            Some(MAX_SUBSTITUTIONS),
            MAX_OUTPUT_BYTES,
        )?;

        if actual_output != expected_output {
            proof.corrupted_paths += 1;
            let bucket = classify_failure_bucket(path);
            match bucket {
                "dollar-pair" => proof.dollar_pair_failures += 1,
                "match-directive" => proof.match_directive_failures += 1,
                _ => proof.remaining_directive_failures += 1,
            }
            if proof.shortest_witness.is_none() {
                proof.shortest_witness =
                    Some(ReplaceWitness { input_path: path.clone(), json_value, template_arg, actual_output, expected_output, bucket });
            }
        }
    }

    Ok(proof)
}

// ---------------------------------------------------------------------------
// Formatting & StudyCase Builder
// ---------------------------------------------------------------------------

fn format_usize(n: usize) -> String {
    let s = n.to_string();
    let mut out = String::with_capacity(s.len() + s.len() / 3);
    for (i, ch) in s.chars().rev().enumerate() {
        if i > 0 && i % 3 == 0 {
            out.push(',');
        }
        out.push(ch);
    }
    out.chars().rev().collect()
}

fn collect_sites(case: &ReplaceTemplateCaseIr) -> Vec<StudySite> {
    let mut raw = Vec::new();
    raw.push(case.replace_site.clone());
    if let Some(ref s) = case.consumer_site {
        raw.push(s.clone());
    }
    if let Some(ref s) = case.serialize_site {
        raw.push(s.clone());
    }
    let mut seen = BTreeMap::<(String, u32, u32), ()>::new();
    let mut out = Vec::new();
    for site in raw {
        if seen.insert((site.path.clone(), site.line, site.column), ()).is_none() {
            out.push(site);
        }
    }
    out
}

fn collect_digests(case: &ReplaceTemplateCaseIr) -> Vec<(String, String)> {
    let mut map = BTreeMap::new();
    map.insert(case.path.clone(), case.source_digest.clone());
    if let Some((ref p, ref d)) = case.consumer_digest {
        map.insert(p.clone(), d.clone());
    }
    if let Some((ref p, ref d)) = case.serialize_digest {
        map.insert(p.clone(), d.clone());
    }
    map.into_iter().collect()
}

type Contract = (String, String, bool, bool, ReplacementKind, Vec<PreTransform>, ValueDomain);
type Cache = BTreeMap<Contract, Result<ReplaceTemplateProof, String>>;

fn cached(cache: &mut Cache, case: &ReplaceTemplateCaseIr) -> Result<ReplaceTemplateProof, String> {
    if !case.unknown_reasons.is_empty() {
        return prove_case(case);
    }
    let key = (case.host.clone(), case.token.clone(), case.global, case.serialized, case.kind, case.pre_transforms.clone(), case.domain);
    cache.entry(key).or_insert_with(|| prove_case(case)).clone()
}

fn build_case(cache: &mut Cache, case: &ReplaceTemplateCaseIr, base_case: Option<&ReplaceTemplateCaseIr>, id: String) -> StudyCase {
    let sites = collect_sites(case);
    let source_digests = collect_digests(case);
    let scope = format!(
        "Exact ECMA-262 GetSubstitution over {} paths (`/` + nonempty words len 1..={MAX_WORD_LEN} over {{$, &, ', a, 1}}), <= {MAX_SUBSTITUTIONS} substitutions, <= 64 KiB output",
        format_usize(TOTAL_LATTICE_PATHS),
    );
    let assumptions = vec![
        "Standard ECMAScript String.prototype.replace/replaceAll GetSubstitution semantics without custom Symbol.replace overrides"
            .to_string(),
        "A string is meant to replace a literal token verbatim. For dynamic hosts the example uses the token itself.".to_string(),
        "WHATWG URL pathname / encodeURI normalization preserves `$`, `&`, and `'` characters".to_string(),
    ];

    match cached(cache, case) {
        Err(reason) => StudyCase {
            study: "replace-template".to_string(),
            id,
            title: format!("{} ({})", case.token, case.path),
            headline: format!("String.replace substitution for `{}` is outside proved scope: {reason}", case.token),
            status: StudyStatus::Unknown,
            scope,
            assumptions,
            source_digests,
            sites,
            summary_metrics: vec![
                ("status".to_string(), "unknown".to_string()),
                ("replacement_kind".to_string(), case.kind.label().to_string()),
            ],
            input: String::new(),
            observations: vec![format!("Soundness blocker: {reason}")],
            alternatives: Vec::new(),
            interactive: Some(serde_json::json!({
                "status": "unknown",
                "reason": reason,
                "token": case.token,
                "replacement_kind": case.kind.label(),
            })),
            coverage: "stopped at Unknown (soundness blocker)".to_string(),
            unknown_reason: Some(reason),
        },
        Ok(proof) => {
            let mut observations = vec![format!(
                "Evaluated {} paths against host `{}`: {} corrupted ({} dollar-pair `$$`, {} match-directive `$&`, {} remaining `$'`/`` $` ``).",
                format_usize(proof.total_paths),
                case.host,
                format_usize(proof.corrupted_paths),
                format_usize(proof.dollar_pair_failures),
                format_usize(proof.match_directive_failures),
                format_usize(proof.remaining_directive_failures),
            )];

            let diff_json = if let Some(base) = base_case {
                match cached(cache, base) {
                    Ok(base_proof) => {
                        observations.push(format!(
                            "Base-to-head diff: {} -> {} corrupted paths (out of {}).",
                            format_usize(base_proof.corrupted_paths),
                            format_usize(proof.corrupted_paths),
                            format_usize(proof.total_paths),
                        ));
                        Some(serde_json::json!({
                            "base_corrupted": base_proof.corrupted_paths,
                            "head_corrupted": proof.corrupted_paths,
                            "total_paths": proof.total_paths,
                        }))
                    }
                    Err(err) => {
                        observations.push(format!("Base-to-head diff: base was Unknown ({err}); head is now within proved scope."));
                        Some(serde_json::json!({ "base_unknown": err, "head_corrupted": proof.corrupted_paths }))
                    }
                }
            } else {
                None
            };

            let summary_metrics = vec![
                ("total_paths".to_string(), proof.total_paths.to_string()),
                ("corrupted_paths".to_string(), proof.corrupted_paths.to_string()),
                ("dollar_pair_failures".to_string(), proof.dollar_pair_failures.to_string()),
                ("match_directive_failures".to_string(), proof.match_directive_failures.to_string()),
                ("remaining_directive_failures".to_string(), proof.remaining_directive_failures.to_string()),
                ("replacement_kind".to_string(), case.kind.label().to_string()),
            ];

            if let Some(ref w) = proof.shortest_witness {
                let headline = match case.kind {
                    ReplacementKind::EagerFactoryCall => format!(
                        "`{}` replacement eagerly invokes a replacer factory as a string, corrupting {} / {} paths via ECMAScript GetSubstitution",
                        case.token,
                        format_usize(proof.corrupted_paths),
                        format_usize(proof.total_paths),
                    ),
                    ReplacementKind::TransformedString => format!(
                        "`{}` replacement uses incomplete `$` escaping, leaving {} / {} paths corrupted via ECMAScript GetSubstitution",
                        case.token,
                        format_usize(proof.corrupted_paths),
                        format_usize(proof.total_paths),
                    ),
                    _ => format!(
                        "`{}` passes a string to String.prototype.replace, corrupting {} / {} paths via `$` directives",
                        case.token,
                        format_usize(proof.corrupted_paths),
                        format_usize(proof.total_paths),
                    ),
                };

                let input = format!("{} => {} (expected {})", w.input_path, w.actual_output, w.expected_output);

                let alternatives = vec![
                    StudyAlternative {
                        id: "current".to_string(),
                        label: format!("Current ({})", case.kind.label()),
                        summary: format!(
                            "{} / {} corrupted paths ({} `$$`, {} `$&`, {} remaining)",
                            format_usize(proof.corrupted_paths),
                            format_usize(proof.total_paths),
                            format_usize(proof.dollar_pair_failures),
                            format_usize(proof.match_directive_failures),
                            format_usize(proof.remaining_directive_failures),
                        ),
                        outcome: vec![input.clone()],
                        code: None,
                        highlight: None,
                        breaks: true,
                    },
                    StudyAlternative {
                        id: "callback".to_string(),
                        label: "Pass a replacer callback `() => serialized`".to_string(),
                        summary: format!(
                            "0 / {} corrupted paths: callback return values bypass GetSubstitution",
                            format_usize(proof.total_paths)
                        ),
                        outcome: vec![format!("{} => {} (exact literal splice)", w.input_path, w.expected_output)],
                        code: None,
                        highlight: None,
                        breaks: false,
                    },
                    StudyAlternative {
                        id: "escape-dollar".to_string(),
                        label: "Escape every `$` with `.replace(/\\$/g, '$$$$')`".to_string(),
                        summary: format!(
                            "0 / {} corrupted paths: doubles every `$` before GetSubstitution",
                            format_usize(proof.total_paths)
                        ),
                        outcome: vec![format!("{} => {} (exact literal splice)", w.input_path, w.expected_output)],
                        code: None,
                        highlight: None,
                        breaks: false,
                    },
                ];

                let interactive = serde_json::json!({
                    "status": "witness",
                    "token": case.token,
                    "host": case.host,
                    "replacement_kind": case.kind.label(),
                    "total_paths": proof.total_paths,
                    "corrupted_paths": proof.corrupted_paths,
                    "dollar_pair_failures": proof.dollar_pair_failures,
                    "match_directive_failures": proof.match_directive_failures,
                    "remaining_directive_failures": proof.remaining_directive_failures,
                    "witness": {
                        "input_path": w.input_path,
                        "json_value": w.json_value,
                        "template_arg": w.template_arg,
                        "actual_output": w.actual_output,
                        "expected_output": w.expected_output,
                        "bucket": w.bucket,
                    },
                    "diff": diff_json,
                });

                StudyCase {
                    study: "replace-template".to_string(),
                    id,
                    title: format!("{} ({})", case.token, case.path),
                    headline,
                    status: StudyStatus::Witness,
                    scope,
                    assumptions,
                    source_digests,
                    sites,
                    summary_metrics,
                    input,
                    observations,
                    alternatives,
                    interactive: Some(interactive),
                    coverage: format!(
                        "{} / {} paths corrupted ({} `$$` + {} `$&` + {} remaining)",
                        format_usize(proof.corrupted_paths),
                        format_usize(proof.total_paths),
                        format_usize(proof.dollar_pair_failures),
                        format_usize(proof.match_directive_failures),
                        format_usize(proof.remaining_directive_failures),
                    ),
                    unknown_reason: None,
                }
            } else {
                let interactive = serde_json::json!({
                    "status": "exhaustive_within_scope",
                    "token": case.token,
                    "host": case.host,
                    "replacement_kind": case.kind.label(),
                    "total_paths": proof.total_paths,
                    "corrupted_paths": 0usize,
                    "dollar_pair_failures": 0usize,
                    "match_directive_failures": 0usize,
                    "remaining_directive_failures": 0usize,
                    "diff": diff_json,
                });

                StudyCase {
                    study: "replace-template".to_string(),
                    id,
                    title: format!("{} ({})", case.token, case.path),
                    headline: format!(
                        "`{}` preserves literal serialized values across all {} paths without GetSubstitution drift",
                        case.token,
                        format_usize(proof.total_paths),
                    ),
                    status: StudyStatus::ExhaustiveWithinScope,
                    scope,
                    assumptions,
                    source_digests,
                    sites,
                    summary_metrics,
                    input: String::new(),
                    observations,
                    alternatives: Vec::new(),
                    interactive: Some(interactive),
                    coverage: format!("0 / {} paths corrupted", format_usize(proof.total_paths)),
                    unknown_reason: None,
                }
            }
        }
    }
}

/// Runs the exact ECMAScript `GetSubstitution` replacement-template prover over `program`
/// (with optional `before` program for `--diff` comparison).
pub fn run(program: &Program, before: Option<&Program>) -> Vec<StudyCase> {
    let mut cache = Cache::new();
    let base_cases = before.map(word_flow::replacements).unwrap_or_default();
    let mut base_by_path_tok: BTreeMap<(String, String), &ReplaceTemplateCaseIr> = BTreeMap::new();
    let mut base_by_tok: BTreeMap<String, &ReplaceTemplateCaseIr> = BTreeMap::new();
    for b in &base_cases {
        base_by_path_tok.entry((b.path.clone(), b.token.clone())).or_insert(b);
        base_by_tok.entry(b.token.clone()).or_insert(b);
    }

    let mut id_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut cases = Vec::new();
    for case in &word_flow::replacements(program) {
        let base_id = format!("replace-template:{}:{}", case.path, case.token);
        let count = id_counts.entry(base_id.clone()).or_insert(0);
        *count += 1;
        let id = if *count == 1 { base_id } else { format!("{base_id}:L{}", case.replace_site.line) };
        let base_match = base_by_path_tok.get(&(case.path.clone(), case.token.clone())).or_else(|| base_by_tok.get(&case.token)).copied();
        cases.push(build_case(&mut cache, case, base_match, id));
    }
    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    cases
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_site(label: &str) -> StudySite {
        StudySite {
            path: "src/node/plugins/clientInjections.ts".to_string(),
            line: 55,
            column: 10,
            label: label.to_string(),
            excerpt: label.to_string(),
        }
    }

    fn mk_case(kind: ReplacementKind, pre_transforms: Vec<PreTransform>) -> ReplaceTemplateCaseIr {
        ReplaceTemplateCaseIr {
            path: "src/node/plugins/clientInjections.ts".to_string(),
            source_digest: "fnv1a:0000000000000000".to_string(),
            consumer_digest: None,
            serialize_digest: None,
            serialized: true,
            token: "__BASE__".to_string(),
            host: "__BASE__ || '/'".to_string(),
            global: true,
            kind,
            pre_transforms,
            domain: ValueDomain::PathString,
            replace_site: mk_site("replace"),
            consumer_site: Some(mk_site("consumer")),
            serialize_site: Some(mk_site("stringify")),
            unknown_reasons: Vec::new(),
        }
    }

    #[test]
    fn get_substitution_matches_ecma_262_directives() {
        let host = "pre-MATCH-post";
        let pos = 4;
        assert_eq!(get_substitution("MATCH", host, pos, &[], None, "$$", 1024).unwrap(), "$");
        assert_eq!(get_substitution("MATCH", host, pos, &[], None, "$&", 1024).unwrap(), "MATCH");
        assert_eq!(get_substitution("MATCH", host, pos, &[], None, "$`", 1024).unwrap(), "pre-");
        assert_eq!(get_substitution("MATCH", host, pos, &[], None, "$'", 1024).unwrap(), "-post");
        // With 0 captures, `$1` and `$<foo>` remain literal.
        assert_eq!(get_substitution("MATCH", host, pos, &[], None, "$1-$<foo>", 1024).unwrap(), "$1-$<foo>");
        // With captures, `$1` / `$2` substitute and out-of-range `$3` remains literal.
        let caps = [Some("A"), Some("B")];
        assert_eq!(get_substitution("MATCH", host, pos, &caps, None, "[$1:$2:$3]", 1024).unwrap(), "[A:B:$3]");
        // With named captures, `$<name>` substitutes.
        let mut named = BTreeMap::new();
        named.insert("tag".to_string(), Some("ok".to_string()));
        assert_eq!(get_substitution("MATCH", host, pos, &[], Some(&named), "<$<tag>>", 1024).unwrap(), "<ok>");
    }

    #[test]
    fn exact_vite_counts_for_parent_fix_eager_and_partial_escape() {
        // Parent raw string: 1,404 / 3,906 = 496 ($$) + 468 ($&) + 440 (remaining), first /$$/ -> /$/
        let parent = mk_case(ReplacementKind::RawString, vec![]);
        let p = prove_case(&parent).unwrap();
        assert_eq!(p.total_paths, 3_906);
        assert_eq!(p.corrupted_paths, 1_404);
        assert_eq!(p.dollar_pair_failures, 496);
        assert_eq!(p.match_directive_failures, 468);
        assert_eq!(p.remaining_directive_failures, 440);
        let w = p.shortest_witness.as_ref().unwrap();
        assert_eq!(w.input_path, "/$$/");
        assert_eq!(w.actual_output, "\"/$/\" || '/'");
        assert_eq!(w.expected_output, "\"/$$/\" || '/'");

        // Safe callback: 0 / 3,906
        let fixed = mk_case(ReplacementKind::SafeCallback, vec![]);
        let f = prove_case(&fixed).unwrap();
        assert_eq!(f.total_paths, 3_906);
        assert_eq!(f.corrupted_paths, 0);
        assert!(f.shortest_witness.is_none());

        // Eager factory call: reproduces all 1,404 / 3,906
        let eager = mk_case(ReplacementKind::EagerFactoryCall, vec![]);
        let e = prove_case(&eager).unwrap();
        assert_eq!(e.corrupted_paths, 1_404);
        assert_eq!(e.shortest_witness.as_ref().unwrap().input_path, "/$$/");

        // Naive non-overlapping $$ doubling via split/join: 964 / 3,906, first /$&/
        let partial = mk_case(
            ReplacementKind::TransformedString,
            vec![PreTransform::SplitJoin { needle: "$$".to_string(), replacement: "$$$$".to_string() }],
        );
        let pt = prove_case(&partial).unwrap();
        assert_eq!(pt.total_paths, 3_906);
        assert_eq!(pt.corrupted_paths, 964);
        let pw = pt.shortest_witness.as_ref().unwrap();
        assert_eq!(pw.input_path, "/$&/");
        assert_eq!(pw.actual_output, "\"/__BASE__/\" || '/'");
        assert_eq!(pw.expected_output, "\"/$&/\" || '/'");

        // Full dollar escaping `.replace(/\$/g, '$$$$')`: 0 / 3,906
        let full = mk_case(
            ReplacementKind::TransformedString,
            vec![PreTransform::Replace {
                needle: "$".to_string(),
                replacement: "$$$$".to_string(),
                global: true,
                replacement_is_callback: false,
            }],
        );
        let fl = prove_case(&full).unwrap();
        assert_eq!(fl.corrupted_paths, 0);
        assert!(fl.shortest_witness.is_none());
    }

    #[test]
    fn oversized_suffix_expansion_stops_at_unknown() {
        let mut big = mk_case(ReplacementKind::RawString, vec![]);
        big.host = format!("__BASE__ || '{}'", "x".repeat(40_000));
        let res = prove_case(&big);
        assert!(res.is_err(), "expected 64 KiB bound error: {res:?}");
    }
}
