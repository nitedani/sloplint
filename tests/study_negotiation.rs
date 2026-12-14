//! End-to-end integration tests for `--study negotiation` (RFC 9110 §12.5.1 HTTP
//! Content-Negotiation Specificity & Quality Prover).

mod support;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;
use std::process::Command;
use support::{code, commit, repo, slopzero, write};
use tempfile::TempDir;

const PARSER_RETAINS_ZERO: &str = r#"
export interface Accept {
  type: string
  params: Record<string, string>
  q: number
}

export const parseAccept = (acceptHeader: string): Accept[] => {
  const accepts = acceptHeader.split(',')
  return accepts
    .map((accept) => {
      const [type, ...params] = accept.trim().split(';')
      const q = params.find((param) => param.trim().startsWith('q='))
      return {
        type: type.trim(),
        params: params.reduce((acc, param) => {
          const [key, value] = param.split('=')
          if (key && value) {
            acc[key.trim()] = value.trim()
          }
          return acc
        }, {} as Record<string, string>),
        q: q ? Number(q.split('=')[1]) : 1,
      }
    })
    .sort((a, b) => b.q - a.q)
}
"#;

const PARSER_DROPS_ZERO: &str = r#"
export interface Accept {
  type: string
  params: Record<string, string>
  q: number
}

export const parseAccept = (acceptHeader: string): Accept[] => {
  return acceptHeader
    .split(',')
    .map((accept) => {
      const [type, ...params] = accept.trim().split(';')
      const q = params.find((param) => param.trim().startsWith('q='))
      return {
        type: type.trim(),
        params: {},
        q: q ? Number(q.split('=')[1]) : 1,
      }
    })
    .filter((entry) => entry.q > 0)
    .sort((a, b) => b.q - a.q)
}
"#;

const HONO_BROKEN_SELECTOR: &str = r#"
import { parseAccept } from '../../utils/accept'
import type { Accept } from '../../utils/accept'

export interface AcceptsConfig {
  header: string
  supports: string[]
  default: string
  match?: (accepts: Accept[], config: AcceptsConfig) => string
}

const getSpecificity = (type: string): number => {
  if (type === '*/*') {
    return 1
  }
  if (type.endsWith('/*')) {
    return 2
  }
  return 3
}

const isMediaTypeMatch = (acceptType: string, support: string): boolean => {
  if (acceptType === '*/*') {
    return false
  }
  if (acceptType.toLowerCase() === support.toLowerCase()) {
    return true
  }
  if (acceptType.endsWith('/*')) {
    return acceptType.split('/')[0].toLowerCase() === support.split('/')[0].toLowerCase()
  }
  return false
}

export const defaultMatch = (accepts: Accept[], config: AcceptsConfig): string => {
  const ranked = accepts
    .filter((accept) => accept.q > 0)
    .sort((a, b) => {
      if (a.q !== b.q) {
        return b.q - a.q
      }
      return getSpecificity(b.type) - getSpecificity(a.type)
    })
  for (const accept of ranked) {
    const match = config.supports.find((support) => isMediaTypeMatch(accept.type, support))
    if (match) {
      return match
    }
  }
  return config.default
}

export const accepts = (headerValue: string | undefined, options: AcceptsConfig): string => {
  if (!headerValue) {
    return options.default
  }
  const parsed = parseAccept(headerValue)
  const match = options.match || defaultMatch
  return match(parsed, options)
}
"#;

const HONO_FIXED_SELECTOR: &str = r#"
import { parseAccept } from '../../utils/accept'
import type { Accept } from '../../utils/accept'

export interface AcceptsConfig {
  header: string
  supports: string[]
  default: string
  match?: (accepts: Accept[], config: AcceptsConfig) => string
}

const getSpecificity = (type: string): number => {
  if (type === '*/*') {
    return 1
  }
  if (type.endsWith('/*')) {
    return 2
  }
  return 3
}

const isMediaTypeMatch = (acceptType: string, support: string): boolean => {
  if (acceptType === '*/*') {
    return false
  }
  if (acceptType.toLowerCase() === support.toLowerCase()) {
    return true
  }
  if (acceptType.endsWith('/*')) {
    return acceptType.split('/')[0].toLowerCase() === support.split('/')[0].toLowerCase()
  }
  return false
}

export const defaultMatch = (accepts: Accept[], config: AcceptsConfig): string => {
  const exactTypes = new Set(
    accepts
      .filter((accept) => getSpecificity(accept.type) === 3)
      .map((accept) => accept.type.toLowerCase())
  )
  const ranked = accepts
    .filter((accept) => accept.q > 0)
    .sort((a, b) => {
      if (a.q !== b.q) {
        return b.q - a.q
      }
      return getSpecificity(b.type) - getSpecificity(a.type)
    })
  for (const accept of ranked) {
    const match = config.supports.find(
      (support) =>
        isMediaTypeMatch(accept.type, support) &&
        (getSpecificity(accept.type) !== 2 || !exactTypes.has(support.toLowerCase()))
    )
    if (match) {
      return match
    }
  }
  return config.default
}

export const accepts = (headerValue: string | undefined, options: AcceptsConfig): string => {
  if (!headerValue) {
    return options.default
  }
  const parsed = parseAccept(headerValue)
  const match = options.match || defaultMatch
  return match(parsed, options)
}
"#;

const RENAMED_PARSER: &str = r#"
export interface MediaEntry {
  token: string
  weight: number
}

export function decodeHeader(raw: string): MediaEntry[] {
  return raw.split(',').map((part) => {
    const pieces = part.trim().split(';')
    const token = pieces[0].trim()
    const qPart = pieces.find((item) => item.trim().startsWith('q='))
    return {
      token,
      weight: qPart ? parseFloat(qPart.split('=')[1]) : 1,
    }
  })
}
"#;

const RENAMED_BROKEN_PICKER: &str = r#"
import { decodeHeader } from './codec'
import type { MediaEntry } from './codec'

function rankLevel(token: string): number {
  if (token === '*/*') return 3
  if (token.endsWith('/*')) return 2
  return 1
}

function tokenCovers(candidate: string, range: string): boolean {
  if (range === '*/*') return false
  if (range.toLowerCase() === candidate.toLowerCase()) return true
  if (range.endsWith('/*')) {
    return range.split('/')[0].toLowerCase() === candidate.split('/')[0].toLowerCase()
  }
  return false
}

export function chooseMedia(entries: MediaEntry[], available: string[], fallback: string): string {
  const ordered = entries
    .filter((e) => e.weight > 0)
    .sort((x, y) => y.weight - x.weight || rankLevel(x.token) - rankLevel(y.token))
  for (const entry of ordered) {
    const picked = available.find((cand) => tokenCovers(cand, entry.token))
    if (picked) return picked
  }
  return fallback
}

export function negotiate(raw: string, available: string[], fallback: string): string {
  return chooseMedia(decodeHeader(raw), available, fallback)
}
"#;

const RENAMED_FIXED_PICKER: &str = r#"
import { decodeHeader } from './codec'
import type { MediaEntry } from './codec'

function rankLevel(token: string): number {
  if (token === '*/*') return 3
  if (token.endsWith('/*')) return 2
  return 1
}

function tokenCovers(candidate: string, range: string): boolean {
  if (range === '*/*') return false
  if (range.toLowerCase() === candidate.toLowerCase()) return true
  if (range.endsWith('/*')) {
    return range.split('/')[0].toLowerCase() === candidate.split('/')[0].toLowerCase()
  }
  return false
}

export function chooseMedia(entries: MediaEntry[], available: string[], fallback: string): string {
  const explicitSet = new Set(
    entries.filter((e) => rankLevel(e.token) === 1).map((e) => e.token.toLowerCase())
  )
  const ordered = entries
    .filter((e) => e.weight > 0)
    .sort((x, y) => y.weight - x.weight || rankLevel(x.token) - rankLevel(y.token))
  for (const entry of ordered) {
    const picked = available.find(
      (cand) => tokenCovers(cand, entry.token) && (rankLevel(entry.token) !== 2 || !explicitSet.has(cand.toLowerCase()))
    )
    if (picked) return picked
  }
  return fallback
}

export function negotiate(raw: string, available: string[], fallback: string): string {
  return chooseMedia(decodeHeader(raw), available, fallback)
}
"#;

const PARTIAL_FIX_REJECTED_ONLY: &str = r#"
interface Range { type: string; q: number }

const specificity = (t: string): number => (t === '*/*' ? 1 : t.endsWith('/*') ? 2 : 3)
const covers = (r: string, o: string): boolean =>
  r === '*/*'
    ? false
    : r.toLowerCase() === o.toLowerCase() || (r.endsWith('/*') && r.split('/')[0].toLowerCase() === o.split('/')[0].toLowerCase())

export function pickPartialRejectedOnly(ranges: Range[], offers: string[], fallback: string): string {
  const rejected = new Set(ranges.filter((r) => specificity(r.type) === 3 && r.q === 0).map((r) => r.type.toLowerCase()))
  const ranked = ranges
    .filter((r) => r.q > 0)
    .sort((a, b) => (a.q !== b.q ? b.q - a.q : specificity(b.type) - specificity(a.type)))
  for (const r of ranked) {
    const found = offers.find((o) => covers(r.type, o) && (specificity(r.type) !== 2 || !rejected.has(o.toLowerCase())))
    if (found) return found
  }
  return fallback
}
"#;

const PARTIAL_FIX_AFTER_FILTER: &str = r#"
interface Range { type: string; q: number }

const specificity = (t: string): number => (t === '*/*' ? 1 : t.endsWith('/*') ? 2 : 3)
const covers = (r: string, o: string): boolean =>
  r === '*/*'
    ? false
    : r.toLowerCase() === o.toLowerCase() || (r.endsWith('/*') && r.split('/')[0].toLowerCase() === o.split('/')[0].toLowerCase())

export function pickAfterFilter(ranges: Range[], offers: string[], fallback: string): string {
  const ranked = ranges
    .filter((r) => r.q > 0)
    .sort((a, b) => (a.q !== b.q ? b.q - a.q : specificity(b.type) - specificity(a.type)))
  const exact = new Set(ranked.filter((r) => specificity(r.type) === 3).map((r) => r.type.toLowerCase()))
  for (const r of ranked) {
    const found = offers.find((o) => covers(r.type, o) && (specificity(r.type) !== 2 || !exact.has(o.toLowerCase())))
    if (found) return found
  }
  return fallback
}
"#;

const CASE_SENSITIVE_GUARD: &str = r#"
interface Range { type: string; q: number }

const specificity = (t: string): number => (t === '*/*' ? 1 : t.endsWith('/*') ? 2 : 3)
const covers = (r: string, o: string): boolean =>
  r === '*/*'
    ? false
    : r.toLowerCase() === o.toLowerCase() || (r.endsWith('/*') && r.split('/')[0].toLowerCase() === o.split('/')[0].toLowerCase())

export function pickCaseSensitiveGuard(ranges: Range[], offers: string[], fallback: string): string {
  const exact = new Set(ranges.filter((r) => specificity(r.type) === 3).map((r) => r.type))
  const ranked = ranges
    .filter((r) => r.q > 0)
    .sort((a, b) => (a.q !== b.q ? b.q - a.q : specificity(b.type) - specificity(a.type)))
  for (const r of ranked) {
    const found = offers.find((o) => covers(r.type, o) && (specificity(r.type) !== 2 || !exact.has(o)))
    if (found) return found
  }
  return fallback
}
"#;

const OFFER_FIRST_CLEAN: &str = r#"
interface Range { type: string; q: number }

const specificity = (t: string): number => (t === '*/*' ? 1 : t.endsWith('/*') ? 2 : 3)
const covers = (r: string, o: string): boolean =>
  r === '*/*'
    ? false
    : r.toLowerCase() === o.toLowerCase() || (r.endsWith('/*') && r.split('/')[0].toLowerCase() === o.split('/')[0].toLowerCase())

export function pickOfferFirst(ranges: Range[], offers: string[], fallback: string): string {
  let bestOffer: string | undefined
  let bestQ = 0
  for (const offer of offers) {
    let bestSpec = 0
    let effQ = 0
    for (const r of ranges) {
      if (covers(r.type, offer)) {
        const sp = specificity(r.type)
        if (sp > bestSpec) {
          bestSpec = sp
          effQ = r.q
        }
      }
    }
    if (effQ > bestQ) {
      bestQ = effQ
      bestOffer = offer
    }
  }
  return bestOffer ?? fallback
}
"#;

const NON_WILDCARD_CONTROL: &str = r#"
export function matchExactMime(header: string, offers: string[]): string | undefined {
  const items = header.split(',').map((s) => s.trim().toLowerCase())
  return offers.find((o) => items.includes(o.toLowerCase()))
}
"#;

fn metric(case: &Value, key: &str) -> String {
    case["summary_metrics"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row[0].as_str() == Some(key))
        .unwrap_or_else(|| panic!("missing metric {key} in {case}"))[1]
        .as_str()
        .unwrap()
        .to_string()
}

fn strip_timings(mut value: Value) -> Value {
    value["analysis_ms"] = serde_json::json!(0);
    value["study_ms"] = serde_json::json!(0);
    value
}

fn extract_script<'a>(html: &'a str, tag_open: &str) -> &'a str {
    html.split_once(tag_open).unwrap_or_else(|| panic!("missing {tag_open}")).1.split_once("</script>").unwrap().0
}

fn decode_gzip_base64_json(encoded: &str) -> Value {
    let gz = STANDARD.decode(encoded).expect("valid base64");
    serde_json::from_reader(GzDecoder::new(gz.as_slice())).expect("valid gzipped JSON")
}

#[test]
fn hono_two_file_parent_proves_480_suboptimal_and_fix_proves_zero_with_sibling_selection() {
    // Broken parent (b3f12720 shape)
    let td_broken = TempDir::new().unwrap();
    write(td_broken.path(), "package.json", r#"{"name":"neg-parent","private":true,"type":"module"}"#);
    write(td_broken.path(), "src/utils/accept.ts", PARSER_RETAINS_ZERO);
    write(td_broken.path(), "src/helper/accepts/accepts.ts", HONO_BROKEN_SELECTOR);

    let out = slopzero(td_broken.path(), &["--study", "negotiation", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["study"], "negotiation");
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "report: {report}");

    let c = &cases[0];
    assert_eq!(c["study"], "negotiation");
    assert_eq!(c["status"], "witness");
    assert_eq!(c["headline"], "The wildcard picks HTML after the client gave HTML a quality of zero.");
    assert!(c["interactive"].is_null());
    assert_eq!(metric(c, "Matrix"), "480/4800 suboptimal");
    assert_eq!(metric(c, "Rejected q=0 wins"), "216");
    assert_eq!(metric(c, "Inferior positive wins"), "264");
    assert_eq!(metric(c, "No-wildcard controls"), "320/320 optimal");
    assert_eq!(metric(c, "Overlapping clean (w <= h)"), "2880/2880 optimal");
    let input = c["input"].as_str().unwrap();
    assert!(input.contains("Accept: text/html;q=0, text/*;q=1, application/json;q=0.5"), "{input}");
    assert!(input.contains("picked text/html (effective q=0) instead of application/json (effective q=0.5)"), "{input}");
    let digests = c["source_digests"].as_array().unwrap();
    assert_eq!(digests.len(), 2, "expected both selector and linked parser digests: {digests:?}");

    // Fixed head (98b35afc shape)
    let td_fixed = TempDir::new().unwrap();
    write(td_fixed.path(), "package.json", r#"{"name":"neg-fix","private":true,"type":"module"}"#);
    write(td_fixed.path(), "src/utils/accept.ts", PARSER_RETAINS_ZERO);
    write(td_fixed.path(), "src/helper/accepts/accepts.ts", HONO_FIXED_SELECTOR);

    let out_fix = slopzero(td_fixed.path(), &["--study", "negotiation", "--format", "json"]);
    assert_eq!(code(&out_fix), 0, "stderr: {}", String::from_utf8_lossy(&out_fix.stderr));
    let rep_fix: Value = serde_json::from_slice(&out_fix.stdout).unwrap();
    let cf = &rep_fix["cases"][0];
    assert_eq!(cf["status"], "exhaustive_within_scope");
    assert!(cf["interactive"].is_null());
    assert_eq!(metric(cf, "Matrix"), "0/4800 suboptimal");
    assert_eq!(metric(cf, "Rejected q=0 wins"), "0");
    assert_eq!(metric(cf, "Inferior positive wins"), "0");
    assert_eq!(metric(cf, "No-wildcard controls"), "320/320 optimal");
    assert_eq!(metric(cf, "Overlapping clean (w <= h)"), "2880/2880 optimal");
    assert_eq!(metric(cf, "Sibling wildcard"), "Text/Plain (q=1)");
}

#[test]
fn renamed_files_and_identifiers_prove_exact_same_counts_without_hardcoding() {
    let td_broken = TempDir::new().unwrap();
    write(td_broken.path(), "package.json", r#"{"name":"renamed-broken","private":true,"type":"module"}"#);
    write(td_broken.path(), "src/http/codec.ts", RENAMED_PARSER);
    write(td_broken.path(), "src/http/picker.ts", RENAMED_BROKEN_PICKER);

    let out = slopzero(td_broken.path(), &["--study", "negotiation", "--format", "json"]);
    assert_eq!(code(&out), 0);
    let rep: Value = serde_json::from_slice(&out.stdout).unwrap();
    let c = &rep["cases"][0];
    assert_eq!(c["status"], "witness");
    assert_eq!(metric(c, "Matrix"), "480/4800 suboptimal");
    assert_eq!(metric(c, "Rejected q=0 wins"), "216");
    assert_eq!(metric(c, "Inferior positive wins"), "264");

    let td_fixed = TempDir::new().unwrap();
    write(td_fixed.path(), "package.json", r#"{"name":"renamed-fixed","private":true,"type":"module"}"#);
    write(td_fixed.path(), "src/http/codec.ts", RENAMED_PARSER);
    write(td_fixed.path(), "src/http/picker.ts", RENAMED_FIXED_PICKER);

    let out_f = slopzero(td_fixed.path(), &["--study", "negotiation", "--format", "json"]);
    assert_eq!(code(&out_f), 0);
    let rep_f: Value = serde_json::from_slice(&out_f.stdout).unwrap();
    let cf = &rep_f["cases"][0];
    assert_eq!(cf["status"], "exhaustive_within_scope");
    assert_eq!(metric(cf, "Matrix"), "0/4800 suboptimal");
    assert_eq!(metric(cf, "Sibling wildcard"), "Text/Plain (q=1)");
}

#[test]
fn partial_fixes_case_bugs_parser_drops_offer_first_and_non_wildcard_controls() {
    // 1. Partial fix guarding only q === 0 still loses 264 positive inferior cases.
    let td1 = TempDir::new().unwrap();
    write(td1.path(), "package.json", r#"{"name":"partial-q0","private":true,"type":"module"}"#);
    write(td1.path(), "src/neg.ts", PARTIAL_FIX_REJECTED_ONLY);
    let r1: Value = serde_json::from_slice(&slopzero(td1.path(), &["--study", "negotiation", "--format", "json"]).stdout).unwrap();
    assert_eq!(r1["cases"][0]["status"], "witness");
    assert_eq!(metric(&r1["cases"][0], "Rejected q=0 wins"), "0");
    assert_eq!(metric(&r1["cases"][0], "Inferior positive wins"), "264");

    // 2. Guard Set constructed AFTER `.filter(q > 0)` loses 216 q=0 cases.
    let td2 = TempDir::new().unwrap();
    write(td2.path(), "package.json", r#"{"name":"after-filter","private":true,"type":"module"}"#);
    write(td2.path(), "src/neg.ts", PARTIAL_FIX_AFTER_FILTER);
    let r2: Value = serde_json::from_slice(&slopzero(td2.path(), &["--study", "negotiation", "--format", "json"]).stdout).unwrap();
    assert_eq!(r2["cases"][0]["status"], "witness");
    assert_eq!(metric(&r2["cases"][0], "Rejected q=0 wins"), "216");
    assert_eq!(metric(&r2["cases"][0], "Inferior positive wins"), "0");

    // 3. Case-sensitive exact guard loses uppercase half (240 = 108 q=0 + 132 positive).
    let td3 = TempDir::new().unwrap();
    write(td3.path(), "package.json", r#"{"name":"case-guard","private":true,"type":"module"}"#);
    write(td3.path(), "src/neg.ts", CASE_SENSITIVE_GUARD);
    let r3: Value = serde_json::from_slice(&slopzero(td3.path(), &["--study", "negotiation", "--format", "json"]).stdout).unwrap();
    assert_eq!(r3["cases"][0]["status"], "witness");
    assert_eq!(metric(&r3["cases"][0], "Matrix"), "240/4800 suboptimal");
    assert_eq!(metric(&r3["cases"][0], "Rejected q=0 wins"), "108");
    assert_eq!(metric(&r3["cases"][0], "Inferior positive wins"), "132");

    // 4. Cross-file parser drops q === 0 before fixed selector ever sees it.
    let td4 = TempDir::new().unwrap();
    write(td4.path(), "package.json", r#"{"name":"parser-drops","private":true,"type":"module"}"#);
    write(td4.path(), "src/utils/accept.ts", PARSER_DROPS_ZERO);
    write(td4.path(), "src/helper/accepts/accepts.ts", HONO_FIXED_SELECTOR);
    let r4: Value = serde_json::from_slice(&slopzero(td4.path(), &["--study", "negotiation", "--format", "json"]).stdout).unwrap();
    assert_eq!(r4["cases"][0]["status"], "witness");
    assert_eq!(metric(&r4["cases"][0], "Rejected q=0 wins"), "216");
    assert_eq!(metric(&r4["cases"][0], "Inferior positive wins"), "0");

    // 5. Offer-first specificity-before-filter implementation is clean (0/4800).
    let td5 = TempDir::new().unwrap();
    write(td5.path(), "package.json", r#"{"name":"offer-first","private":true,"type":"module"}"#);
    write(td5.path(), "src/neg.ts", OFFER_FIRST_CLEAN);
    let r5: Value = serde_json::from_slice(&slopzero(td5.path(), &["--study", "negotiation", "--format", "json"]).stdout).unwrap();
    assert_eq!(r5["cases"][0]["status"], "exhaustive_within_scope");
    assert_eq!(metric(&r5["cases"][0], "Matrix"), "0/4800 suboptimal");

    // 6. Non-wildcard exact matcher control produces 0 cases.
    let td6 = TempDir::new().unwrap();
    write(td6.path(), "package.json", r#"{"name":"no-wildcard-ctrl","private":true,"type":"module"}"#);
    write(td6.path(), "src/exact.ts", NON_WILDCARD_CONTROL);
    let r6: Value = serde_json::from_slice(&slopzero(td6.path(), &["--study", "negotiation", "--format", "json"]).stdout).unwrap();
    assert_eq!(r6["cases"].as_array().unwrap().len(), 0);
}

#[test]
fn diff_contrast_formats_round_trip_and_thread_count_determinism() {
    let td = repo(&[("src/utils/accept.ts", PARSER_RETAINS_ZERO), ("src/helper/accepts/accepts.ts", HONO_BROKEN_SELECTOR)]);
    write(td.path(), "src/helper/accepts/accepts.ts", HONO_FIXED_SELECTOR);
    commit(td.path(), "remember exact types before filtering q > 0");

    // Broken base -> fixed head: resolved!
    let resolved = slopzero(td.path(), &["--diff", "HEAD~1..HEAD", "--study", "negotiation", "--format", "json"]);
    assert_eq!(code(&resolved), 0, "stderr: {}", String::from_utf8_lossy(&resolved.stderr));
    let j_res: Value = serde_json::from_slice(&resolved.stdout).unwrap();
    let c_res = &j_res["cases"][0];
    assert_eq!(c_res["status"], "exhaustive_within_scope");
    let diff_res = metric(c_res, "Diff");
    assert!(diff_res.starts_with("resolved:") && diff_res.contains("480/4,800") && diff_res.contains("to 0/4,800"), "{diff_res}");

    // Reverse diff (fixed base -> broken head): regression!
    let regressed = slopzero(td.path(), &["--diff", "HEAD..HEAD~1", "--study", "negotiation", "--format", "json"]);
    assert_eq!(code(&regressed), 0, "stderr: {}", String::from_utf8_lossy(&regressed.stderr));
    let j_reg: Value = serde_json::from_slice(&regressed.stdout).unwrap();
    let c_reg = &j_reg["cases"][0];
    assert_eq!(c_reg["status"], "witness");
    let diff_reg = metric(c_reg, "Diff");
    assert!(diff_reg.starts_with("regression:") && diff_reg.contains("0/4,800 to 480/4,800"), "{diff_reg}");

    // Text, JSON, HTML, compact HTML round-trip on broken HEAD~1 (via reverse diff) and fixed HEAD.
    let text_out = slopzero(td.path(), &["--study", "negotiation", "--format", "text"]);
    assert_eq!(code(&text_out), 0);
    let text = String::from_utf8(text_out.stdout).unwrap();
    assert!(text.contains("[negotiation]"), "{text}");
    assert!(text.contains("exhaustive within scope"), "{text}");

    let json_out = slopzero(td.path(), &["--study", "negotiation", "--format", "json"]);
    let j1: Value = serde_json::from_slice(&json_out.stdout).unwrap();

    let html_out = slopzero(td.path(), &["--study", "negotiation", "--format", "html"]);
    assert_eq!(code(&html_out), 0);
    let html = String::from_utf8(html_out.stdout).unwrap();
    assert!(html.contains("expand('Evidence'"), "expected one-sentence / one-disclosure Evidence card in report.js");
    let embedded = extract_script(&html, r#"<script type="application/json" id="slopzero-data">"#);
    assert_eq!(strip_timings(serde_json::from_str(embedded).unwrap()), strip_timings(j1.clone()));

    let compact_out = slopzero(td.path(), &["--study", "negotiation", "--format", "html", "--compact"]);
    assert_eq!(code(&compact_out), 0);
    let compact = String::from_utf8(compact_out.stdout).unwrap();
    let gz = extract_script(&compact, r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#);
    assert_eq!(strip_timings(decode_gzip_base64_json(gz)), strip_timings(j1.clone()));

    // Included in `--study all`.
    let all_out = slopzero(td.path(), &["--study", "all", "--format", "json"]);
    assert_eq!(code(&all_out), 0);
    let all_json: Value = serde_json::from_slice(&all_out.stdout).unwrap();
    assert!(all_json["cases"].as_array().unwrap().iter().any(|c| c["study"] == "negotiation"));

    // 1-thread vs 4-thread determinism.
    let bin = env!("CARGO_BIN_EXE_slopzero");
    let run_threads = |n: &str| -> Value {
        let out = Command::new(bin)
            .env("RAYON_NUM_THREADS", n)
            .args(["--study", "negotiation", "--format", "json"])
            .arg(td.path())
            .output()
            .unwrap();
        assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
        strip_timings(serde_json::from_slice(&out.stdout).unwrap())
    };
    assert_eq!(run_threads("1"), run_threads("4"));
}
