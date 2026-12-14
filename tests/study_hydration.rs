//! End-to-end integration tests for `--study hydration` (SSR Hydration
//! Comment-Nesting & Marker-Depth Prover).

mod support;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;
use std::path::Path;
use std::process::Command;
use support::{code, commit, repo, slopzero, write};
use tempfile::TempDir;

const CONSTANTS_JS: &str = r#"
export const HYDRATION_START = '[';
export const HYDRATION_START_ELSE = '[!';
export const HYDRATION_START_FAILED = '[?';
export const HYDRATION_END = ']';
export const COMMENT_NODE = 8;

export const BLOCK_OPEN = `<!--${HYDRATION_START}-->`;
export const BLOCK_OPEN_ELSE = `<!--${HYDRATION_START_ELSE}-->`;
export const BLOCK_CLOSE = `<!--${HYDRATION_END}-->`;
"#;

const SERVER_RENDERER_JS: &str = r#"
import {
  HYDRATION_START,
  HYDRATION_START_FAILED,
  BLOCK_OPEN,
  BLOCK_OPEN_ELSE,
  BLOCK_CLOSE,
} from '../constants.js';

export class Renderer {
  #out = [];

  static #serialize_failed_boundary(error) {
    const escaped = JSON.stringify(error);
    return `<!--${HYDRATION_START_FAILED}${escaped}-->`;
  }

  block(fn) {
    this.#out.push(BLOCK_OPEN);
    fn(this);
    this.#out.push(BLOCK_CLOSE);
  }

  else_block(fn) {
    this.#out.push(BLOCK_OPEN_ELSE);
    fn(this);
    this.#out.push(BLOCK_CLOSE);
  }

  branch(index, fn) {
    this.#out.push(`<!--${HYDRATION_START}${Number(index)}-->`);
    fn(this);
    this.#out.push(BLOCK_CLOSE);
  }

  boundary(result, failed_snippet) {
    this.#out.push(Renderer.#serialize_failed_boundary(result));
    failed_snippet(this, result);
    this.#out.push(BLOCK_CLOSE);
  }
}
"#;

const CLIENT_HYDRATION_BROKEN_JS: &str = r#"
import {
  HYDRATION_START,
  HYDRATION_START_ELSE,
  HYDRATION_END,
  COMMENT_NODE,
} from '../constants.js';

function get_next_sibling(node) {
  return node.nextSibling;
}

export function skip_nodes(hydrate_node, remove = true) {
  var depth = 0;
  var node = hydrate_node;

  while (true) {
    if (node.nodeType === COMMENT_NODE) {
      var data = node.data;

      if (data === HYDRATION_END) {
        if (depth === 0) return node;
        depth -= 1;
      } else if (
        data === HYDRATION_START ||
        data === HYDRATION_START_ELSE ||
        (data[0] === '[' && !isNaN(Number(data.slice(1))))
      ) {
        depth += 1;
      }
    }

    var next = get_next_sibling(node);
    if (remove) node.remove();
    node = next;
  }
}
"#;

const CLIENT_HYDRATION_EXACT_MUTATION_JS: &str = r#"
import {
  HYDRATION_START,
  HYDRATION_START_ELSE,
  HYDRATION_START_FAILED,
  HYDRATION_END,
  COMMENT_NODE,
} from '../constants.js';

function get_next_sibling(node) {
  return node.nextSibling;
}

export function skip_nodes(hydrate_node, remove = true) {
  var depth = 0;
  var node = hydrate_node;

  while (true) {
    if (node.nodeType === COMMENT_NODE) {
      var data = node.data;

      if (data === HYDRATION_END) {
        if (depth === 0) return node;
        depth -= 1;
      } else if (
        data === HYDRATION_START ||
        data === HYDRATION_START_ELSE ||
        data === HYDRATION_START_FAILED ||
        (data[0] === '[' && !isNaN(Number(data.slice(1))))
      ) {
        depth += 1;
      }
    }

    var next = get_next_sibling(node);
    if (remove) node.remove();
    node = next;
  }
}
"#;

const CLIENT_HYDRATION_FIXED_JS: &str = r#"
import {
  HYDRATION_START,
  HYDRATION_START_ELSE,
  HYDRATION_START_FAILED,
  HYDRATION_END,
  COMMENT_NODE,
} from '../constants.js';

function get_next_sibling(node) {
  return node.nextSibling;
}

export function skip_nodes(hydrate_node, remove = true) {
  var depth = 0;
  var node = hydrate_node;

  while (true) {
    if (node.nodeType === COMMENT_NODE) {
      var data = node.data;

      if (data === HYDRATION_END) {
        if (depth === 0) return node;
        depth -= 1;
      } else if (
        data === HYDRATION_START ||
        data === HYDRATION_START_ELSE ||
        data.startsWith(HYDRATION_START_FAILED) ||
        (data[0] === '[' && !isNaN(Number(data.slice(1))))
      ) {
        depth += 1;
      }
    }

    var next = get_next_sibling(node);
    if (remove) node.remove();
    node = next;
  }
}
"#;

const RENAMED_TOKENS_JS: &str = r#"
export const TAG_A = '{';
export const TAG_ALT = '{!';
export const TAG_ERR = '{?';
export const TAG_Z = '}';
export const NODE_KIND_COMMENT = 8;
"#;

const RENAMED_SSR_JS: &str = r#"
import * as M from '../tokens.js';

const OPEN_MAIN = '<!--' + M.TAG_A + '-->';
const OPEN_ALT = '<!--' + M.TAG_ALT + '-->';
const CLOSE_TAG = '<!--' + M.TAG_Z + '-->';

function formatErrMarker(err) {
  const payload = JSON.stringify(err);
  return `<!--${M.TAG_ERR}${payload}-->`;
}

export function emitMain(chunks, render) {
  chunks.push(OPEN_MAIN);
  render(chunks);
  chunks.push(CLOSE_TAG);
}

export function emitAlt(chunks, render) {
  chunks.push(OPEN_ALT);
  render(chunks);
  chunks.push(CLOSE_TAG);
}

export function emitIndexed(chunks, slot, render) {
  chunks.push(`<!--${M.TAG_A}${slot}-->`);
  render(chunks);
  chunks.push(CLOSE_TAG);
}

export function emitFallback(chunks, err, render) {
  chunks.push(formatErrMarker(err));
  render(chunks);
  chunks.push(CLOSE_TAG);
}
"#;

const RENAMED_WALK_BROKEN_JS: &str = r#"
import { TAG_A as A, TAG_ALT as B, TAG_Z as Z, NODE_KIND_COMMENT as CTYPE } from '../tokens.js';

export function walkDom(start, prune = true) {
  let level = 0;
  let cur = start;

  while (cur) {
    if (cur.nodeType === CTYPE) {
      const txt = cur.data;
      if (txt === Z) {
        if (level === 0) return cur;
        level--;
      } else if (txt === A || txt === B || (txt[0] === '{' && !isNaN(Number(txt.slice(1))))) {
        level++;
      }
    }
    const after = cur.nextSibling;
    if (prune) cur.remove();
    cur = after;
  }
}
"#;

const RENAMED_WALK_FIXED_JS: &str = r#"
import { TAG_A as A, TAG_ALT as B, TAG_ERR as ERR, TAG_Z as Z, NODE_KIND_COMMENT as CTYPE } from '../tokens.js';

export function walkDom(start, prune = true) {
  let level = 0;
  let cur = start;

  while (cur) {
    if (cur.nodeType === CTYPE) {
      const txt = cur.data;
      if (txt === Z) {
        if (level === 0) return cur;
        level--;
      } else if (txt === A || txt === B || txt.startsWith(ERR) || (txt[0] === '{' && !isNaN(Number(txt.slice(1))))) {
        level++;
      }
    }
    const after = cur.nextSibling;
    if (prune) cur.remove();
    cur = after;
  }
}
"#;

const NON_HYDRATION_LOOPS_JS: &str = r#"
export function stripComments(root) {
  let node = root.firstChild;
  while (node) {
    const next = node.nextSibling;
    if (node.nodeType === 8) {
      node.remove();
    }
    node = next;
  }
}

export function countComments(start) {
  let count = 0;
  let node = start;
  while (node) {
    if (node.nodeType === 8) {
      count += 1;
    }
    node = node.nextSibling;
  }
  return count;
}

export function findEndSentinel(start) {
  let node = start;
  while (node) {
    if (node.nodeType === 8 && node.data === 'end') {
      return node;
    }
    node = node.nextSibling;
  }
  return null;
}

export function emitStaticHtml(out, title) {
  out.push('<!-- banner -->');
  out.push(`<h1>${title}</h1>`);
}
"#;

fn metric<'a>(case: &'a Value, key: &str) -> Option<&'a str> {
    case["summary_metrics"].as_array()?.iter().find_map(|pair| {
        let arr = pair.as_array()?;
        (arr.first()?.as_str()? == key).then(|| arr.get(1)?.as_str())?
    })
}

fn extract_script<'a>(html: &'a str, tag_open: &str) -> &'a str {
    html.split_once(tag_open).unwrap_or_else(|| panic!("missing {tag_open}")).1.split_once("</script>").unwrap().0
}

fn decode_gzip_base64_json(encoded: &str) -> Value {
    let gz = STANDARD.decode(encoded).expect("valid base64");
    serde_json::from_reader(GzDecoder::new(gz.as_slice())).expect("valid gzipped JSON")
}

fn strip_timings(mut value: Value) -> Value {
    value["analysis_ms"] = serde_json::json!(0);
    value["study_ms"] = serde_json::json!(0);
    value
}

fn run_with_threads(dir: &Path, args: &[&str], threads: usize) -> Value {
    let out = Command::new(env!("CARGO_BIN_EXE_slopzero"))
        .env("RAYON_NUM_THREADS", threads.to_string())
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap();
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    serde_json::from_slice(&out.stdout).unwrap()
}

fn write_svelte_fixture(dir: &Path, client_src: &str) {
    write(dir, "package.json", r#"{"name":"hydration-fixture","private":true,"type":"module"}"#);
    write(dir, "src/constants.js", CONSTANTS_JS);
    write(dir, "src/server/renderer.js", SERVER_RENDERER_JS);
    write(dir, "src/client/hydration.js", client_src);
}

#[test]
fn svelte_shape_broken_exact_mutation_and_fixed_prove_exact_counts() {
    // 1. Broken parent: misses failed opening `[?` -> 15,362/19,303 early stops, 3,941/3,941 ordinary clean.
    let broken_dir = TempDir::new().unwrap();
    write_svelte_fixture(broken_dir.path(), CLIENT_HYDRATION_BROKEN_JS);

    let out = slopzero(broken_dir.path(), &["--study", "hydration", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["study"], "hydration");
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected 1 hydration case: {report}");
    let c = &cases[0];
    assert_eq!(c["status"], "witness");
    assert_eq!(c["interactive"], Value::Null);
    assert_eq!(metric(c, "Early stops"), Some("15362/19303"));
    assert_eq!(metric(c, "Ordinary clean"), Some("3941/3941"));
    assert_eq!(metric(c, "Opening classes"), Some("3/4 recognized"));
    assert_eq!(metric(c, "Opening tokens"), Some("6"));
    let input = c["input"].as_str().unwrap();
    assert!(input.contains("<!--[?0-->"), "input missing [?0 witness: {input}");
    assert!(input.contains("<!--]-->"), "input missing close marker: {input}");
    assert!(input.contains("<stale sibling>"), "input missing stale sibling: {input}");
    assert!(input.contains("index 1"), "expected stop at inner index 1: {input}");
    assert!(input.contains("outer index 3"), "expected outer close at index 3: {input}");

    // 2. Broken exact-equality mutation (`data === HYDRATION_START_FAILED`): STILL 15,362/19,303!
    let mutation_dir = TempDir::new().unwrap();
    write_svelte_fixture(mutation_dir.path(), CLIENT_HYDRATION_EXACT_MUTATION_JS);

    let mut_out = slopzero(mutation_dir.path(), &["--study", "hydration", "--format", "json"]);
    assert_eq!(code(&mut_out), 0, "stderr: {}", String::from_utf8_lossy(&mut_out.stderr));
    let mut_report: Value = serde_json::from_slice(&mut_out.stdout).unwrap();
    let mut_cases = mut_report["cases"].as_array().unwrap();
    assert_eq!(mut_cases.len(), 1);
    assert_eq!(mut_cases[0]["status"], "witness");
    assert_eq!(metric(&mut_cases[0], "Early stops"), Some("15362/19303"));
    assert_eq!(metric(&mut_cases[0], "Ordinary clean"), Some("3941/3941"));

    // 3. Fixed head (`data.startsWith(HYDRATION_START_FAILED)`): 0/19,303 ExhaustiveWithinScope!
    let fixed_dir = TempDir::new().unwrap();
    write_svelte_fixture(fixed_dir.path(), CLIENT_HYDRATION_FIXED_JS);

    let fix_out = slopzero(fixed_dir.path(), &["--study", "hydration", "--format", "json"]);
    assert_eq!(code(&fix_out), 0, "stderr: {}", String::from_utf8_lossy(&fix_out.stderr));
    let fix_report: Value = serde_json::from_slice(&fix_out.stdout).unwrap();
    let fix_cases = fix_report["cases"].as_array().unwrap();
    assert_eq!(fix_cases.len(), 1);
    assert_eq!(fix_cases[0]["status"], "exhaustive_within_scope");
    assert_eq!(metric(&fix_cases[0], "Early stops"), Some("0/19303"));
    assert_eq!(metric(&fix_cases[0], "Ordinary clean"), Some("19303/19303"));
    assert_eq!(metric(&fix_cases[0], "Opening classes"), Some("4/4 recognized"));
}

#[test]
fn renamed_constants_delimiters_and_files_preserve_exact_verdict() {
    let broken_dir = TempDir::new().unwrap();
    write(broken_dir.path(), "package.json", r#"{"name":"renamed-ssr","private":true,"type":"module"}"#);
    write(broken_dir.path(), "src/tokens.js", RENAMED_TOKENS_JS);
    write(broken_dir.path(), "src/ssr/emit.js", RENAMED_SSR_JS);
    write(broken_dir.path(), "src/dom/walk.js", RENAMED_WALK_BROKEN_JS);

    let broken = run_with_threads(broken_dir.path(), &["--study", "hydration", "--format", "json"], 2);
    let cases = broken["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "renamed broken: {broken}");
    assert_eq!(cases[0]["status"], "witness");
    assert_eq!(metric(&cases[0], "Early stops"), Some("15362/19303"));
    assert_eq!(metric(&cases[0], "Ordinary clean"), Some("3941/3941"));
    assert!(cases[0]["input"].as_str().unwrap().contains("<!--{?0-->"));

    write(broken_dir.path(), "src/dom/walk.js", RENAMED_WALK_FIXED_JS);
    let fixed = run_with_threads(broken_dir.path(), &["--study", "hydration", "--format", "json"], 2);
    let fix_cases = fixed["cases"].as_array().unwrap();
    assert_eq!(fix_cases.len(), 1, "renamed fixed: {fixed}");
    assert_eq!(fix_cases[0]["status"], "exhaustive_within_scope");
    assert_eq!(metric(&fix_cases[0], "Early stops"), Some("0/19303"));
    assert_eq!(metric(&fix_cases[0], "Opening classes"), Some("4/4 recognized"));
}

#[test]
fn non_hydration_comment_loops_are_ignored() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"plain-dom","private":true,"type":"module"}"#);
    write(td.path(), "src/dom.js", NON_HYDRATION_LOOPS_JS);

    let out = slopzero(td.path(), &["--study", "hydration", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["cases"], serde_json::json!([]));
}

#[test]
fn unknown_verdicts_on_unresolved_constant_unknown_escaping_and_unpaired_sides() {
    // 1. Unresolved delimiter constant imported from external package.
    let unresolved = TempDir::new().unwrap();
    write(unresolved.path(), "package.json", r#"{"name":"unresolved-const","private":true,"type":"module"}"#);
    write(
        unresolved.path(),
        "src/server.js",
        r#"
import { EXTERNAL_FAILED } from 'external-markers';
export function render(out, err, fn) {
  out.push('<!--[-->');
  fn();
  out.push('<!--]-->');
  out.push(`<!--${EXTERNAL_FAILED}${JSON.stringify(err)}-->`);
  fn();
  out.push('<!--]-->');
}
"#,
    );
    write(
        unresolved.path(),
        "src/client.js",
        r#"
export function walk(start) {
  let depth = 0;
  let node = start;
  while (node) {
    if (node.nodeType === 8) {
      const data = node.data;
      if (data === ']') {
        if (depth === 0) return node;
        depth -= 1;
      } else if (data === '[') {
        depth += 1;
      }
    }
    node = node.nextSibling;
  }
}
"#,
    );
    let r1 = run_with_threads(unresolved.path(), &["--study", "hydration", "--format", "json"], 2);
    assert_eq!(r1["cases"][0]["status"], "unknown", "{r1}");
    assert!(r1["cases"][0]["unknown_reason"].as_str().unwrap().contains("EXTERNAL_FAILED"), "expected unresolved constant reason: {r1}");

    // 2. Unknown escaping via dynamic escape callback parameter.
    let esc_dir = TempDir::new().unwrap();
    write(esc_dir.path(), "package.json", r#"{"name":"unknown-escape","private":true,"type":"module"}"#);
    write(
        esc_dir.path(),
        "src/server.js",
        r#"
export function renderErr(out, err, customEscape, fn) {
  const text = customEscape(err);
  out.push(`<!--[?${text}-->`);
  fn();
  out.push('<!--]-->');
}
"#,
    );
    write(
        esc_dir.path(),
        "src/client.js",
        r#"
export function walk(start) {
  let depth = 0;
  let node = start;
  while (node) {
    if (node.nodeType === 8) {
      const data = node.data;
      if (data === ']') {
        if (depth === 0) return node;
        depth -= 1;
      } else if (data.startsWith('[?')) {
        depth += 1;
      }
    }
    node = node.nextSibling;
  }
}
"#,
    );
    let r2 = run_with_threads(esc_dir.path(), &["--study", "hydration", "--format", "json"], 2);
    assert_eq!(r2["cases"][0]["status"], "unknown", "{r2}");
    assert!(r2["cases"][0]["unknown_reason"].as_str().unwrap().contains("unknown escaping"), "expected unknown escaping reason: {r2}");

    // 3. Missing paired server emitter (client walker only).
    let client_only = TempDir::new().unwrap();
    write(client_only.path(), "package.json", r#"{"name":"client-only","private":true,"type":"module"}"#);
    write(client_only.path(), "src/constants.js", CONSTANTS_JS);
    write(client_only.path(), "src/client/hydration.js", CLIENT_HYDRATION_FIXED_JS);
    let r3 = run_with_threads(client_only.path(), &["--study", "hydration", "--format", "json"], 2);
    assert_eq!(r3["cases"][0]["status"], "unknown", "{r3}");
    assert!(
        r3["cases"][0]["unknown_reason"].as_str().unwrap().contains("missing paired server"),
        "expected missing paired server reason: {r3}"
    );

    // 4. Missing paired client walker (server emitter only).
    let server_only = TempDir::new().unwrap();
    write(server_only.path(), "package.json", r#"{"name":"server-only","private":true,"type":"module"}"#);
    write(server_only.path(), "src/constants.js", CONSTANTS_JS);
    write(server_only.path(), "src/server/renderer.js", SERVER_RENDERER_JS);
    let r4 = run_with_threads(server_only.path(), &["--study", "hydration", "--format", "json"], 2);
    assert_eq!(r4["cases"][0]["status"], "unknown", "{r4}");
    assert!(
        r4["cases"][0]["unknown_reason"].as_str().unwrap().contains("missing paired client"),
        "expected missing paired client reason: {r4}"
    );
}

#[test]
fn diff_contrast_shows_resolution_and_regression() {
    // Broken base -> fixed head (resolved: 15362/19303 -> 0/19303).
    let td = repo(&[
        ("package.json", r#"{"name":"diff-hydration","private":true,"type":"module"}"#),
        ("src/constants.js", CONSTANTS_JS),
        ("src/server/renderer.js", SERVER_RENDERER_JS),
        ("src/client/hydration.js", CLIENT_HYDRATION_BROKEN_JS),
    ]);
    write(td.path(), "src/client/hydration.js", CLIENT_HYDRATION_FIXED_JS);
    commit(td.path(), "fix hydration failed boundary prefix");

    let out = slopzero(td.path(), &["--diff", "HEAD~1..HEAD", "--study", "hydration", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert!(report["base"].is_string());
    assert!(report["head"].is_string());
    let c = &report["cases"][0];
    assert_eq!(c["status"], "exhaustive_within_scope");
    let diff = metric(c, "Diff contrast").expect("Diff contrast metric");
    assert!(diff.contains("resolved"), "expected resolved diff contrast: {diff}");
    assert!(diff.contains("15362/19303"), "expected base count in diff: {diff}");
    assert!(diff.contains("0/19303"), "expected head count in diff: {diff}");

    // Fixed base -> broken head (regression: 0/19303 -> 15362/19303).
    write(td.path(), "src/client/hydration.js", CLIENT_HYDRATION_BROKEN_JS);
    commit(td.path(), "regress hydration failed boundary prefix");

    let reg_out = slopzero(td.path(), &["--diff", "HEAD~1..HEAD", "--study", "hydration", "--format", "json"]);
    assert_eq!(code(&reg_out), 0, "stderr: {}", String::from_utf8_lossy(&reg_out.stderr));
    let reg_report: Value = serde_json::from_slice(&reg_out.stdout).unwrap();
    let rc = &reg_report["cases"][0];
    assert_eq!(rc["status"], "witness");
    let reg_diff = metric(rc, "Diff contrast").expect("Diff contrast metric");
    assert!(reg_diff.contains("regression"), "expected regression diff contrast: {reg_diff}");
    assert!(reg_diff.contains("0/19303"), "expected base 0/19303: {reg_diff}");
    assert!(reg_diff.contains("15362/19303"), "expected head 15362/19303: {reg_diff}");
}

#[test]
fn formats_round_trip_and_one_vs_four_thread_determinism() {
    let td = TempDir::new().unwrap();
    write_svelte_fixture(td.path(), CLIENT_HYDRATION_BROKEN_JS);

    // 1-vs-4 thread determinism.
    let j1 = strip_timings(run_with_threads(td.path(), &["--study", "hydration", "--format", "json"], 1));
    let j4 = strip_timings(run_with_threads(td.path(), &["--study", "hydration", "--format", "json"], 4));
    assert_eq!(j1, j4);

    // Text output.
    let text_out = slopzero(td.path(), &["--study", "hydration", "--format", "text"]);
    assert_eq!(code(&text_out), 0, "stderr: {}", String::from_utf8_lossy(&text_out.stderr));
    let text = String::from_utf8(text_out.stdout).unwrap();
    assert!(text.contains("slopzero study (hydration): 1 case"), "text: {text}");
    assert!(text.contains("15362/19303"), "text missing count: {text}");

    // HTML round-trip.
    let html_out = slopzero(td.path(), &["--study", "hydration", "--format", "html"]);
    assert_eq!(code(&html_out), 0, "stderr: {}", String::from_utf8_lossy(&html_out.stderr));
    let html = String::from_utf8(html_out.stdout).unwrap();
    let embedded = extract_script(&html, r#"<script type="application/json" id="slopzero-data">"#);
    assert_eq!(strip_timings(serde_json::from_str::<Value>(embedded).unwrap()), j1);

    // Compact HTML round-trip.
    let compact_out = slopzero(td.path(), &["--study", "hydration", "--format", "html", "--compact"]);
    assert_eq!(code(&compact_out), 0, "stderr: {}", String::from_utf8_lossy(&compact_out.stderr));
    let compact = String::from_utf8(compact_out.stdout).unwrap();
    let gz = extract_script(&compact, r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#);
    assert_eq!(strip_timings(decode_gzip_base64_json(gz)), j1);

    // `--study all` includes the hydration case.
    let all_json = run_with_threads(td.path(), &["--study", "all", "--format", "json"], 2);
    assert!(
        all_json["cases"].as_array().unwrap().iter().any(|c| c["study"] == "hydration" && metric(c, "Early stops") == Some("15362/19303")),
        "expected hydration case in --study all: {all_json}"
    );
}
