//! End-to-end integration tests for `--study fields` (FormData / URLSearchParams Codec Fidelity Prover).

mod support;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;
use support::{code, commit, repo, slopzero, write};
use tempfile::TempDir;

const TANSTACK_BUGGY_13C750BFD: &str = r#"
function createTransformer<T, S>(
  key: string,
  check: (v: unknown) => v is T,
  toSerializable: (v: T) => S,
  fromSerializable: (v: S) => T,
) {
  return { key, check, toSerializable, fromSerializable }
}

export const defaultTransformers = [
  createTransformer(
    'formData',
    (v): v is FormData => v instanceof FormData,
    (v: FormData) => {
      const entries: Record<string, any> = {}
      v.forEach((value, key) => {
        entries[key] = value
      })
      return entries
    },
    (v) => {
      const formData = new FormData()
      Object.entries(v).forEach(([key, value]) => {
        formData.append(key, value as string | Blob)
      })
      return formData
    },
  ),
] as const
"#;

const TANSTACK_FIXED_72FBD4C99: &str = r#"
function createTransformer<T, S>(
  key: string,
  check: (v: unknown) => v is T,
  toSerializable: (v: T) => S,
  fromSerializable: (v: S) => T,
) {
  return { key, check, toSerializable, fromSerializable }
}

export const defaultTransformers = [
  createTransformer(
    'formData',
    (v): v is FormData => v instanceof FormData,
    (v) => {
      const entries: Record<string, Array<FormDataEntryValue> | FormDataEntryValue> = {}
      v.forEach((value, key) => {
        const entry = entries[key]
        if (entry !== undefined) {
          if (Array.isArray(entry)) {
            entry.push(value)
          } else {
            entries[key] = [entry, value]
          }
        } else {
          entries[key] = value
        }
      })
      return entries
    },
    (v) => {
      const formData = new FormData()
      Object.entries(v).forEach(([key, value]) => {
        if (Array.isArray(value)) {
          value.forEach((val) => formData.append(key, val))
        } else {
          formData.append(key, value)
        }
      })
      return formData
    },
  ),
] as const
"#;

const ORDERED_PAIRS_CODEC: &str = r#"
export const formDataCodec = {
  key: 'formData',
  check: (v: unknown): v is FormData => v instanceof FormData,
  toSerializable: (v: FormData) => Array.from(v.entries()),
  fromSerializable: (pairs: Array<[string, FormDataEntryValue]>) => {
    const formData = new FormData()
    for (const [key, value] of pairs) {
      formData.append(key, value)
    }
    return formData
  },
}
"#;

const OBJECT_FROM_ENTRIES_CODEC: &str = r#"
export function encodeFormData(fd: FormData) {
  return Object.fromEntries(fd)
}

export function decodeFormData(record: Record<string, string>) {
  const fd = new FormData()
  for (const [k, v] of Object.entries(record)) {
    fd.append(k, v)
  }
  return fd
}
"#;

const FIRST_WRITE_CODEC: &str = r#"
export const firstWriteFormCodec = {
  check: (v: unknown): v is FormData => v instanceof FormData,
  encode: (fd: FormData) => {
    const out: Record<string, FormDataEntryValue> = {}
    for (const [k, v] of fd) {
      if (!(k in out)) {
        out[k] = v
      }
    }
    return out
  },
  decode: (data: Record<string, string>) => {
    const fd = new FormData()
    Object.entries(data).forEach(([k, v]) => fd.append(k, v))
    return fd
  },
}
"#;

const URL_SEARCH_PARAMS_PAIRS_CODEC: &str = r#"
export const queryCodec = {
  check: (v: unknown): v is URLSearchParams => v instanceof URLSearchParams,
  encode: (params: URLSearchParams) => Array.from(params.entries()),
  decode: (pairs: Array<[string, string]>) => new URLSearchParams(pairs),
}
"#;

const OPAQUE_CODEC: &str = r#"
declare function packOpaque(fd: FormData): unknown
declare function unpackOpaque(fd: FormData, raw: unknown): void

export const opaqueCodec = {
  check: (v: unknown): v is FormData => v instanceof FormData,
  encode: (fd: FormData) => packOpaque(fd),
  decode: (raw: unknown) => {
    const fd = new FormData()
    unpackOpaque(fd, raw)
    return fd
  },
}
"#;

fn metric<'a>(case: &'a Value, name: &str) -> &'a str {
    case["summary_metrics"]
        .as_array()
        .unwrap()
        .iter()
        .find(|pair| pair[0] == name)
        .unwrap_or_else(|| panic!("missing metric {name} in {case}"))[1]
        .as_str()
        .unwrap()
}

fn extract_script<'a>(html: &'a str, tag_open: &str) -> &'a str {
    html.split_once(tag_open).unwrap_or_else(|| panic!("missing {tag_open}")).1.split_once("</script>").unwrap().0
}

#[test]
fn tanstack_buggy_13c750bfd_proves_328_of_328_getall_loss() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"tanstack-buggy","private":true,"type":"module"}"#);
    write(td.path(), "src/transformer.ts", TANSTACK_BUGGY_13C750BFD);

    let out = slopzero(td.path(), &["--study", "fields", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["study"], "fields");
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected 1 codec case: {report}");

    let c = &cases[0];
    assert_eq!(c["study"], "fields");
    assert_eq!(c["status"], "witness");
    assert_eq!(metric(c, "Repeated-key getAll loss"), "328 / 328");
    assert_eq!(metric(c, "Unique-key controls"), "0 / 13 loss");
    assert_eq!(metric(c, "Identical duplicate loss"), "4 / 4");
    assert_eq!(metric(c, "Whole-sequence order preserved"), "13 / 341");
    assert_eq!(c["input"], "pet=dog, pet=cat");

    let obs = c["observations"].as_array().unwrap();
    assert!(
        obs.iter().any(|o| o.as_str().unwrap().contains("getAll('pet') = ['cat'] instead of ['dog', 'cat']")),
        "expected shortest witness in observations: {obs:?}"
    );
    assert!(
        obs.iter().any(|o| o.as_str().unwrap().contains("4/4") && o.as_str().unwrap().contains("pet=dog, pet=dog")),
        "expected identical duplicate loss witness: {obs:?}"
    );

    let alts = c["alternatives"].as_array().unwrap();
    assert_eq!(alts.len(), 2);
    assert_eq!(alts[0]["id"], "array-promotion");
    assert_eq!(alts[0]["breaks"], false);
    assert_eq!(alts[1]["id"], "ordered-pairs");
    assert_eq!(alts[1]["breaks"], false);
}

#[test]
fn tanstack_fixed_72fbd4c99_proves_zero_getall_loss_and_notes_144_order_reorders() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"tanstack-fixed","private":true,"type":"module"}"#);
    write(td.path(), "src/transformer.ts", TANSTACK_FIXED_72FBD4C99);

    let out = slopzero(td.path(), &["--study", "fields", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected 1 codec case: {report}");

    let c = &cases[0];
    assert_eq!(c["status"], "exhaustive_within_scope");
    assert_eq!(metric(c, "Repeated-key getAll loss"), "0 / 328");
    assert_eq!(metric(c, "Unique-key controls"), "0 / 13 loss");
    assert_eq!(metric(c, "Identical duplicate loss"), "0 / 4");
    assert_eq!(metric(c, "Whole-sequence order preserved"), "197 / 341");

    let obs = c["observations"].as_array().unwrap();
    assert!(
        obs.iter().any(|o| {
            let s = o.as_str().unwrap();
            s.contains("144/341") && s.contains("pet=dog, tag=dog, pet=cat") && s.contains("pet=dog, pet=cat, tag=dog")
        }),
        "expected 144/341 interleaved reorder note: {obs:?}"
    );
}

#[test]
fn ordered_pairs_codec_preserves_all_341_sequences_in_exact_order() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"ordered-pairs","private":true,"type":"module"}"#);
    write(td.path(), "src/codec.ts", ORDERED_PAIRS_CODEC);

    let out = slopzero(td.path(), &["--study", "fields", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected 1 codec case: {report}");

    let c = &cases[0];
    assert_eq!(c["status"], "exhaustive_within_scope");
    assert_eq!(metric(c, "Repeated-key getAll loss"), "0 / 328");
    assert_eq!(metric(c, "Unique-key controls"), "0 / 13 loss");
    assert_eq!(metric(c, "Identical duplicate loss"), "0 / 4");
    assert_eq!(metric(c, "Whole-sequence order preserved"), "341 / 341");
}

#[test]
fn object_from_entries_and_first_write_and_urlsearchparams_and_opaque_classify_accurately() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"fields-matrix","private":true,"type":"module"}"#);
    write(td.path(), "src/from_entries.ts", OBJECT_FROM_ENTRIES_CODEC);
    write(td.path(), "src/first_write.ts", FIRST_WRITE_CODEC);
    write(td.path(), "src/search_params.ts", URL_SEARCH_PARAMS_PAIRS_CODEC);
    write(td.path(), "src/opaque.ts", OPAQUE_CODEC);

    let out = slopzero(td.path(), &["--study", "fields", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 4, "expected 4 codec cases: {report}");

    let by_path = |needle: &str| {
        cases.iter().find(|c| c["id"].as_str().unwrap().contains(needle)).unwrap_or_else(|| panic!("missing case for {needle}: {cases:?}"))
    };

    let from_entries = by_path("src/from_entries.ts");
    assert_eq!(from_entries["status"], "witness");
    assert_eq!(metric(from_entries, "Repeated-key getAll loss"), "328 / 328");

    let first_write = by_path("src/first_write.ts");
    assert_eq!(first_write["status"], "witness");
    assert_eq!(metric(first_write, "Repeated-key getAll loss"), "328 / 328");
    assert!(
        first_write["observations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|o| o.as_str().unwrap().contains("getAll('pet') = ['dog'] instead of ['dog', 'cat']")),
        "expected first-write witness: {first_write}"
    );

    let url_params = by_path("src/search_params.ts");
    assert_eq!(url_params["status"], "exhaustive_within_scope");
    assert_eq!(metric(url_params, "Repeated-key getAll loss"), "0 / 328");
    assert_eq!(metric(url_params, "Whole-sequence order preserved"), "341 / 341");

    let opaque = by_path("src/opaque.ts");
    assert_eq!(opaque["status"], "unknown");
    assert!(opaque["unknown_reason"].is_string());
}

#[test]
fn diff_highlights_regression_and_html_and_json_round_trip() {
    let td = repo(&[("src/transformer.ts", TANSTACK_FIXED_72FBD4C99)]);
    write(td.path(), "src/transformer.ts", TANSTACK_BUGGY_13C750BFD);
    commit(td.path(), "regress to last-write record");

    let json_out = slopzero(td.path(), &["--diff", "main..HEAD", "--study", "fields", "--format", "json"]);
    assert_eq!(code(&json_out), 0, "stderr: {}", String::from_utf8_lossy(&json_out.stderr));
    let mut json_report: Value = serde_json::from_slice(&json_out.stdout).unwrap();
    let case = &json_report["cases"][0];
    assert_eq!(case["status"], "witness");
    assert!(case["headline"].as_str().unwrap().starts_with("Regression:"), "headline: {}", case["headline"]);
    assert_eq!(metric(case, "Diff vs base"), "regression: 0/328 -> 328/328 getAll loss");
    assert_eq!(case["interactive"]["kind"], "fields");
    assert!(case["interactive"]["sequences"].as_array().unwrap().len() >= 4);

    let html_out = slopzero(td.path(), &["--diff", "main..HEAD", "--study", "fields", "--format", "html"]);
    assert_eq!(code(&html_out), 0, "stderr: {}", String::from_utf8_lossy(&html_out.stderr));
    let html = String::from_utf8(html_out.stdout).unwrap();
    assert!(html.contains("buildFieldsLab"), "report.js should contain buildFieldsLab");
    let embedded = extract_script(&html, r#"<script type="application/json" id="slopzero-data">"#);
    let mut html_report: Value = serde_json::from_str(embedded).unwrap();
    json_report["analysis_ms"] = serde_json::json!(0);
    json_report["study_ms"] = serde_json::json!(0);
    html_report["analysis_ms"] = serde_json::json!(0);
    html_report["study_ms"] = serde_json::json!(0);
    assert_eq!(html_report, json_report);

    let compact_out = slopzero(td.path(), &["--diff", "main..HEAD", "--study", "fields", "--format", "html", "--compact"]);
    assert_eq!(code(&compact_out), 0, "stderr: {}", String::from_utf8_lossy(&compact_out.stderr));
    let compact = String::from_utf8(compact_out.stdout).unwrap();
    let gz = extract_script(&compact, r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#);
    let mut compact_report: Value = serde_json::from_reader(GzDecoder::new(STANDARD.decode(gz).unwrap().as_slice())).unwrap();
    compact_report["analysis_ms"] = serde_json::json!(0);
    compact_report["study_ms"] = serde_json::json!(0);
    assert_eq!(compact_report, json_report);

    let all_out = slopzero(td.path(), &["--study", "all", "--format", "json"]);
    assert_eq!(code(&all_out), 0, "stderr: {}", String::from_utf8_lossy(&all_out.stderr));
    let all_report: Value = serde_json::from_slice(&all_out.stdout).unwrap();
    assert!(
        all_report["cases"].as_array().unwrap().iter().any(|c| c["study"] == "fields"),
        "expected fields case inside --study all: {all_report}"
    );
}
