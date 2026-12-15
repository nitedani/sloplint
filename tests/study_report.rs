//! End-to-end CLI tests for `--study <consumers|chunks|restart|all>` across text, json,
//! html, and compact html outputs, flag conflict handling, and CI exit-code isolation.

mod support;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;
use support::{code, commit, repo, slopzero, write};
use tempfile::TempDir;

const P1_BUG: &str = "export function load(read: () => string) {\n  try {\n    return read()\n  } finally {\n    return null\n  }\n}\n";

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

#[test]
fn study_modes_render_text_json_html_and_compact_html_with_exit_0() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"study-fixture","private":true,"type":"module"}"#);
    write(td.path(), "src/load.ts", P1_BUG);

    // Normal scan still fails with exit 1 on P1 findings.
    assert_eq!(code(&slopzero(td.path(), &[])), 1);

    for kind in [
        "consumers",
        "chunks",
        "restart",
        "ci",
        "parity",
        "wake",
        "memo",
        "fields",
        "replay",
        "buffers",
        "bindings",
        "leases",
        "bodies",
        "redaction",
        "schema",
        "scopes",
        "limits",
        "publication",
        "negotiation",
        "drain",
        "hydration",
        "upsert",
        "sourcemaps",
        "route-match",
        "removal",
        "countdown",
        "invalidation",
        "export-order",
        "once",
        "subscribe-gap",
        "all",
    ] {
        let text_out = slopzero(td.path(), &["--study", kind]);
        assert_eq!(code(&text_out), 0, "stderr: {}", String::from_utf8_lossy(&text_out.stderr));
        let text = String::from_utf8(text_out.stdout).unwrap();
        assert_eq!(text, format!("slopzero study ({kind}): 0 cases found\n"));

        let json_out_1 = slopzero(td.path(), &["--study", kind, "--format", "json"]);
        let json_out_2 = slopzero(td.path(), &["--study", kind, "--format", "json"]);
        assert_eq!(code(&json_out_1), 0, "stderr: {}", String::from_utf8_lossy(&json_out_1.stderr));
        assert_eq!(code(&json_out_2), 0, "stderr: {}", String::from_utf8_lossy(&json_out_2.stderr));
        let j1: Value = serde_json::from_slice(&json_out_1.stdout).unwrap();
        let j2: Value = serde_json::from_slice(&json_out_2.stdout).unwrap();
        assert_eq!(j1["version"], 1);
        assert_eq!(j1["study"], kind);
        assert_eq!(j1["cases"], serde_json::json!([]));
        assert_eq!(strip_timings(j1.clone()), strip_timings(j2));

        let html_out = slopzero(td.path(), &["--study", kind, "--format", "html"]);
        assert_eq!(code(&html_out), 0, "stderr: {}", String::from_utf8_lossy(&html_out.stderr));
        let html = String::from_utf8(html_out.stdout).unwrap();
        assert!(html.contains("<noscript>"));
        let embedded = extract_script(&html, r#"<script type="application/json" id="slopzero-data">"#);
        let parsed_html: Value = serde_json::from_str(embedded).unwrap();
        assert_eq!(strip_timings(parsed_html), strip_timings(j1.clone()));

        let compact_out = slopzero(td.path(), &["--study", kind, "--format", "html", "--compact"]);
        assert_eq!(code(&compact_out), 0, "stderr: {}", String::from_utf8_lossy(&compact_out.stderr));
        let compact = String::from_utf8(compact_out.stdout).unwrap();
        assert!(!compact.contains(r#"id="slopzero-data""#));
        let gz = extract_script(&compact, r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#);
        assert_eq!(strip_timings(decode_gzip_base64_json(gz)), strip_timings(j1));
    }
}

#[test]
fn study_supports_diff_and_populates_revisions() {
    let td = repo(&[("src/api.ts", "export function greet(name: string) { return name }\n")]);
    write(td.path(), "src/api.ts", "export function greet(name: string | number) { return String(name) }\n");
    commit(td.path(), "widen");

    let out = slopzero(td.path(), &["--diff", "main..HEAD", "--study", "consumers", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["study"], "consumers");
    assert!(report["base"].is_string(), "expected base rev: {report}");
    assert!(report["head"].is_string(), "expected head rev: {report}");
}

#[test]
fn study_rejects_incompatible_flags_and_sarif_with_exit_2() {
    let td = TempDir::new().unwrap();
    write(td.path(), "src/ok.ts", "export function add(a: number, b: number) { return a + b }\n");

    let sarif = slopzero(td.path(), &["--study", "chunks", "--format", "sarif"]);
    assert_eq!(code(&sarif), 2);
    let sarif_err = String::from_utf8_lossy(&sarif.stderr);
    assert!(sarif_err.contains("--study supports --format text, json, or html"), "unexpected stderr: {sarif_err}");

    for args in [
        &["--study", "chunks", "--fix"][..],
        &["--study", "chunks", "--patch", "out.patch"],
        &["--study", "chunks", "--update-allow", "out.allow"],
        &["--study", "chunks", "--dump-flow", "src/ok.ts"],
        &["--study", "chunks", "--compact"],
    ] {
        let out = slopzero(td.path(), args);
        assert_eq!(code(&out), 2, "expected exit 2 for {args:?}");
    }
}
