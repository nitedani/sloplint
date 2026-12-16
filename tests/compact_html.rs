//! End-to-end checks for compact-by-default `--format html`: gzip+base64 payload shrinking,
//! exact JSON round-trip against `--format json`, and rejection of the removed `--compact` flag.

mod support;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;
use std::fmt::Write as _;
use support::{code, slopzero, write};
use tempfile::TempDir;

fn extract_script<'a>(html: &'a str, tag_open: &str) -> &'a str {
    html.split_once(tag_open).unwrap_or_else(|| panic!("missing {tag_open}")).1.split_once("</script>").unwrap().0
}

fn decode_gzip_base64_json(encoded: &str) -> Value {
    let gz = STANDARD.decode(encoded).expect("valid base64");
    serde_json::from_reader(GzDecoder::new(gz.as_slice())).expect("valid gzipped JSON")
}

fn strip_timings(mut value: Value) -> Value {
    if let Some(budget) = value.pointer_mut("/plan/budget") {
        budget["analysis_ms"] = serde_json::json!(0);
        budget["planning_ms"] = serde_json::json!(0);
    }
    value
}

#[test]
fn html_is_compact_gzip_base64_by_default_and_roundtrips_json_identically() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"compact-fixture","private":true,"main":"src/index.ts","type":"module"}"#);

    let mut index = String::new();
    for file_idx in 0..10 {
        let mut src = String::new();
        for fn_idx in 0..5 {
            let _ = writeln!(
                src,
                "export function check_{file_idx}_{fn_idx}(a: string, b: string, groups: string[][]) {{\n  const flat = groups.map((g) => g).flat();\n  return a == b ? flat.join(',') : 'diff_{file_idx}_{fn_idx}';\n}}"
            );
        }
        let rel = format!("src/module_{file_idx}.ts");
        write(td.path(), &rel, &src);
        let _ = writeln!(index, "export * from './module_{file_idx}';");
    }
    write(td.path(), "src/index.ts", &index);

    let json_out = slopzero(td.path(), &["--format", "json", "--fail-on", "none"]);
    assert_eq!(code(&json_out), 0, "stderr: {}", String::from_utf8_lossy(&json_out.stderr));
    let expected_json: Value = serde_json::from_slice(&json_out.stdout).unwrap();
    let finding_count = expected_json["findings"].as_array().unwrap().len();
    assert!(finding_count >= 50, "expected >= 50 findings in fixture, got {finding_count}");

    let html_out = slopzero(td.path(), &["--format", "html", "--fail-on", "none"]);
    assert_eq!(code(&html_out), 0, "stderr: {}", String::from_utf8_lossy(&html_out.stderr));
    let html = String::from_utf8(html_out.stdout).unwrap();

    assert!(!html.contains("<script type=\"application/json\" id=\"slopzero-data\">"));
    assert!(!html.contains("<script type=\"application/json\" id=\"slopzero-view\">"));

    let data_gz = extract_script(&html, "<script type=\"application/gzip+base64\" id=\"slopzero-data-gz\">");
    let view_gz = extract_script(&html, "<script type=\"application/gzip+base64\" id=\"slopzero-view-gz\">");

    let decoded_data = decode_gzip_base64_json(data_gz);
    let decoded_view = decode_gzip_base64_json(view_gz);
    assert_eq!(strip_timings(decoded_data.clone()), strip_timings(expected_json));
    assert!(decoded_view["paths"].is_object() && decoded_view["rows"].is_array());

    let raw_payload_bytes = serde_json::to_string(&decoded_data).unwrap().len() + serde_json::to_string(&decoded_view).unwrap().len();
    let compact_payload_bytes = data_gz.len() + view_gz.len();
    assert!(
        compact_payload_bytes * 5 < raw_payload_bytes,
        "expected >80% payload shrink: raw={raw_payload_bytes}B, compact={compact_payload_bytes}B"
    );
    assert!(html.contains("<section id=\"problems\"><noscript>"));
}

#[test]
fn removed_compact_flag_is_rejected_with_exit_2() {
    let td = TempDir::new().unwrap();
    write(td.path(), "src/ok.ts", "export function add(a: number, b: number) { return a + b }\n");

    let out = slopzero(td.path(), &["--format", "html", "--compact"]);
    assert_eq!(code(&out), 2, "expected exit 2 for removed --compact flag");
}
