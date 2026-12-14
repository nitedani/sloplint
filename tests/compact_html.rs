//! End-to-end checks for `--format html --compact`: gzip+base64 payload shrinking,
//! exact JSON round-trip against `--format json`, and fail-fast exit 2 on non-HTML formats.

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
fn compact_html_shrinks_payload_and_roundtrips_json_identically() {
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
    let plain_html = String::from_utf8(html_out.stdout).unwrap();

    let compact_out = slopzero(td.path(), &["--format", "html", "--compact", "--fail-on", "none"]);
    assert_eq!(code(&compact_out), 0, "stderr: {}", String::from_utf8_lossy(&compact_out.stderr));
    let compact_html = String::from_utf8(compact_out.stdout).unwrap();

    assert!(plain_html.contains("<script type=\"application/json\" id=\"slopzero-data\">"));
    assert!(plain_html.contains("<script type=\"application/json\" id=\"slopzero-view\">"));
    assert!(!compact_html.contains("<script type=\"application/json\" id=\"slopzero-data\">"));
    assert!(!compact_html.contains("<script type=\"application/json\" id=\"slopzero-view\">"));

    let plain_data_raw = extract_script(&plain_html, "<script type=\"application/json\" id=\"slopzero-data\">");
    let plain_view_raw = extract_script(&plain_html, "<script type=\"application/json\" id=\"slopzero-view\">");
    let compact_data_gz = extract_script(&compact_html, "<script type=\"application/gzip+base64\" id=\"slopzero-data-gz\">");
    let compact_view_gz = extract_script(&compact_html, "<script type=\"application/gzip+base64\" id=\"slopzero-view-gz\">");

    let plain_payload_bytes = plain_data_raw.len() + plain_view_raw.len();
    let compact_payload_bytes = compact_data_gz.len() + compact_view_gz.len();
    let payload_pct = 100.0 * (plain_payload_bytes - compact_payload_bytes) as f64 / plain_payload_bytes as f64;
    let html_pct = 100.0 * (plain_html.len() - compact_html.len()) as f64 / plain_html.len() as f64;
    println!(
        "compact_html metrics: findings={finding_count}, payload {plain_payload_bytes}B -> {compact_payload_bytes}B (-{payload_pct:.1}%), html {}B -> {}B (-{html_pct:.1}%)",
        plain_html.len(),
        compact_html.len()
    );
    assert!(
        compact_html.len() < plain_html.len(),
        "compact HTML ({}) must be smaller than plain HTML ({})",
        compact_html.len(),
        plain_html.len()
    );
    assert!(
        compact_payload_bytes * 5 < plain_payload_bytes,
        "expected >80% payload shrink: plain={plain_payload_bytes}B, compact={compact_payload_bytes}B, plain_html={}B, compact_html={}B",
        plain_html.len(),
        compact_html.len()
    );

    let decoded_data = decode_gzip_base64_json(compact_data_gz);
    assert_eq!(strip_timings(decoded_data), strip_timings(expected_json));

    let plain_view: Value = serde_json::from_str(plain_view_raw).unwrap();
    let decoded_view = decode_gzip_base64_json(compact_view_gz);
    assert_eq!(decoded_view, plain_view);

    // Static <noscript> preview and inline script/styles remain intact.
    let plain_noscript = plain_html.split_once("<section id=\"problems\"><noscript>").unwrap().1.split_once("</noscript>").unwrap().0;
    let compact_noscript = compact_html.split_once("<section id=\"problems\"><noscript>").unwrap().1.split_once("</noscript>").unwrap().0;
    assert_eq!(compact_noscript, plain_noscript);
}

#[test]
fn compact_rejects_non_html_formats_with_exit_2() {
    let td = TempDir::new().unwrap();
    write(td.path(), "src/ok.ts", "export function add(a: number, b: number) { return a + b }\n");

    for args in
        [&["--compact"][..], &["--format", "text", "--compact"], &["--format", "json", "--compact"], &["--format", "sarif", "--compact"]]
    {
        let out = slopzero(td.path(), args);
        assert_eq!(code(&out), 2, "expected exit 2 for {args:?}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains("--compact is only supported with --format html"), "unexpected stderr for {args:?}: {stderr}");
    }
}
