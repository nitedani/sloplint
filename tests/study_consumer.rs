//! End-to-end tests for `--study consumers` (Invisible Customer absent-consumer
//! TypeScript regression synthesis).

mod support;

use serde_json::Value;
use support::{code, commit, json, repo, slopzero, write};

const VIKE_BASE: &str = r#"export type AbortRender = Error
export function render(url: string): AbortRender
export function render(statusCode: 401 | 403 | 404 | 429 | 500 | 503): AbortRender
export function render(arg: string | number): AbortRender {
  return new Error(String(arg))
}
"#;

const VIKE_HEAD: &str = r#"export type AbortRender = Error
export function render(statusCode: 401 | 403 | 404 | 429 | 500 | 503): AbortRender
export function render(url: string): AbortRender
export function render(arg: string | number, _extra?: boolean): AbortRender {
  return new Error(String(arg))
}
"#;

fn metric<'a>(case: &'a Value, name: &str) -> Option<&'a str> {
    case["summary_metrics"].as_array()?.iter().find_map(|pair| (pair[0].as_str() == Some(name)).then(|| pair[1].as_str()).flatten())
}

fn extract_script<'a>(html: &'a str, tag_open: &str) -> &'a str {
    html.split_once(tag_open).unwrap_or_else(|| panic!("missing {tag_open}")).1.split_once("</script>").unwrap().0
}

#[test]
fn vike_overload_reorder_synthesizes_ts2322_consumer_despite_mutual_assignability() {
    let td = repo(&[("package.json", r#"{"name":"vike-demo","private":true,"type":"module"}"#), ("src/abort.ts", VIKE_BASE)]);
    write(td.path(), "src/abort.ts", VIKE_HEAD);
    commit(td.path(), "reorder render overloads");

    let (exit, report) = json(td.path(), &["--diff", "HEAD~1..HEAD", "--study", "consumers"]);
    assert_eq!(exit, 0);
    assert_eq!(report["study"], "consumers");
    let cases = report["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1, "expected 1 consumer case: {report}");

    let case = &cases[0];
    assert_eq!(case["study"], "consumers");
    assert_eq!(case["status"], "witness");
    assert_eq!(metric(case, "Mutually assignable"), Some("yes"), "case: {case}");
    assert_eq!(metric(case, "Direct calls unchanged"), Some("8/8"), "case: {case}");
    assert_eq!(metric(case, "Breaking consumer"), Some("TS2322"), "case: {case}");

    let headline = case["headline"].as_str().unwrap();
    assert!(headline.contains("TS2322"), "headline: {headline}");
    assert!(headline.contains("mutually assignable"), "headline: {headline}");

    // Lost status code literals include 404 (plus all 6 status literals).
    let observations = case["observations"].as_array().unwrap();
    let lost_line = observations
        .iter()
        .filter_map(Value::as_str)
        .find(|line| line.contains("Parameters<typeof render>[0] lost:"))
        .unwrap_or_else(|| panic!("missing lost parameter observation: {observations:?}"));
    for status in ["401", "403", "404", "429", "500", "503"] {
        assert!(lost_line.contains(status), "missing {status} in {lost_line}");
    }

    // Interactive JSON matches studyOps.buildConsumersLab contract with both passing direct call
    // and failing Parameters/wrapper scenarios.
    let interactive = &case["interactive"];
    assert_eq!(interactive["kind"], "consumers");
    assert!(interactive["base_code"].as_str().unwrap().contains("render(url: string)"));
    assert!(interactive["head_code"].as_str().unwrap().contains("render(statusCode:"));
    let scenarios = interactive["scenarios"].as_array().expect("scenarios");
    let direct = scenarios.iter().find(|s| s["id"] == "direct-call").expect("direct-call scenario");
    assert_eq!(direct["base_ok"], true);
    assert_eq!(direct["head_ok"], true);
    assert_eq!(direct["base_status"], "OK");
    assert_eq!(direct["head_status"], "OK");

    let failing = scenarios.iter().find(|s| s["default"] == true).expect("default failing scenario");
    assert_eq!(failing["base_ok"], true);
    assert_eq!(failing["head_ok"], false);
    assert_eq!(failing["base_status"], "OK");
    assert_eq!(failing["head_status"], "TS2322");
    assert!(failing["consumer_code"].as_str().unwrap().contains("Parameters<typeof render>[0]"));
    assert!(failing["diagnostic"].as_str().unwrap().starts_with("TS2322:"));

    let wrapper = scenarios.iter().find(|s| s["id"] == "wrap-fn").expect("wrap-fn scenario");
    assert_eq!(wrapper["base_ok"], true);
    assert_eq!(wrapper["head_ok"], false);
    assert!(wrapper["consumer_code"].as_str().unwrap().contains("Parameters<typeof render>"));
}

#[test]
fn body_only_change_produces_zero_consumer_regressions() {
    let base_src = r#"export type AbortRender = Error
export function render(url: string): AbortRender
export function render(statusCode: 401 | 404): AbortRender
export function render(arg: string | number): AbortRender {
  return new Error(String(arg))
}

export function formatId(id: number): string {
  return `id:${id}`
}
"#;
    let head_src = r#"export type AbortRender = Error
export function render(url: string): AbortRender
export function render(statusCode: 401 | 404): AbortRender
export function render(arg: string | number, _internalFlag?: boolean): AbortRender {
  const prefix = _internalFlag ? "!" : ""
  return new Error(prefix + String(arg))
}

export function formatId(id: number): string {
  return ["id", String(id)].join(":")
}
"#;
    let td = repo(&[("package.json", r#"{"name":"body-only","private":true,"type":"module"}"#), ("src/api.ts", base_src)]);
    write(td.path(), "src/api.ts", head_src);
    commit(td.path(), "body-only refactor");

    let (exit, report) = json(td.path(), &["--diff", "HEAD~1..HEAD", "--study", "consumers"]);
    assert_eq!(exit, 0);
    assert_eq!(report["cases"], serde_json::json!([]), "body-only edit should produce 0 cases: {report}");
}

#[test]
fn reexported_function_through_barrel_and_package_entry_synthesizes_cleanly() {
    let td = repo(&[
        ("package.json", r#"{"name":"vike-pkg","private":true,"type":"module","exports":{"./abort":"./src/abort.ts"}}"#),
        ("src/internal/abort.ts", VIKE_BASE),
        ("src/abort.ts", "export { render } from './internal/abort'\n"),
    ]);
    write(td.path(), "src/internal/abort.ts", VIKE_HEAD);
    commit(td.path(), "reorder re-exported render");

    let (exit, report) = json(td.path(), &["--diff", "HEAD~1..HEAD", "--study", "consumers"]);
    assert_eq!(exit, 0);
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "should deduplicate barrel + declaring file into 1 case: {report}");

    let case = &cases[0];
    assert_eq!(metric(case, "Mutually assignable"), Some("yes"));
    assert_eq!(metric(case, "Breaking consumer"), Some("TS2322"));
    assert!(
        case["input"].as_str().unwrap().contains(r#"from "vike-pkg/abort""#),
        "expected package entry import in consumer: {}",
        case["input"]
    );
    assert!(case["sites"].as_array().unwrap().len() >= 2, "expected declaration site and re-export site: {}", case["sites"]);
}

#[test]
fn missing_declaration_and_bad_import_never_count_as_consumer_regression() {
    let base_src = r#"export { ghost } from './does-not-exist'
export function ok(x: string): string {
  return x
}
"#;
    let head_src = r#"export { ghost } from './still-missing'
export function ok(x: string): string {
  return x.trim()
}
"#;
    let td = repo(&[("package.json", r#"{"name":"bad-import","private":true,"type":"module"}"#), ("src/broken.ts", base_src)]);
    write(td.path(), "src/broken.ts", head_src);
    commit(td.path(), "broken re-export");

    let (exit, report) = json(td.path(), &["--diff", "HEAD~1..HEAD", "--study", "consumers"]);
    assert_eq!(exit, 0);
    assert_eq!(report["cases"], serde_json::json!([]), "unresolved import must not trigger regression: {report}");

    // Also test a changed signature whose own file imports an unresolved external module.
    write(
        td.path(),
        "src/broken_dep.ts",
        "import type { Missing } from 'nonexistent-pkg-xyz'\nexport function run(x: Missing | string): void {}\n",
    );
    commit(td.path(), "add file with missing dep");
    write(
        td.path(),
        "src/broken_dep.ts",
        "import type { Missing } from 'nonexistent-pkg-xyz'\nexport function run(x: Missing | number): void {}\n",
    );
    commit(td.path(), "change file with missing dep");

    let (exit2, report2) = json(td.path(), &["--diff", "HEAD~1..HEAD", "--study", "consumers"]);
    assert_eq!(exit2, 0);
    for case in report2["cases"].as_array().unwrap() {
        let diag = metric(case, "Breaking consumer").unwrap_or("");
        assert_ne!(diag, "TS2307", "TS2307 must never be reported as a breaking consumer: {case}");
        assert_ne!(diag, "TS2305", "TS2305 must never be reported as a breaking consumer: {case}");
    }
}

#[test]
fn html_end_to_end_embeds_valid_consumers_study_report() {
    let td = repo(&[("package.json", r#"{"name":"html-demo","private":true,"type":"module"}"#), ("src/abort.ts", VIKE_BASE)]);
    write(td.path(), "src/abort.ts", VIKE_HEAD);
    commit(td.path(), "reorder for html");

    let out = slopzero(td.path(), &["--diff", "HEAD~1..HEAD", "--study", "consumers", "--format", "html"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let html = String::from_utf8(out.stdout).unwrap();
    assert!(html.contains("<noscript>"));
    assert!(html.contains("TS2322"));

    let embedded = extract_script(&html, r#"<script type="application/json" id="slopzero-data">"#);
    let parsed: Value = serde_json::from_str(embedded).expect("valid embedded StudyReport JSON");
    assert_eq!(parsed["version"], 1);
    assert_eq!(parsed["study"], "consumers");
    let cases = parsed["cases"].as_array().expect("cases");
    assert_eq!(cases.len(), 1);
    assert_eq!(cases[0]["interactive"]["kind"], "consumers");
    let scenarios = cases[0]["interactive"]["scenarios"].as_array().unwrap();
    assert!(scenarios.len() >= 2, "expected passing and failing scenarios: {scenarios:?}");
}
