//! Published schema and byte offsets at the CLI boundary.
mod support;
use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;

fn decode_gz_script(html: &str, marker: &str) -> Value {
    let encoded = html.split_once(marker).unwrap().1.split_once("</script>").unwrap().0;
    let raw = STANDARD.decode(encoded).expect("valid base64");
    serde_json::from_reader(GzDecoder::new(raw.as_slice())).expect("valid gzipped JSON")
}

fn embedded(html: &str) -> Value {
    decode_gz_script(html, "<script type=\"application/gzip+base64\" id=\"slopzero-data-gz\">")
}

fn embedded_view(html: &str) -> Value {
    decode_gz_script(html, "<script type=\"application/gzip+base64\" id=\"slopzero-view-gz\">")
}

fn strip_timings(mut value: Value) -> Value {
    if let Some(budget) = value.pointer_mut("/plan/budget") {
        budget["analysis_ms"] = serde_json::json!(0);
        budget["planning_ms"] = serde_json::json!(0);
    }
    value
}

#[test]
fn source_cannot_close_the_data_element() {
    let dir = tempfile::tempdir().unwrap();
    let source = "export function check(a: string, b: string) { return a == b ? '</script><img src=x>' : '' }\n";
    support::write(dir.path(), "src/script.ts", source);
    let html = String::from_utf8(support::slopzero(dir.path(), &["--only", "loose-equality", "--format", "html"]).stdout).unwrap();
    assert!(!html.contains("</script><img"));
    assert_eq!(embedded_view(&html)["rows"][0][0], source.trim_end());
}

#[test]
fn suffixes_disambiguate_case_and_repeated_basenames() {
    let dir = tempfile::tempdir().unwrap();
    let source = "export function check(a: string, b: string) { return a == b }\n";
    for path in ["a/shared/path.ts", "b/shared/path.ts", "b/other/path.ts", "δ/Case.ts", "δ/case.ts", "rtl/مرحبا.ts"] {
        support::write(dir.path(), path, source);
    }
    let html = String::from_utf8(support::slopzero(dir.path(), &["--only", "loose-equality", "--format", "html"]).stdout).unwrap();
    let view = embedded_view(&html);
    assert_eq!(view["paths"]["a/shared/path.ts"], "a/shared/path.ts");
    assert_eq!(view["paths"]["b/shared/path.ts"], "b/shared/path.ts");
    assert_eq!(view["paths"]["b/other/path.ts"], "other/path.ts");
    assert_eq!(view["paths"]["δ/Case.ts"], "δ/Case.ts");
    assert_eq!(view["paths"]["δ/case.ts"], "δ/case.ts");
    assert_eq!(view["paths"]["rtl/مرحبا.ts"], "مرحبا.ts");
    assert_eq!(view["rows"].as_array().unwrap().len(), 6);
}

#[test]
fn all_formats_include_the_actual_caught_value() {
    let dir = support::repo(&[(
        "src/read.ts",
        "import { fetchReport } from 'report-client'\nexport function load(id: string) {\n  return fetchReport(id).catch((reason: unknown) => {\n    if (reason) return { failed: true }\n    return { failed: false }\n  })\n}\n",
    )]);
    let render = |format: &str| {
        String::from_utf8(support::slopzero(dir.path(), &["--only", "falsy-caught-value", "--format", format]).stdout).unwrap()
    };
    let json: Value = serde_json::from_str(&render("json")).unwrap();
    assert_eq!(json["schema"], 6);
    let result = &json["findings"][0];
    assert_eq!(result["traceInput"], "throw null");
    assert!(result["trace"].is_array() && result["causeId"].is_string());
    for name in ["patches", "certificates", "constraints", "coverage", "budget"] {
        assert!(json["plan"].get(name).is_some());
    }
    let html = embedded(&render("html"));
    assert_eq!(strip_timings(html), strip_timings(json.clone()));
    let text = render("text");
    assert!(text.contains("Input   throw null") && text.contains("feature ") && !text.contains("worktree at"), "{text}");
    let sarif: Value = serde_json::from_str(&render("sarif")).unwrap();
    let issue = &sarif["runs"][0]["results"][0];
    assert_eq!(issue["properties"]["traceInput"], "throw null");
    let flow = &issue["codeFlows"][0]["threadFlows"][0];
    assert_eq!(flow["initialState"]["traceInput"]["text"], "throw null");
    assert_eq!(flow["locations"].as_array().unwrap().len(), result["trace"].as_array().unwrap().len());
}

#[test]
fn patch_bytes_apply_and_match_sarif_and_html() {
    let source = "export function used() { return '😀' }\r\nexport function unused(x: number) { return x * 2 }";
    let dir = support::repo(&[
        ("package.json", r#"{"name":"app","private":true,"main":"src/main.ts","type":"module"}"#),
        ("src/main.ts", "import { used } from './other'\nexport function main() { return used() }\n"),
        ("src/other.ts", source),
    ]);
    let render = |format: &str| String::from_utf8(support::slopzero(dir.path(), &["--format", format]).stdout).unwrap();
    let json: Value = serde_json::from_str(&render("json")).unwrap();
    let sarif: Value = serde_json::from_str(&render("sarif")).unwrap();
    let html = embedded(&render("html"));
    assert_eq!(strip_timings(html.clone()), strip_timings(json.clone()));
    let table = &json["plan"]["patches"];
    assert_eq!(html["plan"]["patches"], *table);
    assert_eq!(sarif["runs"][0]["properties"]["plan"]["patches"], *table);
    let end = &json["plan"]["endstate"];
    assert_eq!(end["zero_regressions"], true);
    assert_eq!(end["filesChanged"], 1);
    assert_eq!(end["patchId"], table[0]["id"]);
    assert_eq!(json["plan"]["constraintVersion"], 2);
    // The production importer uses the adjacent export, never the one removed.
    assert_eq!(json["moves"][0]["explanation"], "1 file changed");
    let file = &table[0]["files"][0];
    let mut diff = file["header"].as_str().unwrap().to_string();
    for hunk in file["hunks"].as_array().unwrap() {
        diff.push_str(hunk.as_str().unwrap())
    }
    assert!(render("text").contains(&diff));
    support::write(dir.path(), "edit.patch", &diff);
    support::git(dir.path(), &["apply", "edit.patch"]);
    let after = std::fs::read_to_string(dir.path().join("src/other.ts")).unwrap();
    assert!(after.contains("used() { return '😀' }") && !after.contains("unused"));
    let issue = sarif["runs"][0]["results"].as_array().unwrap().iter().find(|r| r["ruleId"] == "unused-export").unwrap();
    let replacement = &issue["fixes"][0]["artifactChanges"][0]["replacements"][0];
    let deleted = &replacement["deletedRegion"];
    let start = deleted["byteOffset"].as_u64().unwrap() as usize;
    let end = start + deleted["byteLength"].as_u64().unwrap() as usize;
    let mut fixed = source.to_owned();
    fixed.replace_range(start..end, replacement["insertedContent"]["text"].as_str().unwrap());
    assert_eq!(fixed, after);
}

#[test]
fn separate_operations_on_one_line_each_keep_the_more_specific_proof() {
    let dir = tempfile::tempdir().unwrap();
    let source =
        "export function read() { return [decodeURIComponent(location.hash.slice(1)), atob(localStorage.getItem('token') ?? '')] }\n";
    support::write(dir.path(), "src/read.ts", source);
    let (_, report) = support::json(dir.path(), &["--only", "partial-function-on-external-text"]);
    let findings = report["findings"].as_array().unwrap();
    assert_eq!(findings.len(), 2);
    assert_ne!(findings[0]["span"]["start"], findings[1]["span"]["start"]);
    assert!(findings.iter().all(|f| f["traceInput"] == "%" && f["message"].as_str().unwrap().contains("(breaks on")));
}

#[test]
fn the_actual_safe_caller_and_each_failing_caller_survive_every_format() {
    let dir = tempfile::tempdir().unwrap();
    let main = "import { read } from './read'\nread({user:{name:'ok'}})\ntry { read({}) } catch {}\nread({user:null})\n";
    support::write(dir.path(), "main.ts", main);
    support::write(dir.path(), "get.ts", "export function get(x: any) { return x.user }\n");
    support::write(dir.path(), "read.ts", "import { get } from './get'\nexport function read(x: any) { return get(x)!.name }\n");
    let run = |format: &str| {
        String::from_utf8(
            support::slopzero(dir.path(), &["--only", "null-deref-on-feasible-path", "--format", format, "--fail-on", "none"]).stdout,
        )
        .unwrap()
    };
    let json: Value = serde_json::from_str(&run("json")).unwrap();
    let rows = json["findings"].as_array().unwrap();
    assert_eq!(rows.len(), 2, "{rows:?}");
    let html = embedded(&run("html"));
    assert_eq!(json["findings"], html["findings"]);
    let text = run("text");
    let sarif: Value = serde_json::from_str(&run("sarif")).unwrap();
    for (i, f) in rows.iter().enumerate() {
        let input = f["traceInput"].as_str().unwrap();
        let receiver = if input == "read({})" {
            "undefined"
        } else {
            assert_eq!(input, "read({user:null})");
            "null"
        };
        let steps = f["trace"].as_array().unwrap();
        assert_eq!(steps[0]["path"], "main.ts");
        assert!(steps.iter().any(|s| s["path"] == "get.ts"));
        assert_eq!(steps.last().unwrap()["changes"]["receiver"], receiver);
        assert!(f["evidence"]["reason"].as_str().unwrap().contains(receiver));
        let safe = &f["evidence"]["safe"];
        assert_eq!(safe["traceInput"], "read({user:{name:'ok'}})");
        assert_eq!(safe["trace"].as_array().unwrap().last().unwrap()["changes"]["receiver"], "object");
        assert!(text.contains(input) && text.contains("Safe case"));
        let flows = &sarif["runs"][0]["results"][i]["codeFlows"][0]["threadFlows"];
        assert_eq!(flows[0]["initialState"]["traceInput"]["text"], input);
        assert_eq!(flows[1]["initialState"]["traceInput"]["text"], safe["traceInput"]);
    }
    support::write(dir.path(), "main.ts", "import { read } from './read'\nread({user:undefined})\n");
    let single: Value = serde_json::from_str(&run("json")).unwrap();
    assert_eq!(single["findings"][0]["key"], rows[0]["key"]);
    assert_eq!(single["findings"][0]["evidence"]["safe"], Value::Null);
}

#[test]
fn html_data_matches_json_whole_document_including_cycle_plan() {
    let dir = support::repo(&[
        ("package.json", r#"{"name":"app","private":true,"main":"src/main.ts","type":"module"}"#),
        ("src/main.ts", "import { a } from './a'\nimport { b } from './b'\nexport function main() { return [a(), b()] }\n"),
        ("src/a.ts", "import { helperB } from './b'\nexport function helperA() { return 1 }\nexport function a() { return helperB() }\n"),
        ("src/b.ts", "import { helperA } from './a'\nexport function helperB() { return 2 }\nexport function b() { return helperA() }\n"),
    ]);
    let render =
        |format: &str| String::from_utf8(support::slopzero(dir.path(), &["--format", format, "--fail-on", "none"]).stdout).unwrap();
    let json: Value = serde_json::from_str(&render("json")).unwrap();
    let html = embedded(&render("html"));
    assert_eq!(strip_timings(html), strip_timings(json.clone()));
    assert!(!json["moves"].as_array().unwrap().is_empty(), "expected cycle refactor moves: {json}");
}

#[test]
fn clears_indices_preserve_twin_key_occurrences_and_match_findings_cured() {
    let dir = support::repo(&[
        ("package.json", r#"{"name":"twins","private":true,"main":"src/main.ts","type":"module"}"#),
        ("src/main.ts", "import { used } from './other'\nexport function main() { return used() }\n"),
        (
            "src/other.ts",
            "export function used() { return 1 }\nexport function unused(x: unknown): [\n  any,\n  any,\n] {\n  return [x, x]\n}\n",
        ),
    ]);
    let render =
        |format: &str| String::from_utf8(support::slopzero(dir.path(), &["--format", format, "--fail-on", "none"]).stdout).unwrap();
    let json: Value = serde_json::from_str(&render("json")).unwrap();
    let html = embedded(&render("html"));
    assert_eq!(strip_timings(html), strip_timings(json.clone()));

    let findings = json["findings"].as_array().unwrap();
    let any_indices: Vec<usize> =
        findings.iter().filter(|f| f["rule"] == "any-type").map(|f| f["index"].as_u64().unwrap() as usize).collect();
    assert_eq!(any_indices.len(), 2, "expected two twin any-type findings: {findings:?}");
    assert_eq!(
        findings[any_indices[0]]["key"], findings[any_indices[1]]["key"],
        "expected twin any-type findings in the same function to share a key"
    );

    let moves = json["moves"].as_array().unwrap();
    let included = json["plan"]["endstate"]["included"].as_array().unwrap();
    let nodes = json["plan"]["dag"]["nodes"].as_array().unwrap();
    let mut cleared_indices = std::collections::BTreeSet::new();
    let mut cleared_keys = std::collections::BTreeSet::new();
    for node_id in included {
        let mv_idx = nodes[node_id.as_u64().unwrap() as usize]["move"].as_u64().unwrap() as usize;
        let mv = &moves[mv_idx];
        let indices: Vec<usize> = mv["clearsIndices"].as_array().unwrap().iter().map(|v| v.as_u64().unwrap() as usize).collect();
        let keys: Vec<&str> = mv["clears"].as_array().unwrap().iter().map(|v| v.as_str().unwrap()).collect();
        assert_eq!(indices.len(), keys.len(), "clearsIndices and clears must stay aligned");
        for (&idx, &k) in indices.iter().zip(&keys) {
            assert_eq!(findings[idx]["key"].as_str().unwrap(), k);
            cleared_indices.insert(idx);
            cleared_keys.insert(k.to_string());
        }
    }
    assert!(any_indices.iter().all(|i| cleared_indices.contains(i)), "both twin indices cleared: {cleared_indices:?}");
    assert!(cleared_indices.len() > cleared_keys.len(), "twin key collapses in key set but stays distinct in clearsIndices");
    assert_eq!(json["plan"]["endstate"]["findings_cured"].as_u64().unwrap() as usize, cleared_indices.len());
}
