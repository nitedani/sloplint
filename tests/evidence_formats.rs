//! Published schema and byte offsets at the CLI boundary.
mod support;
use serde_json::Value;

fn embedded(html: &str) -> Value {
    let data = html.split_once("<script type=\"application/json\" id=\"slopzero-data\">").unwrap().1.split_once("</script>").unwrap().0;
    serde_json::from_str(data).unwrap()
}

#[test]
fn source_cannot_close_the_data_element() {
    let dir = tempfile::tempdir().unwrap();
    let source = "export function check(a: string, b: string) { return a == b ? '</script><img src=x>' : '' }\n";
    support::write(dir.path(), "src/script.ts", source);
    let html = String::from_utf8(support::slopzero(dir.path(), &["--only", "loose-equality", "--format", "html"]).stdout).unwrap();
    assert!(!html.contains("</script><img"));
    assert!(html.contains("\\u003c/script>"));
    assert_eq!(embedded(&html)["rows"][0][4], source.trim_end());
}

#[test]
fn suffixes_disambiguate_case_and_repeated_basenames() {
    let dir = tempfile::tempdir().unwrap();
    let source = "export function check(a: string, b: string) { return a == b }\n";
    for path in ["a/shared/path.ts", "b/shared/path.ts", "b/other/path.ts", "δ/Case.ts", "δ/case.ts", "rtl/مرحبا.ts"] {
        support::write(dir.path(), path, source);
    }
    let html = String::from_utf8(support::slopzero(dir.path(), &["--only", "loose-equality", "--format", "html"]).stdout).unwrap();
    let data = embedded(&html);
    assert_eq!(data["paths"]["a/shared/path.ts"], "a/shared/path.ts");
    assert_eq!(data["paths"]["b/shared/path.ts"], "b/shared/path.ts");
    assert_eq!(data["paths"]["b/other/path.ts"], "other/path.ts");
    assert_eq!(data["paths"]["δ/Case.ts"], "δ/Case.ts");
    assert_eq!(data["paths"]["δ/case.ts"], "δ/case.ts");
    assert_eq!(data["paths"]["rtl/مرحبا.ts"], "مرحبا.ts");
    assert_eq!(data["rows"].as_array().unwrap().len(), 6);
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
    for name in ["patches", "certificates", "constraints", "coverage"] {
        assert!(json["plan"].get(name).is_some());
    }
    let html = embedded(&render("html"));
    assert_eq!(html["findings"][0], *result);
    assert_eq!(html["plan"], json["plan"]);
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
    let table = &json["plan"]["patches"];
    assert_eq!(embedded(&render("html"))["plan"]["patches"], *table);
    assert_eq!(sarif["runs"][0]["properties"]["plan"]["patches"], *table);
    let end = &json["plan"]["endstate"];
    assert_eq!(end["zero_regressions"], true);
    assert_eq!(end["filesChanged"], 1);
    assert_eq!(end["patchId"], table[0]["id"]);
    assert_eq!(json["plan"]["constraintVersion"], 2);
    assert!(json["moves"][0]["explanation"].as_str().unwrap().contains("file changed"));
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
