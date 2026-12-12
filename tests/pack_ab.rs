//! Packs A and B: the checker gate, and one finding per fact where another detector sees it too.

mod support;

use support::{json, write};
use tempfile::TempDir;

/// The `(path, line)` of each finding of `rule` in a project of `files`.
fn found(files: &[(&str, &str)], rule: &str) -> Vec<(String, u64)> {
    let td = TempDir::new().unwrap();
    for (path, text) in files {
        write(td.path(), path, text);
    }
    let (_, report) = json(td.path(), &["--only", rule, "--fail-on", "none"]);
    let findings = report["findings"].as_array().unwrap().iter();
    findings.map(|f| (f["path"].as_str().unwrap().to_string(), f["span"]["line"].as_u64().unwrap())).collect()
}

const REASSIGNED: &str = "export function count(): number {\n  const total = 0\n  total = 1\n  return total\n}\n";

#[test]
fn a_typescript_file_gets_no_duplicate_of_ts2588() {
    let files = [
        ("checked.ts", REASSIGNED.to_string()),
        ("plain.js", REASSIGNED.replace(": number", "")),
        ("ts-check.js", format!("// @ts-check\n{}", REASSIGNED.replace(": number", ""))),
        ("nocheck.ts", format!("// @ts-nocheck\n{REASSIGNED}")),
    ];
    let files: Vec<(&str, &str)> = files.iter().map(|(p, t)| (*p, t.as_str())).collect();
    let mut found = found(&files, "immutable-binding-reassignment");
    found.sort();
    assert_eq!(found, [("nocheck.ts".to_string(), 4), ("plain.js".to_string(), 3)]);
}

#[test]
fn an_async_promise_executor_is_reported_once() {
    let td = TempDir::new().unwrap();
    let text = "export function load(read: () => Promise<string>): Promise<string> {\n  return new Promise(async (resolve) => resolve(await read()))\n}\n";
    write(td.path(), "load.ts", text);
    let (_, report) = json(td.path(), &["--fail-on", "none"]);
    let on_line_2: Vec<&str> =
        report["findings"].as_array().unwrap().iter().filter(|f| f["span"]["line"] == 2).map(|f| f["rule"].as_str().unwrap()).collect();
    assert_eq!(on_line_2, ["async-promise-executor"]);
}
