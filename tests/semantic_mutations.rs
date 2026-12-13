//! Exercise the published CLI with real callers, detached revisions and observable mutations.

mod support;

use std::path::Path;
use std::process::Command;
use support::{code, commit, git, json, repo, rules, slopzero, write};
use tempfile::TempDir;

const SAVE: &str = "export async function save() { throw new Error('offline') }\n";
const LOAD: &str = "export function load(read: () => string) { try { return read() } finally { return null } }\n";
const FILTER: &str = "floating-promise,finally-overrides-error,array-callback-extra-args";

fn callers(dir: &Path, api: &str, client: &str, reversed: bool) {
    let save = format!("import {{ save }} from './{api}'\nexport function submit() {{ save() }}\n");
    let numbers = "export function numbers(texts: string[]) { return texts.map(parseInt) }\n";
    let functions = if reversed { format!("{numbers}{LOAD}") } else { format!("{LOAD}{numbers}") };
    write(dir, &format!("{api}.ts"), SAVE);
    write(dir, &format!("{client}.ts"), &(save + &functions));
}

#[test]
fn scheduling_file_order_and_declaration_order_preserve_diagnostics() {
    let td = TempDir::new().unwrap();
    let dir = td.path();
    callers(dir, "a", "z", false);
    let scan = |workers: &str| {
        let out = Command::new(env!("CARGO_BIN_EXE_slopzero"))
            .current_dir(dir)
            .env("RAYON_NUM_THREADS", workers)
            .args(["--format", "json", "--fail-on", "none"])
            .output()
            .unwrap();
        assert_eq!(code(&out), 0, "{}", String::from_utf8_lossy(&out.stderr));
        out.stdout
    };
    let strip_timing = |bytes: &[u8]| -> serde_json::Value {
        let mut v: serde_json::Value = serde_json::from_slice(bytes).unwrap();
        if let Some(b) = v.pointer_mut("/plan/budget") {
            b["analysis_ms"] = serde_json::json!(0);
            b["planning_ms"] = serde_json::json!(0);
        }
        v
    };
    let one = scan("1");
    assert_eq!(strip_timing(&one), strip_timing(&scan("3")));
    let diagnostics = |bytes: &[u8]| {
        let report: serde_json::Value = serde_json::from_slice(bytes).unwrap();
        let mut findings: Vec<_> = report["findings"]
            .as_array()
            .unwrap()
            .iter()
            .map(|f| (f["rule"].to_string(), f["priority"].to_string(), f["message"].to_string(), f["measure"].to_string()))
            .collect();
        findings.sort();
        findings
    };
    let expected = diagnostics(&one);
    let mut found = rules(&serde_json::from_slice(&one).unwrap());
    found.sort();
    assert_eq!(found, ["array-callback-extra-args", "async-without-await", "finally-overrides-error", "floating-promise"]);
    for (api, client, reversed) in [("z", "a", false), ("a", "z", true)] {
        callers(dir, api, client, reversed);
        assert_eq!(expected, diagnostics(&scan("3")));
    }
}

fn mutation(rule: &str, safe: &str, before: &str, after: &str) {
    let td = repo(&[("api.ts", SAVE), ("index.ts", "export { save } from './api'\n"), ("run.ts", safe)]);
    let dir = td.path();
    let args = ["--only", rule, "--fail-on", "p4"];
    let check = |expected: &[&str]| {
        let (exit, report) = json(dir, &args);
        assert_eq!(rules(&report), expected, "{report}");
        assert_eq!(exit, i32::from(!expected.is_empty()));
    };
    check(&[]);
    assert_eq!(safe.matches(before).count(), 1);
    write(dir, "run.ts", &safe.replace(before, after));
    check(&[rule]);
    write(dir, "run.ts", safe);
    check(&[]);
}

#[test]
fn semantic_mutations_flip_the_expected_rule_and_repair_withdraws_it() {
    mutation("floating-promise", "import { save } from './index'\nexport function submit() { return save() }\n", "return save()", "save()");
    mutation(
        "array-callback-extra-args",
        "export function numbers(texts: string[]) { return texts.map(x => parseInt(x, 10)) }\n",
        "x => parseInt(x, 10)",
        "parseInt",
    );
    mutation(
        "finally-overrides-error",
        "export function load(read: () => string, close: () => void) { try { return read() } finally { close() } }\n",
        "close()",
        "return null",
    );
}

#[test]
fn detached_hook_uses_the_named_commits_and_preserves_filters_across_formats() {
    let td = repo(&[("api.ts", SAVE)]);
    let dir = td.path();
    callers(dir, "api", "client", false);
    commit(dir, "drop a promise and override an exception");
    git(dir, &["checkout", "--detach", "-q", "feature"]);
    write(dir, "client.ts", "export const clean = true\n");
    let hook = |spec: &str, extra: &[&str]| slopzero(dir, &[&["--diff", spec, "--fail-on", "error"][..], extra, &["."]].concat());
    assert_eq!(code(&hook("main..main", &[])), 0);
    assert_eq!(code(&hook("main..HEAD", &[])), 1);
    assert_eq!(code(&hook("missing..HEAD", &[])), 2);
    assert_eq!(code(&hook("main..HEAD", &["--rule", "missing-rule"])), 2);
    assert_eq!(code(&hook("main..HEAD", &["--only", "no-such-rule"])), 2);
    assert_eq!(code(&hook("main..HEAD", &["--only", "nested-ternary"])), 0);
    for format in ["json", "sarif", "text", "html"] {
        let out = hook("main..HEAD", &["--only", FILTER, "--format", format]);
        assert_eq!(code(&out), 1, "{format}: {}", String::from_utf8_lossy(&out.stderr));
        let body = String::from_utf8(out.stdout).unwrap();
        match format {
            "json" => {
                let mut found = rules(&serde_json::from_str(&body).unwrap());
                found.sort();
                assert_eq!(found, ["array-callback-extra-args", "finally-overrides-error", "floating-promise"]);
            }
            "sarif" => {
                let report: serde_json::Value = serde_json::from_str(&body).unwrap();
                assert_eq!(report["runs"][0]["results"].as_array().unwrap().len(), 3);
            }
            "html" => assert!(body.starts_with("<!doctype html>") && body.contains("client.ts")),
            _ => assert!(body.contains("client.ts") && body.matches("P1[").count() == 3, "{body}"),
        }
    }
    let version = slopzero(dir, &["--version"]);
    assert_eq!(code(&version), 0);
    let sha = Command::new("git").args(["rev-parse", "--short", "HEAD"]).output().unwrap();
    assert!(sha.status.success());
    assert!(String::from_utf8_lossy(&version.stdout).contains(&format!("({})", String::from_utf8_lossy(&sha.stdout).trim())));
}

#[test]
fn invalid_policy_or_inaccessible_root_is_never_clean() {
    let td = repo(&[("clean.ts", "export const value = 1\n")]);
    let dir = td.path();
    std::fs::write(dir.join(".slopzero.toml"), [0xff, 0xfe]).unwrap();
    assert_eq!(code(&slopzero(dir, &[])), 2);
    write(dir, ".slopzero.toml", "[rules\n");
    commit(dir, "break policy");
    assert_eq!(code(&slopzero(dir, &["--diff", "main..HEAD", "--fail-on", "error"])), 2);
    std::fs::remove_file(dir.join(".slopzero.toml")).unwrap();
    assert_eq!(code(&slopzero(dir, &["absent"])), 2);
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink("loop", dir.join("loop")).unwrap();
        assert_eq!(code(&slopzero(dir, &["loop"])), 2);
    }
}
