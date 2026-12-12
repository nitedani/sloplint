//! Runs every case under `tests/corpus/<rule>/{tp,fp}/` and asserts its exact finding set. A
//! `// ^ rule-id [rule-id…]` comment, or `<!-- ^ rule-id -->` in Markdown, expects one finding of
//! each rule starting on the line above.
//! A case is a file or a directory, copied alone into an empty root; a directory's own
//! `.slopzero.toml` becomes the root's.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const CONFIG: &str = ".slopzero.toml";

fn sorted_entries(dir: &Path) -> Vec<PathBuf> {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    entries.sort();
    entries
}

fn copy(from: &Path, to: &Path) {
    if from.is_dir() {
        fs::create_dir_all(to).unwrap();
        for entry in sorted_entries(from) {
            copy(&entry, &to.join(entry.file_name().unwrap()));
        }
    } else {
        fs::copy(from, to).unwrap();
    }
}

fn files(root: &Path, dir: &Path, out: &mut Vec<(String, String)>) {
    for entry in sorted_entries(dir) {
        if entry.is_dir() {
            files(root, &entry, out);
        } else if let Ok(text) = fs::read_to_string(&entry) {
            let rel = entry.strip_prefix(root).unwrap().to_string_lossy().replace('\\', "/");
            out.push((rel, text));
        }
    }
}

type FindingSet = BTreeMap<(String, u64, String), usize>;

fn expected(root: &Path) -> FindingSet {
    let mut set = FindingSet::new();
    let mut all = Vec::new();
    files(root, root, &mut all);
    for (path, text) in all {
        for (index, line) in text.lines().enumerate() {
            let Some((_, ids)) = line.split_once("// ^ ").or_else(|| line.split_once("<!-- ^ ")) else { continue };
            let ids = ids.trim_end().trim_end_matches("-->");
            for id in ids.split_whitespace() {
                *set.entry((path.clone(), index as u64, id.to_string())).or_default() += 1;
            }
        }
    }
    set
}

fn actual(root: &Path) -> FindingSet {
    let out = Command::new(env!("CARGO_BIN_EXE_slopzero")).arg(root).args(["--format", "json", "--fail-on", "none"]).output().unwrap();
    assert!(out.status.success(), "slopzero failed: {}", String::from_utf8_lossy(&out.stderr));
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let mut set = FindingSet::new();
    for f in report["findings"].as_array().unwrap() {
        let key = (f["path"].as_str().unwrap().to_string(), f["span"]["line"].as_u64().unwrap(), f["rule"].as_str().unwrap().to_string());
        *set.entry(key).or_default() += 1;
    }
    set
}

#[test]
fn corpus() {
    let corpus = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/corpus");
    let mut failures = Vec::new();
    let mut cases = 0;
    for rule_dir in sorted_entries(&corpus) {
        let rule = rule_dir.file_name().unwrap().to_string_lossy().to_string();
        for side in ["tp", "fp"] {
            let dir = rule_dir.join(side);
            assert!(dir.is_dir(), "{rule} needs both tp/ and fp/ cases");
            for case in sorted_entries(&dir) {
                cases += 1;
                let root = tempfile::tempdir().unwrap();
                copy(&case, &root.path().join(case.file_name().unwrap()));
                if case.join(CONFIG).is_file() {
                    fs::copy(case.join(CONFIG), root.path().join(CONFIG)).unwrap();
                }
                let expected = expected(root.path());
                let has_rule = expected.keys().any(|(_, _, id)| *id == rule);
                if side == "tp" && !has_rule {
                    failures.push(format!("{}: a tp case must expect `{rule}`", case.display()));
                }
                if side == "fp" && has_rule {
                    failures.push(format!("{}: an fp case must not expect `{rule}`", case.display()));
                }
                let actual = actual(root.path());
                if actual != expected {
                    failures.push(format!("{}:\n  expected {expected:?}\n  actual   {actual:?}", case.display()));
                }
            }
        }
    }
    assert!(cases > 0, "no corpus cases found");
    assert!(failures.is_empty(), "{} of {cases} corpus cases failed:\n{}", failures.len(), failures.join("\n"));
}
