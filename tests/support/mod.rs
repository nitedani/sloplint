//! Helpers every integration test file shares: run the binary, read its JSON, build git repositories.
#![allow(dead_code, reason = "each test file uses some of the helpers")]

use std::fs;
use std::path::Path;
use std::process::{Command, Output};
use tempfile::TempDir;

pub fn write(root: &Path, rel: &str, text: &str) {
    let path = root.join(rel);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

pub fn slopzero(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_slopzero")).current_dir(dir).args(args).output().unwrap()
}

pub fn code(out: &Output) -> i32 {
    out.status.code().unwrap()
}

pub fn json(dir: &Path, args: &[&str]) -> (i32, serde_json::Value) {
    let out = slopzero(dir, &[args, &["--format", "json"]].concat());
    let value = serde_json::from_slice(&out.stdout)
        .unwrap_or_else(|e| panic!("{e}: {}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)));
    (code(&out), value)
}

pub fn rules(report: &serde_json::Value) -> Vec<String> {
    report["findings"].as_array().unwrap().iter().map(|f| f["rule"].as_str().unwrap().to_string()).collect()
}

pub fn git(dir: &Path, args: &[&str]) {
    let out = Command::new("git").current_dir(dir).args(args).output().unwrap();
    assert!(out.status.success(), "git {args:?}: {}", String::from_utf8_lossy(&out.stderr));
}

/// A repo whose `main` holds `files`, with a `feature` branch checked out.
pub fn repo(files: &[(&str, &str)]) -> TempDir {
    let td = TempDir::new().unwrap();
    git(td.path(), &["init", "-q", "-b", "main"]);
    git(td.path(), &["config", "user.name", "t"]);
    git(td.path(), &["config", "user.email", "t@example.com"]);
    for (path, text) in files {
        write(td.path(), path, text);
    }
    commit(td.path(), "base");
    git(td.path(), &["checkout", "-q", "-b", "feature"]);
    td
}

pub fn commit(dir: &Path, message: &str) {
    git(dir, &["add", "-A"]);
    git(dir, &["commit", "-q", "--allow-empty", "-m", message]);
}
