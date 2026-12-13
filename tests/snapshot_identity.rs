//! A scan reads one revision, regardless of which paths name it or which worker visits it first.

mod support;

use std::process::Command;
use support::{commit, json, repo, rules, write};
use tempfile::TempDir;

#[test]
fn the_last_statement_of_a_large_file_is_checked_with_and_without_git() {
    let source = format!("/*{}*/\nexport const x = 1 +;\n", " ".repeat(2 << 20));
    let plain = TempDir::new().unwrap();
    write(plain.path(), "big.ts", &source);
    let tree = repo(&[]);
    write(tree.path(), "big.ts", &source);
    commit(tree.path(), "large source");
    write(tree.path(), "big.ts", "export const x = 1\n");
    for (root, args) in [(plain.path(), &[][..]), (tree.path(), &["--diff", "main..HEAD"][..])] {
        let (code, report) = json(root, args);
        assert_eq!(code, 1, "{report}");
        assert_eq!(rules(&report), ["parse-error"]);
        assert_eq!(report["findings"][0]["path"], "big.ts");
        assert_eq!(report["files"]["skipped"], serde_json::json!([]));
    }
}

#[test]
fn a_new_worktree_file_cannot_satisfy_an_old_import() {
    let td = repo(&[]);
    write(td.path(), "main.ts", "import { x } from './later'\nexport const y = x\n");
    commit(td.path(), "missing import");
    write(td.path(), "later.ts", "export const x = 1\n");
    let (_, old) = json(td.path(), &["--diff", "main..HEAD", "--only", "unresolved-import"]);
    assert_eq!(rules(&old), ["unresolved-import"]);
    assert!(rules(&json(td.path(), &["--only", "unresolved-import"]).1).is_empty());
}

#[cfg(unix)]
#[test]
fn aliases_share_a_declaration_and_findings_keep_the_real_source_path() {
    let td = TempDir::new().unwrap();
    write(td.path(), "real.ts", "export function read() { return 1 }\n");
    std::os::unix::fs::symlink("real.ts", td.path().join("alias.ts")).unwrap();
    write(td.path(), "use.ts", "import { read } from './alias'\nexport function run() { read() }\n");
    let (_, report) = json(td.path(), &["--only", "ignored-pure-return,unresolved-import"]);
    assert_eq!(rules(&report), ["ignored-pure-return"]);
    assert_eq!(report["findings"][0]["path"], "use.ts");
    assert_eq!(report["files"]["analyzed"], 2);
}

#[test]
fn worker_count_does_not_change_findings_or_ids() {
    let dir = TempDir::new().unwrap();
    write(dir.path(), "read.ts", "export function read(x: any) { return x.user!.name }\n");
    for i in (0..15).rev() {
        write(dir.path(), &format!("caller{i}.ts"), "import { read } from './read'\nexport const result = read({})\n");
    }
    let scan = |workers: Option<&str>| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_slopzero"));
        match workers {
            Some(n) => cmd.env("RAYON_NUM_THREADS", n),
            None => cmd.env_remove("RAYON_NUM_THREADS"),
        };
        let out = cmd.current_dir(dir.path()).args(["--format", "json", "--fail-on", "none"]).output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let mut parsed: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert!(!rules(&parsed).is_empty());
        if let Some(budget) = parsed.pointer_mut("/plan/budget").and_then(serde_json::Value::as_object_mut) {
            budget.remove("analysis_ms");
            budget.remove("planning_ms");
        }
        parsed
    };
    let one = scan(Some("1"));
    assert_eq!(one, scan(Some("2")));
    assert_eq!(one, scan(None));
}

#[test]
fn a_cycle_beyond_sixteen_configs_is_diagnosed() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", "{}");
    write(td.path(), "index.ts", "export const x = 1\n");
    write(td.path(), "tsconfig.json", r#"{"extends":["./base0","./shared"]}"#);
    write(td.path(), "shared.json", "{}");
    for i in 0..40 {
        write(td.path(), &format!("base{i}.json"), &format!(r#"{{"extends":"./base{}"}}"#, (i + 1) % 40));
    }
    let (_, report) = json(td.path(), &[]);
    assert!(report["findings"].as_array().unwrap().iter().any(|f| f["rule"] == "parse-error" && f["path"] == "base0.json"), "{report}");
    write(td.path(), "base39.json", r#"{"extends":"./shared"}"#);
    assert!(!rules(&json(td.path(), &[]).1).iter().any(|rule| rule == "parse-error"));
}
