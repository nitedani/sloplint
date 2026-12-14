//! E2E CLI tests for `--fix --dry-run`, `--patch <FILE>`, and `--fix-rules <RULES>`.

mod support;

use std::fs;
use std::process::Command;
use support::{code, git, json, repo, rules, slopzero, write};

const ARRAY_PASS: &str = "export function names(groups: string[][]) {\n  return groups.map((g) => g).flat()\n}\n";

const TWO_RULES: &str =
    "export function process(groups: string[][]) {\n  const unusedValue = 42\n  return groups.map((g) => g).flat()\n}\n";

#[test]
fn cli_flag_validation_rejects_invalid_combinations_and_rules() {
    let td = repo(&[("src/app.ts", ARRAY_PASS)]);
    let dir = td.path();

    let dry_without_fix = slopzero(dir, &["--dry-run"]);
    assert_eq!(code(&dry_without_fix), 2, "--dry-run must require --fix");

    let rules_without_mode = slopzero(dir, &["--fix-rules", "redundant-array-pass"]);
    assert_eq!(code(&rules_without_mode), 2, "--fix-rules must require --fix or --patch");
    assert!(
        String::from_utf8_lossy(&rules_without_mode.stderr).contains("--fix-rules requires --fix or --patch"),
        "{}",
        String::from_utf8_lossy(&rules_without_mode.stderr)
    );

    for args in [&["--fix", "--fix-rules", "no-such-rule"][..], &["--patch", "out.patch", "--fix-rules", "no-such-rule"]] {
        let out = slopzero(dir, args);
        assert_eq!(code(&out), 2, "{args:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("`no-such-rule` is not a slopzero rule"),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn fix_dry_run_previews_planned_edits_without_mutating_files() {
    let td = repo(&[("src/app.ts", ARRAY_PASS)]);
    let dir = td.path();
    let before_bytes = fs::read(dir.join("src/app.ts")).unwrap();

    let out = slopzero(dir, &["--fix", "--dry-run", "--only", "redundant-array-pass", "--fail-on", "p4"]);
    assert_eq!(code(&out), 1, "dry-run does not mutate disk, so findings remain active");

    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("dry-run: would apply 1 verified fix(es) across 1 file(s)"), "{stderr}");
    assert!(stderr.contains("redundant-array-pass"), "{stderr}");
    assert!(stderr.contains("modify src/app.ts (+1 -1)"), "{stderr}");

    let after_bytes = fs::read(dir.join("src/app.ts")).unwrap();
    assert_eq!(before_bytes, after_bytes, "--dry-run must leave files byte-for-byte untouched");

    let status = Command::new("git").current_dir(dir).args(["status", "--porcelain"]).output().unwrap();
    assert!(status.stdout.is_empty(), "worktree must remain clean: {}", String::from_utf8_lossy(&status.stdout));
}

#[test]
fn patch_exports_git_apply_diff_for_modified_and_created_files_without_mutating_repo() {
    // Repo with a modified file fix (`redundant-array-pass`) and a cycle (`BreakCycle` creates a new file).
    let td = repo(&[
        ("package.json", "{\"name\":\"app\",\"private\":true,\"main\":\"src/index.ts\"}\n"),
        (
            "src/index.ts",
            "import { a } from './a'\nexport function run(groups: string[][]) {\n  return [a(), ...groups.map((g) => g).flat()]\n}\n",
        ),
        ("src/a.ts", "import { b } from './b'\nexport const shared = 'ok'\nexport function a() {\n  return b()\n}\n"),
        ("src/b.ts", "import { shared } from './a'\nexport function b() {\n  return shared\n}\n"),
    ]);
    let dir = td.path();
    let patch_file = dir.join("fixes/out.patch");
    let before_index = fs::read_to_string(dir.join("src/index.ts")).unwrap();
    let before_a = fs::read_to_string(dir.join("src/a.ts")).unwrap();
    let before_b = fs::read_to_string(dir.join("src/b.ts")).unwrap();

    let out = slopzero(dir, &["--patch", patch_file.to_str().unwrap(), "--budget", "none", "--fail-on", "none"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));

    // Repo must remain untouched prior to `git apply`.
    assert_eq!(fs::read_to_string(dir.join("src/index.ts")).unwrap(), before_index);
    assert_eq!(fs::read_to_string(dir.join("src/a.ts")).unwrap(), before_a);
    assert_eq!(fs::read_to_string(dir.join("src/b.ts")).unwrap(), before_b);

    let patch_text = fs::read_to_string(&patch_file).unwrap();
    assert!(!patch_text.is_empty(), "patch must not be empty");
    assert!(patch_text.contains("--- a/src/index.ts\n+++ b/src/index.ts\n"), "{patch_text}");
    assert!(patch_text.contains("@@ "), "{patch_text}");
    assert!(patch_text.ends_with('\n'), "patch must end with a newline");
    assert!(patch_text.contains("--- /dev/null\n+++ b/"), "cycle break should create a new module file:\n{patch_text}");

    let check = Command::new("git").current_dir(dir).args(["apply", "--check", patch_file.to_str().unwrap()]).output().unwrap();
    assert!(check.status.success(), "git apply --check failed: {}\n{patch_text}", String::from_utf8_lossy(&check.stderr));

    git(dir, &["apply", patch_file.to_str().unwrap()]);
    let updated_index = fs::read_to_string(dir.join("src/index.ts")).unwrap();
    assert!(updated_index.contains("groups.flatMap((g) => g)"), "{updated_index}");

    let rescan = slopzero(dir, &["--only", "redundant-array-pass,module-cycle", "--fail-on", "p4"]);
    assert_eq!(code(&rescan), 0, "re-scan after git apply must be clean: {}", String::from_utf8_lossy(&rescan.stdout));
}

#[test]
fn patch_handles_deleted_files_cleanly_with_git_apply() {
    let td = repo(&[
        ("package.json", "{\"name\":\"app\",\"private\":true,\"main\":\"src/index.ts\"}\n"),
        ("src/index.ts", "export function main() {\n  return 1\n}\n"),
        ("src/dead.ts", "export function unused() {\n  return 2\n}\n"),
    ]);
    let dir = td.path();
    let patch_file = dir.join("delete.patch");

    let out = slopzero(dir, &["--patch", patch_file.to_str().unwrap(), "--only", "unused-file", "--budget", "none", "--fail-on", "none"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    assert!(dir.join("src/dead.ts").exists(), "--patch must not delete files on disk");

    let patch_text = fs::read_to_string(&patch_file).unwrap();
    assert!(patch_text.contains("--- a/src/dead.ts\n+++ /dev/null\n"), "expected deleted file diff:\n{patch_text}");

    let check = Command::new("git").current_dir(dir).args(["apply", "--check", patch_file.to_str().unwrap()]).output().unwrap();
    assert!(check.status.success(), "git apply --check failed: {}\n{patch_text}", String::from_utf8_lossy(&check.stderr));

    git(dir, &["apply", patch_file.to_str().unwrap()]);
    assert!(!dir.join("src/dead.ts").exists(), "git apply must delete src/dead.ts");
}

#[test]
fn fix_rules_applies_and_exports_only_requested_rules_and_warns_on_zero_matches() {
    let td = repo(&[("src/app.ts", TWO_RULES)]);
    let dir = td.path();

    // Confirm both rules are present before filtering.
    let (_, initial) = json(dir, &["--only", "redundant-array-pass,unused-binding", "--fail-on", "none"]);
    let found = rules(&initial);
    assert!(found.contains(&"redundant-array-pass".to_string()), "{found:?}");
    assert!(found.contains(&"unused-binding".to_string()), "{found:?}");

    // 1. Export only `redundant-array-pass` via `--patch --fix-rules`.
    let patch_file = dir.join("only-array.patch");
    let out = slopzero(
        dir,
        &[
            "--patch",
            patch_file.to_str().unwrap(),
            "--fix-rules",
            "redundant-array-pass",
            "--only",
            "redundant-array-pass,unused-binding",
            "--fail-on",
            "none",
        ],
    );
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let patch_text = fs::read_to_string(&patch_file).unwrap();
    assert!(patch_text.contains("flatMap"), "{patch_text}");
    assert!(!patch_text.contains("-  const unusedValue = 42"), "must not remove unused-binding:\n{patch_text}");
    let check = Command::new("git").current_dir(dir).args(["apply", "--check", patch_file.to_str().unwrap()]).output().unwrap();
    assert!(check.status.success(), "git apply --check failed: {}", String::from_utf8_lossy(&check.stderr));

    // 2. Warn clearly when `--fix-rules` matches 0 verified moves.
    let unmatched = slopzero(
        dir,
        &["--fix", "--fix-rules", "finally-overrides-error", "--only", "redundant-array-pass,unused-binding", "--fail-on", "none"],
    );
    assert_eq!(code(&unmatched), 0);
    let warn_stderr = String::from_utf8_lossy(&unmatched.stderr);
    assert!(warn_stderr.contains("warning: --fix-rules matched 0 verified fix(es)"), "{warn_stderr}");
    assert_eq!(fs::read_to_string(dir.join("src/app.ts")).unwrap(), TWO_RULES);

    // 3. Apply ONLY `redundant-array-pass` with `--fix --fix-rules`.
    let fix_a = slopzero(
        dir,
        &["--fix", "--fix-rules", "redundant-array-pass", "--only", "redundant-array-pass,unused-binding", "--fail-on", "p4"],
    );
    assert_eq!(code(&fix_a), 1, "unused-binding remains uncured, so --fail-on p4 must still exit 1");
    let after_a = fs::read_to_string(dir.join("src/app.ts")).unwrap();
    assert!(after_a.contains("groups.flatMap((g) => g)"), "{after_a}");
    assert!(after_a.contains("const unusedValue = 42"), "unused-binding must stay untouched:\n{after_a}");

    // 4. Now apply `unused-binding` and confirm both are clean.
    let fix_b =
        slopzero(dir, &["--fix", "--fix-rules", "unused-binding", "--only", "redundant-array-pass,unused-binding", "--fail-on", "p4"]);
    assert_eq!(code(&fix_b), 0, "stderr: {}", String::from_utf8_lossy(&fix_b.stderr));
    let after_b = fs::read_to_string(dir.join("src/app.ts")).unwrap();
    assert!(!after_b.contains("unusedValue"), "{after_b}");

    // Also test comma-separated `--fix-rules` applying both rules at once on a fresh file.
    write(dir, "src/both.ts", TWO_RULES);
    let fix_both = slopzero(
        dir,
        &[
            "--fix",
            "--fix-rules",
            "redundant-array-pass,unused-binding",
            "--only",
            "redundant-array-pass,unused-binding",
            "--fail-on",
            "p4",
        ],
    );
    assert_eq!(code(&fix_both), 0, "stderr: {}", String::from_utf8_lossy(&fix_both.stderr));
    let after_both = fs::read_to_string(dir.join("src/both.ts")).unwrap();
    assert!(after_both.contains("groups.flatMap((g) => g)") && !after_both.contains("unusedValue"), "{after_both}");
}
