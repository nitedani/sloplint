mod support;

use std::process::Command;

#[test]
fn discovery_checks_all_identical_exports_on_one_worker() {
    let dir = tempfile::tempdir().unwrap();
    // Extracting the clone makes every rejected string conversion eligible for another trial.
    let source = "export function emit(x: object) { return String(x) }
export function total(xs: number[]) {
    let count = 0
    for (const x of xs) {
        if (!Number.isFinite(x)) continue
        count += x
    }
    return count
}";
    for i in 0..67 {
        support::write(dir.path(), &format!("part{i}.ts"), source);
    }
    let out = Command::new(env!("CARGO_BIN_EXE_slopzero"))
        .current_dir(dir.path())
        .env("RAYON_NUM_THREADS", "1")
        .args(["--format", "json", "--fail-on", "none", "--budget", "none"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let rules = support::rules(&report);
    assert_eq!(rules.iter().filter(|r| *r == "object-to-string").count(), 67);
    assert_eq!(report["moves"][0]["kind"], "extract");
    assert_eq!(report["plan"]["budget"]["complete"], true);
}
