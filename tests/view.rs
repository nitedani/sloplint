//! What the output shows first: refactor targets before local findings, every finding unless `--top`
//! asks for fewer, and the history and health lines that say what the run covered.

mod support;

use std::process::Command;
use support::{code, commit, json, repo, slopzero, write};
use tempfile::TempDir;

/// `route` is too complex and takes too many positional parameters (shape), and holds local findings.
const ROUTE: &str = "export function route(kind: string, n: number, a: boolean, b: boolean, c: boolean) {
  const x = a ? (b ? 1 : 2) : 3
  if (kind === 'a') { if (n > 1) { for (let i = 0; i < n; i++) { if (i > 3) { if (a) { if (b) { if (c) return i } } } } } }
  if (kind === 'b') { while (n > 0) { if (n % 2 === 0) { n -= 2 } else if (a && b || c) { n -= 1 } else { n-- } } }
  if (kind === 'c') { try { if (a) { return x } } catch { if (b) { return 1 } } }
  return x == 1 ? 0 : 1
}
";
const LOST_ERROR: &str = "export function load(read: () => string) {\n  try {\n    return read()\n  } finally {\n    return null\n  }\n}\n";
const PICK: &str = "export const pick = (a: boolean, b: boolean) => (a ? (b ? 1 : 2) : 3)\n";

fn text(dir: &std::path::Path, args: &[&str]) -> String {
    String::from_utf8(slopzero(dir, args).stdout).unwrap()
}

fn targets_fixture() -> TempDir {
    let td = TempDir::new().unwrap();
    write(td.path(), "src/big.ts", ROUTE);
    write(td.path(), "src/load.ts", LOST_ERROR);
    write(td.path(), "src/pick.ts", PICK);
    td
}

#[test]
fn a_refactor_target_prints_before_local_findings_and_holds_the_ones_inside_it() {
    let td = targets_fixture();
    let dir = td.path();
    let out = text(dir, &[]);
    let shape = out.find("== Shape: 1 refactor target(s) (P2: 1) ==").unwrap_or_else(|| panic!("{out}"));
    let local =
        out.find("== Local: 2 finding(s) (P1: 1, P3: 1); 5 more inside the refactor targets above ==").unwrap_or_else(|| panic!("{out}"));
    assert!(out.starts_with("P1 blockers: 1 (finally-overrides-error: 1); slopzero --only finally-overrides-error\n"), "{out}");
    assert!(shape < local && local < out.find("P1[finally-overrides-error]").unwrap(), "{out}");
    assert!(out.contains("P2 target  src/big.ts  `route`  7 line(s), impact "), "{out}");
    assert!(out.contains("\n   cognitive-complexity  :1  "), "{out}");
    assert!(out.contains("   also inside: 5 local finding(s) (fix the shape above first; slopzero --lane local src)\n"), "{out}");
    assert!(!out.contains("loose-equality"), "a local finding inside a target is folded into it: {out}");

    let (status, report) = json(dir, &[]);
    assert_eq!(status, 1);
    let loose = report["findings"].as_array().unwrap().iter().find(|f| f["rule"] == "loose-equality").expect("JSON keeps folded findings");
    assert_eq!((&loose["lane"], &loose["target"]), (&"local".into(), &"src/big.ts#route".into()));
    let target = &report["targets"][0];
    assert_eq!(
        (&target["id"], &target["subject"], &target["priority"], &target["lines"]),
        (&"src/big.ts#route".into(), &"route".into(), &"P2".into(), &7.into())
    );
    assert_eq!(target["inside"]["loose-equality"], 1);
    assert!(target["causes"].as_array().unwrap().iter().any(|k| k.as_str().unwrap().starts_with("cognitive-complexity:src/big.ts#route:")));

    let out = text(dir, &["--lane", "local"]);
    assert!(out.contains("P2[loose-equality]") && !out.contains("== Shape"), "{out}");
    let out = text(dir, &["--lane", "shape"]);
    assert!(out.contains("P1 blockers: 1") && out.contains("== Shape") && !out.contains("== Local"), "{out}");
    let (status, report) = json(dir, &["--lane", "shape"]);
    assert_eq!(status, 1, "the exit code counts every lane");
    assert!(report["findings"].as_array().unwrap().iter().all(|f| f["lane"] == "shape"), "{report}");
    assert_eq!(report["summary"]["by_lane"], serde_json::json!({ "shape": 2, "local": 7 }));
}

/// Production lines: 7 in `big.ts`, 7 in `load.ts`, 1 in `pick.ts`; `route`'s 7 are inside a target.
#[test]
fn json_schema_4_carries_lanes_targets_history_health_and_the_plan() {
    let td = targets_fixture();
    let (_, report) = json(td.path(), &[]);
    assert_eq!(report["schema"], 6);
    let plan = &report["plan"];
    assert_eq!(
        (&report["moves"], &plan["lines"], &plan["groups"], &plan["advice"]),
        (&serde_json::json!([]), &serde_json::json!([]), &serde_json::json!([]), &serde_json::json!([]))
    );
    assert_eq!(plan["stats"], serde_json::json!({ "positions": 0, "blunders": 0, "rejected": {}, "capped": false }));
    assert_eq!(plan["dag"], serde_json::json!({ "nodes": [], "roots": [], "waves": [], "unplayed": 0 }));
    assert_eq!(report["clusters"], serde_json::json!([]));
    for t in report["targets"].as_array().unwrap() {
        assert!(t["move"].is_null(), "{t}");
    }
    assert_eq!(report["summary"]["health"], 53);
    assert_eq!(report["summary"]["by_rule"]["finally-overrides-error"], 1);
    assert_eq!(report["history"], serde_json::json!({ "commits": 0, "state": "not_git", "blobs_read": 0, "blobs_skipped": 0 }));
    for f in report["findings"].as_array().unwrap() {
        assert!(f["lane"].is_string() && f.get("target").is_some() && f["links"].is_array(), "{f}");
    }
    let cc = report["findings"].as_array().unwrap().iter().find(|f| f["rule"] == "cognitive-complexity").unwrap();
    assert!(
        cc["links"]
            .as_array()
            .unwrap()
            .contains(&serde_json::json!({ "relation": "on", "root": { "path": "src/big.ts", "name": "route" } })),
        "{cc}"
    );
    assert!(text(td.path(), &[]).contains("\nhealth: 53 (47% of production lines are inside a refactor target)\n"));

    let sarif: serde_json::Value = serde_json::from_slice(&slopzero(td.path(), &["--format", "sarif"]).stdout).unwrap();
    let run = &sarif["runs"][0];
    let rule = run["tool"]["driver"]["rules"].as_array().unwrap().iter().find(|r| r["id"] == "cognitive-complexity").unwrap();
    assert_eq!(rule["properties"]["lane"], "shape");
    let loose = run["results"].as_array().unwrap().iter().find(|r| r["ruleId"] == "loose-equality").unwrap();
    assert_eq!((&loose["properties"]["lane"], &loose["properties"]["target"]), (&"local".into(), &"src/big.ts#route".into()));
    assert_eq!(loose["properties"]["status"], "new");
}

/// 500 findings of `boolean-naming` and one each of three other rules, all P3 and local.
fn noisy_fixture() -> TempDir {
    let td = TempDir::new().unwrap();
    for file in 0..50 {
        let noisy: String = (0..10).map(|i| format!("export const isNotReady{}_{} = true\n", file, i)).collect();
        write(td.path(), &format!("src/noisy_{file}.ts"), &noisy);
    }
    write(td.path(), "src/pick.ts", PICK);
    write(td.path(), "src/fail.ts", "export function fail() {\n  throw 'failed'\n}\n");
    write(
        td.path(),
        "src/read.ts",
        "export function read(f: () => number) {\n  try {\n    return f()\n  } catch {\n    return 0\n  }\n}\n",
    );
    td
}

#[test]
fn no_finding_is_hidden_without_top() {
    let td = noisy_fixture();
    let dir = td.path();
    let heads =
        |out: &str| out.lines().filter(|l| l.starts_with("P3[")).map(|l| l[3..l.find(']').unwrap()].to_string()).collect::<Vec<_>>();
    for args in [&[][..], &["--only", "boolean-naming"], &["--sort", "path"]] {
        let out = text(dir, args);
        assert_eq!(heads(&out).iter().filter(|r| *r == "boolean-naming").count(), 500, "{args:?}");
        assert!(!out.contains("more boolean-naming"), "{out}");
    }
    let out = text(dir, &["--top", "4"]);
    assert_eq!(heads(&out).len(), 4, "{out}");
    assert!(out.contains("showing 4 of 503 finding(s)"), "{out}");
    let (_, report) = json(dir, &["--top", "4"]);
    assert_eq!(report["findings"].as_array().unwrap().len(), 503, "JSON is never capped");
}

#[test]
fn top_reserves_most_of_its_room_for_refactor_targets() {
    let td = targets_fixture();
    let out = text(td.path(), &["--top", "1"]);
    assert!(out.contains("P2 target  src/big.ts") && !out.contains("== Local"), "{out}");
    assert!(out.contains("showing 1 of 1 refactor target(s) and 0 of 2 local finding(s)"), "{out}");
    let out = text(td.path(), &["--top", "0"]);
    assert!(!out.contains("== ") && out.contains("slopzero: 9 finding(s)"), "{out}");
    assert_eq!(code(&slopzero(td.path(), &["--top", "0"])), 1);
}

#[test]
fn summary_fits_one_screen() {
    let td = targets_fixture();
    let out = text(td.path(), &["--summary"]);
    assert!(out.contains("\nP2  src/big.ts  `route`  7 line(s)  cognitive-complexity, too-many-positional; 5 local inside\n"), "{out}");
    let top = out.lines().find_map(|l| l.strip_prefix("top rules: ")).unwrap_or_else(|| panic!("{out}"));
    let counts: serde_json::Map<String, serde_json::Value> = top
        .split(", ")
        .map(|pair| pair.rsplit_once(' ').unwrap())
        .map(|(rule, n)| (rule.to_string(), n.parse::<u64>().unwrap().into()))
        .collect();
    assert_eq!(
        serde_json::Value::Object(counts),
        json(td.path(), &[]).1["summary"]["by_rule"],
        "every reported rule, as JSON counts them: {out}"
    );
    let all = "nested-ternary 2, cognitive-complexity 1, deep-nesting 1, finally-overrides-error 1, loose-equality 1, swallowed-error 1, too-many-positional 1, unthrowing-try 1";
    assert_eq!(top, all, "the findings folded into the target and its causes count too");
    assert!(out.contains("\nhistory: none") && out.contains("\nhealth: 53 "), "{out}");
    assert!(!out.contains("  --> "), "{out}");
}

#[test]
fn explain_prints_a_rule_and_rejects_an_unknown_one() {
    let td = TempDir::new().unwrap();
    let out = slopzero(td.path(), &["--explain", "cognitive-complexity"]);
    let card = String::from_utf8_lossy(&out.stdout);
    assert_eq!(code(&out), 0);
    for line in [
        "  priority  P2 (high)",
        "  lane      shape",
        "  category  readability",
        "  limit     max = 20",
        "// slopzero-ignore cognitive-complexity: <reason>",
        "\"cognitive-complexity\" = { priority = \"p3\", max = 20 }",
    ] {
        assert!(card.contains(line), "{line} missing from {card}");
    }
    assert_eq!(code(&slopzero(td.path(), &["--explain", "no-such-rule"])), 2);
}

#[test]
fn init_writes_a_config_that_loads_and_never_overwrites_it() {
    let td = TempDir::new().unwrap();
    write(td.path(), "src/a.ts", PICK);
    let out = slopzero(td.path(), &["--init"]);
    assert_eq!(code(&out), 0);
    let printed = String::from_utf8_lossy(&out.stdout);
    for recipe in ["  slopzero    ", "  slopzero --lane shape --summary ", "  slopzero --diff origin/main ", "run: npx slopzero --diff"] {
        assert!(printed.contains(recipe), "{recipe} missing from {printed}");
    }
    let config = std::fs::read_to_string(td.path().join(".slopzero.toml")).unwrap();
    assert_eq!(code(&slopzero(td.path(), &[])), 0, "the written config loads");
    let again = slopzero(td.path(), &["--init"]);
    assert_eq!(code(&again), 2);
    assert!(String::from_utf8_lossy(&again.stderr).contains("already exists"));
    assert_eq!(std::fs::read_to_string(td.path().join(".slopzero.toml")).unwrap(), config);
}

#[test]
fn the_history_line_says_how_much_history_the_run_read() {
    let plain = targets_fixture();
    assert!(text(plain.path(), &[]).contains("\nhistory: none (not a git repository); history rules did not run\n"));

    let td = repo(&[("src/a.ts", PICK)]);
    write(td.path(), "src/b.ts", PICK);
    commit(td.path(), "second");
    write(td.path(), "src/c.ts", PICK);
    commit(td.path(), "third");
    assert!(text(td.path(), &[]).contains("\nhistory: 3 commits read\n"));
    assert_eq!(json(td.path(), &[]).1["history"]["state"], "complete");

    let shallow = TempDir::new().unwrap();
    let source = format!("file://{}", td.path().display());
    let out = Command::new("git").args(["clone", "-q", "--depth", "2", &source, "."]).current_dir(shallow.path()).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let out = text(shallow.path(), &[]);
    assert!(out.contains("\nhistory: 1 commits read (shallow clone — run `git fetch --unshallow` for full history)\n"), "{out}");
}

#[test]
fn every_format_is_byte_identical_across_runs() {
    let td = noisy_fixture();
    write(td.path(), "src/big.ts", ROUTE);
    for args in [&["--format", "text"][..], &["--format", "json"], &["--format", "sarif"], &["--format", "html"], &["--summary"]] {
        let first = slopzero(td.path(), args).stdout;
        for _ in 0..5 {
            assert_eq!(slopzero(td.path(), args).stdout, first, "{args:?}");
        }
    }
}
