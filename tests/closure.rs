//! Diff mode's closure audit: a base finding the head lost is cured, masked or relocated, and a
//! masked or relocated one fails the gate under its own rule and priority.

mod support;

use serde_json::Value;
use support::{commit, json, repo, slopzero, write};

const SAVE: &str = "async function save(): Promise<void> {}\nasync function flush(): Promise<void> {}\n";

/// `run` with `line` as its second statement, after `SAVE`.
fn run_with(line: &str) -> String {
    format!("{SAVE}export async function run(x: unknown) {{\n  const n = x\n  {line}\n  await flush()\n  return n\n}}\n")
}

fn finding<'a>(report: &'a Value, rule: &str) -> Option<&'a Value> {
    report["findings"].as_array().unwrap().iter().find(|f| f["rule"] == rule)
}

fn verdicts(report: &Value) -> Vec<String> {
    report["closures"].as_array().unwrap().iter().map(|c| c["verdict"].as_str().unwrap().to_string()).collect()
}

#[test]
fn a_mask_over_a_p1_statement_fails_the_gate_under_the_p1_rule() {
    for (mask, line) in [
        ("`void`", "void save()"),
        ("`as any`", "save() as any"),
        ("`// slopzero-ignore floating-promise`", "// slopzero-ignore floating-promise: fire and forget here\n  save()"),
        ("an empty `.catch`", "save().catch(() => {})"),
        ("an empty `.catch`", "save().catch(function (e) {})"),
    ] {
        let td = repo(&[("src/run.ts", &run_with("save()"))]);
        write(td.path(), "src/run.ts", &run_with(line));
        commit(td.path(), "mask");
        let (status, report) = json(td.path(), &["--diff", "main"]);
        let masked = finding(&report, "floating-promise").unwrap_or_else(|| panic!("{line}: {report}"));
        assert_eq!((status, &masked["status"], &masked["priority"]), (1, &"masked".into(), &"P1".into()), "{line}: {report}");
        let message = masked["message"].as_str().unwrap();
        assert!(message.starts_with(&format!("masked: {mask} added")), "{line}: {message}");
        assert_eq!(masked["witness"][0]["span"]["line"], 5, "the base line: {line}");
        assert_eq!(verdicts(&report), ["masked"], "{line}");
        assert_eq!(report["summary"]["closed"]["masked"], 1);
    }
}

#[test]
fn a_mask_over_module_level_code_is_masked() {
    let boot = |line: &str| format!("async function boot(): Promise<void> {{}}\n{line}\n");
    let td = repo(&[("src/boot.ts", &boot("boot()"))]);
    write(td.path(), "src/boot.ts", &boot("void boot()"));
    commit(td.path(), "mask");
    let (status, report) = json(td.path(), &["--diff", "main"]);
    let masked = finding(&report, "floating-promise").unwrap_or_else(|| panic!("{report}"));
    assert_eq!((status, &masked["status"], &masked["span"]["line"]), (1, &"masked".into(), &2.into()), "{report}");
    assert!(masked["message"].as_str().unwrap().starts_with("masked: `void` added"), "{report}");
}

#[test]
fn a_real_fix_beside_an_unrelated_cast_is_cured() {
    let td = repo(&[("src/run.ts", &run_with("save()"))]);
    write(td.path(), "src/run.ts", &run_with("await save()").replace("const n = x", "const n = x as any"));
    commit(td.path(), "fix");
    let (status, report) = json(td.path(), &["--diff", "main"]);
    assert_eq!((status, finding(&report, "floating-promise")), (0, None), "{report}");
    assert_eq!(verdicts(&report), ["cured"]);
}

/// Diff mode gating on cognitive complexity alone, at P2, its priority.
const COMPLEXITY_GATE: &[&str] = &["--diff", "main", "--only", "cognitive-complexity", "--fail-on", "p2"];

/// A top-level function of `pairs` nested `if`s (3 each) and `singles` flat ones (1 each), calling `helpers`.
fn branchy(name: &str, pairs: u32, singles: u32, helpers: &[&str], export: bool) -> String {
    let mut body = String::from("  let n = 0\n");
    for k in 0..pairs {
        body += &format!("  if (x > {k}) {{\n    if (x > {}) {{\n      n += 1\n    }}\n  }}\n", k + 100);
    }
    for k in 0..singles {
        body += &format!("  if (x === {}) {{\n    n += 2\n  }}\n", k + 200);
    }
    for helper in helpers {
        body += &format!("  n += {helper}(x)\n");
    }
    let export = if export { "export " } else { "" };
    format!("{export}function {name}(x: number): number {{\n{body}  return n\n}}\n")
}

/// `route` at 41 and the head's split of it into helpers each called once.
fn split(route_pairs: u32, helpers: &[(&str, u32, u32)], extra: &str) -> (String, String) {
    let base = branchy("route", 13, 2, &[], true);
    let names: Vec<&str> = helpers.iter().map(|(name, _, _)| *name).collect();
    let mut head = branchy("route", route_pairs, 0, &names, true);
    for (name, pairs, singles) in helpers {
        head += &branchy(name, *pairs, *singles, &[], false);
    }
    (base, head + extra)
}

#[test]
fn a_function_split_into_single_caller_helpers_is_relocated_with_the_sum() {
    let (base, head) = split(2, &[("readRows", 4, 2), ("applyRows", 4, 0), ("checkRows", 3, 1)], "");
    let td = repo(&[("src/route.ts", &base)]);
    let (_, at_base) = json(td.path(), &[]);
    assert_eq!(finding(&at_base, "cognitive-complexity").unwrap()["measure"], 41, "{at_base}");
    write(td.path(), "src/route.ts", &head);
    commit(td.path(), "split route");
    let (status, report) = json(td.path(), COMPLEXITY_GATE);
    let relocated = finding(&report, "cognitive-complexity").unwrap_or_else(|| panic!("{report}"));
    assert_eq!((status, &relocated["status"], &relocated["priority"]), (1, &"relocated".into(), &"P2".into()), "{report}");
    let message = relocated["message"].as_str().unwrap();
    assert!(message.starts_with("relocated: 41 → 6 here + 14 `readRows` + 12 `applyRows` + 10 `checkRows` = 42;"), "{message}");
    assert_eq!((&relocated["measure"], &relocated["base_measure"]), (&42.into(), &41.into()));
    assert_eq!(verdicts(&report), ["relocated"]);
    let text = String::from_utf8(slopzero(td.path(), &["--diff", "main"]).stdout).unwrap();
    assert!(text.contains("\nclosed: 0 cured, 0 masked, 1 relocated\n"), "{text}");
}

#[test]
fn deleting_half_the_branches_cures() {
    let td = repo(&[("src/route.ts", &branchy("route", 13, 2, &[], true))]);
    write(td.path(), "src/route.ts", &branchy("route", 6, 1, &[], true));
    commit(td.path(), "delete branches");
    let (status, report) = json(td.path(), COMPLEXITY_GATE);
    assert_eq!((status, verdicts(&report)), (0, vec!["cured".to_string()]), "{report}");
    let (base, head) = split(2, &[("readRows", 2, 1), ("applyRows", 3, 0)], "");
    let td = repo(&[("src/route.ts", &base)]);
    write(td.path(), "src/route.ts", &head);
    commit(td.path(), "split and delete");
    let (status, report) = json(td.path(), COMPLEXITY_GATE);
    assert_eq!((status, verdicts(&report)), (0, vec!["cured".to_string()]), "{report}");
}

#[test]
fn a_helper_with_a_second_caller_leaves_the_unit() {
    let shared = "export function audit(x: number): number {\n  return checkRows(x)\n}\n";
    let (base, head) = split(2, &[("readRows", 4, 2), ("applyRows", 4, 0), ("checkRows", 3, 1)], shared);
    let td = repo(&[("src/route.ts", &base)]);
    write(td.path(), "src/route.ts", &head);
    commit(td.path(), "split with a shared helper");
    let (status, report) = json(td.path(), COMPLEXITY_GATE);
    assert_eq!((status, verdicts(&report)), (0, vec!["cured".to_string()]), "{report}");
}

#[test]
fn a_function_moved_to_another_file_unchanged_is_inherited() {
    let lost = "export function load(read: () => string) {\n  try {\n    return read()\n  } finally {\n    return null\n  }\n}\n";
    let td = repo(&[("src/a.ts", lost), ("src/b.ts", "export const b = 1\n")]);
    write(td.path(), "src/a.ts", "export const a = 1\n");
    write(td.path(), "src/b.ts", &format!("export const b = 1\n{lost}"));
    commit(td.path(), "move load");
    let (status, report) = json(td.path(), &["--diff", "main"]);
    assert_eq!((status, &report["inherited"], verdicts(&report)), (0, &1.into(), vec![]), "{report}");
}

#[test]
fn diff_output_carries_schema_4_and_is_byte_identical() {
    let td = repo(&[("src/run.ts", &run_with("save()"))]);
    write(td.path(), "src/run.ts", &run_with("void save()"));
    commit(td.path(), "mask");
    let (_, report) = json(td.path(), &["--diff", "main"]);
    assert_eq!(report["schema"], 6);
    for field in ["functions", "closed_functions", "calls", "resolved_calls", "types", "closed_types"] {
        assert!(report["summary"]["coverage"][field].is_u64(), "{field}: {report}");
    }
    assert_eq!(report["summary"]["closed"], serde_json::json!({ "cured": 0, "by_rewrite": 0, "masked": 1, "relocated": 0 }));
    for total in ["complexity", "state_cells", "escapes", "decisions", "suppressions"] {
        assert!(report["summary"]["mass"][total]["base"].is_u64() && report["summary"]["mass"][total]["head"].is_u64(), "{total}");
    }
    assert!(report["closures"][0]["key"].as_str().unwrap().starts_with("floating-promise:src/run.ts#run:"), "{report}");
    let sarif: Value = serde_json::from_slice(&slopzero(td.path(), &["--diff", "main", "--format", "sarif"]).stdout).unwrap();
    assert_eq!(sarif["runs"][0]["results"][0]["properties"]["status"], "masked");
    let strip_timing = |bytes: Vec<u8>, format: &str| -> Vec<u8> {
        if format == "text" {
            return bytes;
        }
        let mut v: Value = serde_json::from_slice(&bytes).unwrap();
        for ptr in ["/plan/budget", "/runs/0/properties/plan/budget"] {
            if let Some(b) = v.pointer_mut(ptr) {
                b["analysis_ms"] = serde_json::json!(0);
                b["planning_ms"] = serde_json::json!(0);
            }
        }
        serde_json::to_vec(&v).unwrap()
    };
    for format in ["text", "json", "sarif"] {
        let runs: Vec<Vec<u8>> = (0..3)
            .map(|_| strip_timing(slopzero(td.path(), &["--diff", "main", "--format", format, "--budget", "none"]).stdout, format))
            .collect();
        assert!(runs.windows(2).all(|w| w[0] == w[1]), "{format}");
    }
    let text = String::from_utf8(slopzero(td.path(), &["--diff", "main"]).stdout).unwrap();
    assert!(text.contains("\nclosed: 0 cured, 1 masked, 0 relocated\n"), "{text}");
    assert!(text.contains("\nmass: complexity "), "{text}");
    let (_, full) = json(td.path(), &[]);
    assert_eq!(
        (&full["summary"]["closed"], &full["summary"]["mass"], &full["closures"]),
        (&Value::Null, &Value::Null, &serde_json::json!([]))
    );
}
