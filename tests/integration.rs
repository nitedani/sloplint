use std::fs;
use std::path::Path;
use std::process::Command;
use tempfile::TempDir;

fn bin() -> &'static str {
    env!("CARGO_BIN_EXE_sloplint")
}

fn write(root: &Path, rel: &str, content: &str) {
    let p = root.join(rel);
    if let Some(parent) = p.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(p, content).unwrap();
}

fn run_json(dir: &Path, extra: &[&str]) -> (i32, serde_json::Value) {
    let mut cmd = Command::new(bin());
    cmd.arg(dir).args(["--format", "json"]).args(extra);
    let out = cmd.output().unwrap();
    let code = out.status.code().unwrap_or(-1);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let val: serde_json::Value = serde_json::from_str(&stdout).unwrap_or_else(|e| {
        panic!("invalid json (rc={code}): {e}\nstdout={stdout}\nstderr={}", String::from_utf8_lossy(&out.stderr))
    });
    (code, val)
}

fn rules_in(val: &serde_json::Value) -> Vec<String> {
    val["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .map(|d| d["rule"].as_str().unwrap().to_string())
        .collect()
}

#[test]
fn detects_ts_anti_slop_rules() {
    let td = TempDir::new().unwrap();
    // 1. module-cycle (runtime cycle between a.ts and b.ts)
    write(
        td.path(),
        "src/a.ts",
        r#"
import { bVal } from './b'
export function aVal() { return bVal() + 1 }
export function deadExport() { return 42 }
export const wrapA = (x: number) => aVal(x)
export function unsafeCast(x: unknown) {
  return x as any
}
export function swallow(fn: () => void) {
  try { fn() } catch (e) {}
}
export function failOpen(fn: () => string) {
  try { return fn() } catch (e) { return null }
}
// This now uses a different approach instead of the old cache
export function getCount(this: { count: number }) {
  this.count += 1
  return this.count
}
"#,
    );
    write(
        td.path(),
        "src/b.ts",
        r#"
import { aVal } from './a'
export function bVal() { return aVal() }
"#,
    );
    // 2. time-in-test & test-bloat
    write(
        td.path(),
        "src/a.test.ts",
        r#"
test('sleeps and asserts nothing', async () => {
  await new Promise((r) => setTimeout(r, 250))
  const x = 1 + 1
  console.log(x)
})
test('tautology', () => {
  expect(true).toBe(true)
})
"#,
    );

    let (code, val) = run_json(td.path(), &[]);
    assert_eq!(code, 1, "errors must exit 1: {val}");
    let rules = rules_in(&val);
    for expected in [
        "module-cycle",
        "unused-export",
        "identity-wrapper",
        "ts-escape-hatch",
        "fail-open-catch",
        "comment-slop",
        "mutating-query",
        "time-in-test",
        "test-bloat",
    ] {
        assert!(
            rules.iter().any(|r| r == expected),
            "expected rule `{expected}` in {rules:?}\nfull={val}"
        );
    }
}

#[test]
fn detects_type_only_cycle_is_not_flagged() {
    let td = TempDir::new().unwrap();
    write(
        td.path(),
        "src/a.ts",
        "import type { B } from './b'\nexport interface A { b?: B }\n",
    );
    write(
        td.path(),
        "src/b.ts",
        "import type { A } from './a'\nexport interface B { a?: A }\n",
    );
    let (code, val) = run_json(td.path(), &["--only", "module-cycle"]);
    assert_eq!(code, 0, "type-only cycles must not fail: {val}");
    assert!(rules_in(&val).is_empty());
}

#[test]
fn detects_duplicate_blocks_across_renamed_identifiers() {
    let td = TempDir::new().unwrap();
    write(
        td.path(),
        "src/one.ts",
        r#"
export function processOrders(orders: number[], limit: number) {
  let total = 0
  let skipped = 0
  const result: number[] = []
  for (let i = 0; i < orders.length; i++) {
    const item = orders[i]
    if (item <= 0) {
      skipped += 1
      continue
    }
    if (total + item > limit) {
      break
    }
    total += item
    result.push(item * 2 + 1)
  }
  return { total, skipped, result }
}
"#,
    );
    write(
        td.path(),
        "src/two.ts",
        r#"
export function processInvoices(invoices: number[], cap: number) {
  let sum = 0
  let ignored = 0
  const output: number[] = []
  for (let j = 0; j < invoices.length; j++) {
    const val = invoices[j]
    if (val <= 0) {
      ignored += 1
      continue
    }
    if (sum + val > cap) {
      break
    }
    sum += val
    output.push(val * 2 + 1)
  }
  return { sum, ignored, output }
}
"#,
    );
    let (code, val) = run_json(td.path(), &["--only", "duplicate-blocks"]);
    assert_eq!(code, 1, "expected clone detection to fail: {val}");
    assert!(rules_in(&val).contains(&"duplicate-blocks".to_string()));
}

#[test]
fn detects_architecture_tangle_field_leak_and_shallow_module() {
    let td = TempDir::new().unwrap();
    write(
        td.path(),
        "src/parent/coord.ts",
        "import { childFn } from './child/worker'\nexport function run(x: { _queue: number[] }) { return childFn() + x._queue.length }\n",
    );
    write(
        td.path(),
        "src/parent/child/worker.ts",
        "import { run } from '../coord'\nexport function childFn() { return typeof run === 'function' ? 1 : 0 }\nexport function peek(x: { _queue: number[] }) { return x._queue[0] }\n",
    );
    write(
        td.path(),
        "src/micro.ts",
        "export function a(x: number) { return x + 1 }\n\
         export function b(x: number) { return x + 2 }\n\
         export function c(x: number) { return x + 3 }\n\
         export function d(x: number) { return x + 4 }\n\
         export function e(x: number) { return x + 5 }\n\
         export function f(x: number) { return x + 6 }\n",
    );
    let (_code, val) = run_json(td.path(), &["--only", "tangle,field-leak,shallow-module"]);
    let rules = rules_in(&val);
    assert!(rules.contains(&"tangle".to_string()), "missing tangle: {val}");
    assert!(rules.contains(&"field-leak".to_string()), "missing field-leak: {val}");
    assert!(rules.contains(&"shallow-module".to_string()), "missing shallow-module: {val}");
}

#[test]
fn detects_python_rust_and_go_slop() {
    let td = TempDir::new().unwrap();
    write(
        td.path(),
        "pkg/app.py",
        "def helper(x):\n    return x + 1\n\n\
         def wrap(x):\n    return helper(x)\n\n\
         def risky():\n    try:\n        return 1\n    except Exception:\n        pass\n",
    );
    write(
        td.path(),
        "pkg/test_app.py",
        "import time\ndef test_slow():\n    time.sleep(0.2)\n    assert True\n",
    );
    write(
        td.path(),
        "rs/foo_test.rs",
        "use std::thread;\nuse std::time::Duration;\n#[test]\nfn slow_test() {\n    thread::sleep(Duration::from_millis(50));\n    assert_eq!(1, 1);\n}\n",
    );
    write(
        td.path(),
        "go/foo_test.go",
        "package foo\nimport (\"testing\"; \"time\")\nfunc TestSlow(t *testing.T) {\n\ttime.Sleep(10 * time.Millisecond)\n}\n",
    );

    let (code, val) = run_json(td.path(), &[]);
    assert_eq!(code, 1, "multi-lang errors expected: {val}");
    let diags = val["diagnostics"].as_array().unwrap();
    assert!(diags.iter().any(|d| d["file"] == "pkg/app.py" && d["rule"] == "identity-wrapper"));
    assert!(diags.iter().any(|d| d["file"] == "pkg/app.py" && d["rule"] == "fail-open-catch"));
    assert!(diags.iter().any(|d| d["file"] == "pkg/test_app.py" && d["rule"] == "time-in-test"));
    assert!(diags.iter().any(|d| d["file"] == "rs/foo_test.rs" && d["rule"] == "time-in-test"));
    assert!(diags.iter().any(|d| d["file"] == "go/foo_test.go" && d["rule"] == "time-in-test"));
}

#[test]
fn diff_mode_only_reports_newly_introduced_slop() {
    let td = TempDir::new().unwrap();
    let git = |args: &[&str]| {
        let out = Command::new("git")
            .args(args)
            .current_dir(td.path())
            .output()
            .unwrap();
        assert!(out.status.success(), "git {:?} failed: {}", args, String::from_utf8_lossy(&out.stderr));
    };
    git(&["init", "-b", "main"]);
    git(&["config", "user.name", "Test"]);
    git(&["config", "user.email", "test@example.com"]);

    // Pre-existing slop on `main` in legacy.ts
    write(
        td.path(),
        "src/legacy.ts",
        "export function oldBad(x: unknown) { try { return x as any } catch (e) {} }\n",
    );
    write(
        td.path(),
        "src/clean.ts",
        "export function ok(n: number) { return n + 1 }\n",
    );
    write(
        td.path(),
        "src/index.ts",
        "import { ok } from './clean'\nexport const run = () => ok(1)\n",
    );
    git(&["add", "."]);
    git(&["commit", "-m", "base"]);

    // Branch adds clean code only -> diff mode must pass!
    git(&["checkout", "-b", "feat/clean"]);
    write(
        td.path(),
        "src/clean.ts",
        "export function ok(n: number) { return n + 2 }\n",
    );
    git(&["add", "."]);
    git(&["commit", "-m", "clean change"]);

    let (code, val) = run_json(td.path(), &["--diff", "main"]);
    assert_eq!(code, 0, "legacy slop in untouched file must not fail diff mode: {val}");

    // Now introduce new slop on the branch -> diff mode MUST fail!
    write(
        td.path(),
        "src/clean.ts",
        "export function ok(n: number) { try { return (n as any) + 2 } catch (e) {} }\n",
    );
    let (code2, val2) = run_json(td.path(), &["--diff", "main"]);
    assert_eq!(code2, 1, "new slop in diff must fail: {val2}");
    let rules = rules_in(&val2);
    assert!(rules.contains(&"ts-escape-hatch".to_string()));
    assert!(rules.contains(&"fail-open-catch".to_string()));
}

#[test]
fn inline_suppression_requires_reason_and_allowlist_works() {
    let td = TempDir::new().unwrap();
    write(
        td.path(),
        "src/sup.ts",
        r#"
export function ok(x: unknown) {
  // sloplint-ignore ts-escape-hatch: third-party SDK lacks generic typings
  return x as any
}
export function bad(x: unknown) {
  // sloplint-ignore ts-escape-hatch
  return x as any
}
"#,
    );
    let (code, val) = run_json(td.path(), &["--only", "ts-escape-hatch,comment-slop"]);
    assert_eq!(code, 1, "bare ignore must not suppress ts-escape-hatch: {val}");
    let diags = val["diagnostics"].as_array().unwrap();
    // Line 4 is suppressed with a reason; line 8 is NOT suppressed, and line 7 triggers bare-ignore comment-slop!
    assert!(!diags.iter().any(|d| d["line"] == 4));
    assert!(diags.iter().any(|d| d["line"] == 8 && d["rule"] == "ts-escape-hatch"));
    assert!(diags.iter().any(|d| d["line"] == 7 && d["rule"] == "comment-slop"));

    // Allowlist baseline mutes existing findings cleanly.
    let allow_file = td.path().join(".sloplint.allow");
    let up = Command::new(bin())
        .arg(td.path())
        .args(["--update-allow", allow_file.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(up.status.success());

    let (code_after, val_after) = run_json(td.path(), &[]);
    assert_eq!(code_after, 0, "allowlist should mute baselined findings: {val_after}");
}

#[test]
fn sarif_and_list_rules_work() {
    let td = TempDir::new().unwrap();
    write(td.path(), "src/a.ts", "export function f(x: any) { return x }\n");
    let out = Command::new(bin())
        .arg(td.path())
        .args(["--format", "sarif", "--fail-on", "none"])
        .output()
        .unwrap();
    assert!(out.status.success());
    let sarif: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(sarif["version"], "2.1.0");
    assert_eq!(sarif["runs"][0]["tool"]["driver"]["name"], "sloplint");

    let lr = Command::new(bin()).arg("--list-rules").output().unwrap();
    assert!(lr.status.success());
    let text = String::from_utf8_lossy(&lr.stdout);
    assert!(text.contains("module-cycle"));
    assert!(text.contains("duplicate-blocks"));
    assert!(text.contains("fail-open-catch"));
}
