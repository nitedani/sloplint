//! End-to-end oracle-verified integration tests for Stream S6 (S1:RewriteExpr + S2:PruneLocal + mined candidates).
//!
//! Every test runs the real `slopzero` binary through `Judge::judge` (`tsrs` + all 406 rules)
//! and asserts that the verified patch actually clears the targeted finding with zero regressions.

mod support;

use serde_json::Value;
use support::{code, slopzero, write};
use tempfile::TempDir;

fn scan_with_plan(files: &[(&str, &str)], only: &[&str]) -> Value {
    let td = TempDir::new().unwrap();
    let dir = td.path();
    write(dir, "package.json", r#"{ "name": "app", "private": true }"#);
    write(
        dir,
        "tsconfig.json",
        r#"{ "compilerOptions": { "target": "ES2023", "module": "ESNext", "moduleResolution": "Bundler", "strict": true, "noEmit": true } }"#,
    );
    for (path, content) in files {
        write(dir, path, content);
    }
    let mut args = vec!["--format", "json", "--fail-on", "none"];
    let joined;
    if !only.is_empty() {
        joined = only.join(",");
        args.push("--only");
        args.push(&joined);
    }
    let out = slopzero(dir, &args);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    serde_json::from_slice(&out.stdout).unwrap()
}

fn verified_move_for_rule<'a>(report: &'a Value, rule: &str) -> Option<(&'a Value, &'a Value)> {
    let moves = report["moves"].as_array()?;
    let patches = report["plan"]["patches"].as_array()?;
    let prefix = format!("{rule}:");
    for mv in moves {
        let clears = mv["clears"].as_array()?;
        let hits_rule = clears.iter().any(|c| c.as_str().is_some_and(|k| k.starts_with(&prefix)));
        if hits_rule {
            let pid = mv["patchId"].as_str()?;
            let patch = patches.iter().find(|p| p["id"].as_str() == Some(pid))?;
            return Some((mv, patch));
        }
    }
    None
}

fn patch_diff(patch: &Value) -> String {
    patch["files"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|f| f["hunks"].as_array().into_iter().flatten())
        .filter_map(Value::as_str)
        .collect::<Vec<_>>()
        .join("\n")
}

#[test]
fn high_frequency_vike_telefunc_s1_moves_are_oracle_verified() {
    let cases: &[(&str, &str, &str)] = &[
        ("single-use-alias", "export function double(n: number) {\n  const result = n * 2;\n  return result;\n}\n", "+  return n * 2;"),
        ("hoist-regex", "export function hasFoo(s: string) {\n  return /foo/i.test(s);\n}\n", "+const FOO_RE = /foo/i;"),
        (
            "hoistable-inner-function",
            "export function outer(x: number) {\n  function helper(n: number) {\n    const a = n + 1;\n    const b = a * 2;\n    const c = b - 3;\n    return c;\n  }\n  return helper(x);\n}\n",
            "+function helper(n: number) {",
        ),
        (
            "optional-chain-opportunity",
            "export function getName(user?: { profile?: { name: string } }) {\n  return user && user.profile && user.profile.name;\n}\n",
            "user?.profile?.name",
        ),
        (
            "confusing-void-expression",
            "function log(s: string): void { console.error(s); }\nexport function run(s: string) {\n  const x = log(s);\n}\n",
            "+  log(s);",
        ),
        (
            "nullish-default-opportunity",
            "export function pick(a: string | undefined, b: string) {\n  return a !== undefined ? a : b;\n}\n",
            "a ?? b",
        ),
        ("redundant-boolean-comparison", "export function check(flag: boolean) {\n  return flag === true;\n}\n", "+  return flag;"),
        (
            "boolean-naming",
            "export function status(x: number) {\n  const isNotReady = x < 0;\n  return !isNotReady;\n}\n",
            "+  const isReady = x >= 0;",
        ),
        ("loose-equality", "export function same(a: number, b: number) {\n  return a == b;\n}\n", "+  return a === b;"),
        (
            "early-let-mutation",
            "export function label(ok: boolean) {\n  let text;\n  if (ok) {\n    text = 'yes';\n  } else {\n    text = 'no';\n  }\n  return text;\n}\n",
            "+  const text = ok ? 'yes' : 'no';",
        ),
        (
            "else-after-exit",
            "export function work(n: number) {\n  let res = 0;\n  if (n < 0) {\n    return 0;\n  } else {\n    const doubled = n * 2;\n    res = doubled + 1;\n  }\n  return res;\n}\n",
            "+  const doubled = n * 2;",
        ),
        ("unnecessary-template-expression", "export function echo(s: string) {\n  return `${s}`;\n}\n", "+  return s;"),
        ("throw-non-error", "export function fail() {\n  throw 'boom';\n}\n", "+  throw new Error('boom');"),
        (
            "map-without-return",
            "export function notify(xs: string[], send: (s: string) => void) {\n  xs.map((x) => send(x));\n}\n",
            "+  xs.forEach((x) => send(x));",
        ),
        (
            "index-membership",
            "export function hasItem(xs: string[], x: string) {\n  return xs.indexOf(x) !== -1;\n}\n",
            "+  return xs.includes(x);",
        ),
        (
            "manual-starts-ends-with",
            "export function isHttp(url: string) {\n  return url.slice(0, 4) === 'http';\n}\n",
            "+  return url.startsWith('http');",
        ),
        ("meaningless-void", "function act(): void {}\nexport function go() {\n  void act();\n}\n", "+  act();"),
    ];

    for &(rule, src, expected) in cases {
        let report = scan_with_plan(&[("src/a.ts", src)], &[rule]);
        let (mv, patch) = verified_move_for_rule(&report, rule).unwrap_or_else(|| {
            panic!("expected verified move for `{rule}`\nfindings: {}\nadvice: {}", report["findings"], report["plan"]["advice"])
        });
        assert_eq!(mv["kind"].as_str(), Some("replace-chunk"), "rule `{rule}` kind");
        let diff = patch_diff(patch);
        assert!(diff.contains(expected), "rule `{rule}` diff missing `{expected}`:\n{diff}");
    }
}

#[test]
fn p1_p2_p3_p4_s1_correctness_and_perf_moves_are_oracle_verified() {
    let cases: &[(&str, &str, &str)] = &[
        ("array-callback-extra-args", "export function nums(xs: string[]) {\n  return xs.map(parseInt);\n}\n", "parseInt(x, 10)"),
        ("array-delete", "export function dropAt(xs: number[], i: number) {\n  delete xs[i];\n}\n", "+  xs.splice(i, 1);"),
        (
            "array-fill-shared-reference",
            "export function grid(n: number) {\n  const rows = new Array(n).fill([]);\n  rows[0].push(1);\n  return rows;\n}\n",
            "Array.from({ length: n }, () => [])",
        ),
        ("bad-bitwise-or-xor-power", "export const bits = 2 ^ 8;\n", "+export const bits = 2 ** 8;"),
        (
            "broken-sort-comparator",
            "export function sortAsc(xs: number[]) {\n  return xs.sort((a, b) => a > b);\n}\n",
            "a > b ? 1 : a < b ? -1 : 0",
        ),
        ("debugger-statement", "export function f(x: number) {\n  debugger;\n  return x;\n}\n", "-  debugger;"),
        (
            "duplicate-case",
            "export function pick(k: number) {\n  switch (k) {\n    case 1: return 'a';\n    case 1: return 'b';\n    default: return 'c';\n  }\n}\n",
            "-    case 1: return 'b';",
        ),
        (
            "focused-test",
            "declare const it: { (n: string, fn: () => void): void; only: (n: string, fn: () => void) => void };\nit.only('works', () => {});\n",
            "+it('works', () => {});",
        ),
        ("identical-operands", "export function isNanVal(x: number) {\n  return x !== x;\n}\n", "+  return Number.isNaN(x);"),
        (
            "ignored-pure-return",
            "export function norm(input: string) {\n  let s = input;\n  s.trim();\n  return s;\n}\n",
            "+  s = s.trim();",
        ),
        ("invalid-nan-or-neg-zero-check", "export function isNegZero(x: number) {\n  return x === -0;\n}\n", "+  return Object.is(x, -0);"),
        ("misrefactored-assign-op", "export function add(a: number, b: number) {\n  a += a + b;\n  return a;\n}\n", "+  a += b;"),
        ("non-global-regex-in-all-method", "export function all(s: string) {\n  return [...s.matchAll(/foo/i)];\n}\n", "/foo/ig"),
        ("self-assignment", "export function noop(x: number) {\n  x = x;\n  return x;\n}\n", "-  x = x;"),
        (
            "unsafe-negation",
            "export function missing(k: string, o: Record<string, number>) {\n  return !k in o;\n}\n",
            "+  return !(k in o);",
        ),
        ("boxed-primitive-wrapper", "export function wrap(x: unknown) {\n  return new String(x);\n}\n", "+  return String(x);"),
        (
            "coercing-global-isnan-isfinite",
            "export function check() {\n  return isNaN('' as unknown as number);\n}\n",
            "+  return Number.isNaN('' as unknown as number);",
        ),
        (
            "json-roundtrip-clone",
            "export function clone<T>(x: T): T {\n  return JSON.parse(JSON.stringify(x));\n}\n",
            "+  return structuredClone(x);",
        ),
        ("template-curly-in-string", "export function greet(name: string) {\n  return 'Hello ${name}';\n}\n", "+  return `Hello ${name}`;"),
        (
            "unsorted-array-sort",
            "export function sortNums(xs: number[]) {\n  return xs.sort();\n}\n",
            "+  return xs.sort((a, b) => a - b);",
        ),
        (
            "hot-path-allocation",
            "export function decodeAll(chunks: Uint8Array[]) {\n  let out = '';\n  for (const c of chunks) {\n    out += new TextDecoder().decode(c);\n  }\n  return out;\n}\n",
            "+  const cachedTextDecoder = new TextDecoder();",
        ),
        (
            "local-symbol-key",
            "const KEY = Symbol('state');\nexport function get() {\n  return (globalThis as Record<symbol, unknown>)[KEY];\n}\n",
            "Symbol.for('app:state')",
        ),
        ("side-effect-ternary", "export function act(ok: boolean, a: () => void, b: () => void) {\n  ok ? a() : b();\n}\n", "+  if (ok) {"),
        ("identity-mapper", "export function same(xs: number[]) {\n  return xs.map((x) => x);\n}\n", "+  return [...xs];"),
        (
            "rethrow-only-catch",
            "function boom(): number { throw new Error('fail'); }\nexport function load() {\n  try {\n    return boom();\n  } catch (e) {\n    throw e;\n  }\n}\n",
            "-  } catch (e) {",
        ),
        ("roundtrip-conversion", "export function text(x: unknown) {\n  return String(String(x));\n}\n", "+  return String(x);"),
        (
            "unthrowing-try",
            "export function safe(a: number) {\n  try {\n    const x = a;\n    return x;\n  } catch {\n    return 0;\n  }\n}\n",
            "-  try {",
        ),
    ];

    for &(rule, src, expected) in cases {
        let report = scan_with_plan(&[("src/a.ts", src)], &[rule]);
        let (mv, patch) = verified_move_for_rule(&report, rule).unwrap_or_else(|| {
            panic!("expected verified move for `{rule}`\nfindings: {}\nadvice: {}", report["findings"], report["plan"]["advice"])
        });
        assert_eq!(mv["kind"].as_str(), Some("replace-chunk"), "rule `{rule}` kind");
        let diff = patch_diff(patch);
        assert!(diff.contains(expected), "rule `{rule}` diff missing `{expected}`:\n{diff}");
    }
}

#[test]
fn s2_prune_local_moves_are_oracle_verified() {
    type MultiFileCase<'a> = (&'a str, &'a [(&'a str, &'a str)], &'a str);
    let cases: &[MultiFileCase<'_>] = &[
        ("unnecessary-condition", &[("src/a.ts", "export function len(s: string) {\n  return s?.length;\n}\n")], "+  return s.length;"),
        (
            "unused-binding",
            &[("src/a.ts", "export function f(x: number) {\n  const unused = 123;\n  return x;\n}\n")],
            "-  const unused = 123;",
        ),
        (
            "import-alias",
            &[
                ("src/lib.ts", "export const format = (s: string) => s;\n"),
                ("src/a.ts", "import { format as fmt } from './lib';\nexport const run = (s: string) => ({ fmt, out: fmt(s) });\n"),
            ],
            "fmt: format, out: format(s)",
        ),
        (
            "zombie-branch",
            &[(
                "src/a.ts",
                "const ENABLED = true;\nexport function f() {\n  if (ENABLED) {\n    return 1;\n  } else {\n    return 2;\n  }\n}\n",
            )],
            "+  return 1;",
        ),
        (
            "identical-branches",
            &[(
                "src/a.ts",
                "export function f(ok: boolean, x: number) {\n  if (ok) {\n    return x + 1;\n  } else {\n    return x + 1;\n  }\n}\n",
            )],
            "+  return x + 1;",
        ),
        (
            "unused-expression-statement",
            &[("src/a.ts", "export function f(a: number, b: number) {\n  a === b;\n  return a;\n}\n")],
            "-  a === b;",
        ),
        (
            "unused-parameter",
            &[("src/a.ts", "function helper(a: number, unused: number) {\n  return a;\n}\nexport const run = () => helper(1, 2);\n")],
            "_unused: number",
        ),
        (
            "stale-parameter-doc",
            &[(
                "src/a.ts",
                "/**\n * Add numbers.\n * @param a first\n * @param old removed\n */\nexport function add(a: number) {\n  return a;\n}\n",
            )],
            "- * @param old removed",
        ),
        (
            "unreachable-code",
            &[("src/a.ts", "export function f(x: number) {\n  return x;\n  const dead = x + 1;\n}\n")],
            "-  const dead = x + 1;",
        ),
        (
            "repeated-condition",
            &[("src/a.ts", "export function f(a: boolean, b: boolean) {\n  return a && b && a;\n}\n")],
            "+  return a && b;",
        ),
        ("empty-control-block", &[("src/a.ts", "export function f(ok: boolean) {\n  if (ok) {}\n  return 0;\n}\n")], "-  if (ok) {}"),
        (
            "unused-private-class-member",
            &[("src/a.ts", "export class Box {\n  private dead = 1;\n  value = 2;\n}\n")],
            "-  private dead = 1;",
        ),
        (
            "unused-suppression",
            &[("src/a.ts", "// slopzero-ignore loose-equality: no longer needed\nexport const ok = 1 === 1;\n")],
            "-// slopzero-ignore loose-equality: no longer needed",
        ),
    ];

    for &(rule, files, expected) in cases {
        let only: Vec<&str> = if rule == "unused-suppression" { vec![rule, "loose-equality"] } else { vec![rule] };
        let report = scan_with_plan(files, &only);
        let (mv, patch) = verified_move_for_rule(&report, rule).unwrap_or_else(|| {
            panic!("expected verified move for `{rule}`\nfindings: {}\nadvice: {}", report["findings"], report["plan"]["advice"])
        });
        assert_eq!(mv["kind"].as_str(), Some("prune-local"), "rule `{rule}` kind");
        let diff = patch_diff(patch);
        assert!(diff.contains(expected), "rule `{rule}` diff missing `{expected}`:\n{diff}");
    }
}

#[test]
fn semantic_guards_refuse_unsafe_rewrites() {
    // 1. Impure unused initializer MUST NOT be silently deleted.
    let impure = "declare function sideEffect(): number;\nexport function f() {\n  const unused = sideEffect();\n  return 1;\n}\n";
    let report = scan_with_plan(&[("src/a.ts", impure)], &["unused-binding"]);
    assert!(verified_move_for_rule(&report, "unused-binding").is_none(), "must not delete impure unused binding: {}", report["plan"]);

    // 2. `json-roundtrip-clone` MUST respect `engines.node < 17` (no `structuredClone`).
    let td = TempDir::new().unwrap();
    let dir = td.path();
    write(dir, "package.json", r#"{ "name": "old-node", "engines": { "node": ">=16.0.0" } }"#);
    write(dir, "src/a.ts", "export function clone<T>(x: T): T {\n  return JSON.parse(JSON.stringify(x));\n}\n");
    let out = slopzero(dir, &["--format", "json", "--fail-on", "none", "--only", "json-roundtrip-clone"]);
    assert_eq!(code(&out), 0);
    let old_report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert!(verified_move_for_rule(&old_report, "json-roundtrip-clone").is_none(), "must not emit structuredClone on Node 16");

    // 3. Exported double-negative boolean MUST NOT be renamed.
    let exported = "export const isNotReady = true;\n";
    let exp_report = scan_with_plan(&[("src/a.ts", exported)], &["boolean-naming"]);
    assert!(verified_move_for_rule(&exp_report, "boolean-naming").is_none(), "must not rename exported boolean-naming symbol");
}
