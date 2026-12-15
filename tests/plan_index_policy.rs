mod support;

use serde_json::Value;
use std::fs;
use std::path::Path;
use std::process::Command;
use support::{git, json, slopzero, write};
use tempfile::TempDir;

const EFFECT_PKG_JSON: (&str, &str) = (
    "package.json",
    r#"{
  "name": "effect-shape",
  "private": true,
  "type": "module",
  "exports": {
    "./*": "./src/*.ts",
    "./internal/*": null
  }
}"#,
);

const SCHEMA_GETTER_TS: &str = r#"const digitsRegex = /^\d+$/

export function parseBracketPath(raw: string): Array<string | number> {
  return raw.split(".").map((segment) => (digitsRegex.test(segment) ? globalThis.Number(segment) : segment))
}
"#;

const CONFIG_PROVIDER_TS: &str = r#"const indexRegex = /^(0|[1-9][0-9]*)$/

export function inferArrayLength(keys: ReadonlyArray<string>): number | undefined {
  if (keys.length === 0 || !keys.every((k) => indexRegex.test(k))) {
    return undefined
  }
  const maxIndex = Math.max(...keys.map((k) => parseInt(k, 10)))
  return maxIndex + 1
}
"#;

const JSON_PATCH_TS: &str = r#"export function parsePatchIndex(token: string, length: number): number {
  if (token === "-") {
    return length
  }
  if (!/^(0|[1-9]\d*)$/.test(token)) {
    throw new Error(`Invalid array index: ${token}`)
  }
  return Number(token)
}
"#;

const OPTIC_LOW_COHESION_TS: &str = r#"export class OptionalAccessor {
  private readonly tag: string
  private readonly label: string

  constructor(tag: string, label: string) {
    this.tag = tag
    this.label = label
  }

  readTag(): string {
    return this.tag
  }

  formatTag(): string {
    return `[${this.tag}]`
  }

  hasTag(expected: string): boolean {
    return this.tag === expected
  }

  readLabel(): string {
    return this.label
  }

  formatLabel(): string {
    return `(${this.label})`
  }

  removeKey(target: Record<PropertyKey, unknown> | Array<unknown>, key: PropertyKey): string {
    const index = typeof key === "symbol" ? NaN : Number(key)
    if (Array.isArray(target) && (typeof key === "number" || (String(index) === key && Number.isInteger(index) && index >= 0 && index < 0xFFFFFFFF))) {
      target.splice(index, 1)
    } else if (!Array.isArray(target)) {
      delete target[key]
    }
    return this.label
  }
}
"#;

const INDEX_TS: &str = r#"export { parseBracketPath } from "./SchemaGetter"
export { inferArrayLength } from "./ConfigProvider"
export { parsePatchIndex } from "./JsonPatch"
export { OptionalAccessor } from "./Optic"
"#;

fn effect_shape_files() -> Vec<(&'static str, &'static str)> {
    vec![
        EFFECT_PKG_JSON,
        ("src/SchemaGetter.ts", SCHEMA_GETTER_TS),
        ("src/ConfigProvider.ts", CONFIG_PROVIDER_TS),
        ("src/JsonPatch.ts", JSON_PATCH_TS),
        ("src/Optic.ts", OPTIC_LOW_COHESION_TS),
        ("src/index.ts", INDEX_TS),
    ]
}

fn scan(files: &[(&str, &str)], extra_args: &[&str]) -> (TempDir, Value) {
    let dir = TempDir::new().unwrap();
    for (rel, text) in files {
        write(dir.path(), rel, text);
    }
    let mut args = vec!["--fail-on", "none"];
    args.extend_from_slice(extra_args);
    let (code, report) = json(dir.path(), &args);
    assert_eq!(code, 0, "slopzero exited {code}: {report:#}");
    (dir, report)
}

fn rule_findings<'a>(report: &'a Value, rule_id: &str) -> Vec<&'a Value> {
    report["findings"].as_array().unwrap().iter().filter(|f| f["rule"].as_str() == Some(rule_id)).collect()
}

fn read_all_files(root: &Path, rels: &[&str]) -> Vec<(String, String)> {
    rels.iter().map(|&r| (r.to_string(), fs::read_to_string(root.join(r)).unwrap())).collect()
}

#[test]
fn effect_shape_four_file_fixture_verified_patch_equals_fix_and_idempotent() {
    let files = effect_shape_files();
    let (_dir, report) = scan(&files, &["--only", "divergent-index-policy,low-cohesion-class"]);

    // 1. Exactly 1 `divergent-index-policy` finding naming BOTH `"00"` and `"4294967295"`.
    let findings = rule_findings(&report, "divergent-index-policy");
    assert_eq!(findings.len(), 1, "expected 1 divergent-index-policy finding: {report:#}");
    assert_eq!(findings[0]["measure"].as_u64(), Some(3), "measure must be members - 1 = 3: {findings:#?}");
    assert_eq!(findings[0]["witness"].as_array().unwrap().len(), 3, "expected 3 sibling witnesses: {findings:#?}");
    let msg = findings[0]["message"].as_str().unwrap_or("");
    assert!(msg.contains("\"00\"") && msg.contains("\"4294967295\""), "message must surface shortest distinguishing inputs: {msg}");

    // 2. Judge-verified 4-file behavior-preserving patch (`src/internal/decimalKey.ts` + 3 callers),
    // automatically excluding `src/Optic.ts` because touching its low-cohesion class triggers a Judge regression!
    assert_eq!(report["plan"]["endstate"]["findings_cured"].as_u64(), Some(1), "{report:#}");
    assert_eq!(report["plan"]["endstate"]["zero_regressions"].as_bool(), Some(true), "{report:#}");
    let patch_files: Vec<&str> = report["plan"]["patches"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|p| p["files"].as_array().unwrap().iter())
        .filter_map(|f| f["path"].as_str())
        .collect();
    assert_eq!(patch_files.len(), 4, "expected 4-file refactor (1 leaf + 3 callers): {patch_files:?}");
    assert!(patch_files.contains(&"src/internal/decimalKey.ts"), "expected private internal leaf: {patch_files:?}");
    assert!(!patch_files.contains(&"src/Optic.ts"), "Optic.ts must stay byte-identical: {patch_files:?}");

    // 3. Apply via `--fix` and via `--patch` + `git apply`, asserting byte-identical output.
    let dir_fix = TempDir::new().unwrap();
    let dir_patch = TempDir::new().unwrap();
    git(dir_patch.path(), &["init", "-q"]);
    for (rel, text) in &files {
        write(dir_fix.path(), rel, text);
        write(dir_patch.path(), rel, text);
    }

    let fix_out = slopzero(dir_fix.path(), &["--fix", "--only", "divergent-index-policy,low-cohesion-class", "--fail-on", "none"]);
    assert_eq!(fix_out.status.code(), Some(0), "stderr={}", String::from_utf8_lossy(&fix_out.stderr));

    let patch_file = dir_patch.path().join("slopzero.patch");
    let patch_out = slopzero(
        dir_patch.path(),
        &["--patch", patch_file.to_str().unwrap(), "--only", "divergent-index-policy,low-cohesion-class", "--fail-on", "none"],
    );
    assert_eq!(patch_out.status.code(), Some(0), "stderr={}", String::from_utf8_lossy(&patch_out.stderr));
    let apply = Command::new("git").current_dir(dir_patch.path()).args(["apply", patch_file.to_str().unwrap()]).output().unwrap();
    assert!(apply.status.success(), "git apply failed: {}", String::from_utf8_lossy(&apply.stderr));
    fs::remove_file(&patch_file).unwrap();

    let mut all_rels: Vec<&str> = files.iter().map(|(r, _)| *r).collect();
    all_rels.push("src/internal/decimalKey.ts");
    assert_eq!(
        read_all_files(dir_fix.path(), &all_rels),
        read_all_files(dir_patch.path(), &all_rels),
        "`--fix` and `--patch` must produce byte-identical files including created helper"
    );

    // 4. Inspect created private helper and rewritten callers.
    let leaf_after = fs::read_to_string(dir_fix.path().join("src/internal/decimalKey.ts")).unwrap();
    assert!(!leaf_after.contains("import "), "private leaf helper must have zero imports:\n{leaf_after}");
    assert!(leaf_after.contains("export function decodeDigitsOrKey"), "missing decodeDigitsOrKey:\n{leaf_after}");
    assert!(leaf_after.contains("export function isUnpaddedDecimal"), "missing isUnpaddedDecimal:\n{leaf_after}");
    assert!(leaf_after.contains("export function parseUnpaddedDecimal"), "missing parseUnpaddedDecimal:\n{leaf_after}");

    let json_patch_after = fs::read_to_string(dir_fix.path().join("src/JsonPatch.ts")).unwrap();
    assert!(json_patch_after.contains("parseUnpaddedDecimal(token)"), "JsonPatch must call parseUnpaddedDecimal:\n{json_patch_after}");
    assert!(
        json_patch_after.contains("throw new Error(`Invalid array index: ${token}`)"),
        "throw site must stay intact:\n{json_patch_after}"
    );

    let optic_after = fs::read_to_string(dir_fix.path().join("src/Optic.ts")).unwrap();
    assert_eq!(optic_after, OPTIC_LOW_COHESION_TS, "Optic.ts must remain byte-identical");

    // 5. Idempotent second pass: 0 `divergent-index-policy` findings and 0 patch edits.
    let (post_code, post_report) = json(dir_fix.path(), &["--only", "divergent-index-policy", "--fail-on", "none"]);
    assert_eq!(post_code, 0);
    assert_eq!(rule_findings(&post_report, "divergent-index-policy").len(), 0, "{post_report:#}");
    assert!(post_report["plan"]["patches"].as_array().unwrap().is_empty(), "second pass must emit 0 edits: {post_report:#}");
}

#[test]
fn renamed_and_moved_callers_preserve_verdict_and_nodenext_specifiers() {
    let files = [
        (
            "package.json",
            r#"{ "name": "path-kit", "private": true, "type": "module", "exports": { "./*": "./lib/*.ts", "./internal/*": null } }"#,
        ),
        (
            "tsconfig.json",
            r#"{ "compilerOptions": { "strict": true, "module": "nodenext", "moduleResolution": "nodenext", "target": "es2022" } }"#,
        ),
        (
            "lib/tokens/bracket.ts",
            "const asciiDigits = /^[0-9]+$/;\n\
             export function splitToken(raw: string): Array<string | number> {\n  return raw.split('.').map((part) => (asciiDigits.test(part) ? Number(part) : part));\n}\n",
        ),
        (
            "lib/env/trie.ts",
            "const plainNum = /^(0|[1-9][0-9]*)$/;\n\
             export function nextSize(names: ReadonlyArray<string>): number | undefined {\n  if (names.length === 0 || !names.every((n) => plainNum.test(n))) return undefined;\n  return Math.max(...names.map((n) => parseInt(n, 10))) + 1;\n}\n",
        ),
        (
            "lib/patch/pointer.ts",
            "export function readSlot(seg: string): number {\n  if (!/^(0|[1-9]\\d*)$/.test(seg)) {\n    throw new RangeError(`Bad slot ${seg}`);\n  }\n  return Number(seg);\n}\n",
        ),
        (
            "lib/lens/optional.ts",
            "export function dropProperty(box: Record<PropertyKey, unknown> | Array<unknown>, prop: PropertyKey): void {\n\
               const pos = typeof prop === 'symbol' ? NaN : Number(prop);\n\
               if (Array.isArray(box) && (typeof prop === 'number' || (String(pos) === prop && Number.isInteger(pos) && pos >= 0 && pos < 2 ** 32 - 1))) {\n\
                 box.splice(pos, 1);\n\
               }\n\
             }\n",
        ),
        (
            "lib/index.ts",
            "export { splitToken } from './tokens/bracket.js';\n\
             export { nextSize } from './env/trie.js';\n\
             export { readSlot } from './patch/pointer.js';\n\
             export { dropProperty } from './lens/optional.js';\n",
        ),
    ];

    let (dir, report) = scan(&files, &["--only", "divergent-index-policy"]);
    let findings = rule_findings(&report, "divergent-index-policy");
    assert_eq!(findings.len(), 1, "{report:#}");
    let msg = findings[0]["message"].as_str().unwrap_or("");
    assert!(msg.contains("\"00\"") && msg.contains("\"4294967295\""), "{msg}");
    assert_eq!(report["plan"]["endstate"]["findings_cured"].as_u64(), Some(1), "{report:#}");
    assert_eq!(report["plan"]["endstate"]["zero_regressions"].as_bool(), Some(true), "{report:#}");

    let fix_out = slopzero(dir.path(), &["--fix", "--only", "divergent-index-policy", "--fail-on", "none"]);
    assert_eq!(fix_out.status.code(), Some(0));

    let leaf_after = fs::read_to_string(dir.path().join("lib/internal/decimalKey.ts")).unwrap();
    assert!(!leaf_after.contains("import "), "created leaf must have zero imports:\n{leaf_after}");
    let nodenext_callers = ["lib/tokens/bracket.ts", "lib/env/trie.ts", "lib/patch/pointer.ts", "lib/lens/optional.ts"]
        .iter()
        .filter(|rel| fs::read_to_string(dir.path().join(rel)).unwrap().contains("../internal/decimalKey.js"))
        .count();
    assert!(nodenext_callers >= 3, "expected at least 3 callers importing ../internal/decimalKey.js, got {nodenext_callers}");

    let (_, post_report) = json(dir.path(), &["--only", "divergent-index-policy", "--fail-on", "none"]);
    assert_eq!(rule_findings(&post_report, "divergent-index-policy").len(), 0);
}

#[test]
fn negative_controls_fewer_than_three_stateful_shadowed_and_already_unified() {
    let files = [
        ("package.json", r#"{ "name": "neg-index", "private": true, "type": "module", "main": "src/index.ts" }"#),
        // Only 2 clean files (< 3)
        ("src/twoA.ts", "const d = /^\\d+$/;\nexport function fA(s: string): number | string { return d.test(s) ? Number(s) : s; }\n"),
        (
            "src/twoB.ts",
            "const u = /^(0|[1-9][0-9]*)$/;\nexport function fB(xs: string[]): number { return xs.every((x) => u.test(x)) ? parseInt(xs[0], 10) : -1; }\n",
        ),
        // Stateful `g` regexes (must be ignored)
        (
            "src/stateful1.ts",
            "const d = /^\\d+$/g;\nexport function s1(s: string): number | string { return d.test(s) ? Number(s) : s; }\n",
        ),
        (
            "src/stateful2.ts",
            "const d = /^\\d+$/y;\nexport function s2(s: string): number | string { return d.test(s) ? Number(s) : s; }\n",
        ),
        // Shadowed `Number` intrinsic (must be ignored)
        (
            "src/shadowed.ts",
            "const d = /^\\d+$/;\nfunction Number(v: string): number { return v.length; }\nexport function sh(s: string): number | string { return d.test(s) ? Number(s) : s; }\n",
        ),
        (
            "src/index.ts",
            "export { fA } from './twoA';\nexport { fB } from './twoB';\nexport { s1 } from './stateful1';\nexport { s2 } from './stateful2';\nexport { sh } from './shadowed';\n",
        ),
    ];
    let (_dir, report) = scan(&files, &["--only", "divergent-index-policy"]);
    assert_eq!(rule_findings(&report, "divergent-index-policy").len(), 0, "{report:#}");

    // Already-unified helper imported by 3 callers -> 0 findings.
    let unified = [
        ("package.json", r#"{ "name": "unified-index", "private": true, "type": "module", "main": "src/index.ts" }"#),
        (
            "src/internal/decimalKey.ts",
            "const digitsPattern = /^\\d+$/;\n\
             function hasDecimalDigits(text: string): boolean { return digitsPattern.test(text); }\n\
             export function isUnpaddedDecimal(text: string): boolean { return hasDecimalDigits(text) && (text.length === 1 || !text.startsWith('0')); }\n\
             export function decodeDigitsOrKey(text: string): number | string { return hasDecimalDigits(text) ? Number(text) : text; }\n\
             export function parseUnpaddedDecimal(text: string): number | undefined { return isUnpaddedDecimal(text) ? Number(text) : undefined; }\n",
        ),
        (
            "src/a.ts",
            "import { decodeDigitsOrKey } from './internal/decimalKey';\nexport function decodeA(s: string): number | string { return decodeDigitsOrKey(s); }\n",
        ),
        (
            "src/b.ts",
            "import { isUnpaddedDecimal } from './internal/decimalKey';\nexport function checkB(xs: string[]): number { return xs.every((x) => isUnpaddedDecimal(x)) ? parseInt(xs[0], 10) : -1; }\n",
        ),
        (
            "src/c.ts",
            "import { parseUnpaddedDecimal } from './internal/decimalKey';\nexport function parseC(s: string): number { const n = parseUnpaddedDecimal(s); if (n === undefined) throw new Error(s); return n; }\n",
        ),
        ("src/index.ts", "export { decodeA } from './a';\nexport { checkB } from './b';\nexport { parseC } from './c';\n"),
    ];
    let (_dir2, unified_report) = scan(&unified, &["--only", "divergent-index-policy"]);
    assert_eq!(rule_findings(&unified_report, "divergent-index-policy").len(), 0, "{unified_report:#}");

    // Cross-package split: 2 files in pkg-a + 1 in pkg-b must NOT group together.
    let cross_pkg = [
        ("package.json", r#"{ "name": "mono-index", "private": true, "workspaces": ["packages/*"] }"#),
        ("packages/a/package.json", r#"{ "name": "pkg-a", "private": true, "type": "module", "main": "src/index.ts" }"#),
        ("packages/b/package.json", r#"{ "name": "pkg-b", "private": true, "type": "module", "main": "src/index.ts" }"#),
        (
            "packages/a/src/one.ts",
            "const d = /^\\d+$/;\nexport function f1(s: string): number | string { return d.test(s) ? Number(s) : s; }\n",
        ),
        (
            "packages/a/src/two.ts",
            "const u = /^(0|[1-9][0-9]*)$/;\nexport function f2(xs: string[]): number { return xs.every((x) => u.test(x)) ? parseInt(xs[0], 10) : -1; }\n",
        ),
        ("packages/a/src/index.ts", "export { f1 } from './one';\nexport { f2 } from './two';\n"),
        (
            "packages/b/src/three.ts",
            "export function f3(s: string): number { if (!/^(0|[1-9]\\d*)$/.test(s)) throw new Error(s); return Number(s); }\n",
        ),
        ("packages/b/src/index.ts", "export { f3 } from './three';\n"),
    ];
    let (_dir3, cross_report) = scan(&cross_pkg, &["--only", "divergent-index-policy"]);
    assert_eq!(rule_findings(&cross_report, "divergent-index-policy").len(), 0, "{cross_report:#}");
}

#[test]
fn full_suite_effect_shape_zero_regressions() {
    let files = effect_shape_files();
    let (_dir, full_report) = scan(&files, &[]);
    assert_eq!(rule_findings(&full_report, "divergent-index-policy").len(), 1, "{full_report:#}");
    assert_eq!(full_report["plan"]["endstate"]["zero_regressions"].as_bool(), Some(true), "{full_report:#}");
    assert!(
        full_report["plan"]["endstate"]["findings_cured"].as_u64().unwrap_or(0) >= 1,
        "full suite must cure divergent-index-policy: {full_report:#}"
    );
}
