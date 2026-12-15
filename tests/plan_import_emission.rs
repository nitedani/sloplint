mod support;

use serde_json::Value;
use std::fs;
use std::path::Path;
use std::process::Command;
use support::{git, json, slopzero, write};
use tempfile::TempDir;

const VITE_PKG_JSON: (&str, &str) = (
    "package.json",
    r#"{
  "name": "vite-shape",
  "private": true,
  "type": "module",
  "exports": {
    ".": "./src/node/index.ts"
  }
}"#,
);

const HTML_PARENT_TS: &str = r#"export function injectHtmlProxies(id: string, url: string, index: number, js: string): string {
  let out = js
  out += `\nimport "${id}?html-proxy&index=${index}.js"`
  out += `\nimport "${id}?html-proxy&inline-css&index=${index}.css"`
  out += `\nimport "${id}?html-proxy&direct&index=${index}.js"`
  out += `\nimport ${JSON.stringify(url)}`
  out += `\nimport ${JSON.stringify(`${id}?inline-module&index=${index}.js`)}`
  const removalKey = `\nimport ${JSON.stringify(url)}`
  out = out.replace(removalKey, '')
  return out
}
"#;

const IMPORT_ANALYSIS_PARENT_TS: &str = r#"export function emitInterop(url: string, binding: string): string {
  const dyn = `import("${url}").then((m) => m.default)`
  const side = `import "${url}";\n`
  const def = `import ${binding} from "${url}";\n`
  return `${dyn}\n${side}${def}`
}
"#;

const ROLLDOWN_PARENT_TS: &str = r#"const FS_PREFIX = '/@fs/'

export function emitDepWrapper(id: string, isCss: boolean): string {
  const imported = `"${FS_PREFIX}${id}"`
  if (isCss) {
    return `import ${imported}`
  }
  return `export * from ${imported}`
}
"#;

const HTML_SAFE_TS: &str = r#"export function injectHtmlProxies(id: string, url: string, index: number, js: string): string {
  let out = js
  out += `\nimport ${JSON.stringify(`${id}?html-proxy&index=${index}.js`)}`
  out += `\nimport ${JSON.stringify(`${id}?html-proxy&inline-css&index=${index}.css`)}`
  out += `\nimport ${JSON.stringify(`${id}?html-proxy&direct&index=${index}.js`)}`
  out += `\nimport ${JSON.stringify(url)}`
  out += `\nimport ${JSON.stringify(`${id}?inline-module&index=${index}.js`)}`
  const removalKey = `\nimport ${JSON.stringify(url)}`
  out = out.replace(removalKey, '')
  return out
}
"#;

const IMPORT_ANALYSIS_SAFE_TS: &str = r#"export function emitInterop(url: string, binding: string): string {
  const dyn = `import(${JSON.stringify(url)}).then((m) => m.default)`
  const side = `import ${JSON.stringify(url)};\n`
  const def = `import ${binding} from ${JSON.stringify(url)};\n`
  return `${dyn}\n${side}${def}`
}
"#;

const ROLLDOWN_SAFE_TS: &str = r#"const FS_PREFIX = '/@fs/'

export function emitDepWrapper(id: string, isCss: boolean): string {
  const imported = JSON.stringify(`${FS_PREFIX}${id}`)
  if (isCss) {
    return `import ${imported}`
  }
  return `export * from ${imported}`
}
"#;

const INDEX_TS: &str = r#"export { injectHtmlProxies } from './plugins/html'
export { emitInterop } from './plugins/importAnalysis'
export { emitDepWrapper } from './optimizer/rolldownDepPlugin'
"#;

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
fn vite_shape_raw_quote_parent_proves_3003_of_5850_corruption_and_refuses_consolidation() {
    let files = [
        VITE_PKG_JSON,
        ("src/node/plugins/html.ts", HTML_PARENT_TS),
        ("src/node/plugins/importAnalysis.ts", IMPORT_ANALYSIS_PARENT_TS),
        ("src/node/optimizer/rolldownDepPlugin.ts", ROLLDOWN_PARENT_TS),
        ("src/node/index.ts", INDEX_TS),
    ];

    let (_dir, report) = scan(&files, &["--only", "scattered-import-emission"]);
    let findings = rule_findings(&report, "scattered-import-emission");
    assert_eq!(findings.len(), 1, "expected 1 scattered-import-emission finding: {report:#}");
    assert_eq!(findings[0]["measure"].as_u64(), Some(2), "measure must be distinct_files - 1 = 2: {findings:#?}");
    assert_eq!(findings[0]["witness"].as_array().unwrap().len(), 9, "expected 9 sibling witnesses across 10 sites");

    let msg = findings[0]["message"].as_str().unwrap_or("");
    assert!(
        msg.contains("3003/5850") && msg.contains("2270 invalid") && msg.contains("733 decoded mismatch") && msg.contains("`\"`"),
        "expected exact 3003/5850 round-trip corruption proof and shortest counterexample `\"`: {msg}"
    );

    // Must REFUSE to consolidate unsafe raw-quote slots!
    assert_eq!(report["plan"]["endstate"]["findings_cured"].as_u64(), Some(0), "{report:#}");
    assert!(
        report["plan"]["patches"].as_array().unwrap().is_empty(),
        "must refuse consolidation when raw-quote round-trip failures exist: {report:#}"
    );
}

#[test]
fn vite_shape_safe_json_stringify_consolidates_4_files_patch_equals_fix_and_idempotent() {
    let files = [
        VITE_PKG_JSON,
        ("src/node/plugins/html.ts", HTML_SAFE_TS),
        ("src/node/plugins/importAnalysis.ts", IMPORT_ANALYSIS_SAFE_TS),
        ("src/node/optimizer/rolldownDepPlugin.ts", ROLLDOWN_SAFE_TS),
        ("src/node/index.ts", INDEX_TS),
    ];

    let (_dir, report) = scan(&files, &["--only", "scattered-import-emission"]);
    let findings = rule_findings(&report, "scattered-import-emission");
    assert_eq!(findings.len(), 1, "{report:#}");
    assert_eq!(findings[0]["measure"].as_u64(), Some(2));
    let msg = findings[0]["message"].as_str().unwrap_or("");
    assert!(msg.contains("0/5850"), "expected 0/5850 clean round-trip proof: {msg}");

    assert_eq!(report["plan"]["endstate"]["findings_cured"].as_u64(), Some(1), "{report:#}");
    assert_eq!(report["plan"]["endstate"]["zero_regressions"].as_bool(), Some(true), "{report:#}");

    let patch_files: Vec<&str> = report["plan"]["patches"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|p| p["files"].as_array().unwrap().iter())
        .filter_map(|f| f["path"].as_str())
        .collect();
    assert_eq!(patch_files.len(), 4, "expected atomic 4-file patch (moduleSyntax.ts + 3 callers): {patch_files:?}");
    assert!(patch_files.contains(&"src/node/moduleSyntax.ts"), "{patch_files:?}");

    // Apply via `--fix` and via `--patch` + `git apply`, asserting byte-identical output.
    let dir_fix = TempDir::new().unwrap();
    let dir_patch = TempDir::new().unwrap();
    git(dir_patch.path(), &["init", "-q"]);
    for (rel, text) in &files {
        write(dir_fix.path(), rel, text);
        write(dir_patch.path(), rel, text);
    }

    let fix_out = slopzero(dir_fix.path(), &["--fix", "--only", "scattered-import-emission", "--fail-on", "none"]);
    assert_eq!(fix_out.status.code(), Some(0), "stderr={}", String::from_utf8_lossy(&fix_out.stderr));

    let patch_file = dir_patch.path().join("slopzero.patch");
    let patch_out =
        slopzero(dir_patch.path(), &["--patch", patch_file.to_str().unwrap(), "--only", "scattered-import-emission", "--fail-on", "none"]);
    assert_eq!(patch_out.status.code(), Some(0), "stderr={}", String::from_utf8_lossy(&patch_out.stderr));
    let apply = Command::new("git").current_dir(dir_patch.path()).args(["apply", patch_file.to_str().unwrap()]).output().unwrap();
    assert!(apply.status.success(), "git apply failed: {}", String::from_utf8_lossy(&apply.stderr));
    fs::remove_file(&patch_file).unwrap();

    let mut all_rels: Vec<&str> = files.iter().map(|(r, _)| *r).collect();
    all_rels.push("src/node/moduleSyntax.ts");
    assert_eq!(
        read_all_files(dir_fix.path(), &all_rels),
        read_all_files(dir_patch.path(), &all_rels),
        "`--fix` and `--patch` must produce byte-identical files including created moduleSyntax.ts"
    );

    let leaf_after = fs::read_to_string(dir_fix.path().join("src/node/moduleSyntax.ts")).unwrap();
    assert!(
        !leaf_after.lines().any(|l| l.trim_start().starts_with("import ")),
        "private leaf helper must have zero import declarations:\n{leaf_after}"
    );
    assert!(leaf_after.contains("export function formatModuleSpecifier"), "{leaf_after}");
    assert!(leaf_after.contains("export function emitSideEffectImport"), "{leaf_after}");
    assert!(leaf_after.contains("export function emitDefaultImport"), "{leaf_after}");
    assert!(leaf_after.contains("export function emitDynamicImport"), "{leaf_after}");

    let html_after = fs::read_to_string(dir_fix.path().join("src/node/plugins/html.ts")).unwrap();
    assert!(!html_after.contains("const removalKey"), "adjacent single-use temporary must be inlined:\n{html_after}");
    assert!(html_after.contains("out.replace(`\\n${emitSideEffectImport(url)}`, '')"), "{html_after}");

    let analysis_after = fs::read_to_string(dir_fix.path().join("src/node/plugins/importAnalysis.ts")).unwrap();
    assert!(analysis_after.contains("${emitDynamicImport(url)}.then((m) => m.default)"), "{analysis_after}");
    assert!(analysis_after.contains("${emitSideEffectImport(url)};\\n"), "{analysis_after}");
    assert!(analysis_after.contains("${emitDefaultImport(binding, url)};\\n"), "{analysis_after}");

    let dep_after = fs::read_to_string(dir_fix.path().join("src/node/optimizer/rolldownDepPlugin.ts")).unwrap();
    assert!(dep_after.contains("formatModuleSpecifier(`${FS_PREFIX}${id}`)"), "{dep_after}");
    assert!(dep_after.contains("return `import ${imported}`") && dep_after.contains("return `export * from ${imported}`"), "{dep_after}");

    // Idempotent second pass: 0 findings and 0 patch edits.
    let (post_code, post_report) = json(dir_fix.path(), &["--only", "scattered-import-emission", "--fail-on", "none"]);
    assert_eq!(post_code, 0);
    assert_eq!(rule_findings(&post_report, "scattered-import-emission").len(), 0, "{post_report:#}");
    assert!(post_report["plan"]["patches"].as_array().unwrap().is_empty(), "second pass must emit 0 edits: {post_report:#}");
}

#[test]
fn renamed_callers_and_wildcard_exports_pick_private_internal_leaf_with_nodenext_specifiers() {
    let files = [
        (
            "package.json",
            r#"{ "name": "bundler-kit", "private": true, "type": "module", "exports": { "./*": "./lib/*.ts", "./internal/*": null } }"#,
        ),
        (
            "tsconfig.json",
            r#"{ "compilerOptions": { "strict": true, "module": "nodenext", "moduleResolution": "nodenext", "target": "es2022" } }"#,
        ),
        ("lib/markup/docGen.ts", "export function addAsset(url: string): string {\n  return `\\nimport ${JSON.stringify(url)}`;\n}\n"),
        (
            "lib/graph/rewrite.ts",
            "export function makeLazy(spec: string, ident: string): string {\n  return `import(${JSON.stringify(spec)}).then(x => x)\\nimport ${ident} from ${JSON.stringify(spec)};`;\n}\n",
        ),
        (
            "lib/pack/shim.ts",
            "export function wrapDep(path: string, bare: boolean): string {\n  const lit = JSON.stringify(path);\n  return bare ? `import ${lit}` : `export * from ${lit}`;\n}\n",
        ),
        (
            "lib/index.ts",
            "export { addAsset } from './markup/docGen.js';\nexport { makeLazy } from './graph/rewrite.js';\nexport { wrapDep } from './pack/shim.js';\n",
        ),
    ];

    let (dir, report) = scan(&files, &["--only", "scattered-import-emission"]);
    assert_eq!(rule_findings(&report, "scattered-import-emission").len(), 1, "{report:#}");
    assert_eq!(report["plan"]["endstate"]["findings_cured"].as_u64(), Some(1), "{report:#}");
    assert_eq!(report["plan"]["endstate"]["zero_regressions"].as_bool(), Some(true), "{report:#}");

    let fix_out = slopzero(dir.path(), &["--fix", "--only", "scattered-import-emission", "--fail-on", "none"]);
    assert_eq!(fix_out.status.code(), Some(0));

    // Wildcard export `./*: ./lib/*.ts` with `./internal/*: null` must place the private leaf under `lib/internal/moduleSyntax.ts`.
    let leaf_after = fs::read_to_string(dir.path().join("lib/internal/moduleSyntax.ts")).unwrap();
    assert!(
        !leaf_after.lines().any(|l| l.trim_start().starts_with("import ")),
        "private leaf helper must have zero import declarations:\n{leaf_after}"
    );
    for rel in ["lib/markup/docGen.ts", "lib/graph/rewrite.ts", "lib/pack/shim.ts"] {
        let after = fs::read_to_string(dir.path().join(rel)).unwrap();
        assert!(after.contains("../internal/moduleSyntax.js"), "expected NodeNext .js import in {rel}:\n{after}");
    }

    let (_, post_report) = json(dir.path(), &["--only", "scattered-import-emission", "--fail-on", "none"]);
    assert_eq!(rule_findings(&post_report, "scattered-import-emission").len(), 0);
}

#[test]
fn negative_controls_fewer_than_three_shadowed_json_already_unified_and_cross_package() {
    // 1. Fewer than 3 eligible files (2 clean + 1 shadowing JSON + 1 shadowing String) -> 0 findings.
    let files = [
        ("package.json", r#"{ "name": "neg-import", "private": true, "type": "module", "main": "src/index.ts" }"#),
        ("src/a.ts", "export function a(u: string): string { return `import ${JSON.stringify(u)}`; }\n"),
        ("src/b.ts", "export function b(u: string): string { return `import(${JSON.stringify(u)})`; }\n"),
        (
            "src/shadowJson.ts",
            "const JSON = { stringify: (s: string) => s };\nexport function c(u: string): string { return `import ${JSON.stringify(u)}`; }\n",
        ),
        (
            "src/shadowString.ts",
            "function String(v: string): string { return v; }\nexport function d(u: string): string { return `import ${String(u)}`; }\n",
        ),
        (
            "src/index.ts",
            "export { a } from './a';\nexport { b } from './b';\nexport { c } from './shadowJson';\nexport { d } from './shadowString';\n",
        ),
    ];
    let (_dir, report) = scan(&files, &["--only", "scattered-import-emission"]);
    assert_eq!(rule_findings(&report, "scattered-import-emission").len(), 0, "{report:#}");

    // 2. Already-unified helper imported by 3 callers -> 0 findings.
    let unified = [
        ("package.json", r#"{ "name": "unified-import", "private": true, "type": "module", "main": "src/index.ts" }"#),
        (
            "src/moduleSyntax.ts",
            "export function formatModuleSpecifier(s: string): string { return JSON.stringify(s); }\n\
             export function emitSideEffectImport(s: string): string { return `import ${formatModuleSpecifier(s)}`; }\n\
             export function emitDynamicImport(s: string): string { return `import(${formatModuleSpecifier(s)})`; }\n",
        ),
        (
            "src/a.ts",
            "import { emitSideEffectImport } from './moduleSyntax';\nexport function a(u: string): string { return emitSideEffectImport(u); }\n",
        ),
        (
            "src/b.ts",
            "import { emitDynamicImport } from './moduleSyntax';\nexport function b(u: string): string { return emitDynamicImport(u); }\n",
        ),
        (
            "src/c.ts",
            "import { formatModuleSpecifier } from './moduleSyntax';\nexport function c(u: string): string { const s = formatModuleSpecifier(u); return `export * from ${s}`; }\n",
        ),
        ("src/index.ts", "export { a } from './a';\nexport { b } from './b';\nexport { c } from './c';\n"),
    ];
    let (_dir2, unified_report) = scan(&unified, &["--only", "scattered-import-emission"]);
    assert_eq!(rule_findings(&unified_report, "scattered-import-emission").len(), 0, "{unified_report:#}");

    // 3. Cross-package split (2 in pkg-a, 1 in pkg-b) -> 0 findings.
    let cross_pkg = [
        ("package.json", r#"{ "name": "mono-import", "private": true, "workspaces": ["packages/*"] }"#),
        ("packages/a/package.json", r#"{ "name": "pkg-a", "private": true, "type": "module", "main": "src/index.ts" }"#),
        ("packages/b/package.json", r#"{ "name": "pkg-b", "private": true, "type": "module", "main": "src/index.ts" }"#),
        ("packages/a/src/a.ts", "export function a(u: string): string { return `import ${JSON.stringify(u)}`; }\n"),
        ("packages/a/src/b.ts", "export function b(u: string): string { return `import(${JSON.stringify(u)})`; }\n"),
        ("packages/a/src/index.ts", "export { a } from './a';\nexport { b } from './b';\n"),
        ("packages/b/src/c.ts", "export function c(u: string, n: string): string { return `import ${n} from ${JSON.stringify(u)}`; }\n"),
        ("packages/b/src/index.ts", "export { c } from './c';\n"),
    ];
    let (_dir3, cross_report) = scan(&cross_pkg, &["--only", "scattered-import-emission"]);
    assert_eq!(rule_findings(&cross_report, "scattered-import-emission").len(), 0, "{cross_report:#}");
}

#[test]
fn full_suite_vite_shape_zero_regressions() {
    let files = [
        VITE_PKG_JSON,
        ("src/node/plugins/html.ts", HTML_SAFE_TS),
        ("src/node/plugins/importAnalysis.ts", IMPORT_ANALYSIS_SAFE_TS),
        ("src/node/optimizer/rolldownDepPlugin.ts", ROLLDOWN_SAFE_TS),
        ("src/node/index.ts", INDEX_TS),
    ];

    let (_dir, full_report) = scan(&files, &[]);
    assert_eq!(rule_findings(&full_report, "scattered-import-emission").len(), 1, "{full_report:#}");
    assert_eq!(full_report["plan"]["endstate"]["zero_regressions"].as_bool(), Some(true), "{full_report:#}");
    assert!(
        full_report["plan"]["endstate"]["findings_cured"].as_u64().unwrap_or(0) >= 1,
        "full suite must cure scattered-import-emission: {full_report:#}"
    );
}
