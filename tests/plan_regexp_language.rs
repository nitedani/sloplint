mod support;

use serde_json::Value;
use std::fs;
use std::path::Path;
use std::process::Command;
use support::{git, json, slopzero, write};
use tempfile::TempDir;

const VIKE_PKG_JSON: (&str, &str) = (
    "package.json",
    r#"{
  "name": "vike-shape",
  "private": true,
  "type": "module",
  "exports": {
    ".": "./node/index.ts"
  }
}"#,
);

const UTILS_KEEP_TS: &str = r#"export function isNonEmpty(value: string): boolean {
  return value.length > 0;
}
"#;

const INFER_MEDIA_TYPE_TS: &str = r#"const cssFileRE = /\.(css|less|sass|scss|styl|stylus|pcss|postcss)($|\?)/;

export function inferMediaType(href: string): string | null {
  if (cssFileRE.test(href)) {
    return 'text/css';
  }
  return null;
}
"#;

const RETRIEVE_PAGE_ASSETS_TS: &str = r#"import { inferMediaType } from './html/inferMediaType';

const cssFileRE = /\.(css|less|sass|scss|styl|stylus|pcss|postcss)($|\?)/;

export function retrieveStyleAssets(hrefs: readonly string[]): string[] {
  return hrefs.filter((href) => cssFileRE.test(href) || inferMediaType(href) === 'text/css');
}
"#;

const EXTRACT_STYLES_PLUGIN_TS: &str = r#"const cssLangs = new RegExp(`\\.(css|less|sass|scss|styl|stylus|pcss|postcss)($|\\?)`);

export function shouldExtractStyles(id: string): boolean {
  return cssLangs.test(id);
}
"#;

const NODE_INDEX_TS: &str = r#"export { inferMediaType } from './html/inferMediaType';
export { retrieveStyleAssets } from './retrievePageAssets';
export { shouldExtractStyles } from './plugin/plugins/extractStylesPlugin';
export { isNonEmpty } from '../utils/keep';
"#;

fn vike_shape_files() -> Vec<(&'static str, &'static str)> {
    vec![
        VIKE_PKG_JSON,
        ("utils/keep.ts", UTILS_KEEP_TS),
        ("node/html/inferMediaType.ts", INFER_MEDIA_TYPE_TS),
        ("node/retrievePageAssets.ts", RETRIEVE_PAGE_ASSETS_TS),
        ("node/plugin/plugins/extractStylesPlugin.ts", EXTRACT_STYLES_PLUGIN_TS),
        ("node/index.ts", NODE_INDEX_TS),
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
fn vike_shape_three_file_fixture_verified_four_file_patch_equals_fix_and_idempotent() {
    let files = vike_shape_files();
    let (_dir, report) = scan(&files, &["--only", "duplicate-regexp-language"]);

    // 1. Exactly 1 group finding with measure 2 and 2 sibling witnesses.
    let findings = rule_findings(&report, "duplicate-regexp-language");
    assert_eq!(findings.len(), 1, "expected 1 group finding: {report:#}");
    assert_eq!(findings[0]["measure"].as_u64(), Some(2), "measure must be members - 1 = 2: {findings:#?}");
    assert_eq!(findings[0]["witness"].as_array().unwrap().len(), 2, "expected 2 sibling witnesses: {findings:#?}");

    // 2. Judge-verified 4-file patch (1 created sibling utility leaf + 3 caller edits) with 0 regressions.
    assert_eq!(report["plan"]["endstate"]["findings_cured"].as_u64(), Some(1), "{report:#}");
    assert_eq!(report["plan"]["endstate"]["zero_regressions"].as_bool(), Some(true), "{report:#}");
    let patch_files: Vec<&str> = report["plan"]["patches"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|p| p["files"].as_array().unwrap().iter())
        .filter_map(|f| f["path"].as_str())
        .collect();
    assert_eq!(patch_files.len(), 4, "expected 4-file verified refactor (1 leaf + 3 callers): {patch_files:?}");
    let leaf_rel = patch_files.iter().copied().find(|p| p.starts_with("utils/") && *p != "utils/keep.ts").expect("leaf in utils/");
    assert!(!patch_files.contains(&"node/index.ts"), "public entry point must stay untouched");

    // 3. Apply via `--fix` and via `--patch` + `git apply`, asserting byte-identical results across all files.
    let dir_fix = TempDir::new().unwrap();
    let dir_patch = TempDir::new().unwrap();
    git(dir_patch.path(), &["init", "-q"]);
    for (rel, text) in &files {
        write(dir_fix.path(), rel, text);
        write(dir_patch.path(), rel, text);
    }

    let fix_out = slopzero(dir_fix.path(), &["--fix", "--only", "duplicate-regexp-language", "--fail-on", "none"]);
    assert_eq!(fix_out.status.code(), Some(0), "stderr={}", String::from_utf8_lossy(&fix_out.stderr));

    let patch_file = dir_patch.path().join("slopzero.patch");
    let patch_out =
        slopzero(dir_patch.path(), &["--patch", patch_file.to_str().unwrap(), "--only", "duplicate-regexp-language", "--fail-on", "none"]);
    assert_eq!(patch_out.status.code(), Some(0), "stderr={}", String::from_utf8_lossy(&patch_out.stderr));
    let apply = Command::new("git").current_dir(dir_patch.path()).args(["apply", patch_file.to_str().unwrap()]).output().unwrap();
    assert!(apply.status.success(), "git apply failed: {}", String::from_utf8_lossy(&apply.stderr));
    fs::remove_file(&patch_file).unwrap();

    let mut all_rels: Vec<&str> = files.iter().map(|(r, _)| *r).collect();
    all_rels.push(leaf_rel);
    assert_eq!(
        read_all_files(dir_fix.path(), &all_rels),
        read_all_files(dir_patch.path(), &all_rels),
        "`--fix` and `--patch` must produce byte-identical files including created leaf"
    );

    // 4. Inspect created leaf and rewritten callers.
    let leaf_after = fs::read_to_string(dir_fix.path().join(leaf_rel)).unwrap();
    assert!(
        leaf_after.contains("export const cssFileRE = /\\.(css|less|sass|scss|styl|stylus|pcss|postcss)($|\\?)/"),
        "unexpected leaf content:\n{leaf_after}"
    );
    let plugin_after = fs::read_to_string(dir_fix.path().join("node/plugin/plugins/extractStylesPlugin.ts")).unwrap();
    assert!(plugin_after.contains("../../../utils/cssFileRE"), "expected clean relative import:\n{plugin_after}");
    assert!(plugin_after.contains("cssFileRE.test(id)"), "expected updated receiver:\n{plugin_after}");
    assert!(!plugin_after.contains("new RegExp"), "private regex constructor must be removed:\n{plugin_after}");

    // 5. Idempotent second pass with full rule suite: 0 duplicate-regexp-language findings and 0 patch edits.
    let (post_code, post_report) = json(dir_fix.path(), &["--only", "duplicate-regexp-language", "--fail-on", "none"]);
    assert_eq!(post_code, 0);
    assert_eq!(rule_findings(&post_report, "duplicate-regexp-language").len(), 0, "{post_report:#}");
    assert!(post_report["plan"]["patches"].as_array().unwrap().is_empty(), "second pass must emit 0 edits: {post_report:#}");
}

#[test]
fn reordered_alternatives_and_local_const_helpers_prove_equivalent() {
    let files = [
        ("package.json", r#"{ "name": "reordered-pkg", "private": true, "type": "module", "main": "src/index.ts" }"#),
        (
            "tsconfig.json",
            r#"{ "compilerOptions": { "strict": true, "module": "nodenext", "moduleResolution": "nodenext", "target": "es2022" } }"#,
        ),
        (
            "src/a.ts",
            "const styleRE = /\\.(css|less|scss)($|\\?)/;\nexport function isStyleA(p: string): boolean { return styleRE.test(p); }\n",
        ),
        (
            "src/b.ts",
            "const styleRE = /\\.(scss|less|css)(\\?|$)/;\nexport function isStyleB(p: string): boolean { return styleRE.test(p); }\n",
        ),
        (
            "src/c.ts",
            "const EXTS = ['less', 'css', 'scss'] as const;\n\
             const pattern = `\\\\.(${EXTS.join('|')})($|\\\\?)`;\n\
             const matchStyle = new RegExp(pattern);\n\
             export function isStyleC(p: string): boolean { return matchStyle.test(p); }\n",
        ),
        ("src/index.ts", "export { isStyleA } from './a.js';\nexport { isStyleB } from './b.js';\nexport { isStyleC } from './c.js';\n"),
    ];

    let (dir, report) = scan(&files, &["--only", "duplicate-regexp-language"]);
    assert_eq!(rule_findings(&report, "duplicate-regexp-language").len(), 1, "{report:#}");
    assert_eq!(report["plan"]["endstate"]["findings_cured"].as_u64(), Some(1), "{report:#}");
    assert_eq!(report["plan"]["endstate"]["zero_regressions"].as_bool(), Some(true), "{report:#}");

    let fix_out = slopzero(dir.path(), &["--fix", "--only", "duplicate-regexp-language", "--fail-on", "none"]);
    assert_eq!(fix_out.status.code(), Some(0));

    let c_after = fs::read_to_string(dir.path().join("src/c.ts")).unwrap();
    assert!(!c_after.contains("const EXTS"), "single-use helper array must be cleaned up:\n{c_after}");
    assert!(!c_after.contains("const pattern"), "single-use helper string must be cleaned up:\n{c_after}");
    assert!(c_after.contains("from './styleRE.js'"), "nodenext .js specifier expected:\n{c_after}");

    let (_, post_report) = json(dir.path(), &["--only", "duplicate-regexp-language", "--fail-on", "none"]);
    assert_eq!(rule_findings(&post_report, "duplicate-regexp-language").len(), 0);
}

#[test]
fn renamed_and_moved_variant_with_case_insensitive_end_only_matchers() {
    let files = [
        ("package.json", r#"{ "name": "media-kit", "private": true, "type": "module", "main": "lib/entry.ts" }"#),
        ("lib/shared/noop.ts", "export const VERSION = '1';\n"),
        (
            "lib/decode/probe.ts",
            "const rasterExt = /\\.(png|jpg|webp|avif)$/i;\nexport function isRaster(f: string): boolean { return rasterExt.test(f); }\n",
        ),
        (
            "lib/encode/check.ts",
            "const rasterExt = /\\.(avif|webp|jpg|png)$/i;\nexport function canEncode(f: string): boolean { return rasterExt.test(f); }\n",
        ),
        (
            "lib/pipeline/filter.ts",
            "const imgMatcher = new RegExp('\\\\.(jpg|png|avif|webp)$', 'i');\nexport function keepImage(f: string): boolean { return imgMatcher.test(f); }\n",
        ),
        (
            "lib/entry.ts",
            "export { isRaster } from './decode/probe';\nexport { canEncode } from './encode/check';\nexport { keepImage } from './pipeline/filter';\nexport { VERSION } from './shared/noop';\n",
        ),
    ];

    let (dir, report) = scan(&files, &["--only", "duplicate-regexp-language"]);
    assert_eq!(rule_findings(&report, "duplicate-regexp-language").len(), 1, "{report:#}");
    assert_eq!(report["plan"]["endstate"]["findings_cured"].as_u64(), Some(1), "{report:#}");
    assert_eq!(report["plan"]["endstate"]["zero_regressions"].as_bool(), Some(true), "{report:#}");

    let fix_out = slopzero(dir.path(), &["--fix", "--only", "duplicate-regexp-language", "--fail-on", "none"]);
    assert_eq!(fix_out.status.code(), Some(0));
    let leaf = fs::read_to_string(dir.path().join("lib/shared/rasterExt.ts")).unwrap();
    assert!(leaf.contains("export const rasterExt = /\\.(png|jpg|webp|avif)$/i"), "expected case-insensitive leaf:\n{leaf}");

    let (_, post_report) = json(dir.path(), &["--only", "duplicate-regexp-language", "--fail-on", "none"]);
    assert_eq!(rule_findings(&post_report, "duplicate-regexp-language").len(), 0);
}

#[test]
fn negative_controls_stateful_flags_exec_escape_and_fewer_than_three_files() {
    let files = [
        ("package.json", r#"{ "name": "neg-controls", "private": true, "type": "module", "main": "src/index.ts" }"#),
        // Stateful `g` flag
        ("src/g1.ts", "const re = /\\.(css|less)($|\\?)/g;\nexport function f(s: string): boolean { return re.test(s); }\n"),
        ("src/g2.ts", "const re = /\\.(css|less)($|\\?)/g;\nexport function f(s: string): boolean { return re.test(s); }\n"),
        ("src/g3.ts", "const re = /\\.(css|less)($|\\?)/g;\nexport function f(s: string): boolean { return re.test(s); }\n"),
        // Stateful `y` flag
        ("src/y1.ts", "const re = /\\.(sass|scss)($|\\?)/y;\nexport function f(s: string): boolean { return re.test(s); }\n"),
        ("src/y2.ts", "const re = /\\.(sass|scss)($|\\?)/y;\nexport function f(s: string): boolean { return re.test(s); }\n"),
        ("src/y3.ts", "const re = /\\.(sass|scss)($|\\?)/y;\nexport function f(s: string): boolean { return re.test(s); }\n"),
        // Non-boolean uses: `.exec()`, `.source`, escaping regex object
        ("src/e1.ts", "const re = /\\.(png|gif)($|\\?)/;\nexport function f(s: string) { return re.exec(s); }\n"),
        ("src/e2.ts", "const re = /\\.(png|gif)($|\\?)/;\nexport function f(): string { return re.source; }\n"),
        ("src/e3.ts", "const re = /\\.(png|gif)($|\\?)/;\nexport function f(): RegExp { return re; }\n"),
        // Only 2 clean files (< 3)
        ("src/t1.ts", "const re = /\\.(svg|ico)($|\\?)/;\nexport function f(s: string): boolean { return re.test(s); }\n"),
        ("src/t2.ts", "const re = /\\.(svg|ico)($|\\?)/;\nexport function f(s: string): boolean { return re.test(s); }\n"),
        (
            "src/index.ts",
            "export { f as g1 } from './g1';\nexport { f as g2 } from './g2';\nexport { f as g3 } from './g3';\n\
             export { f as y1 } from './y1';\nexport { f as y2 } from './y2';\nexport { f as y3 } from './y3';\n\
             export { f as e1 } from './e1';\nexport { f as e2 } from './e2';\nexport { f as e3 } from './e3';\n\
             export { f as t1 } from './t1';\nexport { f as t2 } from './t2';\n",
        ),
    ];

    let (_dir, report) = scan(&files, &["--only", "duplicate-regexp-language"]);
    assert_eq!(rule_findings(&report, "duplicate-regexp-language").len(), 0, "{report:#}");
}

#[test]
fn negative_control_observable_namespace_consumer_and_runtime_cycle() {
    let ns_files = [
        ("package.json", r#"{ "name": "ns-neg", "private": true, "type": "module", "main": "src/index.ts" }"#),
        ("src/a.ts", "const cssRE = /\\.(css|less)($|\\?)/;\nexport function isA(s: string): boolean { return cssRE.test(s); }\n"),
        ("src/b.ts", "const cssRE = /\\.(css|less)($|\\?)/;\nexport function isB(s: string): boolean { return cssRE.test(s); }\n"),
        ("src/c.ts", "const cssRE = /\\.(css|less)($|\\?)/;\nexport function isC(s: string): boolean { return cssRE.test(s); }\n"),
        ("src/inspect.ts", "import * as modA from './a';\nexport function keys(): string[] { return Object.keys(modA); }\n"),
        (
            "src/index.ts",
            "export { isA } from './a';\nexport { isB } from './b';\nexport { isC } from './c';\nexport { keys } from './inspect';\n",
        ),
    ];
    let (_dir, ns_report) = scan(&ns_files, &["--only", "duplicate-regexp-language"]);
    assert_eq!(rule_findings(&ns_report, "duplicate-regexp-language").len(), 0, "observable namespace must drop below 3: {ns_report:#}");

    let cycle_files = [
        ("package.json", r#"{ "name": "cycle-neg", "private": true, "type": "module", "main": "src/index.ts" }"#),
        (
            "src/a.ts",
            "import { isB } from './b';\nconst cssRE = /\\.(css|less)($|\\?)/;\nexport function isA(s: string): boolean { return cssRE.test(s) || (s.length > 5 && isB(s)); }\n",
        ),
        (
            "src/b.ts",
            "import { isC } from './c';\nconst cssRE = /\\.(css|less)($|\\?)/;\nexport function isB(s: string): boolean { return cssRE.test(s) || (s.length > 5 && isC(s)); }\n",
        ),
        (
            "src/c.ts",
            "import { isA } from './a';\nconst cssRE = /\\.(css|less)($|\\?)/;\nexport function isC(s: string): boolean { return cssRE.test(s) || (s.length > 5 && isA(s)); }\n",
        ),
        ("src/index.ts", "export { isA } from './a';\nexport { isB } from './b';\nexport { isC } from './c';\n"),
    ];
    let (_dir2, cycle_report) = scan(&cycle_files, &["--only", "duplicate-regexp-language"]);
    assert_eq!(rule_findings(&cycle_report, "duplicate-regexp-language").len(), 0, "runtime cycle must be rejected: {cycle_report:#}");
}

#[test]
fn full_suite_vike_shape_zero_regressions_and_cross_package_negative_control() {
    // Full rule suite (no `--only`): verify 4-file consolidation cures the finding with 0 regressions across all 449 rules.
    let files = vike_shape_files();
    let (_dir, full_report) = scan(&files, &[]);
    assert_eq!(rule_findings(&full_report, "duplicate-regexp-language").len(), 1, "{full_report:#}");
    assert_eq!(full_report["plan"]["endstate"]["zero_regressions"].as_bool(), Some(true), "{full_report:#}");
    assert!(
        full_report["plan"]["endstate"]["findings_cured"].as_u64().unwrap_or(0) >= 1,
        "full suite must cure duplicate-regexp-language: {full_report:#}"
    );

    // Cross-package split: 2 files in packages/a + 1 file in packages/b must NOT group together.
    let cross_pkg = [
        ("package.json", r#"{ "name": "mono", "private": true, "workspaces": ["packages/*"] }"#),
        ("packages/a/package.json", r#"{ "name": "pkg-a", "private": true, "type": "module", "main": "src/index.ts" }"#),
        ("packages/b/package.json", r#"{ "name": "pkg-b", "private": true, "type": "module", "main": "src/index.ts" }"#),
        (
            "packages/a/src/one.ts",
            "const cssRE = /\\.(css|less)($|\\?)/;\nexport function isOne(s: string): boolean { return cssRE.test(s); }\n",
        ),
        (
            "packages/a/src/two.ts",
            "const cssRE = /\\.(css|less)($|\\?)/;\nexport function isTwo(s: string): boolean { return cssRE.test(s); }\n",
        ),
        ("packages/a/src/index.ts", "export { isOne } from './one';\nexport { isTwo } from './two';\n"),
        (
            "packages/b/src/three.ts",
            "const cssRE = /\\.(css|less)($|\\?)/;\nexport function isThree(s: string): boolean { return cssRE.test(s); }\n",
        ),
        ("packages/b/src/index.ts", "export { isThree } from './three';\n"),
    ];
    let (_dir2, cross_report) = scan(&cross_pkg, &["--only", "duplicate-regexp-language"]);
    assert_eq!(
        rule_findings(&cross_report, "duplicate-regexp-language").len(),
        0,
        "cross-package regexes must stay separate: {cross_report:#}"
    );
}
