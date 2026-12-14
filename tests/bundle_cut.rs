//! Integration tests for `eager-heavy-dependency-cut` (startup bundle minimum-cut prover).

mod support;

use std::path::Path;
use support::{json, rules, write};
use tempfile::TempDir;

const RULE: &str = "eager-heavy-dependency-cut";

/// Build a valid JS module of at least `target_bytes` source bytes exporting `render` and `format`.
fn make_js_payload(target_bytes: usize) -> String {
    let header = "export function render(input) { return TABLE[0] + input }\nexport function format(input) { return input + TABLE[0] }\nconst TABLE = [\n";
    let footer = "]\n";
    let mut out = String::with_capacity(target_bytes + 256);
    out.push_str(header);
    let mut i = 0usize;
    while out.len() + footer.len() < target_bytes {
        out.push_str(&format!("  \"row_{i:06}_payload_padding_data_0123456789abcdef\",\n"));
        i += 1;
    }
    out.push_str(footer);
    out
}

fn install_package(root: &Path, name: &str, target_bytes: usize) -> usize {
    let payload = make_js_payload(target_bytes);
    let actual_bytes = payload.len();
    write(
        root,
        &format!("node_modules/{name}/package.json"),
        &format!(r#"{{ "name": "{name}", "type": "module", "main": "./dist/index.js", "exports": {{ ".": "./dist/index.js" }} }}"#),
    );
    write(root, &format!("node_modules/{name}/dist/index.js"), &payload);
    actual_bytes
}

fn run_rule(dir: &Path) -> serde_json::Value {
    let (status, report) = json(dir, &["--only", RULE, "--fail-on", "none"]);
    assert_eq!(status, 0, "{report}");
    report
}

#[test]
fn single_movable_static_import_of_heavy_package_reports_cut_1_and_exact_kb() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{ "name": "app", "private": true, "main": "src/index.ts" }"#);
    let bytes = install_package(td.path(), "heavy-renderer", 200 * 1024);
    let expected_kb = (bytes as u64 + 512) / 1024;
    write(
        td.path(),
        "src/index.ts",
        "import { render } from 'heavy-renderer'\n\nexport async function handleRequest(body: string) {\n  return render(body)\n}\n",
    );

    let report = run_rule(td.path());
    assert_eq!(rules(&report), vec![RULE], "{report}");
    let finding = &report["findings"][0];
    assert_eq!(finding["path"], "src/index.ts");
    assert_eq!(finding["span"]["line"], 1);
    assert_eq!(finding["measure"], expected_kb);
    let msg = finding["message"].as_str().unwrap();
    assert!(msg.contains("heavy-renderer"), "{msg}");
    assert!(msg.contains(&format!("~{expected_kb} KB")), "{msg}");
    assert!(msg.contains("1 static import"), "{msg}");
    let witnesses = finding["witness"].as_array().unwrap();
    assert_eq!(witnesses.len(), 1, "{witnesses:?}");
    assert_eq!(witnesses[0]["path"], "src/index.ts");
    assert_eq!(witnesses[0]["span"]["line"], 1);
    assert!(witnesses[0]["note"].as_str().unwrap().contains("heavy-renderer"));
}

#[test]
fn diamond_shared_heavy_package_reports_cut_2_with_both_witnesses() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{ "name": "app", "private": true, "main": "src/index.ts" }"#);
    let bytes = install_package(td.path(), "heavy-highlighter", 220 * 1024);
    let expected_kb = (bytes as u64 + 512) / 1024;
    write(
        td.path(),
        "src/index.ts",
        "import { renderCode } from './code'\nimport { renderDiff } from './diff'\n\nexport async function handle(kind: string, text: string) {\n  return kind === 'diff' ? renderDiff(text) : renderCode(text)\n}\n",
    );
    write(
        td.path(),
        "src/code.ts",
        "import { render } from 'heavy-highlighter'\n\nexport async function renderCode(text: string) {\n  return render(text)\n}\n",
    );
    write(
        td.path(),
        "src/diff.ts",
        "import { format } from 'heavy-highlighter'\n\nexport async function renderDiff(text: string) {\n  return format(text)\n}\n",
    );

    let report = run_rule(td.path());
    assert_eq!(rules(&report), vec![RULE], "{report}");
    let finding = &report["findings"][0];
    assert_eq!(finding["measure"], expected_kb);
    let msg = finding["message"].as_str().unwrap();
    assert!(msg.contains("heavy-highlighter"), "{msg}");
    assert!(msg.contains(&format!("~{expected_kb} KB")), "{msg}");
    assert!(msg.contains("converting 1 of 2 static imports saves 0 KB; convert all 2 cut edges to dynamic `import()`"), "{msg}");
    let witnesses = finding["witness"].as_array().unwrap();
    assert_eq!(witnesses.len(), 2, "{witnesses:?}");
    let paths: Vec<&str> = witnesses.iter().map(|w| w["path"].as_str().unwrap()).collect();
    assert_eq!(paths, vec!["src/code.ts", "src/diff.ts"]);
    assert_eq!(witnesses[0]["span"]["line"], 1);
    assert_eq!(witnesses[1]["span"]["line"], 1);
}

#[test]
fn bottleneck_cut_beats_larger_leaf_cut() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{ "name": "app", "private": true, "main": "src/index.ts" }"#);
    install_package(td.path(), "heavy-pdf", 180 * 1024);
    write(
        td.path(),
        "src/index.ts",
        "import { exportFeature } from './feature'\n\nexport async function onExport(doc: string) {\n  return exportFeature(doc)\n}\n",
    );
    write(
        td.path(),
        "src/feature.ts",
        "import { partA } from './a'\nimport { partB } from './b'\n\nexport async function exportFeature(doc: string) {\n  return partA(doc) + partB(doc)\n}\n",
    );
    write(td.path(), "src/a.ts", "import { render } from 'heavy-pdf'\nexport function partA(doc: string) { return render(doc) }\n");
    write(td.path(), "src/b.ts", "import { format } from 'heavy-pdf'\nexport function partB(doc: string) { return format(doc) }\n");

    let report = run_rule(td.path());
    assert_eq!(rules(&report), vec![RULE], "{report}");
    let finding = &report["findings"][0];
    assert_eq!(finding["path"], "src/index.ts");
    let witnesses = finding["witness"].as_array().unwrap();
    assert_eq!(witnesses.len(), 1, "cutting 1 bottleneck edge beats cutting 2 leaf edges: {witnesses:?}");
    assert_eq!(witnesses[0]["path"], "src/index.ts");
    assert!(witnesses[0]["note"].as_str().unwrap().contains("./feature"));
}

#[test]
fn in_repo_heavy_data_module_reports_cut_1() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{ "name": "app", "private": true, "main": "src/index.ts" }"#);
    let payload = make_js_payload(170 * 1024);
    let expected_kb = (payload.len() as u64 + 512) / 1024;
    write(td.path(), "src/vendor/heavy-table.js", &payload);
    write(
        td.path(),
        "src/index.ts",
        "import { render } from './vendor/heavy-table.js'\n\nexport async function lookup(key: string) {\n  return render(key)\n}\n",
    );

    let report = run_rule(td.path());
    assert_eq!(rules(&report), vec![RULE], "{report}");
    let finding = &report["findings"][0];
    assert_eq!(finding["path"], "src/index.ts");
    assert_eq!(finding["measure"], expected_kb);
    assert!(finding["message"].as_str().unwrap().contains("src/vendor/heavy-table.js"));
}

#[test]
fn fp_guard_dynamic_import_already_used() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{ "name": "app", "private": true, "main": "src/index.ts" }"#);
    install_package(td.path(), "heavy-renderer", 200 * 1024);
    write(
        td.path(),
        "src/index.ts",
        "export async function handleRequest(body: string) {\n  const { render } = await import('heavy-renderer')\n  return render(body)\n}\n",
    );

    let report = run_rule(td.path());
    assert_eq!(rules(&report), Vec::<String>::new(), "{report}");
}

#[test]
fn fp_guard_import_type_only() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{ "name": "app", "private": true, "main": "src/index.ts" }"#);
    install_package(td.path(), "heavy-types", 200 * 1024);
    write(td.path(), "src/index.ts", "import type { render } from 'heavy-types'\n\nexport type Renderer = typeof render\n");

    let report = run_rule(td.path());
    assert_eq!(rules(&report), Vec::<String>::new(), "{report}");
}

#[test]
fn fp_guard_top_level_init_side_effect() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{ "name": "app", "private": true, "main": "src/index.ts" }"#);
    install_package(td.path(), "heavy-init", 200 * 1024);
    write(td.path(), "src/index.ts", "import { render } from 'heavy-init'\n\nexport const BOOT_BANNER = render('boot')\n");

    let report = run_rule(td.path());
    assert_eq!(rules(&report), Vec::<String>::new(), "{report}");
}

#[test]
fn fp_guard_cross_file_top_level_call_prevents_false_cut() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{ "name": "app", "private": true, "main": "src/index.ts" }"#);
    install_package(td.path(), "heavy-boot", 200 * 1024);
    write(td.path(), "src/index.ts", "import { boot } from './boot'\n\nboot()\n");
    write(td.path(), "src/boot.ts", "import { render } from 'heavy-boot'\n\nexport function boot() {\n  return render('init')\n}\n");

    let report = run_rule(td.path());
    assert_eq!(rules(&report), Vec::<String>::new(), "{report}");
}

#[test]
fn fp_guard_mixed_unmovable_and_movable_diamond_saves_zero_kb() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{ "name": "app", "private": true, "main": "src/index.ts" }"#);
    install_package(td.path(), "heavy-mixed", 200 * 1024);
    write(
        td.path(),
        "src/index.ts",
        "import { bootVal } from './eager'\nimport { lazyRun } from './lazy'\n\nconsole.log(bootVal)\nexport async function run(x: string) { return lazyRun(x) }\n",
    );
    write(td.path(), "src/eager.ts", "import { render } from 'heavy-mixed'\nexport const bootVal = render('startup')\n");
    write(
        td.path(),
        "src/lazy.ts",
        "import { format } from 'heavy-mixed'\nexport async function lazyRun(x: string) { return format(x) }\n",
    );

    let report = run_rule(td.path());
    assert_eq!(rules(&report), Vec::<String>::new(), "{report}");
}

#[test]
fn fp_guard_small_package_under_150kb() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{ "name": "app", "private": true, "main": "src/index.ts" }"#);
    install_package(td.path(), "tiny-helper", 8 * 1024);
    write(
        td.path(),
        "src/index.ts",
        "import { render } from 'tiny-helper'\n\nexport async function handleRequest(body: string) {\n  return render(body)\n}\n",
    );

    let report = run_rule(td.path());
    assert_eq!(rules(&report), Vec::<String>::new(), "{report}");
}

#[test]
fn fp_guard_test_script_and_bin_files_excluded() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{ "name": "app", "private": true, "bin": { "app": "src/cli.ts" } }"#);
    install_package(td.path(), "heavy-renderer", 200 * 1024);
    let body = "import { render } from 'heavy-renderer'\n\nexport async function run(x: string) {\n  return render(x)\n}\n";
    write(td.path(), "src/app.test.ts", body);
    write(td.path(), "scripts/generate.ts", body);
    write(td.path(), "examples/demo.ts", body);
    write(td.path(), "src/cli.ts", body);

    let report = run_rule(td.path());
    assert_eq!(rules(&report), Vec::<String>::new(), "{report}");
}

#[test]
fn fp_guard_bare_side_effect_import() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{ "name": "app", "private": true, "main": "src/index.ts" }"#);
    install_package(td.path(), "heavy-polyfill", 200 * 1024);
    write(td.path(), "src/index.ts", "import 'heavy-polyfill'\n\nexport function ready() { return true }\n");

    let report = run_rule(td.path());
    assert_eq!(rules(&report), Vec::<String>::new(), "{report}");
}
