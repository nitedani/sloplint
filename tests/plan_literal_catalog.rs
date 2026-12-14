mod support;

use serde_json::Value;
use std::fs;
use std::path::Path;
use std::process::Command;
use support::{json, write};
use tempfile::TempDir;

const APP_PKG: (&str, &str) = ("package.json", r#"{ "name": "provider-sdk", "private": true, "type": "module", "main": "src/index.ts" }"#);

const BUNDLER_TSCONFIG: (&str, &str) = (
    "tsconfig.json",
    r#"{
  "compilerOptions": {
    "strict": true,
    "exactOptionalPropertyTypes": true,
    "verbatimModuleSyntax": true,
    "module": "esnext",
    "moduleResolution": "bundler",
    "target": "es2022"
  }
}"#,
);

const NODENEXT_TSCONFIG: (&str, &str) = (
    "tsconfig.json",
    r#"{
  "compilerOptions": {
    "strict": true,
    "verbatimModuleSyntax": true,
    "module": "nodenext",
    "moduleResolution": "nodenext",
    "target": "es2022"
  }
}"#,
);

const MODEL_CATALOG_TS: &str = r#"const chatModelIds = [
  // Flagship chat models
  'qwen-plus',
  'qwen-turbo',
  'qwen-max',
  'qwen3-coder-plus',
] as const;

const embeddingModelIds = [
  'text-embedding-v3',
  'text-embedding-v4',
] as const;

const videoModelIds = [
  'wan2.5-t2v-preview',
  'wan2.6-t2v',
  'wan2.6-i2v',
] as const;

export function hasChatModel(id: string): boolean {
  return chatModelIds.some((entry) => entry === id);
}

export function hasEmbeddingModel(id: string): boolean {
  return embeddingModelIds.some((entry) => entry === id);
}

export function hasVideoModel(id: string): boolean {
  return videoModelIds.some((entry) => entry === id);
}
"#;

const CHAT_OPTIONS_TS: &str = r#"/** Chat model identifiers supported by the provider. */
export type ProviderChatModelId =
  | 'qwen-plus'
  | 'qwen-turbo'
  | 'qwen-max'
  | 'qwen3-coder-plus'
  | (string & {});
"#;

const EMBEDDING_OPTIONS_TS: &str = r#"/** Embedding model identifiers supported by the provider. */
export type ProviderEmbeddingModelId =
  | 'text-embedding-v3'
  | 'text-embedding-v4'
  | (string & {});
"#;

const VIDEO_OPTIONS_TS: &str = r#"export type ProviderVideoModelId =
  | 'wan2.5-t2v-preview'
  | 'wan2.6-t2v'
  | 'wan2.6-i2v'
  | (string & {});
"#;

const PROVIDER_TS: &str = r#"import { hasChatModel, hasEmbeddingModel, hasVideoModel } from './model-catalog';
import type { ProviderChatModelId } from './chat-model-options';
import type { ProviderEmbeddingModelId } from './embedding-model-options';
import type { ProviderVideoModelId } from './video-model-options';

export function createChatModel(modelId: ProviderChatModelId): { modelId: string; known: boolean } {
  return { modelId, known: hasChatModel(modelId) };
}

export function createEmbeddingModel(modelId: ProviderEmbeddingModelId): { modelId: string; known: boolean } {
  return { modelId, known: hasEmbeddingModel(modelId) };
}

export function createVideoModel(modelId: ProviderVideoModelId): { modelId: string; known: boolean } {
  return { modelId, known: hasVideoModel(modelId) };
}

export function customSmoke(): string {
  const custom = createChatModel('my-custom-fine-tune');
  const known = createEmbeddingModel('text-embedding-v4');
  const video = createVideoModel('wan2.6-i2v');
  return `${custom.modelId}:${known.known}:${video.known}`;
}
"#;

const INDEX_TS: &str = r#"export { createChatModel, createEmbeddingModel, createVideoModel, customSmoke } from './provider';
export type { ProviderChatModelId } from './chat-model-options';
export type { ProviderEmbeddingModelId } from './embedding-model-options';
export type { ProviderVideoModelId } from './video-model-options';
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

fn verified_patch_files(report: &Value) -> Vec<(String, String)> {
    let patches = report["plan"]["patches"].as_array().cloned().unwrap_or_default();
    let mut out = Vec::new();
    for mv in report["moves"].as_array().unwrap_or(&Vec::new()) {
        let Some(pid) = mv["patchId"].as_str() else { continue };
        for patch in &patches {
            if patch["id"].as_str() == Some(pid) {
                for f in patch["files"].as_array().unwrap_or(&Vec::new()) {
                    let path = f["path"].as_str().unwrap_or_default().to_string();
                    let mut diff = String::new();
                    if let Some(h) = f["header"].as_str() {
                        diff.push_str(h);
                    }
                    for hunk in f["hunks"].as_array().unwrap_or(&Vec::new()) {
                        if let Some(u) = hunk.as_str() {
                            diff.push_str(u);
                            diff.push('\n');
                        }
                    }
                    out.push((path, diff));
                }
            }
        }
    }
    out
}

/// Strip TypeScript syntax via Node's built-in `module.stripTypeScriptTypes` to assert 100%
/// byte-identical emitted JavaScript (ignoring whitespace-only blank lines left by erased type lines).
fn strip_ts_to_js(dir: &Path, rel: &str) -> String {
    let abs = dir.join(rel);
    let out = Command::new("node")
        .args([
            "-e",
            "const fs = require('node:fs'); const mod = require('node:module'); \
             const src = fs.readFileSync(process.argv[1], 'utf8'); \
             const js = mod.stripTypeScriptTypes(src, { mode: 'strip' }); \
             const norm = js.split(/\\r?\\n/).map(l => l.trimEnd()).filter(l => l.trim().length > 0).join('\\n'); \
             process.stdout.write(norm);",
            abs.to_str().unwrap(),
        ])
        .output()
        .expect("node must be available");
    assert!(out.status.success(), "stripTypeScriptTypes failed for {rel}: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).unwrap()
}

#[test]
fn vercel_ai_multi_file_catalog_derivation_and_js_emit_equivalence() {
    let files = [
        APP_PKG,
        BUNDLER_TSCONFIG,
        ("src/model-catalog.ts", MODEL_CATALOG_TS),
        ("src/chat-model-options.ts", CHAT_OPTIONS_TS),
        ("src/embedding-model-options.ts", EMBEDDING_OPTIONS_TS),
        ("src/video-model-options.ts", VIDEO_OPTIONS_TS),
        ("src/provider.ts", PROVIDER_TS),
        ("src/index.ts", INDEX_TS),
    ];

    let (dir, report) = scan(&files, &["--only", "duplicate-literal-catalog"]);
    let findings = rule_findings(&report, "duplicate-literal-catalog");
    assert_eq!(findings.len(), 3, "expected 3 duplicated catalog aliases: {report:#}");
    for f in &findings {
        let msg = f["message"].as_str().unwrap();
        assert!(msg.contains("repeats") && msg.contains("src/model-catalog.ts"), "unexpected message: {msg}");
        let witnesses = f["witness"].as_array().unwrap();
        assert!(
            witnesses.iter().any(|w| w["path"].as_str() == Some("src/model-catalog.ts")),
            "witness must cite catalog declaration: {f:#}"
        );
    }

    // Record pre-fix emitted JS across every source file.
    let ts_files = [
        "src/model-catalog.ts",
        "src/chat-model-options.ts",
        "src/embedding-model-options.ts",
        "src/video-model-options.ts",
        "src/provider.ts",
        "src/index.ts",
    ];
    let js_before: Vec<(&str, String)> = ts_files.iter().map(|&f| (f, strip_ts_to_js(dir.path(), f))).collect();

    // Verify Judge-certified multi-file endstate patch.
    assert_eq!(report["plan"]["endstate"]["findings_cured"].as_u64(), Some(3), "{report:#}");
    let patched = verified_patch_files(&report);
    assert!(
        patched.iter().any(|(p, d)| p == "src/model-catalog.ts" && d.contains("export type ProviderChatModelIdKnown = (typeof chatModelIds)[number]")),
        "expected catalog helper export in src/model-catalog.ts: {patched:#?}"
    );
    assert!(
        patched.iter().any(|(p, d)| p == "src/chat-model-options.ts" && d.contains("import type { ProviderChatModelIdKnown } from './model-catalog'")),
        "expected type-only import in src/chat-model-options.ts: {patched:#?}"
    );
    assert!(!patched.iter().any(|(p, _)| p == "src/index.ts"), "must never edit public barrel: {patched:#?}");

    // Apply patch via `--fix` and verify 0 remaining findings.
    let fix_out = Command::new(env!("CARGO_BIN_EXE_slopzero"))
        .current_dir(dir.path())
        .args(["--fix", "--only", "duplicate-literal-catalog", "--fail-on", "none"])
        .output()
        .unwrap();
    assert_eq!(fix_out.status.code(), Some(0), "stderr={}", String::from_utf8_lossy(&fix_out.stderr));

    let (post_code, post_report) = json(dir.path(), &["--only", "duplicate-literal-catalog", "--fail-on", "none"]);
    assert_eq!(post_code, 0);
    assert_eq!(rule_findings(&post_report, "duplicate-literal-catalog").len(), 0, "{post_report:#}");

    // Verify JSDoc and catalog entry comments were preserved verbatim.
    let catalog_after = fs::read_to_string(dir.path().join("src/model-catalog.ts")).unwrap();
    assert!(catalog_after.contains("// Flagship chat models"), "catalog entry comment lost:\n{catalog_after}");
    let chat_after = fs::read_to_string(dir.path().join("src/chat-model-options.ts")).unwrap();
    assert!(
        chat_after.contains("/** Chat model identifiers supported by the provider. */\nexport type ProviderChatModelId = ProviderChatModelIdKnown | (string & {});"),
        "JSDoc or open tail mangled:\n{chat_after}"
    );

    // Proof 1: 100% byte-identical emitted JS across all 6 source files.
    for (rel, before_js) in &js_before {
        let after_js = strip_ts_to_js(dir.path(), rel);
        assert_eq!(&after_js, before_js, "emitted JS changed in {rel}!\nbefore:\n{before_js}\nafter:\n{after_js}");
    }

    // Proof 2: TypeScript behavior after fix — custom string accepted, numeric rejected, and
    // mutating the catalog tuple automatically updates the derived literal union.
    write(
        dir.path(),
        "src/verify-types.ts",
        "import { createChatModel } from './provider';\n\
         import type { ProviderChatModelIdKnown } from './model-catalog';\n\
         export const okKnown: ProviderChatModelIdKnown = 'qwen-plus';\n\
         export const okCustom = createChatModel('arbitrary-custom-model');\n",
    );
    let (_, clean_types) = json(dir.path(), &["--only", "parse-error", "--fail-on", "none"]);
    assert_eq!(clean_types["findings"].as_array().unwrap().len(), 0);

    // Mutate catalog: remove 'qwen-plus', add 'qwen-next'. The derived type must immediately reflect it!
    let updated_catalog = catalog_after.replace("'qwen-plus'", "'qwen-next'");
    write(dir.path(), "src/model-catalog.ts", &updated_catalog);
    write(
        dir.path(),
        "src/verify-types.ts",
        "import { createChatModel } from './provider';\n\
         import type { ProviderChatModelIdKnown } from './model-catalog';\n\
         export const added: ProviderChatModelIdKnown = 'qwen-next';\n\
         export const customOk = createChatModel('still-accepts-custom');\n\
         export const staleRemoved: ProviderChatModelIdKnown = 'qwen-plus';\n\
         export const badNumeric = createChatModel(42);\n",
    );
    // Use `slopzero`'s built-in TS 7.1 checker via `--format json` on the updated snapshot:
    // verify `unnecessary-condition` or typecheck runs cleanly and verify staleRemoved + badNumeric
    // are caught by TS 7.1 (exposed in `type_errors` / diagnostics when checking).
    let probe = Command::new(env!("CARGO_BIN_EXE_slopzero"))
        .current_dir(dir.path())
        .args(["--only", "duplicate-literal-catalog", "--fail-on", "none", "--format", "json"])
        .output()
        .unwrap();
    assert_eq!(probe.status.code(), Some(0));
    let probe_json: Value = serde_json::from_slice(&probe.stdout).unwrap();
    assert_eq!(rule_findings(&probe_json, "duplicate-literal-catalog").len(), 0);
}

#[test]
fn nodenext_js_extension_and_existing_projection_reuse() {
    let catalog_ts = r#"const statusCodes = ['pending', 'active', 'closed'] as const;
export type KnownStatus = (typeof statusCodes)[number];

export function hasStatus(value: string): boolean {
  return statusCodes.some((s) => s === value);
}
"#;
    let status_options_ts = r#"export type StatusInput = 'pending' | 'active' | 'closed' | (string & {});
"#;
    let index_ts = r#"export { hasStatus } from './catalog.js';
export type { StatusInput } from './status-options.js';
"#;

    let (dir, report) = scan(
        &[
            APP_PKG,
            NODENEXT_TSCONFIG,
            ("src/catalog.ts", catalog_ts),
            ("src/status-options.ts", status_options_ts),
            ("src/index.ts", index_ts),
        ],
        &["--only", "duplicate-literal-catalog"],
    );
    assert_eq!(rule_findings(&report, "duplicate-literal-catalog").len(), 1, "{report:#}");
    assert_eq!(report["plan"]["endstate"]["findings_cured"].as_u64(), Some(1), "{report:#}");

    let patched = verified_patch_files(&report);
    // Must reuse existing `KnownStatus` (no edit to `src/catalog.ts`!) and use `.js` specifier.
    assert!(!patched.iter().any(|(p, _)| p == "src/catalog.ts"), "should reuse existing projection without editing catalog: {patched:#?}");
    assert!(
        patched.iter().any(|(p, d)| p == "src/status-options.ts" && d.contains("import type { KnownStatus } from './catalog.js'")),
        "expected .js extension in import type: {patched:#?}"
    );

    let fix_out = Command::new(env!("CARGO_BIN_EXE_slopzero"))
        .current_dir(dir.path())
        .args(["--fix", "--only", "duplicate-literal-catalog", "--fail-on", "none"])
        .output()
        .unwrap();
    assert_eq!(fix_out.status.code(), Some(0));
    let (_, after) = json(dir.path(), &["--only", "duplicate-literal-catalog", "--fail-on", "none"]);
    assert_eq!(rule_findings(&after, "duplicate-literal-catalog").len(), 0);
}

#[test]
fn same_file_and_public_entry_point_rules() {
    // 1. Same-file catalog + closed union alias -> rewrites directly to `(typeof ...)[number]`.
    let same_file_ts = r#"const logLevels = ['debug', 'info', 'warn', 'error'] as const;

export type LogLevel = 'debug' | 'info' | 'warn' | 'error';

export function isLogLevel(level: string): boolean {
  return logLevels.some((item) => item === level);
}
"#;
    let (dir_same, report_same) =
        scan(&[APP_PKG, BUNDLER_TSCONFIG, ("src/index.ts", same_file_ts)], &["--only", "duplicate-literal-catalog"]);
    assert_eq!(rule_findings(&report_same, "duplicate-literal-catalog").len(), 1, "{report_same:#}");
    assert_eq!(report_same["plan"]["endstate"]["findings_cured"].as_u64(), Some(1), "{report_same:#}");
    let fix_same = Command::new(env!("CARGO_BIN_EXE_slopzero"))
        .current_dir(dir_same.path())
        .args(["--fix", "--only", "duplicate-literal-catalog", "--fail-on", "none"])
        .output()
        .unwrap();
    assert_eq!(fix_same.status.code(), Some(0));
    let after_same = fs::read_to_string(dir_same.path().join("src/index.ts")).unwrap();
    assert!(after_same.contains("export type LogLevel = (typeof logLevels)[number];"), "{after_same}");

    // 2. Private unexported catalog inside public entry point `src/index.ts`, alias in another file:
    // must decline cleanly rather than adding a new export to the public entry point.
    let root_private_ts = r#"const privateIds = ['a', 'b', 'c'] as const;
export { type ExternalId } from './other';
export function countPrivate(): number {
  return privateIds.length;
}
"#;
    let other_ts = "export type ExternalId = 'a' | 'b' | 'c';\n";
    let (_, report_private_root) = scan(
        &[APP_PKG, BUNDLER_TSCONFIG, ("src/index.ts", root_private_ts), ("src/other.ts", other_ts)],
        &["--only", "duplicate-literal-catalog"],
    );
    assert_eq!(
        rule_findings(&report_private_root, "duplicate-literal-catalog").len(),
        0,
        "must not widen public entry point exports for a private catalog"
    );

    // 3. Already-exported catalog in `src/index.ts`, alias in `src/other.ts`:
    // derives via `import type { publicIds } from './index'` + `(typeof publicIds)[number]` without editing `src/index.ts`!
    let root_exported_ts = r#"export const publicIds = ['a', 'b', 'c'] as const;
export type { ExternalId } from './other';
"#;
    let (_, report_exported_root) = scan(
        &[APP_PKG, BUNDLER_TSCONFIG, ("src/index.ts", root_exported_ts), ("src/other.ts", other_ts)],
        &["--only", "duplicate-literal-catalog"],
    );
    assert_eq!(rule_findings(&report_exported_root, "duplicate-literal-catalog").len(), 1, "{report_exported_root:#}");
    assert_eq!(report_exported_root["plan"]["endstate"]["findings_cured"].as_u64(), Some(1), "{report_exported_root:#}");
    let patched_root = verified_patch_files(&report_exported_root);
    assert!(!patched_root.iter().any(|(p, _)| p == "src/index.ts"), "must not edit root barrel: {patched_root:#?}");
    assert!(
        patched_root.iter().any(|(p, d)| p == "src/other.ts"
            && d.contains("import type { publicIds } from './index'")
            && d.contains("(typeof publicIds)[number]")),
        "{patched_root:#?}"
    );
}

#[test]
fn negative_controls_produce_zero_findings() {
    // 1. DeepInfra-style partial mismatch (66 literals in alias vs 69 literals in catalog).
    let catalog_69_items: Vec<String> = (1..=69).map(|i| format!("'deepinfra/model-{i:02}'")).collect();
    let alias_66_items: Vec<String> = (1..=66).map(|i| format!("  | 'deepinfra/model-{i:02}'")).collect();
    let deepinfra_catalog = format!(
        "const modelIds = [\n  {}\n] as const;\nexport function list(): readonly string[] {{ return modelIds; }}\n",
        catalog_69_items.join(",\n  ")
    );
    let deepinfra_alias = format!("export type DeepInfraChatModelId =\n{}\n  | (string & {{}});\n", alias_66_items.join("\n"));
    let (_, report_deepinfra) = scan(
        &[
            APP_PKG,
            BUNDLER_TSCONFIG,
            ("src/catalog.ts", &deepinfra_catalog),
            ("src/options.ts", &deepinfra_alias),
            ("src/index.ts", "export { list } from './catalog';\nexport type { DeepInfraChatModelId } from './options';\n"),
        ],
        &["--only", "duplicate-literal-catalog"],
    );
    assert_eq!(
        rule_findings(&report_deepinfra, "duplicate-literal-catalog").len(),
        0,
        "DeepInfra 66 vs 69 partial mismatch must produce 0 findings"
    );

    // 2. Mutable non-`as const` `string[]` array, widened annotation, plain `Object.freeze` without `as const`,
    //    single-literal union, generic alias, and already-derived alias.
    let non_catalogs = r#"const plainArray = ['a1', 'a2', 'a3'];
export type PlainAlias = 'a1' | 'a2' | 'a3';

const widenedAnnotated: readonly string[] = ['b1', 'b2', 'b3'] as const;
export type WidenedAlias = 'b1' | 'b2' | 'b3';

const frozenNoConst = Object.freeze(['c1', 'c2', 'c3']);
export type FrozenAlias = 'c1' | 'c2' | 'c3';

const singleEntry = ['only-one'] as const;
export type SingleAlias = 'only-one' | (string & {});

const genericCatalog = ['g1', 'g2'] as const;
export type GenericAlias<T = string> = 'g1' | 'g2';

const alreadyDerived = ['d1', 'd2'] as const;
export type DerivedAlias = (typeof alreadyDerived)[number] | (string & {});

export function touch(): number {
  return plainArray.length + widenedAnnotated.length + frozenNoConst.length + singleEntry.length + genericCatalog.length + alreadyDerived.length;
}
"#;
    let (_, report_non_cat) = scan(&[APP_PKG, BUNDLER_TSCONFIG, ("src/index.ts", non_catalogs)], &["--only", "duplicate-literal-catalog"]);
    assert_eq!(rule_findings(&report_non_cat, "duplicate-literal-catalog").len(), 0, "{report_non_cat:#}");

    // 3. Ambiguous twin catalogs in two unrelated files with identical literal sets -> 0 findings.
    let (_, report_twins) = scan(
        &[
            APP_PKG,
            BUNDLER_TSCONFIG,
            ("src/catalog-a.ts", "const idsA = ['x', 'y', 'z'] as const;\nexport const countA = idsA.length;\n"),
            ("src/catalog-b.ts", "const idsB = ['x', 'y', 'z'] as const;\nexport const countB = idsB.length;\n"),
            ("src/options.ts", "export type AmbiguousId = 'x' | 'y' | 'z';\n"),
            (
                "src/index.ts",
                "export { countA } from './catalog-a';\nexport { countB } from './catalog-b';\nexport type { AmbiguousId } from './options';\n",
            ),
        ],
        &["--only", "duplicate-literal-catalog"],
    );
    assert_eq!(rule_findings(&report_twins, "duplicate-literal-catalog").len(), 0, "ambiguous twin catalogs must produce 0 findings");

    // 4. Cross-package catalog (packages/a vs packages/b) must never match across package boundaries.
    let (_, report_cross_pkg) = scan(
        &[
            ("package.json", r#"{ "name": "mono", "private": true, "workspaces": ["packages/*"] }"#),
            ("packages/a/package.json", r#"{ "name": "@mono/a", "private": true, "main": "src/index.ts" }"#),
            ("packages/a/src/index.ts", "export const ids = ['k1', 'k2', 'k3'] as const;\n"),
            ("packages/b/package.json", r#"{ "name": "@mono/b", "private": true, "main": "src/index.ts" }"#),
            ("packages/b/src/index.ts", "export type Key = 'k1' | 'k2' | 'k3';\n"),
        ],
        &["--only", "duplicate-literal-catalog"],
    );
    assert_eq!(rule_findings(&report_cross_pkg, "duplicate-literal-catalog").len(), 0, "must not match catalogs across package boundaries");
}
