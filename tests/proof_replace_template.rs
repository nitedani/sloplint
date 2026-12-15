//! End-to-end and library-level proof tests for `replacement-template-drift`
//! (Exact ECMAScript `GetSubstitution` prover for serialized `String.prototype.replace` / `replaceAll`).

mod support;

use serde_json::Value;
use support::{assert_default_cli_proof_rule_roundtrip, commit, default_cli_proof_findings, repo, run_proof_study, write};
use tempfile::TempDir;

const VITE_CONFIG_TS: &str = r#"
export interface ResolvedConfig {
  base: string
  mode: string
}

export function resolveBaseUrl(rawBase = '/'): string {
  let base = rawBase
  if (!base.startsWith('/')) {
    base = '/' + base
  }
  base = new URL(base, 'http://vitejs.dev').pathname
  if (!base.endsWith('/')) {
    base += '/'
  }
  return base
}
"#;

const VITE_CLIENT_TS: &str = r#"
declare const __BASE__: string
declare const __MODE__: string

export const base = __BASE__ || '/'
export const mode = __MODE__
"#;

const VITE_PLUGIN_PARENT: &str = r#"
import type { ResolvedConfig } from '../config'

export function clientInjectionsPlugin(config: ResolvedConfig) {
  return {
    name: 'vite:client-inject',
    transform(code: string) {
      const devBase = config.base
      return code
        .replace(/__MODE__/g, JSON.stringify(config.mode === 'prod' ? 'prod' : 'dev'))
        .replace(/__BASE__/g, JSON.stringify(devBase))
    },
  }
}
"#;

const VITE_PLUGIN_FIX_ARROW: &str = r#"
import type { ResolvedConfig } from '../config'

function escapeReplacement(value: string) {
  const jsonValue = JSON.stringify(value)
  return () => jsonValue
}

export function clientInjectionsPlugin(config: ResolvedConfig) {
  return {
    name: 'vite:client-inject',
    transform(code: string) {
      const devBase = config.base
      const baseReplacement = escapeReplacement(devBase)
      return code
        .replace(/__MODE__/g, JSON.stringify(config.mode === 'prod' ? 'prod' : 'dev'))
        .replace(/__BASE__/g, baseReplacement)
    },
  }
}
"#;

const VITE_PLUGIN_FIX_FUNCTION: &str = r#"
import type { ResolvedConfig } from '../config'

function escapeReplacement(value: string) {
  const jsonValue = JSON.stringify(value)
  return function () {
    return jsonValue
  }
}

export function clientInjectionsPlugin(config: ResolvedConfig) {
  return {
    name: 'vite:client-inject',
    transform(code: string) {
      const devBase = config.base
      const baseReplacement = escapeReplacement(devBase)
      return code.replace(/__BASE__/g, baseReplacement)
    },
  }
}
"#;

const VITE_PLUGIN_BROKEN_EAGER: &str = r#"
import type { ResolvedConfig } from '../config'

function escapeReplacement(value: string) {
  const jsonValue = JSON.stringify(value)
  return () => jsonValue
}

export function clientInjectionsPlugin(config: ResolvedConfig) {
  return {
    name: 'vite:client-inject',
    transform(code: string) {
      const devBase = config.base
      const baseReplacement = escapeReplacement(devBase)
      return code.replace(/__BASE__/g, baseReplacement())
    },
  }
}
"#;

const VITE_PLUGIN_BROKEN_PARTIAL_SPLIT_JOIN: &str = r#"
import type { ResolvedConfig } from '../config'

function escapeReplacement(value: string) {
  const jsonValue = JSON.stringify(value)
  return () => jsonValue
}

export function clientInjectionsPlugin(config: ResolvedConfig) {
  return {
    name: 'vite:client-inject',
    transform(code: string) {
      const devBase = config.base
      const baseReplacement = escapeReplacement(devBase)
      return code.replace(/__BASE__/g, baseReplacement().split('$$').join('$$$$'))
    },
  }
}
"#;

const VITE_PLUGIN_BROKEN_PARTIAL_REGEX_4_DOLLARS: &str = r#"
import type { ResolvedConfig } from '../config'

export function clientInjectionsPlugin(config: ResolvedConfig) {
  return {
    name: 'vite:client-inject',
    transform(code: string) {
      const devBase = config.base
      return code.replace(/__BASE__/g, JSON.stringify(devBase).replace(/\$\$/g, '$$$$'))
    },
  }
}
"#;

const VITE_PLUGIN_BROKEN_PARTIAL_REGEX_8_DOLLARS: &str = r#"
import type { ResolvedConfig } from '../config'

export function clientInjectionsPlugin(config: ResolvedConfig) {
  return {
    name: 'vite:client-inject',
    transform(code: string) {
      const devBase = config.base
      return code.replace(/__BASE__/g, JSON.stringify(devBase).replace(/\$\$/g, '$$$$$$$$'))
    },
  }
}
"#;

const VITE_PLUGIN_SAFE_FULL_ESCAPE: &str = r#"
import type { ResolvedConfig } from '../config'

export function clientInjectionsPlugin(config: ResolvedConfig) {
  return {
    name: 'vite:client-inject',
    transform(code: string) {
      const devBase = config.base
      return code.replace(/__BASE__/g, JSON.stringify(devBase).replace(/\$/g, '$$$$'))
    },
  }
}
"#;

fn setup_vite_dir(plugin_src: &str) -> TempDir {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"vite-replace-fixture","private":true,"type":"module"}"#);
    write(td.path(), "src/node/config.ts", VITE_CONFIG_TS);
    write(td.path(), "src/node/plugins/clientInjections.ts", plugin_src);
    write(td.path(), "src/client/client.ts", VITE_CLIENT_TS);
    td
}

fn find_case<'a>(doc: &'a Value, token: &str) -> &'a Value {
    doc["cases"]
        .as_array()
        .expect("cases array")
        .iter()
        .find(|c| c["interactive"]["token"].as_str() == Some(token))
        .unwrap_or_else(|| panic!("missing case for token `{token}` in {doc}"))
}

#[test]
fn vite_parent_proves_exact_1404_of_3906_and_emits_default_cli_finding() {
    let td = setup_vite_dir(VITE_PLUGIN_PARENT);

    let doc = run_proof_study(td.path(), "replace-template", None);
    let case = find_case(&doc, "__BASE__");
    assert_eq!(case["status"], "witness");
    assert_eq!(case["interactive"]["total_paths"], 3_906);
    assert_eq!(case["interactive"]["corrupted_paths"], 1_404);
    assert_eq!(case["interactive"]["dollar_pair_failures"], 496);
    assert_eq!(case["interactive"]["match_directive_failures"], 468);
    assert_eq!(case["interactive"]["remaining_directive_failures"], 440);
    assert_eq!(case["interactive"]["witness"]["input_path"], "/$$/");
    assert_eq!(case["interactive"]["witness"]["actual_output"], "\"/$/\" || '/'");
    assert_eq!(case["interactive"]["witness"]["expected_output"], "\"/$$/\" || '/'");

    // Default CLI (zero extra flags) emits `replacement-template-drift` as P1 and round-trips across formats + 1 vs 4 threads.
    let (exit, findings) = default_cli_proof_findings(td.path(), "replacement-template-drift", None);
    assert_eq!(exit, 1, "P1 proof rule must fail default scan");
    assert_eq!(findings.len(), 1, "expected exactly 1 finding: {findings:?}");
    assert_eq!(findings[0]["priority"], "P1");
    assert_eq!(findings[0]["path"], "src/node/plugins/clientInjections.ts");
    assert!(findings[0]["message"].as_str().unwrap().contains("/$$/"), "finding: {}", findings[0]);

    assert_default_cli_proof_rule_roundtrip(td.path(), "replacement-template-drift", None);
}

#[test]
fn vite_fixes_arrow_and_function_callbacks_and_diff_contrast_are_clean() {
    for (label, src) in [("arrow", VITE_PLUGIN_FIX_ARROW), ("function", VITE_PLUGIN_FIX_FUNCTION)] {
        let td = setup_vite_dir(src);
        let doc = run_proof_study(td.path(), "replace-template", None);
        let case = find_case(&doc, "__BASE__");
        assert_eq!(case["status"], "exhaustive_within_scope", "{label}: {case}");
        assert_eq!(case["interactive"]["total_paths"], 3_906);
        assert_eq!(case["interactive"]["corrupted_paths"], 0);

        let (_, findings) = default_cli_proof_findings(td.path(), "replacement-template-drift", None);
        assert!(findings.is_empty(), "{label} fix must emit 0 CLI findings: {findings:?}");
    }

    // `--diff` contrast: parent (1,404) -> fix (0)
    let td = repo(&[
        ("package.json", r#"{"name":"vite-diff","private":true,"type":"module"}"#),
        ("src/node/config.ts", VITE_CONFIG_TS),
        ("src/node/plugins/clientInjections.ts", VITE_PLUGIN_PARENT),
        ("src/client/client.ts", VITE_CLIENT_TS),
    ]);
    write(td.path(), "src/node/plugins/clientInjections.ts", VITE_PLUGIN_FIX_ARROW);
    commit(td.path(), "fix: pass callback to replace");

    let diff_doc = run_proof_study(td.path(), "replace-template", Some("main..HEAD"));
    let case = find_case(&diff_doc, "__BASE__");
    assert_eq!(case["status"], "exhaustive_within_scope");
    assert_eq!(case["interactive"]["diff"]["base_corrupted"], 1_404);
    assert_eq!(case["interactive"]["diff"]["head_corrupted"], 0);
}

#[test]
fn broken_mutations_eager_invocation_and_naive_dollar_pair_doubling_are_caught() {
    // 1. Eager factory invocation reproduces all 1,404 / 3,906 failures.
    let td_eager = setup_vite_dir(VITE_PLUGIN_BROKEN_EAGER);
    let doc_eager = run_proof_study(td_eager.path(), "replace-template", None);
    let case_eager = find_case(&doc_eager, "__BASE__");
    assert_eq!(case_eager["status"], "witness");
    assert_eq!(case_eager["interactive"]["replacement_kind"], "eager-factory-call");
    assert_eq!(case_eager["interactive"]["corrupted_paths"], 1_404);
    assert_eq!(case_eager["interactive"]["witness"]["input_path"], "/$$/");
    let (exit, findings) = default_cli_proof_findings(td_eager.path(), "replacement-template-drift", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1);

    // 2. Naive non-overlapping $$ doubling via `.split('$$').join('$$$$')` leaves 964 / 3,906 starting at `/$&/`.
    let td_split = setup_vite_dir(VITE_PLUGIN_BROKEN_PARTIAL_SPLIT_JOIN);
    let doc_split = run_proof_study(td_split.path(), "replace-template", None);
    let case_split = find_case(&doc_split, "__BASE__");
    assert_eq!(case_split["status"], "witness");
    assert_eq!(case_split["interactive"]["total_paths"], 3_906);
    assert_eq!(case_split["interactive"]["corrupted_paths"], 964);
    assert_eq!(case_split["interactive"]["witness"]["input_path"], "/$&/");
    assert_eq!(case_split["interactive"]["witness"]["actual_output"], "\"/__BASE__/\" || '/'");
    let (exit, findings) = default_cli_proof_findings(td_split.path(), "replacement-template-drift", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1);

    // 3. Regex non-overlapping $$ doubling `.replace(/\$\$/g, '$$$$$$$$')` also leaves 964 / 3,906 starting at `/$&/`.
    let td_rx8 = setup_vite_dir(VITE_PLUGIN_BROKEN_PARTIAL_REGEX_8_DOLLARS);
    let doc_rx8 = run_proof_study(td_rx8.path(), "replace-template", None);
    let case_rx8 = find_case(&doc_rx8, "__BASE__");
    assert_eq!(case_rx8["status"], "witness");
    assert_eq!(case_rx8["interactive"]["corrupted_paths"], 964);
    assert_eq!(case_rx8["interactive"]["witness"]["input_path"], "/$&/");

    // 4. Naive `.replace(/\$\$/g, '$$$$')` is a JS GetSubstitution no-op -> 1,404 / 3,906 starting at `/$$/`.
    let td_rx4 = setup_vite_dir(VITE_PLUGIN_BROKEN_PARTIAL_REGEX_4_DOLLARS);
    let doc_rx4 = run_proof_study(td_rx4.path(), "replace-template", None);
    let case_rx4 = find_case(&doc_rx4, "__BASE__");
    assert_eq!(case_rx4["status"], "witness");
    assert_eq!(case_rx4["interactive"]["corrupted_paths"], 1_404);
    assert_eq!(case_rx4["interactive"]["witness"]["input_path"], "/$$/");
}

#[test]
fn safe_intentional_templates_full_escaping_and_dollar_free_domains_emit_zero_findings() {
    // 1. Full dollar escaping `.replace(/\$/g, '$$$$')` -> 0 / 3,906 -> 0 CLI findings.
    let td_full = setup_vite_dir(VITE_PLUGIN_SAFE_FULL_ESCAPE);
    let doc_full = run_proof_study(td_full.path(), "replace-template", None);
    let case_full = find_case(&doc_full, "__BASE__");
    assert_eq!(case_full["status"], "exhaustive_within_scope");
    assert_eq!(case_full["interactive"]["corrupted_paths"], 0);
    let (_, findings) = default_cli_proof_findings(td_full.path(), "replacement-template-drift", None);
    assert!(findings.is_empty(), "full escaping must emit 0 findings: {findings:?}");

    // 2. Intentional capture-group replacement templates and dollar-free values -> 0 findings.
    let td_safe = TempDir::new().unwrap();
    write(td_safe.path(), "package.json", r#"{"name":"safe-templates","private":true,"type":"module"}"#);
    write(
        td_safe.path(),
        "src/format.ts",
        r#"
export function bracketWord(str: string): string {
  return str.replace(/(foo)/g, '[$1]')
}

export function wrapMatch(str: string): string {
  return str.replace(/(\w+)/g, '<$&>')
}

export function injectPort(code: string, port: number): string {
  return code.replace(/__PORT__/g, JSON.stringify(port))
}

export function injectEncoded(code: string, raw: string): string {
  const safe = encodeURIComponent(raw)
  return code.replace(/__ENC__/g, JSON.stringify(safe))
}
"#,
    );
    write(
        td_safe.path(),
        "src/consumer.ts",
        r#"
declare const __PORT__: number
declare const __ENC__: string
export const p = __PORT__ || 3000
export const e = __ENC__ || ''
"#,
    );
    let (_, safe_findings) = default_cli_proof_findings(td_safe.path(), "replacement-template-drift", None);
    assert!(safe_findings.is_empty(), "safe templates and dollar-free domains must emit 0 findings: {safe_findings:?}");
}

#[test]
fn renamed_files_and_identifiers_preserve_exact_counts() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"renamed-fixture","private":true,"type":"module"}"#);
    write(
        td.path(),
        "src/settings/normalizeMount.ts",
        r#"
export interface AppSettings {
  mountPrefix: string
}

export function normalizeMountPrefix(input = '/'): string {
  let mountPrefix = input
  mountPrefix = new URL(mountPrefix, 'https://example.invalid').pathname
  return mountPrefix
}
"#,
    );
    write(
        td.path(),
        "src/compiler/patchBundle.ts",
        r#"
import type { AppSettings } from '../settings/normalizeMount'

export function rewriteRuntime(source: string, settings: AppSettings): string {
  const activeMount = settings.mountPrefix
  return source.replaceAll('__APP_MOUNT_SLOT__', JSON.stringify(activeMount))
}
"#,
    );
    write(
        td.path(),
        "src/browser/entry.ts",
        r#"
declare const __APP_MOUNT_SLOT__: string
export const resolvedMount = __APP_MOUNT_SLOT__ || '/'
"#,
    );

    let doc = run_proof_study(td.path(), "replace-template", None);
    let case = find_case(&doc, "__APP_MOUNT_SLOT__");
    assert_eq!(case["status"], "witness");
    assert_eq!(case["interactive"]["total_paths"], 3_906);
    assert_eq!(case["interactive"]["corrupted_paths"], 1_404);
    assert_eq!(case["interactive"]["dollar_pair_failures"], 496);
    assert_eq!(case["interactive"]["match_directive_failures"], 468);
    assert_eq!(case["interactive"]["remaining_directive_failures"], 440);
    assert_eq!(case["interactive"]["witness"]["input_path"], "/$$/");

    let (exit, findings) = default_cli_proof_findings(td.path(), "replacement-template-drift", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1);
    assert_eq!(findings[0]["path"], "src/compiler/patchBundle.ts");
}

#[test]
fn unknown_soundness_blockers_emit_zero_cli_findings() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"unknown-blockers","private":true,"type":"module"}"#);
    write(
        td.path(),
        "src/client.ts",
        r#"
declare const __TOK_SYM__: string
declare const __TOK_CAP__: string
declare const __TOK_LATER__: string
declare const __TOK_DOMAIN__: string
export const a = __TOK_SYM__ || '/'
export const b = __TOK_CAP__ || '/'
export const c = __TOK_LATER__ || '/'
export const d = __TOK_DOMAIN__ || '/'
"#,
    );
    write(
        td.path(),
        "src/blockers.ts",
        r#"
declare function opaqueExternal(x: unknown): string

export function customSymbolReplace(code: string, base: string): string {
  const customHook = {
    [Symbol.replace](input: string, rep: string) {
      return input.split('__TOK_SYM__').join(rep)
    },
  }
  return code.replace(customHook as unknown as RegExp, JSON.stringify(base))
}

export function unresolvedCapture(code: string, base: string): string {
  return code.replace(/(__TOK_CAP__)/g, JSON.stringify(base))
}

export function laterUnmodeledSub(code: string, base: string, dynamicRe: RegExp): string {
  return code
    .replace(/__TOK_LATER__/g, JSON.stringify(base))
    .replace(dynamicRe, 'patched')
}

export function uncertainDomain(code: string, raw: unknown): string {
  return code.replace(/__TOK_DOMAIN__/g, JSON.stringify(opaqueExternal(raw)))
}
"#,
    );

    let doc = run_proof_study(td.path(), "replace-template", None);
    let cases = doc["cases"].as_array().expect("cases array");
    assert!(!cases.is_empty(), "expected Unknown cases to be recorded: {doc}");
    for c in cases {
        assert_eq!(c["status"], "unknown", "expected Unknown status for blocker case: {c}");
    }

    // Unknown blockers must NEVER emit CLI findings.
    let (_, findings) = default_cli_proof_findings(td.path(), "replacement-template-drift", None);
    assert!(findings.is_empty(), "Unknown blockers must emit 0 CLI findings: {findings:?}");
}

#[test]
fn oversized_suffix_and_unrelated_programs_emit_zero_findings() {
    let td_big = TempDir::new().unwrap();
    write(td_big.path(), "package.json", r#"{"name":"oversized-host","private":true,"type":"module"}"#);
    let big_suffix = "a".repeat(40_000);
    write(
        td_big.path(),
        "src/big.ts",
        &format!(
            "export function injectBig(base: string): string {{\n  const tpl = \"__BIG__ || '{big_suffix}'\"\n  return tpl.replace(/__BIG__/g, JSON.stringify(base))\n}}\n"
        ),
    );
    let doc_big = run_proof_study(td_big.path(), "replace-template", None);
    let case_big = find_case(&doc_big, "__BIG__");
    assert_eq!(case_big["status"], "unknown", "oversized >64 KiB expansion must yield Unknown: {case_big}");
    let (_, big_findings) = default_cli_proof_findings(td_big.path(), "replacement-template-drift", None);
    assert!(big_findings.is_empty(), "oversized Unknown must emit 0 CLI findings: {big_findings:?}");

    // Unrelated program -> 0 cases, 0 findings.
    let td_unrelated = TempDir::new().unwrap();
    write(td_unrelated.path(), "package.json", r#"{"name":"unrelated","private":true,"type":"module"}"#);
    write(td_unrelated.path(), "src/math.ts", "export function add(a: number, b: number) { return a + b }\n");
    let doc_unrelated = run_proof_study(td_unrelated.path(), "replace-template", None);
    assert!(doc_unrelated["cases"].as_array().unwrap().is_empty());
    let (_, unrelated_findings) = default_cli_proof_findings(td_unrelated.path(), "replacement-template-drift", None);
    assert!(unrelated_findings.is_empty());
}
