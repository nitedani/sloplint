mod support;

use serde_json::Value;
use support::{json, write};
use tempfile::tempdir;

fn scan(files: &[(&str, &str)], extra_args: &[&str]) -> Value {
    let dir = tempdir().unwrap();
    for (path, text) in files {
        write(dir.path(), path, text);
    }
    let mut args = vec!["--fail-on", "none"];
    args.extend_from_slice(extra_args);
    let (code, report) = json(dir.path(), &args);
    assert_eq!(code, 0, "slopzero failed: {report}");
    report
}

/// Return the unified diff strings of all oracle-verified moves (whose `patchId` resolves in `plan.patches`).
fn verified_diffs(report: &Value) -> Vec<String> {
    let patches = report["plan"]["patches"].as_array().cloned().unwrap_or_default();
    let mut out = Vec::new();
    for mv in report["moves"].as_array().unwrap_or(&Vec::new()) {
        let Some(pid) = mv["patchId"].as_str() else { continue };
        for patch in &patches {
            if patch["id"].as_str() == Some(pid) {
                let mut combined = String::new();
                for f in patch["files"].as_array().unwrap_or(&Vec::new()) {
                    if let Some(h) = f["header"].as_str() {
                        combined.push_str(h);
                    }
                    for hunk in f["hunks"].as_array().unwrap_or(&Vec::new()) {
                        if let Some(u) = hunk.as_str() {
                            combined.push_str(u);
                            combined.push('\n');
                        }
                    }
                }
                out.push(combined);
            }
        }
    }
    out
}

const APP_PKG: (&str, &str) = ("package.json", r#"{ "name": "app", "private": true, "type": "module", "main": "src/main.ts" }"#);

const VERBATIM_TSCONFIG: (&str, &str) =
    ("tsconfig.json", r#"{ "compilerOptions": { "strict": true, "verbatimModuleSyntax": true, "module": "esnext", "target": "es2022" } }"#);

#[test]
fn upgrade1_cycle_type_only_import_demotion_breaks_runtime_cycle() {
    let report = scan(
        &[
            APP_PKG,
            VERBATIM_TSCONFIG,
            ("src/main.ts", "import { run } from './a'\nconsole.log(run({ name: 'ok' }))\n"),
            ("src/a.ts", "import { Config } from './b'\nexport function run(c: Config) {\n  return c.name\n}\n"),
            (
                "src/b.ts",
                "import { run } from './a'\nexport interface Config { name: string }\nexport function boot() {\n  return run({ name: 'boot' })\n}\n",
            ),
        ],
        &["--only", "module-cycle"],
    );
    let diffs = verified_diffs(&report);
    assert!(
        diffs.iter().any(|d| d.contains("import type { Config }")),
        "expected verified import type demotion patch, got moves={:#?}, diffs={diffs:#?}",
        report["moves"]
    );
}

#[test]
fn upgrade2_near_duplicate_ast_anti_unification_extracts_parameterized_helper() {
    let report = scan(
        &[
            APP_PKG,
            ("src/main.ts", "import { formatUser, formatAdmin } from './fmt'\nconsole.log(formatUser('a', 1), formatAdmin('b', 2))\n"),
            (
                "src/fmt.ts",
                "export function formatUser(name: string, count: number): string {\n\
                   const clean = name.trim()\n\
                   const upper = clean.toUpperCase()\n\
                   const padded = upper.padStart(4, '_')\n\
                   const label = 'USER:' + padded\n\
                   const scaled = count * 2\n\
                   const total = scaled + 10\n\
                   const tag = label.length > 0 ? label : 'NONE'\n\
                   return `${tag}#${total}`\n\
                 }\n\n\
                 export function formatAdmin(name: string, count: number): string {\n\
                   const clean = name.trim()\n\
                   const upper = clean.toUpperCase()\n\
                   const padded = upper.padStart(4, '_')\n\
                   const label = 'ADMIN:' + padded\n\
                   const scaled = count * 2\n\
                   const total = scaled + 20\n\
                   const tag = label.length > 0 ? label : 'NONE'\n\
                   return `${tag}#${total}`\n\
                 }\n",
            ),
        ],
        &["--only", "near-duplicate", "--only", "duplicate-code"],
    );
    let diffs = verified_diffs(&report);
    assert!(
        diffs.iter().any(|d| d.contains("sharedFormatUser") && d.contains("'USER:'") && d.contains("'ADMIN:'")),
        "expected verified anti-unified helper patch, got findings={:#?}, moves={:#?}, advice={:#?}",
        report["findings"],
        report["moves"],
        report["plan"]["advice"]
    );
}

#[test]
fn upgrade3_n09_class_optional_fields_synthesize_tagged_state_union() {
    let report = scan(
        &[
            APP_PKG,
            (
                "src/main.ts",
                "import { Channel } from './channel'\n\
                 const ch = new Channel()\n\
                 ch.start()\n\
                 ch.done('connected')\n\
                 ch.fail('timeout')\n\
                 console.log(ch.status())\n",
            ),
            (
                "src/channel.ts",
                "export class Channel {\n\
                   #loading = false\n\
                   #error: string | null = null\n\
                   #data: string | null = null\n\n\
                   start() {\n\
                     this.#loading = true\n\
                     this.#error = null\n\
                     this.#data = null\n\
                   }\n\n\
                   fail(reason: string) {\n\
                     this.#loading = false\n\
                     this.#error = reason\n\
                     this.#data = null\n\
                   }\n\n\
                   done(value: string) {\n\
                     this.#loading = false\n\
                     this.#error = null\n\
                     this.#data = value\n\
                   }\n\n\
                   status() {\n\
                     return { loading: this.#loading, error: this.#error, data: this.#data }\n\
                   }\n\
                 }\n",
            ),
        ],
        &["--only", "impossible-states"],
    );
    let diffs = verified_diffs(&report);
    assert!(
        diffs.iter().any(|d| d.contains("type ChannelState =") && d.contains("this.#state =")),
        "expected verified class tagged-state patch, got findings={:#?}, moves={:#?}, advice={:#?}",
        report["findings"],
        report["moves"],
        report["plan"]["advice"]
    );
}

#[test]
fn s5_self_import_deletes_self_import_statement() {
    let report = scan(
        &[
            APP_PKG,
            ("src/main.ts", "import { compute } from './self'\nconsole.log(compute())\n"),
            (
                "src/self.ts",
                "import { helper } from './self'\nexport function helper() {\n  return 42\n}\nexport function compute() {\n  return helper() + 1\n}\n",
            ),
        ],
        &["--only", "self-import"],
    );
    let diffs = verified_diffs(&report);
    assert!(diffs.iter().any(|d| d.contains("-import { helper } from './self'")), "diffs={diffs:#?}");
}

#[test]
fn s5_type_only_import_export_leak_demotes_to_import_type() {
    let report = scan(
        &[
            APP_PKG,
            VERBATIM_TSCONFIG,
            ("src/main.ts", "import { useCfg } from './use'\nconsole.log(useCfg({ id: '1' }))\n"),
            ("src/effect.ts", "console.log('loaded')\nexport interface Cfg { id: string }\n"),
            ("src/use.ts", "import { Cfg } from './effect'\nexport function useCfg(c: Cfg) {\n  return c.id\n}\n"),
        ],
        &["--only", "type-only-import-export-leak"],
    );
    let diffs = verified_diffs(&report);
    assert!(diffs.iter().any(|d| d.contains("import type { Cfg }")), "diffs={diffs:#?}");
}

#[test]
fn s5_layer_inversion_retargets_to_public_package_export() {
    let report = scan(
        &[
            ("package.json", r#"{ "name": "mono", "private": true, "workspaces": ["packages/*"] }"#),
            ("packages/core/package.json", r#"{ "name": "core", "type": "module", "exports": { ".": "./src/index.ts" } }"#),
            ("packages/core/src/index.ts", "export { greet } from './internal'\n"),
            ("packages/core/src/internal.ts", "export function greet(name: string) {\n  return `hi ${name}`\n}\n"),
            ("packages/app/package.json", r#"{ "name": "app", "private": true, "type": "module", "main": "src/main.ts" }"#),
            ("packages/app/src/main.ts", "import { greet } from '../../core/src/internal'\nconsole.log(greet('world'))\n"),
        ],
        &["--only", "layer-inversion"],
    );
    let diffs = verified_diffs(&report);
    assert!(diffs.iter().any(|d| d.contains("from 'core'")), "diffs={diffs:#?}");
}

#[test]
fn s5_test_app_source_import_rewrites_to_package_name() {
    let report = scan(
        &[
            ("package.json", r#"{ "name": "mono", "private": true, "workspaces": ["packages/*"] }"#),
            ("packages/foo/package.json", r#"{ "name": "foo", "type": "module", "exports": { ".": "./src/index.ts" } }"#),
            ("packages/foo/src/index.ts", "export function add(a: number, b: number) {\n  return a + b\n}\n"),
            ("examples/demo/main.ts", "import { add } from '../../packages/foo/src/index'\nconsole.log(add(1, 2))\n"),
        ],
        &["--only", "test-app-source-import"],
    );
    let diffs = verified_diffs(&report);
    assert!(diffs.iter().any(|d| d.contains("from 'foo'")), "diffs={diffs:#?}");
}

#[test]
fn s5_compat_shim_inlines_export_alias_across_closed_callers() {
    let report = scan(
        &[
            APP_PKG,
            ("src/main.ts", "import { oldSum } from './math'\nconsole.log(oldSum(2, 3))\n"),
            ("src/math.ts", "export function sum(a: number, b: number) {\n  return a + b\n}\nexport const oldSum = sum\n"),
        ],
        &["--only", "compat-shim"],
    );
    let diffs = verified_diffs(&report);
    assert!(
        diffs.iter().any(|d| d.contains("+import { sum } from './math'") && d.contains("-export const oldSum = sum")),
        "diffs={diffs:#?}"
    );
}

#[test]
fn s5_single_implementation_interface_collapses_to_class() {
    let report = scan(
        &[
            APP_PKG,
            (
                "src/main.ts",
                "import { useStore } from './use'\nimport { MemoryStore } from './store'\nconsole.log(useStore(new MemoryStore()))\n",
            ),
            (
                "src/store.ts",
                "export interface Store {\n  get(key: string): string\n}\n\
                 export class MemoryStore implements Store {\n  get(key: string): string {\n    return key\n  }\n}\n",
            ),
            ("src/use.ts", "import type { Store } from './store'\nexport function useStore(s: Store) {\n  return s.get('a')\n}\n"),
        ],
        &["--only", "single-implementation-interface"],
    );
    let diffs = verified_diffs(&report);
    assert!(
        diffs.iter().any(|d| d.contains("+export class MemoryStore {") && d.contains("+import type { MemoryStore }")),
        "diffs={diffs:#?}"
    );
}

#[test]
fn s5_near_duplicate_type_factors_shared_base_or_extends() {
    let report = scan(
        &[
            APP_PKG,
            (
                "src/main.ts",
                "import type { User, Admin } from './types'\n\
                 const u: User = { id: '1', name: 'a', email: 'a@b', active: true }\n\
                 const a: Admin = { id: '2', name: 'b', email: 'b@c', active: true, role: 'super' }\n\
                 console.log(u, a)\n",
            ),
            (
                "src/types.ts",
                "export interface User {\n  id: string\n  name: string\n  email: string\n  active: boolean\n}\n\n\
                 export interface Admin {\n  id: string\n  name: string\n  email: string\n  active: boolean\n  role: string\n}\n",
            ),
        ],
        &["--only", "near-duplicate-type"],
    );
    let diffs = verified_diffs(&report);
    assert!(diffs.iter().any(|d| d.contains("interface Admin extends User")), "diffs={diffs:#?}");
}

#[test]
fn s5_test_only_export_relocates_helper_to_test_file() {
    let report = scan(
        &[
            APP_PKG,
            ("src/main.ts", "import { real } from './lib'\nconsole.log(real())\n"),
            ("src/lib.ts", "export function real() {\n  return 1\n}\nexport function testSeed() {\n  return 99\n}\n"),
            ("src/lib.test.ts", "import { testSeed } from './lib'\nconsole.log(testSeed())\n"),
        ],
        &["--only", "test-only-export"],
    );
    let diffs = verified_diffs(&report);
    assert!(diffs.iter().any(|d| d.contains("-export function testSeed()") && d.contains("+function testSeed()")), "diffs={diffs:#?}");
}

#[test]
fn s5_micro_helper_fragmentation_and_n08_inline_trivial_helpers() {
    let report = scan(
        &[
            APP_PKG,
            ("src/main.ts", "import { pipeline } from './pipe'\nconsole.log(pipeline('  hello  '))\n"),
            (
                "src/pipe.ts",
                "function step1(s: string) { return s.trim() }\n\
                 function step2(s: string) { return s.toLowerCase() }\n\
                 function step3(s: string) { return s + '!' }\n\
                 function step4(s: string) { return '[' + s + ']' }\n\
                 function step5(s: string) { return s.slice(0, 20) }\n\
                 export function pipeline(input: string) {\n\
                   const a = step1(input)\n\
                   const b = step2(a)\n\
                   const c = step3(b)\n\
                   const d = step4(c)\n\
                   return step5(d)\n\
                 }\n",
            ),
        ],
        &["--only", "micro-helper-fragmentation"],
    );
    let diffs = verified_diffs(&report);
    assert!(diffs.iter().any(|d| d.contains("input.trim()") && d.contains("-function step1")), "diffs={diffs:#?}");
}

#[test]
fn s5_stateless_class_flattens_to_module_functions() {
    let report = scan(
        &[
            APP_PKG,
            (
                "src/main.ts",
                "class MathUtil {\n  static add(a: number, b: number) {\n    return a + b\n  }\n  static mul(a: number, b: number) {\n    return a * b\n  }\n}\n\
                 export const out = MathUtil.add(1, 2) + MathUtil.mul(3, 4)\n",
            ),
        ],
        &["--only", "stateless-class"],
    );
    let diffs = verified_diffs(&report);
    assert!(diffs.iter().any(|d| d.contains("function add(") && d.contains("add(1, 2)")), "diffs={diffs:#?}");
}

#[test]
fn s5_scattered_env_read_centralizes_into_shared_helper() {
    let report = scan(
        &[
            APP_PKG,
            ("src/main.ts", "import { a } from './a'\nimport { b } from './b'\nimport { c } from './c'\nconsole.log(a(), b(), c())\n"),
            ("src/a.ts", "export function a() {\n  return process.env.MY_API_URL ?? ''\n}\n"),
            ("src/b.ts", "export function b() {\n  return process.env.MY_API_URL ?? 'fallback'\n}\n"),
            ("src/c.ts", "export function c() {\n  return Boolean(process.env.MY_API_URL)\n}\n"),
        ],
        &["--only", "scattered-env-read"],
    );
    let diffs = verified_diffs(&report);
    assert!(diffs.iter().any(|d| d.contains("export function getMyApiUrl()")), "diffs={diffs:#?}");
}

#[test]
fn s5_call_site_ritual_synthesizes_composed_helper() {
    let report = scan(
        &[
            APP_PKG,
            ("src/main.ts", "import { f1, f2, f3 } from './use'\nconsole.log(f1('a'), f2('b'), f3('c'))\n"),
            (
                "src/ops.ts",
                "export function validate(s: string) {\n  console.log('v', s)\n}\n\
                 export function audit(s: string) {\n  console.log('a', s)\n}\n",
            ),
            (
                "src/use.ts",
                "import { validate, audit } from './ops'\n\
                 export function f1(a: string) {\n  validate(a)\n  audit(a)\n  return a.length\n}\n\
                 export function f2(b: string) {\n  validate(b)\n  audit(b)\n  return b.toUpperCase()\n}\n\
                 export function f3(c: string) {\n  validate(c)\n  audit(c)\n  return c.trim()\n}\n",
            ),
        ],
        &["--only", "call-site-ritual"],
    );
    let diffs = verified_diffs(&report);
    assert!(
        diffs.iter().any(|d| d.contains("validateAndAudit")),
        "expected verified call-site-ritual patch, got moves={:#?}, advice={:#?}",
        report["moves"],
        report["plan"]["advice"]
    );
}

#[test]
fn s5_n03_module_state_migrates_to_repo_global_object_helper() {
    let report = scan(
        &[
            APP_PKG,
            ("src/main.ts", "import { put, get } from './cache'\nput('k', 'v')\nconsole.log(get('k'))\n"),
            (
                "src/global.ts",
                "const store: Record<string, unknown> = {}\n\
                 export function getGlobalObject<T extends Record<string, unknown>>(key: string, defaultValue: T): T {\n\
                   return (store[key] ??= defaultValue) as T\n\
                 }\n",
            ),
            (
                "src/cache.ts",
                "const entries: Record<string, string> = {}\n\
                 export function put(k: string, v: string) {\n  entries[k] = v\n}\n\
                 export function get(k: string) {\n  return entries[k]\n}\n",
            ),
        ],
        &["--only", "module-state"],
    );
    let diffs = verified_diffs(&report);
    assert!(diffs.iter().any(|d| d.contains("getGlobalObject('src/cache.ts', {})")), "diffs={diffs:#?}");
}

#[test]
fn s5_barrel_bloat_retargets_sparse_importers_to_leaf_modules() {
    let mut files: Vec<(String, String)> = vec![
        ("package.json".into(), r#"{ "name": "app", "private": true, "type": "module", "main": "src/main.ts" }"#.into()),
        ("src/main.ts".into(), "import { u1 } from './u1'\nimport { u2 } from './u2'\nconsole.log(u1(), u2())\n".into()),
        ("src/u1.ts".into(), "import { m1 } from './barrel/index'\nexport const u1 = () => m1()\n".into()),
        ("src/u2.ts".into(), "import { m2 } from './barrel/index'\nexport const u2 = () => m2()\n".into()),
    ];
    let mut index = String::new();
    for i in 1..=10 {
        files.push((format!("src/barrel/m{i}.ts"), format!("export function m{i}() {{\n  return {i}\n}}\n")));
        index.push_str(&format!("export {{ m{i} }} from './m{i}'\n"));
    }
    files.push(("src/barrel/index.ts".into(), index));
    let borrowed: Vec<(&str, &str)> = files.iter().map(|(p, t)| (p.as_str(), t.as_str())).collect();
    let report = scan(&borrowed, &["--only", "barrel-bloat"]);
    let diffs = verified_diffs(&report);
    assert!(diffs.iter().any(|d| d.contains("./barrel/m1") && d.contains("./barrel/m2")), "diffs={diffs:#?}");
}

#[test]
fn s5_duplicate_store_factory_consolidates_into_shared_hook() {
    let report = scan(
        &[
            APP_PKG,
            (
                "src/App.tsx",
                "declare function useMemo<T>(fn: () => T, deps: unknown[]): T\n\
                 function createAppStore() { return { count: 0 } }\n\
                 export function PanelA() {\n  const store = useMemo(() => createAppStore(), [])\n  return store.count\n}\n\
                 export function PanelB() {\n  const store = useMemo(() => createAppStore(), [])\n  return store.count + 1\n}\n",
            ),
        ],
        &["--only", "duplicate-store-factory"],
    );
    let diffs = verified_diffs(&report);
    assert!(diffs.iter().any(|d| d.contains("function useAppStore()")), "diffs={diffs:#?}");
}

#[test]
fn s5_feature_envy_extracts_method_to_standalone_function() {
    let report = scan(
        &[
            APP_PKG,
            (
                "src/main.ts",
                "interface Order { a: number; b: number; c: number; d: number; e: number }\n\
                 class Processor {\n\
                   private total(order: Order) {\n\
                     return order.a + order.b + order.c + order.d + order.e\n\
                   }\n\
                   run(order: Order) {\n\
                     return this.total(order)\n\
                   }\n\
                 }\n\
                 export const res = new Processor().run({ a: 1, b: 2, c: 3, d: 4, e: 5 })\n",
            ),
        ],
        &["--only", "feature-envy"],
    );
    let diffs = verified_diffs(&report);
    assert!(diffs.iter().any(|d| d.contains("function total(") && d.contains("return total(order)")), "diffs={diffs:#?}");
}

#[test]
fn s5_tangle_demotes_type_only_cross_dir_import() {
    let report = scan(
        &[
            APP_PKG,
            VERBATIM_TSCONFIG,
            ("src/main.ts", "import { run } from './parent'\nconsole.log(run())\n"),
            (
                "src/parent.ts",
                "import { childFn } from './sub/child'\nexport interface ParentCfg { name: string }\nexport function run() {\n  return childFn({ name: 'ok' })\n}\n",
            ),
            ("src/sub/child.ts", "import { ParentCfg } from '../parent'\nexport function childFn(c: ParentCfg) {\n  return c.name\n}\n"),
        ],
        &["--only", "tangle"],
    );
    let diffs = verified_diffs(&report);
    assert!(
        diffs.iter().any(|d| d.contains("import type { ParentCfg }")),
        "expected verified tangle demotion patch, got findings={:#?}, moves={:#?}, advice={:#?}",
        report["findings"],
        report["moves"],
        report["plan"]["advice"]
    );
}

#[test]
fn s5_generic_imports_specific_demotes_type_only_import() {
    let report = scan(
        &[
            APP_PKG,
            VERBATIM_TSCONFIG,
            ("src/main.ts", "import { render } from './pages/home'\nconsole.log(render())\n"),
            (
                "src/pages/home.ts",
                "import { formatPage } from '../utils/fmt'\nexport interface PageData { title: string }\nexport function render() {\n  return formatPage({ title: 'hi' })\n}\n",
            ),
            (
                "src/utils/fmt.ts",
                "import { PageData } from '../pages/home'\nexport function formatPage(p: PageData) {\n  return p.title\n}\n",
            ),
        ],
        &["--only", "generic-imports-specific"],
    );
    let diffs = verified_diffs(&report);
    assert!(
        diffs.iter().any(|d| d.contains("import type { PageData }")),
        "expected verified generic-imports-specific patch, got findings={:#?}, moves={:#?}",
        report["findings"],
        report["moves"]
    );
}

#[test]
fn s5_optional_spread_ritual_extracts_defined_prop_helper() {
    let mut body = String::from("export function build(x?: string) {\n  return [\n");
    for _ in 0..21 {
        body.push_str("    { ...(x !== undefined ? { x } : {}) },\n");
    }
    body.push_str("  ]\n}\n");
    let report = scan(
        &[APP_PKG, ("src/main.ts", "import { build } from './opt'\nconsole.log(build('ok'))\n"), ("src/opt.ts", &body)],
        &["--only", "optional-spread-ritual"],
    );
    let diffs = verified_diffs(&report);
    assert!(
        diffs.iter().any(|d| d.contains("function definedProp") && d.contains("...definedProp('x', x)")),
        "expected verified optional-spread-ritual patch, got findings={:#?}, moves={:#?}, advice={:#?}",
        report["findings"],
        report["moves"],
        report["plan"]["advice"]
    );
}

#[test]
fn s5_prop_drilling_bundles_drilled_param_into_ctx() {
    let report = scan(
        &[
            APP_PKG,
            ("src/main.ts", "import { hop1 } from './a'\nexport function run() {\n  return hop1('tok')\n}\nconsole.log(run())\n"),
            ("src/a.ts", "import { hop2 } from './b'\nexport function hop1(token: string) {\n  const x = 1\n  return hop2(token) + x\n}\n"),
            (
                "src/b.ts",
                "export function hop2(token: string) {\n  const y = 2\n  return hop3(token) + y\n}\n\
                 function hop3(token: string) {\n  const z = 3\n  return hop4(token) + z\n}\n\
                 function hop4(token: string) {\n  const w = 4\n  return leaf(token) + w\n}\n\
                 function leaf(token: string) {\n  return token.length\n}\n",
            ),
        ],
        &["--only", "prop-drilling"],
    );
    let diffs = verified_diffs(&report);
    assert!(
        diffs.iter().any(|d| d.contains("ctx: { token: string }") && d.contains("ctx.token")),
        "expected verified prop-drilling patch, got findings={:#?}, moves={:#?}, advice={:#?}",
        report["findings"],
        report["moves"],
        report["plan"]["advice"]
    );
}

#[test]
fn s5_low_cohesion_class_splits_disconnected_group() {
    let report = scan(
        &[
            APP_PKG,
            (
                "src/main.ts",
                "class Mixed {\n\
                   count = 0\n\
                   label = 'init'\n\
                   inc() { this.count += 1 }\n\
                   dec() { this.count -= 1 }\n\
                   getCount() { return this.count }\n\
                   setLabel(s: string) { this.label = s }\n\
                   clearLabel() { this.label = '' }\n\
                   getLabel() { return this.label }\n\
                 }\n\
                 const counter = new Mixed()\n\
                 const labeler = new Mixed()\n\
                 export function runCounter() {\n\
                   counter.inc()\n\
                   return counter.getCount()\n\
                 }\n\
                 export function runLabel() {\n\
                   labeler.setLabel('ok')\n\
                   return labeler.getLabel()\n\
                 }\n",
            ),
        ],
        &["--only", "low-cohesion-class"],
    );
    let diffs = verified_diffs(&report);
    assert!(
        diffs.iter().any(|d| d.contains("class MixedPart")),
        "expected verified low-cohesion-class split patch, got findings={:#?}, moves={:#?}, advice={:#?}",
        report["findings"],
        report["moves"],
        report["plan"]["advice"]
    );
}

#[test]
fn s5_n01_edge_top_level_node_import_synthesizes_lazy_dynamic_loader() {
    let report = scan(
        &[
            (
                "package.json",
                r#"{ "name": "edge-pkg", "private": true, "type": "module", "exports": { ".": { "workerd": "./src/main.ts", "default": "./src/main.ts" } } }"#,
            ),
            (
                "src/main.ts",
                "import { readFile } from 'node:fs/promises'\n\n\
                 export async function loadConfig(path: string) {\n\
                   return await readFile(path, 'utf8')\n\
                 }\n",
            ),
        ],
        &[],
    );
    let advice = report["plan"]["advice"].as_array().cloned().unwrap_or_default();
    assert!(
        advice.iter().any(|a| {
            a["steps"].as_array().is_some_and(|s| s.iter().any(|st| st.as_str().unwrap_or("").contains("memoized lazy dynamic import")))
                && a["edits"]
                    .as_array()
                    .is_some_and(|e| e.iter().any(|ed| ed["text"].as_str().unwrap_or("").contains("import('node:fs/promises')")))
        }),
        "expected N01 edge lazy dynamic import candidate in plan.advice, got advice={advice:#?}"
    );
}
