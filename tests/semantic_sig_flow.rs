//! End-to-end oracle-verified integration tests for Stream S5:
//! S4:RefactorSignature (+ N04), S6:ProtectMutation (+ N17), and S10:FlattenControlFlow.
//!
//! Every test runs the full `slopzero --plan --budget none --format json` pipeline, so every
//! asserted move passed `Judge::judge` (type checking + all 406 rules + zero regressions).

mod support;

use serde_json::Value;
use support::{commit, json, repo, write};

const APP_PKG: (&str, &str) =
    ("package.json", r#"{ "name": "app", "private": true, "main": "src/main.ts", "type": "module", "engines": { "node": ">=22" } }"#);

const NODE18_PKG: (&str, &str) =
    ("package.json", r#"{ "name": "app", "private": true, "main": "src/main.ts", "type": "module", "engines": { "node": ">=18" } }"#);

const TSCONFIG: (&str, &str) = (
    "tsconfig.json",
    r#"{ "compilerOptions": { "target": "es2023", "module": "esnext", "moduleResolution": "bundler", "strict": true } }"#,
);

fn run_plan(files: &[(&str, &str)]) -> Value {
    let td = repo(files);
    let (_, report) = json(td.path(), &["--budget", "none"]);
    report
}

fn has_finding(report: &Value, rule: &str) -> bool {
    report["findings"].as_array().unwrap().iter().any(|f| f["rule"] == rule)
}

fn verified_moves<'a>(report: &'a Value, kind: &str) -> Vec<&'a Value> {
    report["moves"].as_array().unwrap().iter().filter(|m| m["kind"] == kind && m["proof"]["kind"] == "semantic").collect()
}

fn move_clears_rule(report: &Value, mv: &Value, rule: &str) -> bool {
    let finding_keys: Vec<&str> =
        report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == rule).filter_map(|f| f["key"].as_str()).collect();
    mv["clears"].as_array().unwrap().iter().filter_map(|k| k.as_str()).any(|k| finding_keys.contains(&k))
}

fn all_edit_texts(mv: &Value) -> String {
    mv["edits"].as_array().unwrap().iter().filter_map(|e| e["text"].as_str()).collect::<Vec<_>>().join("\n")
}

// ============================================================================
// PART A — S4: RefactorSignature (+ N04)
// ============================================================================

#[test]
fn s4_too_many_positional_closed_cross_file_and_skips_open_root() {
    let report = run_plan(&[
        APP_PKG,
        TSCONFIG,
        (
            "src/main.ts",
            "import { buildUrl } from './url'\n\
             export function openApi(a: string, b: string, c: number, d: string, e: string) {\n\
               return `${a}:${b}:${c}:${d}:${e}`\n\
             }\n\
             export const demo = () => buildUrl('https', 'example.com', 443, '/v1', 'q=1')\n",
        ),
        (
            "src/url.ts",
            "export function buildUrl(scheme: string, host: string, port: number, path: string, query: string = '') {\n\
               return `${scheme}://${host}:${port}${path}?${query}`\n\
             }\n",
        ),
    ]);
    assert!(has_finding(&report, "too-many-positional"), "{report}");
    let moves = verified_moves(&report, "refactor-signature");
    assert_eq!(
        moves.len(),
        1,
        "only closed `buildUrl` should be rewritten, never open `openApi`: {moves:?}\nadvice: {}",
        report["plan"]["advice"]
    );
    assert!(move_clears_rule(&report, moves[0], "too-many-positional"), "{moves:?}");
    let joined = all_edit_texts(moves[0]);
    assert!(joined.contains("scheme: string"), "{joined}");
    assert!(joined.contains("query?: string"), "{joined}");
}

#[test]
fn s4_n04_constructor_positional_to_options() {
    let report = run_plan(&[
        APP_PKG,
        TSCONFIG,
        (
            "src/main.ts",
            "import { RequestSpec } from './spec'\n\
             export function make(host: string) {\n\
               const a = new RequestSpec(host, 443, '/api', 'GET', true)\n\
               const b = new RequestSpec('cdn.local', 80, '/img', 'HEAD', false)\n\
               return a.describe() + b.describe()\n\
             }\n",
        ),
        (
            "src/spec.ts",
            "export class RequestSpec {\n\
               url: string\n\
               constructor(host: string, port: number, path: string, method: string, secure: boolean) {\n\
                 this.url = `${secure ? 'https' : 'http'}://${host}:${port}${path}:${method}`\n\
               }\n\
               describe() {\n\
                 return this.url\n\
               }\n\
             }\n",
        ),
    ]);
    assert!(has_finding(&report, "too-many-positional"), "{report}");
    let moves = verified_moves(&report, "refactor-signature");
    assert!(
        moves
            .iter()
            .any(|m| m["proof"]["strategy"] == "constructor-positional-to-options" && move_clears_rule(&report, m, "too-many-positional")),
        "{moves:?}"
    );
}

#[test]
fn s4_mixed_positional_options_moves_options_last() {
    let report = run_plan(&[
        APP_PKG,
        TSCONFIG,
        (
            "src/main.ts",
            "import { send } from './send'\n\
             export const go = () => send('hi', { retries: 2 }, 500)\n",
        ),
        (
            "src/send.ts",
            "export function send(body: string, { retries }: { retries: number }, timeout: number) {\n\
               return `${body}:${retries}:${timeout}`\n\
             }\n",
        ),
    ]);
    assert!(has_finding(&report, "mixed-positional-options"), "{report}");
    let moves = verified_moves(&report, "refactor-signature");
    assert!(moves.iter().any(|m| move_clears_rule(&report, m, "mixed-positional-options")), "{moves:?}");
}

#[test]
fn s4_boolean_positional_args_and_stringly_typed_params() {
    let report = run_plan(&[
        APP_PKG,
        TSCONFIG,
        (
            "src/main.ts",
            "import { syncUser, connectEndpoint } from './ops'\n\
             export const run = () => {\n\
               const a = syncUser('u1', true, false)\n\
               const b = connectEndpoint('prod', 'us-east', 'primary')\n\
               return a + b\n\
             }\n",
        ),
        (
            "src/ops.ts",
            "export function syncUser(id: string, force: boolean, dryRun: boolean) {\n\
               return `${id}:${force}:${dryRun}`\n\
             }\n\
             export function connectEndpoint(env: string, region: string, cluster: string) {\n\
               return `${env}/${region}/${cluster}`\n\
             }\n",
        ),
    ]);
    assert!(has_finding(&report, "boolean-positional-args"), "{report}");
    assert!(has_finding(&report, "stringly-typed-params"), "{report}");
    let moves = verified_moves(&report, "refactor-signature");
    assert!(moves.iter().any(|m| move_clears_rule(&report, m, "boolean-positional-args")), "{moves:?}");
    assert!(moves.iter().any(|m| move_clears_rule(&report, m, "stringly-typed-params")), "{moves:?}");
}

#[test]
fn s4_data_clump_synthesizes_shared_interface() {
    let report = run_plan(&[
        APP_PKG,
        TSCONFIG,
        (
            "src/main.ts",
            "import { readTenant, writeTenant, auditTenant } from './tenant'\n\
             export const run = () => {\n\
               const tenantId = 't1'\n\
               const regionCode = 'eu'\n\
               const localeTag = 'en'\n\
               return readTenant(tenantId, regionCode, localeTag) + writeTenant(tenantId, regionCode, localeTag) + auditTenant(tenantId, regionCode, localeTag)\n\
             }\n",
        ),
        (
            "src/tenant.ts",
            "export function readTenant(tenantId: string, regionCode: string, localeTag: string) {\n\
               return `r:${tenantId}:${regionCode}:${localeTag}`\n\
             }\n\
             export function writeTenant(tenantId: string, regionCode: string, localeTag: string) {\n\
               return `w:${tenantId}:${regionCode}:${localeTag}`\n\
             }\n\
             export function auditTenant(tenantId: string, regionCode: string, localeTag: string) {\n\
               return `a:${tenantId}:${regionCode}:${localeTag}`\n\
             }\n",
        ),
    ]);
    assert!(has_finding(&report, "data-clump"), "{report}");
    let moves = verified_moves(&report, "refactor-signature");
    assert!(
        moves.iter().any(|m| m["proof"]["strategy"] == "data-clump-interface" && move_clears_rule(&report, m, "data-clump")),
        "{moves:?}"
    );
}

#[test]
fn s4_swapped_arguments_and_unused_result() {
    let report = run_plan(&[
        APP_PKG,
        TSCONFIG,
        (
            "src/main.ts",
            "import { drawBox, recordTick } from './gfx'\n\
             export function render(width: number, height: number) {\n\
               recordTick(1)\n\
               recordTick(2)\n\
               recordTick(3)\n\
               return drawBox(height, width)\n\
             }\n",
        ),
        (
            "src/gfx.ts",
            "let ticks = 0\n\
             export function drawBox(width: number, height: number) {\n\
               return width * 10 + height\n\
             }\n\
             export function recordTick(step: number): number {\n\
               ticks += step\n\
               return ticks\n\
             }\n",
        ),
    ]);
    assert!(has_finding(&report, "swapped-arguments"), "{report}");
    assert!(has_finding(&report, "unused-result"), "{report}");
    let moves = verified_moves(&report, "refactor-signature");
    assert!(moves.iter().any(|m| move_clears_rule(&report, m, "swapped-arguments")), "{moves:?}");
    assert!(moves.iter().any(|m| move_clears_rule(&report, m, "unused-result")), "{moves:?}");
}

#[test]
fn s4_flag_parameter_splits_closed_function() {
    let report = run_plan(&[
        APP_PKG,
        TSCONFIG,
        (
            "src/main.ts",
            "declare function formatWithTax(n: number): string\n\
             declare function formatNet(n: number): string\n\
             function formatPrice(amount: number, includeTax: boolean) {\n\
               if (includeTax) {\n\
                 return formatWithTax(amount)\n\
               } else {\n\
                 return formatNet(amount)\n\
               }\n\
             }\n\
             export const demo = (n: number) => formatPrice(n, true) + formatPrice(n, false)\n",
        ),
    ]);
    assert!(has_finding(&report, "flag-parameter"), "{report}");
    let moves = verified_moves(&report, "refactor-signature");
    assert!(
        moves.iter().any(|m| m["proof"]["strategy"] == "split-flag-parameter" && move_clears_rule(&report, m, "flag-parameter")),
        "{moves:?}\nadvice: {}",
        report["plan"]["advice"]
    );
}

#[test]
fn s4_dto_strip_and_deps_bag() {
    let report = run_plan(&[
        APP_PKG,
        TSCONFIG,
        (
            "src/main.ts",
            "import { toPublicUser, verifyUser, runJob } from './service'\n\
             export const demo = () => {\n\
               const raw = { id: '1', name: 'Ada', password: 'x', salt: 'y', secret: 'z' }\n\
               const pub = toPublicUser(raw)\n\
               const out = runJob({ a: () => 1, b: () => 2 })\n\
               return pub.id + pub.name + verifyUser(raw) + String(out)\n\
             }\n",
        ),
        (
            "src/service.ts",
            "export interface User {\n\
               id: string\n\
               name: string\n\
               password: string\n\
               salt: string\n\
               secret: string\n\
             }\n\
             export function verifyUser(user: User) {\n\
               return user.password + user.salt + user.secret\n\
             }\n\
             export function toPublicUser(user: User) {\n\
               const { password: _password, salt: _salt, secret: _secret, ...rest } = user\n\
               return rest\n\
             }\n\
             interface Deps {\n\
               a?: () => number\n\
               b?: () => number\n\
               c?: () => number\n\
               d?: () => number\n\
               e?: () => number\n\
               f?: () => number\n\
             }\n\
             export function runJob(deps: Deps = {}) {\n\
               const fa = deps.a ?? (() => 1)\n\
               const fb = deps.b ?? (() => 2)\n\
               const fc = deps.c ?? (() => 3)\n\
               const fd = deps.d ?? (() => 4)\n\
               const fe = deps.e ?? (() => 5)\n\
               const ff = deps.f ?? (() => 6)\n\
               return fa() + fb() + fc() + fd() + fe() + ff()\n\
             }\n",
        ),
    ]);
    assert!(has_finding(&report, "dto-strip"), "{report}");
    assert!(has_finding(&report, "deps-bag"), "{report}");
    let moves = verified_moves(&report, "refactor-signature");
    assert!(moves.iter().any(|m| move_clears_rule(&report, m, "dto-strip")), "moves: {moves:?}\nadvice: {}", report["plan"]["advice"]);
    assert!(moves.iter().any(|m| move_clears_rule(&report, m, "deps-bag")), "moves: {moves:?}\nadvice: {}", report["plan"]["advice"]);
}

#[test]
fn s4_bolted_on_parameter_delta_rule() {
    let td = repo(&[
        APP_PKG,
        TSCONFIG,
        ("src/main.ts", "import { createNote } from './note'\nexport const run = () => createNote('a', 'b', 'c')\n"),
        (
            "src/note.ts",
            "export function createNote(title: string, body: string, author: string) {\n  return `${title}:${body}:${author}`\n}\n",
        ),
    ]);
    write(td.path(), "src/main.ts", "import { createNote } from './note'\nexport const run = () => createNote('a', 'b', 'c', 'tag')\n");
    write(
        td.path(),
        "src/note.ts",
        "export function createNote(title: string, body: string, author: string, tag: string) {\n  return `${title}:${body}:${author}:${tag}`\n}\n",
    );
    commit(td.path(), "bolt on tag parameter");
    let (_, report) = json(td.path(), &["--diff", "main..HEAD", "--budget", "none"]);
    assert!(has_finding(&report, "bolted-on-parameter"), "{report}");
    let moves = verified_moves(&report, "refactor-signature");
    assert!(
        moves.iter().any(|m| m["proof"]["strategy"] == "bolted-on-to-options"),
        "bolted-on-parameter should synthesize options-object move: {moves:?}\nadvice: {}",
        report["plan"]["advice"]
    );
}

// ============================================================================
// PART B — S6: ProtectMutation (+ N17)
// ============================================================================

#[test]
fn s6_param_mutation_respects_runtime_es2023_and_node18_fallback() {
    let code = "export function copyTopScores(items: number[]) {\n\
                  return items.sort((a, b) => b - a)\n\
                }\n\
                export function formatConfig(cfg: { timeout: number; label: string }) {\n\
                  cfg.timeout = Math.max(0, cfg.timeout)\n\
                  return cfg.label\n\
                }\n";

    // Node 22 + ES2023 -> `.toSorted(...)`
    let report22 = run_plan(&[APP_PKG, TSCONFIG, ("src/main.ts", code)]);
    assert!(has_finding(&report22, "param-mutation"), "{report22}");
    let moves22 = verified_moves(&report22, "protect-mutation");
    assert!(
        moves22.iter().any(|m| all_edit_texts(m).contains("toSorted") && move_clears_rule(&report22, m, "param-mutation")),
        "{moves22:?}"
    );
    assert!(
        moves22.iter().any(|m| all_edit_texts(m).contains("{ ...cfg }") && move_clears_rule(&report22, m, "param-mutation")),
        "{moves22:?}"
    );

    // Node 18 -> falls back to `[...items].sort(...)` (never emits `.toSorted`!)
    let report18 = run_plan(&[NODE18_PKG, ("src/main.ts", code)]);
    assert!(has_finding(&report18, "param-mutation"), "{report18}");
    let moves18 = verified_moves(&report18, "protect-mutation");
    assert!(
        moves18.iter().any(|m| all_edit_texts(m).contains("[...items].sort") && move_clears_rule(&report18, m, "param-mutation")),
        "{moves18:?}"
    );
    assert!(moves18.iter().all(|m| !all_edit_texts(m).contains("toSorted")), "{moves18:?}");

    // Out-parameter void mutator -> NEVER clone on entry (cloning would discard the caller's mutation!)
    let out_param = "export function markLoaded(state: { loaded: boolean; value: number }): void {\n\
                       state.loaded = true\n\
                       state.value = 42\n\
                     }\n";
    let report_out = run_plan(&[APP_PKG, TSCONFIG, ("src/out.ts", out_param)]);
    let moves_out = verified_moves(&report_out, "protect-mutation");
    assert!(moves_out.is_empty(), "must not clone out-parameter into a dead local copy: {moves_out:?}");
}

#[test]
fn s6_unbound_method_field_leak_and_imported_state_mutation() {
    let report = run_plan(&[
        APP_PKG,
        TSCONFIG,
        (
            "src/main.ts",
            "import { Vault, settings, resetSettings } from './state'\n\
             class Counter {\n\
               value = 0\n\
               inc() { return ++this.value }\n\
             }\n\
             function invoke(fn: () => number) { return fn() }\n\
             export function run() {\n\
               const c = new Counter()\n\
               const v = new Vault()\n\
               resetSettings()\n\
               settings.debug = true\n\
               return invoke(c.inc) + v._token.length\n\
             }\n",
        ),
        (
            "src/state.ts",
            "export class Vault {\n\
               _token = 'abc'\n\
             }\n\
             export const settings = { debug: false }\n\
             export function resetSettings() {\n\
               settings.debug = false\n\
             }\n",
        ),
    ]);
    assert!(has_finding(&report, "unbound-method"), "{report}");
    assert!(has_finding(&report, "field-leak"), "{report}");
    assert!(has_finding(&report, "imported-state-mutation"), "{report}");
    let moves = verified_moves(&report, "protect-mutation");
    assert!(moves.iter().any(|m| move_clears_rule(&report, m, "unbound-method")), "{moves:?}");
    assert!(moves.iter().any(|m| move_clears_rule(&report, m, "field-leak")), "{moves:?}");
    assert!(
        moves.iter().any(|m| move_clears_rule(&report, m, "imported-state-mutation")),
        "moves: {moves:?}\nadvice: {}",
        report["plan"]["advice"]
    );
}

#[test]
fn s6_leaky_seam_shared_constant_and_mutable_esm_export() {
    let report = run_plan(&[
        APP_PKG,
        TSCONFIG,
        (
            "src/main.ts",
            "import { getRegistry, activeMode, setMode } from './store'\n\
             const snap = activeMode\n\
             const DEFAULTS = ['a', 'b']\n\
             export function useStore(input?: string[]) {\n\
               const list = input ?? DEFAULTS\n\
               list.push('c')\n\
               const reg = getRegistry()\n\
               reg.set('k', 1)\n\
               setMode('prod')\n\
               return snap + list.join(',')\n\
             }\n",
        ),
        (
            "src/store.ts",
            "const registry = new Map<string, number>()\n\
             export function getRegistry() {\n\
               return registry\n\
             }\n\
             export let activeMode = 'dev'\n\
             export function setMode(next: string) {\n\
               activeMode = next\n\
             }\n",
        ),
    ]);
    assert!(has_finding(&report, "leaky-seam"), "{report}");
    assert!(has_finding(&report, "shared-constant-mutation"), "{report}");
    assert!(has_finding(&report, "mutable-esm-export"), "{report}");
    let moves = verified_moves(&report, "protect-mutation");
    assert!(moves.iter().any(|m| move_clears_rule(&report, m, "leaky-seam")), "{moves:?}");
    assert!(
        moves.iter().any(|m| move_clears_rule(&report, m, "shared-constant-mutation")),
        "moves: {moves:?}\nadvice: {}",
        report["plan"]["advice"]
    );
    assert!(moves.iter().any(|m| move_clears_rule(&report, m, "mutable-esm-export")), "{moves:?}");
}

#[test]
fn s6_aliased_input_mutation_and_n17_structured_clone() {
    let report = run_plan(&[
        APP_PKG,
        TSCONFIG,
        (
            "src/main.ts",
            "import { inspectMeta } from './meta'\n\
             export function run() {\n\
               const meta = { tags: ['a'], count: 1 }\n\
               const size = inspectMeta(meta)\n\
               return size + meta.tags.length\n\
             }\n",
        ),
        (
            "src/meta.ts",
            "export function inspectMeta(meta: { tags: string[]; count: number }) {\n\
               meta.tags.push('extra')\n\
               return meta.tags.length\n\
             }\n",
        ),
    ]);
    let has_alias = has_finding(&report, "aliased-input-mutation") || has_finding(&report, "param-mutation");
    assert!(has_alias, "{report}");
    let moves = verified_moves(&report, "protect-mutation");
    assert!(
        moves.iter().any(|m| all_edit_texts(m).contains("structuredClone")),
        "nested mutation should synthesize structuredClone: {moves:?}"
    );
}

// ============================================================================
// PART C — S10: FlattenControlFlow
// ============================================================================

#[test]
fn s10_callback_pyramid_flattens_then_chain_and_named_steps() {
    let report = run_plan(&[
        APP_PKG,
        TSCONFIG,
        (
            "src/main.ts",
            "declare function stepA(id: string): Promise<string>\n\
             declare function stepB(tok: string): Promise<number>\n\
             declare function stepC(n: number): Promise<boolean>\n\
             declare function withLock(fn: (k: string) => void): void\n\
             export async function runPipeline(id: string) {\n\
               return stepA(id).then((tok) => {\n\
                 return stepB(tok).then((num) => {\n\
                   return stepC(num).then((ok) => {\n\
                     return ok ? num : 0\n\
                   })\n\
                 })\n\
               })\n\
             }\n\
             export function nestedCallbacks(out: string[]) {\n\
               withLock((a) => {\n\
                 withLock((b) => {\n\
                   withLock((c) => {\n\
                     out.push(a + b + c)\n\
                   })\n\
                 })\n\
               })\n\
             }\n",
        ),
    ]);
    assert!(has_finding(&report, "callback-pyramid"), "{report}");
    let moves = verified_moves(&report, "flatten-control-flow");
    assert!(
        moves.iter().any(|m| m["proof"]["strategy"] == "flatten-then-pyramid-to-async" && move_clears_rule(&report, m, "callback-pyramid")),
        "moves: {moves:?}\nadvice: {}",
        report["plan"]["advice"]
    );
    assert!(
        moves.iter().any(|m| m["proof"]["strategy"] == "extract-named-callback-step" && move_clears_rule(&report, m, "callback-pyramid")),
        "moves: {moves:?}\nadvice: {}",
        report["plan"]["advice"]
    );
}

#[test]
fn s10_deep_nesting_and_cognitive_complexity_guard_inversion() {
    let report = run_plan(&[
        APP_PKG,
        TSCONFIG,
        (
            "src/main.ts",
            "export function processItems(items: { active: boolean; valid: boolean; ready: boolean; score: number }[], out: number[]) {\n\
               for (const item of items) {\n\
                 if (item.active) {\n\
                   if (item.valid) {\n\
                     if (item.ready) {\n\
                       if (item.score > 10) {\n\
                         out.push(item.score)\n\
                       }\n\
                     }\n\
                   }\n\
                 }\n\
               }\n\
             }\n",
        ),
    ]);
    assert!(has_finding(&report, "deep-nesting"), "{report}");
    let moves = verified_moves(&report, "flatten-control-flow");
    assert!(moves.iter().any(|m| move_clears_rule(&report, m, "deep-nesting")), "{moves:?}");
}

#[test]
fn s10_long_condition_and_control_flow_as_table() {
    let report = run_plan(&[
        APP_PKG,
        TSCONFIG,
        (
            "src/main.ts",
            "export function eligible(u: { a: boolean; b: boolean; c: boolean; d: boolean; e: boolean }) {\n\
               if (u.a && u.b && u.c && u.d && u.e) {\n\
                 return 'yes'\n\
               }\n\
               return 'no'\n\
             }\n\
             export function statusLabel(code: string): string {\n\
               switch (code) {\n\
                 case 'a': return 'alpha'\n\
                 case 'b': return 'beta'\n\
                 case 'c': return 'gamma'\n\
                 case 'd': return 'delta'\n\
                 case 'e': return 'epsilon'\n\
                 case 'f': return 'zeta'\n\
                 default: return 'unknown'\n\
               }\n\
             }\n",
        ),
    ]);
    assert!(has_finding(&report, "long-condition"), "{report}");
    assert!(has_finding(&report, "control-flow-as-table"), "{report}");
    let moves = verified_moves(&report, "flatten-control-flow");
    assert!(moves.iter().any(|m| move_clears_rule(&report, m, "long-condition")), "moves: {moves:?}\nadvice: {}", report["plan"]["advice"]);
    assert!(moves.iter().any(|m| move_clears_rule(&report, m, "control-flow-as-table")), "{moves:?}");
}

#[test]
fn s10_cognitive_complexity_cohesive_block_extraction() {
    let report = run_plan(&[
        APP_PKG,
        TSCONFIG,
        (
            "src/main.ts",
            "export function analyze(rows: number[], limit: number, bias: number): number {\n\
               let total = 0\n\
               for (const r of rows) {\n\
                 if (r > 0) {\n\
                   if (r < limit) {\n\
                     if (r % 2 === 0) {\n\
                       total += r + bias\n\
                     } else {\n\
                       total += r - bias\n\
                     }\n\
                   } else if (r > limit * 2) {\n\
                     if (bias > 0) {\n\
                       total += limit\n\
                     } else {\n\
                       total -= limit\n\
                     }\n\
                   }\n\
                 }\n\
               }\n\
               for (const r of rows) {\n\
                 if (r < 0) {\n\
                   if (-r < limit) {\n\
                     if (r % 3 === 0) {\n\
                       total -= r\n\
                     }\n\
                   }\n\
                 }\n\
               }\n\
               return total\n\
             }\n",
        ),
    ]);
    assert!(has_finding(&report, "cognitive-complexity"), "{report}");
    let moves = verified_moves(&report, "flatten-control-flow");
    assert!(
        moves.iter().any(|m| move_clears_rule(&report, m, "cognitive-complexity")),
        "moves: {moves:?}\nadvice: {}",
        report["plan"]["advice"]
    );
}

#[test]
fn s6_direct_state_mutation_in_react_component() {
    let report = run_plan(&[
        ("package.json", r#"{ "name": "app", "private": true, "main": "src/main.tsx", "type": "module", "engines": { "node": ">=22" } }"#),
        (
            "src/react.d.ts",
            "declare module 'react' {\n  export function useState<T>(init: T): [T, (next: T | ((prev: T) => T)) => void]\n}\n",
        ),
        (
            "src/main.tsx",
            "import { useState } from 'react'\n\
             export function Cart() {\n\
               const [items, setItems] = useState<string[]>([])\n\
               const add = (text: string) => {\n\
                 items.push(text)\n\
                 setItems(items)\n\
               }\n\
               return <button onClick={() => add('b')}>{items.length}</button>\n\
             }\n",
        ),
    ]);
    assert!(has_finding(&report, "direct-state-or-prop-mutation"), "{report}");
    let moves = verified_moves(&report, "protect-mutation");
    assert!(
        moves.iter().any(|m| move_clears_rule(&report, m, "direct-state-or-prop-mutation") && all_edit_texts(m).contains("[...s")),
        "moves: {moves:?}\nadvice: {}",
        report["plan"]["advice"]
    );
}

#[test]
fn s10_complexity_regression_delta_rule() {
    let td = repo(&[
        APP_PKG,
        TSCONFIG,
        (
            "src/main.ts",
            "export function run(items: { ok: boolean; ready: boolean; live: boolean; score: number }[], out: number[]) {\n\
               for (const item of items) {\n\
                 if (item.ok) {\n\
                   out.push(item.score)\n\
                 }\n\
               }\n\
             }\n",
        ),
    ]);
    write(
        td.path(),
        "src/main.ts",
        "export function run(items: { ok: boolean; ready: boolean; live: boolean; score: number }[], out: number[]) {\n\
           for (const item of items) {\n\
             if (item.ok) {\n\
               if (item.ready) {\n\
                 if (item.live) {\n\
                   if (item.score > 10) {\n\
                     out.push(item.score)\n\
                   }\n\
                 }\n\
               }\n\
             }\n\
           }\n\
         }\n",
    );
    commit(td.path(), "regress complexity");
    let (_, report) = json(td.path(), &["--diff", "main..HEAD", "--budget", "none"]);
    assert!(has_finding(&report, "complexity-regression"), "{report}");
    let moves = verified_moves(&report, "flatten-control-flow");
    assert!(moves.iter().any(|m| all_edit_texts(m).contains("continue;")), "moves: {moves:?}\nadvice: {}", report["plan"]["advice"]);
}

#[test]
fn s10_hotspot_function_flattens_in_one_move() {
    let report = run_plan(&[
        APP_PKG,
        TSCONFIG,
        (
            "src/main.ts",
            "declare function withLock(fn: (k: string) => void): void\n\
             export function handleHotspot(\n\
               u: { a: boolean; b: boolean; c: boolean; d: boolean; e: boolean; f: boolean; g: boolean; h: boolean; code: string },\n\
               items: { ok: boolean; ready: boolean; live: boolean; active: boolean; score: number }[],\n\
               out: number[]\n\
             ): string {\n\
               if (u.a && u.b && u.c && u.d && u.e) {\n\
                 out.push(1)\n\
               }\n\
               if (u.b && u.c && u.d && u.e && u.f) {\n\
                 out.push(2)\n\
               }\n\
               if (u.c && u.d && u.e && u.f && u.g) {\n\
                 out.push(3)\n\
               }\n\
               withLock((x) => {\n\
                 withLock((y) => {\n\
                   withLock((z) => {\n\
                     out.push(x.length + y.length + z.length)\n\
                   })\n\
                 })\n\
               })\n\
               for (const item of items) {\n\
                 if (item.ok) {\n\
                   if (item.ready) {\n\
                     if (item.live) {\n\
                       if (item.active) {\n\
                         if (item.score > 0) {\n\
                           out.push(item.score)\n\
                         }\n\
                       }\n\
                     }\n\
                   }\n\
                 }\n\
               }\n\
               if (u.code === 'a') return 'alpha'\n\
               else if (u.code === 'b') return 'beta'\n\
               else if (u.code === 'c') return 'gamma'\n\
               else if (u.code === 'd') return 'delta'\n\
               else if (u.code === 'e') return 'epsilon'\n\
               else if (u.code === 'f') return 'zeta'\n\
               else return 'other'\n\
             }\n",
        ),
    ]);
    assert!(has_finding(&report, "hotspot-function"), "{report}");
    let moves = verified_moves(&report, "flatten-control-flow");
    assert!(
        moves.iter().any(|m| m["proof"]["strategy"] == "flatten-hotspot-function" && move_clears_rule(&report, m, "hotspot-function")),
        "moves: {moves:?}\nadvice: {}",
        report["plan"]["advice"]
    );
}
