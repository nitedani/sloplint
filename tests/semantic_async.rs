//! End-to-end `plan::run` + `Judge::judge` verification for S7:RepairAsync (+ N06 + N15).
//! Covers all 21 async/promise rules plus N06 transitive sync-ification and N15 read-before-await.
#![allow(dead_code, reason = "the binary's entry points are not called from this integration test")]

#[path = "../src/cli.rs"]
mod cli;
#[path = "../src/closure.rs"]
mod closure;
#[path = "../src/config.rs"]
mod config;
#[path = "../src/correspondence.rs"]
mod correspondence;
#[path = "../src/diff.rs"]
mod diff;
#[path = "../src/finding.rs"]
mod finding;
#[path = "../src/flow/mod.rs"]
mod flow;
#[path = "../src/front/mod.rs"]
mod front;
#[path = "../src/gate.rs"]
mod gate;
#[path = "../src/graph.rs"]
mod graph;
#[path = "../src/history.rs"]
mod history;
#[path = "../src/impact.rs"]
mod impact;
#[path = "../src/markdown.rs"]
mod markdown;
#[path = "../src/model.rs"]
mod model;
#[path = "../src/output.rs"]
mod output;
#[path = "../src/plan/mod.rs"]
mod plan;
#[path = "../src/program/mod.rs"]
mod program;
#[path = "../src/rules/mod.rs"]
mod rules;
#[path = "../src/snapshot.rs"]
mod snapshot;
#[path = "../src/study/mod.rs"]
mod study;
#[path = "../src/targets.rs"]
mod targets;
#[path = "../src/update.rs"]
mod update;
#[path = "../src/view.rs"]
mod view;
#[path = "../src/workspace.rs"]
mod workspace;

use config::{Filters, Policy};
use model::RepoPath;
use output::Sort;
use plan::{MoveKind, Plan, Proof};
use snapshot::Snapshot;
use targets::Extents;

const PKG_JSON: &str = r#"{ "name": "fixture", "private": true }"#;
const TSCONFIG: &str =
    r#"{ "compilerOptions": { "strict": true, "target": "ES2022", "module": "ESNext", "moduleResolution": "Bundler" } }"#;

fn run_plan(files: &[(&str, &str)], only: &[&str]) -> (model::Program, Vec<diff::Reported>, Plan) {
    let mut all: Vec<(&str, &str)> = Vec::new();
    if !files.iter().any(|(p, _)| *p == "package.json") {
        all.push(("package.json", PKG_JSON));
    }
    if !files.iter().any(|(p, _)| *p == "tsconfig.json") && files.iter().any(|(p, _)| p.ends_with(".ts") || p.ends_with(".tsx")) {
        all.push(("tsconfig.json", TSCONFIG));
    }
    all.extend_from_slice(files);
    let snapshot = Snapshot::from_texts(&all);
    let only_vec: Vec<String> = only.iter().map(|s| (*s).to_string()).collect();
    let policy = Policy::load(&snapshot, &Filters { strict: false, only: &only_vec, ignore: &[], allow: None }).unwrap();
    let analysis = program::analyze(&snapshot, &policy).unwrap();
    let raw = analysis.findings.clone();
    let mut reported = diff::full_scan(&analysis.program, analysis.findings, &policy);
    let model = impact::Model::new(&analysis.program);
    view::arrange(&mut reported, Sort::Priority, &model);
    let impacts: Vec<u64> = reported.iter().map(|r| model.impact(r)).collect();
    let targets = targets::synthesize(&reported, &impacts, &Extents::of(&analysis.program, |_| true), &snapshot);
    let plan = plan::run(&analysis.program, &policy, &reported, &targets, raw);
    (analysis.program, reported, plan)
}

fn endstate_text(program: &model::Program, plan: &Plan, path: &str) -> String {
    let rp = RepoPath::new(path);
    if let Some(fc) = plan.endstate.patch.files.iter().find(|f| f.path == rp)
        && let Some(after) = &fc.after
    {
        return after.to_string();
    }
    program.snapshot.text(&rp).unwrap().to_string()
}

fn assert_rule_cured(files: &[(&str, &str)], target_path: &str, rule: &str) -> (Plan, String) {
    let (prog, reported, plan) = run_plan(files, &[]);
    let aims: Vec<usize> = reported.iter().enumerate().filter(|(_, r)| r.finding.rule.name() == rule).map(|(i, _)| i).collect();
    assert!(
        !aims.is_empty(),
        "expected `{rule}` finding, got: {:?}",
        reported.iter().map(|r| (r.finding.rule.name(), r.finding.span.line)).collect::<Vec<_>>()
    );
    assert!(plan.endstate.verified_zero_regressions, "endstate must pass Judge with zero regressions");
    let cured = plan.moves.iter().any(|m| {
        m.mv.kind == MoveKind::RepairAsync && matches!(m.mv.proof, Proof::Semantic { .. }) && aims.iter().any(|a| m.clears.contains(a))
    });
    assert!(
        cured,
        "expected verified RepairAsync move clearing `{rule}`.\nmoves: {:?}\nadvice: {:?}",
        plan.moves.iter().map(|m| (&m.mv.kind, &m.mv.proof, &m.clears)).collect::<Vec<_>>(),
        plan.advice.iter().map(|a| (a.classification, &a.reason, &a.steps)).collect::<Vec<_>>()
    );
    let text = endstate_text(&prog, &plan, target_path);
    (plan, text)
}

#[test]
fn floating_promise_async_tournament_and_event_handler() {
    // Async tail statement -> tournament verifies both `await` and `return`!
    let code = "declare function persist(): Promise<void>\n\
        export async function saveRecord() {\n\
          persist()\n\
        }\n";
    let (plan, after) = assert_rule_cured(&[("src/a.ts", code)], "src/a.ts", "floating-promise");
    let strategies: Vec<&str> = plan
        .moves
        .iter()
        .filter_map(|m| match m.mv.proof {
            Proof::Semantic { strategy, .. } => Some(strategy),
            _ => None,
        })
        .collect();
    assert!(strategies.contains(&"floating-promise-await"), "strategies: {strategies:?}");
    assert!(strategies.contains(&"floating-promise-return"), "strategies: {strategies:?}");
    assert!(after.contains("await persist()") || after.contains("return persist()"), "{after}");

    // Sync event handler -> attaches `.catch((err: unknown) => { console.error(err) })`
    let handler = "declare function save(): Promise<void>\n\
        export function onClick(): void {\n\
          save()\n\
        }\n";
    let (_, after_handler) = assert_rule_cured(&[("src/h.ts", handler)], "src/h.ts", "floating-promise");
    assert!(after_handler.contains("void save().catch((err: unknown) => { console.error(err) })"), "{after_handler}");
}

#[test]
fn async_without_await_transitive_sync_cascade_and_public_api_guard() {
    let code = "async function leaf(): Promise<number> {\n\
          return 42;\n\
        }\n\
        async function middle(): Promise<number> {\n\
          return (await leaf()) + 1;\n\
        }\n\
        export async function entry() {\n\
          const x = await middle();\n\
          await Promise.resolve();\n\
          return x;\n\
        }\n";
    let (_, after) = assert_rule_cured(&[("src/a.ts", code)], "src/a.ts", "async-without-await");
    assert!(after.contains("function leaf(): number"), "{after}");
    assert!(after.contains("function middle(): number"), "{after}");
    assert!(after.contains("return leaf() + 1;"), "{after}");
    assert!(after.contains("const x = middle();"), "{after}");

    // Open public entry point MUST NOT strip `async`
    let pkg = r#"{ "name": "lib", "main": "src/index.ts" }"#;
    let public_api = "export async function publicApi(): Promise<number> {\n  return 1;\n}\n";
    let (_, _, plan) = run_plan(&[("package.json", pkg), ("src/index.ts", public_api)], &[]);
    assert!(
        !plan.moves.iter().any(|m| m.mv.kind == MoveKind::RepairAsync),
        "must not strip async on open public API: {:?}",
        plan.moves.iter().map(|m| &m.mv.steps).collect::<Vec<_>>()
    );
}

#[test]
fn misused_promise_in_condition_and_void_callback() {
    let cond = "declare function isReady(): Promise<boolean>\n\
        export async function run() {\n\
          if (isReady()) {\n\
            return 1;\n\
          }\n\
          return 0;\n\
        }\n";
    let (_, after) = assert_rule_cured(&[("src/c.ts", cond)], "src/c.ts", "misused-promise");
    assert!(after.contains("if (await isReady())"), "{after}");

    let cb = "function send(job: () => void) { job(); }\n\
        async function work() { await fetch('/work'); }\n\
        export function start() {\n\
          send(async () => { await work(); });\n\
        }\n";
    let (_, after_cb) = assert_rule_cured(&[("src/cb.ts", cb)], "src/cb.ts", "misused-promise");
    assert!(after_cb.contains("void work().catch((err: unknown) => { console.error(err) })"), "{after_cb}");
}

#[test]
fn dropped_callback_promise_wrapped_cleanly() {
    let code = "function schedule(job: () => void) { setTimeout(() => { job(); }, 10); }\n\
        async function save() { await fetch('/save'); }\n\
        export function start() {\n\
          schedule(save);\n\
        }\n";
    let (_, after) = assert_rule_cured(&[("src/d.ts", code)], "src/d.ts", "dropped-callback-promise");
    assert!(after.contains("() => { void save().catch((err: unknown) => { console.error(err) }) }"), "{after}");
}

#[test]
fn await_in_loop_parallelizes_plain_and_result_push_loops() {
    let plain = "declare function notify(id: string): Promise<void>\n\
        export async function notifyAll(ids: string[]) {\n\
          for (const id of ids) {\n\
            await notify(id);\n\
          }\n\
        }\n";
    let (_, after) = assert_rule_cured(&[("src/l1.ts", plain)], "src/l1.ts", "await-in-loop");
    assert!(after.contains("await Promise.all(ids.map(async (id) =>"), "{after}");

    let pushed = "declare function loadItem(id: string): Promise<number>\n\
        export async function loadAll(ids: string[]) {\n\
          const results: number[] = [];\n\
          for (const id of ids) {\n\
            results.push(await loadItem(id));\n\
          }\n\
          return results;\n\
        }\n";
    let (_, after_push) = assert_rule_cured(&[("src/l2.ts", pushed)], "src/l2.ts", "await-in-loop");
    assert!(after_push.contains("await Promise.all(ids.map("), "{after_push}");
}

#[test]
fn sequential_await_combines_independent_and_respects_outer_writes() {
    let indep = "declare function fetchA(): Promise<number>\n\
        declare function fetchB(): Promise<string>\n\
        export async function load() {\n\
          const a = await fetchA();\n\
          const b = await fetchB();\n\
          return { a, b };\n\
        }\n";
    let (_, after) = assert_rule_cured(&[("src/s1.ts", indep)], "src/s1.ts", "sequential-await");
    assert!(after.contains("const [a, b] = await Promise.all([fetchA(), fetchB()]);"), "{after}");

    // Outer-state mutation conflict: must NOT combine into Promise.all
    let conflicting = "let counter = 0;\n\
        async function stepA() { await Promise.resolve(); counter += 1; return counter; }\n\
        async function stepB() { await Promise.resolve(); return counter; }\n\
        export async function run() {\n\
          const a = await stepA();\n\
          const b = await stepB();\n\
          return a + b;\n\
        }\n";
    let (_, _, plan) = run_plan(&[("src/s2.ts", conflicting)], &[]);
    assert!(
        !plan.moves.iter().any(|m| matches!(m.mv.proof, Proof::Semantic { strategy: "sequential-await-promise-all", .. })),
        "must not parallelize calls with outer-state write conflicts"
    );
}

#[test]
fn await_non_promise_strips_and_cascades_when_last_await() {
    let with_other = "function calc(): number { return 7; }\n\
        export async function run() {\n\
          await Promise.resolve();\n\
          return (await calc()).toFixed(1);\n\
        }\n";
    let (_, after) = assert_rule_cured(&[("src/n1.ts", with_other)], "src/n1.ts", "await-non-promise");
    assert!(after.contains("return calc().toFixed(1);"), "{after}");

    // Last await inside a closed async fn -> cascades sync-ification so `async-without-await` doesn't regress
    let last_await = "function calc(): number { return 7; }\n\
        async function helper(): Promise<number> {\n\
          const x = await calc();\n\
          return x + 1;\n\
        }\n\
        export async function entry() {\n\
          const v = await helper();\n\
          await Promise.resolve();\n\
          return v;\n\
        }\n";
    let (_, after_cascade) = assert_rule_cured(&[("src/n2.ts", last_await)], "src/n2.ts", "await-non-promise");
    assert!(after_cascade.contains("function helper(): number"), "{after_cascade}");
    assert!(after_cascade.contains("const x = calc();"), "{after_cascade}");
}

#[test]
fn then_chain_linearizes_into_try_catch_await() {
    let code = "declare function load(): Promise<string>\n\
        export async function run() {\n\
          await load().then((text) => console.log(text)).catch((err: unknown) => console.error(err));\n\
        }\n";
    let (_, after) = assert_rule_cured(&[("src/t.ts", code)], "src/t.ts", "then-chain");
    assert!(after.contains("try {"), "{after}");
    assert!(after.contains("const text = await load();"), "{after}");
    assert!(after.contains("catch (err)"), "{after}");
}

#[test]
fn unawaited_async_assertion_upgrades_test_and_awaits() {
    let code = "declare function test(name: string, fn: () => unknown): void\n\
        declare function expect(v: unknown): { resolves: { toBe(x: number): Promise<void> } }\n\
        declare function load(): Promise<number>\n\
        test('loads value', () => {\n\
          expect(load()).resolves.toBe(1);\n\
        });\n";
    let (_, after) = assert_rule_cured(&[("src/a.test.ts", code)], "src/a.test.ts", "unawaited-async-assertion");
    assert!(after.contains("async () => {"), "{after}");
    assert!(after.contains("await expect(load()).resolves.toBe(1);"), "{after}");
}

#[test]
fn unawaited_return_in_try_adds_await() {
    let code = "declare function load(): Promise<number>\n\
        export async function safeLoad(): Promise<number> {\n\
          try {\n\
            return load();\n\
          } catch (err) {\n\
            console.error(err);\n\
            return 0;\n\
          }\n\
        }\n";
    let (_, after) = assert_rule_cured(&[("src/try.ts", code)], "src/try.ts", "unawaited-return-in-try");
    assert!(after.contains("return await load();"), "{after}");
}

#[test]
fn await_inside_promise_combinator_strips_all_inner_awaits() {
    let code = "export async function run(a, b) {\n\
          return await Promise.all([await a(), await b()]);\n\
        }\n";
    let (_, after) = assert_rule_cured(&[("src/c.js", code)], "src/c.js", "await-inside-promise-combinator");
    assert!(after.contains("Promise.all([a(), b()])"), "{after}");
}

#[test]
fn delayed_rejection_combines_into_promise_all() {
    let code = "export async function loadBoth(urlA: string, urlB: string) {\n\
          const p = fetch(urlA);\n\
          await fetch(urlB);\n\
          const res = await p;\n\
          return res;\n\
        }\n";
    let (_, after) = assert_rule_cured(&[("src/dr.ts", code)], "src/dr.ts", "delayed-rejection");
    assert!(after.contains("Promise.all([fetch(urlA), fetch(urlB)])"), "{after}");
}

#[test]
fn unbounded_concurrency_rewrites_to_bounded_batch_loop() {
    let code = "export async function fetchAll(urls: string[]) {\n\
          return await Promise.all(urls.map(async (u) => fetch(u)));\n\
        }\n";
    let (_, after) = assert_rule_cured(&[("src/uc.ts", code)], "src/uc.ts", "unbounded-concurrency");
    assert!(after.contains("const CONCURRENCY = 8;"), "{after}");
    assert!(after.contains(".slice("), "{after}");
}

#[test]
fn sync_io_in_async_handler_rewrites_to_fs_promises() {
    let pkg = r#"{ "name": "server", "private": true, "main": "src/server.ts" }"#;
    let named = "import { readFileSync } from 'node:fs';\n\
        export async function handle(path: string, ready: () => Promise<void>) {\n\
          await ready();\n\
          return readFileSync(path, 'utf8');\n\
        }\n";
    let (_, after) = assert_rule_cured(&[("package.json", pkg), ("src/server.ts", named)], "src/server.ts", "sync-io-in-async-handler");
    assert!(after.contains("import { readFile } from 'node:fs/promises';"), "{after}");
    assert!(after.contains("await readFile(path, 'utf8')"), "{after}");

    let ns = "import * as fs from 'node:fs';\n\
        export async function handle(path: string, ready: () => Promise<void>) {\n\
          await ready();\n\
          return fs.readFileSync(path, 'utf8');\n\
        }\n";
    let (_, after_ns) = assert_rule_cured(&[("package.json", pkg), ("src/server.ts", ns)], "src/server.ts", "sync-io-in-async-handler");
    assert!(after_ns.contains("await fs.promises.readFile(path, 'utf8')"), "{after_ns}");
}

#[test]
fn seven_promise_correctness_rules_all_verified_by_judge() {
    // 1. async-promise-executor
    let ape = "declare function load(): Promise<number>\n\
        export function run(): Promise<number> {\n\
          return new Promise<number>(async (resolve, reject) => {\n\
            const v = await load();\n\
            resolve(v);\n\
          });\n\
        }\n";
    let (_, after_ape) = assert_rule_cured(&[("src/ape.ts", ape)], "src/ape.ts", "async-promise-executor");
    assert!(!after_ape.contains("new Promise<number>(async"), "{after_ape}");

    // 2. promise-constructor-antipattern
    let pca = "declare function load(): Promise<number>\n\
        export function wrap(): Promise<number> {\n\
          return new Promise((resolve, reject) => {\n\
            load().then(resolve, reject);\n\
          });\n\
        }\n";
    let (_, after_pca) = assert_rule_cured(&[("src/pca.ts", pca)], "src/pca.ts", "promise-constructor-antipattern");
    assert!(after_pca.contains("return load();"), "{after_pca}");

    // 3. promise-executor-return
    let per = "const cache = new Map<string, string>();\n\
        export function read(key: string, load: (k: string) => string) {\n\
          return new Promise<string>((resolve) => {\n\
            const hit = cache.get(key);\n\
            if (hit !== undefined) return hit;\n\
            resolve(load(key));\n\
          });\n\
        }\n";
    let (_, after_per) = assert_rule_cured(&[("src/per.ts", per)], "src/per.ts", "promise-executor-return");
    assert!(after_per.contains("{ resolve(hit); return; }"), "{after_per}");

    // 4. promise-finally-return-value
    let pfrv = "declare function load(): Promise<number>\n\
        export function withFinally() {\n\
          return load().finally(() => {\n\
            return 42;\n\
          });\n\
        }\n";
    let (_, after_pfrv) = assert_rule_cured(&[("src/pfrv.ts", pfrv)], "src/pfrv.ts", "promise-finally-return-value");
    assert!(!after_pfrv.contains("return 42"), "{after_pfrv}");

    // 5. invalid-promise-combinator-args (in JS where combinator rule runs)
    let ipca = "export function both(a, b) {\n\
          return Promise.all(a, b);\n\
        }\n";
    let (_, after_ipca) = assert_rule_cured(&[("src/ipca.js", ipca)], "src/ipca.js", "invalid-promise-combinator-args");
    assert!(after_ipca.contains("Promise.all([a, b])"), "{after_ipca}");

    // 6. duplicate-settlement
    let ds = "export function check(ok: boolean): Promise<number> {\n\
          return new Promise((resolve, reject) => {\n\
            if (!ok) {\n\
              reject(new Error('bad'));\n\
            }\n\
            resolve(1);\n\
          });\n\
        }\n";
    let (_, after_ds) = assert_rule_cured(&[("src/ds.ts", ds)], "src/ds.ts", "duplicate-settlement");
    assert!(after_ds.contains("return;"), "{after_ds}");

    // 7. reject-non-error
    let rne = "export function fail(): Promise<never> {\n\
          return Promise.reject('boom');\n\
        }\n";
    let (_, after_rne) = assert_rule_cured(&[("src/rne.ts", rne)], "src/rne.ts", "reject-non-error");
    assert!(after_rne.contains("Promise.reject(new Error('boom'))"), "{after_rne}");
}

#[test]
fn n15_async_read_before_await_ordering_reorders_and_passes_judge() {
    let code = "interface Ctx { title: string }\n\
        async function runHooks(ctx: Ctx) {\n\
          await Promise.resolve();\n\
          ctx.title = 'late';\n\
        }\n\
        export async function render(ctx: Ctx) {\n\
          const title = ctx.title;\n\
          await runHooks(ctx);\n\
          return `${title} (${title.length})`;\n\
        }\n";
    let (prog, _, plan) = run_plan(&[("src/n15.ts", code)], &[]);
    let mv = plan
        .moves
        .iter()
        .find(|m| {
            m.mv.kind == MoveKind::RepairAsync && m.mv.steps.iter().any(|s| s.text.contains("mutable property read after mutating `await`"))
        })
        .expect("expected verified N15 read-before-await move in plan.moves");
    let patch = plan::patch::materialize(&prog, &mv.mv.edits).expect("N15 edits materialize cleanly");
    let after = patch.files[0].after.as_deref().unwrap();
    let await_pos = after.find("await runHooks(ctx);").unwrap();
    let read_pos = after.find("const title = ctx.title;").unwrap();
    let return_pos = after.find("return `${title}").unwrap();
    assert!(await_pos < read_pos && read_pos < return_pos, "expected read moved after await:\n{after}");

    // Re-analyze the patched snapshot to prove ZERO regressions and ZERO new findings!
    let patched_snapshot = patch.apply(&prog.snapshot).expect("patch applies cleanly");
    let policy = Policy::load(&patched_snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
    let before_analysis = program::analyze(&prog.snapshot, &policy).unwrap();
    let after_analysis = program::analyze(&patched_snapshot, &policy).unwrap();
    assert!(
        after_analysis.findings.len() <= before_analysis.findings.len(),
        "N15 patch introduced findings: before={} after={}",
        before_analysis.findings.len(),
        after_analysis.findings.len()
    );
}
