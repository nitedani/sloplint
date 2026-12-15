#[path = "support/mod.rs"]
mod cli;
#[path = "support/variant.rs"]
mod variant;

use variant::{Variants, assert_variant_survival};

// Run every layout in the shared variant gate with both worker counts.
mod support {
    pub use crate::cli::{rules, write};

    pub fn json(dir: &std::path::Path, args: &[&str]) -> (i32, serde_json::Value) {
        let run = |threads: &str| {
            let out = std::process::Command::new(env!("CARGO_BIN_EXE_slopzero"))
                .current_dir(dir)
                .env("RAYON_NUM_THREADS", threads)
                .args(args)
                .args(["--format", "json"])
                .output()
                .unwrap();
            assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
            (crate::cli::code(&out), serde_json::from_slice::<serde_json::Value>(&out.stdout).unwrap())
        };
        let (exit, one) = run("1");
        let (parallel_exit, four) = run("4");
        assert_eq!(exit, parallel_exit);
        assert_eq!(one["findings"], four["findings"]);
        (exit, one)
    }
}

const DEADLOCK: &str = "fragmented-permit-deadlock";
const THROTTLE: &str = "spent-throttle-handle";
const LATEST: &str = "superseded-stream-write";

const POOL: &str = r#"
export function pool(cap: number) {
    const lanes = new Map<string, { need: number, wake: () => void }>()
    let cursor = lanes.values()
    let pending = 0
    function join(key: string, count: number, done: () => void) {
        if (count > cap) return
        lanes.set(key, { need: count, wake: () => { lanes.delete(key); done() } })
    }
    function release(count: number) {
        pending += count
        while (pending > 0 && lanes.size > 0) {
            let item = cursor.next()
            if (item.done) {
                cursor = lanes.values()
                item = cursor.next()
                if (item.done) break
            }
            const job = item.value
            job.need -= 1
            pending -= 1
            if (job.need === 0) job.wake()
        }
    }
    return { join, release }
}
"#;
const RATE: &str = r#"
export function throttle(send: (item: string) => void, delay = 100) {
    let last = 0
    let timer: ReturnType<typeof setTimeout> | undefined
    return function push(item: string) {
        const now = Date.now()
        if (now - last > delay) {
            last = now
            clearTimeout(timer)
            timer = undefined
            send(item)
            return
        }
        timer ??= setTimeout(() => { push(item) }, delay)
    }
}
"#;
const STREAM: &str = r#"
export function feed() {
    let owner: symbol | null = null
    const state = { value: '' }
    async function submit(parts: AsyncIterable<string>) {
        const key = Symbol()
        owner = key
        try {
            for await (const part of parts) {
                state.value = part
            }
        } finally {
            if (owner === key) owner = null
        }
    }
    return { submit, state }
}
"#;

#[test]
fn allocator_tracks_the_grant_to_the_selected_waiter() {
    assert_variant_survival(
        DEADLOCK,
        Variants {
            inline: POOL,
            alpha_renamed: &POOL
                .replace("pool", "quota")
                .replace("job", "ticket")
                .replace("pending", "credit")
                .replace("need", "units")
                .replace("wake", "resume"),
            helper_name: "grant",
            helper: "function grant(entry: { need: number }) { entry.need -= 1 }",
            caller: &POOL.replace("job.need -= 1", "grant(job)"),
            hardened: &POOL
                .replace("let cursor = lanes.values()", "")
                .replace("let item = cursor.next()", "let cursor = lanes.values(); let item = cursor.next()"),
        },
    );
}

#[test]
fn throttle_tracks_the_returned_timer_handle() {
    assert_variant_survival(
        THROTTLE,
        Variants {
            inline: RATE,
            alpha_renamed: &RATE
                .replace("throttle", "limit")
                .replace("push", "enqueue")
                .replace("timer", "slot")
                .replace("last", "previous"),
            helper_name: "schedule",
            helper: "function schedule(cb: () => void, ms: number) { return setTimeout(cb, ms) }",
            caller: &RATE.replace("setTimeout(()", "schedule(()"),
            hardened: &RATE.replace("() => { push(item) }", "() => { timer = undefined; push(item) }"),
        },
    );
}

#[test]
fn ownership_tracks_the_destination_of_the_write() {
    assert_variant_survival(
        LATEST,
        Variants {
            inline: STREAM,
            alpha_renamed: &STREAM.replace("feed", "store").replace("owner", "active").replace("state", "target").replace("submit", "load"),
            helper_name: "publish",
            helper: "function publish(out: { value: string }, data: string) { out.value = data }",
            caller: &STREAM.replace("state.value = part", "publish(state, part)"),
            hardened: &STREAM.replace("state.value = part", "if (owner === key) state.value = part"),
        },
    );
}

#[test]
fn equivalent_contracts_keep_all_their_sites() {
    let dir = tempfile::tempdir().unwrap();
    for i in 0..67 {
        support::write(dir.path(), &format!("src/site{i}.ts"), &format!("{POOL}{RATE}{STREAM}"));
    }
    let (_, report) = support::json(dir.path(), &["--fail-on", "none"]);
    for rule in [DEADLOCK, THROTTLE, LATEST] {
        let paths: Vec<_> =
            report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == rule).map(|f| f["path"].as_str().unwrap()).collect();
        assert_eq!(paths.len(), 67, "{rule}");
        assert_eq!(paths.into_iter().collect::<std::collections::BTreeSet<_>>().len(), 67, "{rule}");
    }
}

#[test]
fn shadowed_platform_bindings_are_not_proof_sources() {
    let dir = tempfile::tempdir().unwrap();
    let source = format!("declare const Map: any, Date: any, Symbol: any;\n{POOL}{RATE}{STREAM}");
    support::write(dir.path(), "src/shadow.ts", &source);
    let (_, report) = support::json(dir.path(), &["--fail-on", "none"]);
    for rule in [DEADLOCK, THROTTLE, LATEST] {
        assert!(!support::rules(&report).iter().any(|id| id == rule), "{rule}");
    }
}

#[test]
fn barrel_helpers_preserve_the_pool_clock_and_request_identity() {
    let dir = tempfile::tempdir().unwrap();
    support::write(dir.path(), "src/index.ts", "export { run as drain, expired as ready, save as put } from './operations.js'");
    let helpers = r#"
interface Job { need: number, wake: () => void }
interface State { lanes: Map<string, Job>, cursor: IterableIterator<Job>, pending: number }
export function run(state: State, count: number) {
    state.pending += count
    while (state.pending > 0 && state.lanes.size > 0) {
        let item = state.cursor.next()
        if (item.done) {
            state.cursor = state.lanes.values()
            item = state.cursor.next()
            if (item.done) break
        }
        const job = item.value
        job.need -= 1
        state.pending -= 1
        if (job.need === 0) job.wake()
    }
}
export function expired(now: number, prev: number, ms: number) { return now - prev > ms }
export function save(dest: { value: string }, data: string, active: symbol | null, token: symbol) {
    if (active !== null) dest.value = data
}
"#;
    let caller = r#"
import { drain, ready, put } from './index.js'
export function pool() {
    const lanes = new Map<string, {need: number, wake: () => void}>()
    const state = { lanes, pending: 0, cursor: lanes.values() }
    function join(key: string, count: number, done: () => void) {
        lanes.set(key, { need: count, wake: () => { lanes.delete(key); done() } })
    }
    function release(count: number) { drain(state, count) }
    return { join, release }
}
"#;
    let rate = RATE.replace("now - last > delay", "ready(now, last, delay)");
    let stream = STREAM.replace("state.value = part", "put(state, part, owner, key)");
    support::write(dir.path(), "src/main.ts", &format!("{caller}{rate}{stream}"));
    let fixed = helpers
        .replace("let item = state.cursor.next()", "let item = state.lanes.values().next()")
        .replace("prev > ms", "prev >= ms")
        .replace("active !== null", "active === token");
    for (source, expected) in [(helpers, 1), (&fixed, 0)] {
        support::write(dir.path(), "src/operations.ts", source);
        let (_, report) = support::json(dir.path(), &["--fail-on", "none"]);
        let rules = support::rules(&report);
        for rule in [DEADLOCK, THROTTLE, LATEST] {
            assert_eq!(rules.iter().filter(|id| *id == rule).count(), expected, "{rule}: {rules:?}");
        }
    }
}

#[test]
fn the_waiter_must_be_enqueued_on_the_partitions_being_drained() {
    let dir = tempfile::tempdir().unwrap();
    let source = POOL.replace("lanes.set(key", "const other = new Map(); other.set(key");
    support::write(dir.path(), "src/unrelated.ts", &source);
    let (_, report) = support::json(dir.path(), &["--fail-on", "none"]);
    assert!(!support::rules(&report).iter().any(|id| id == DEADLOCK));
}
