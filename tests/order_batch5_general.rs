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

const LEASE: &str = "lease-deadline-gap";
const SCOPE: &str = "concurrent-scope-ownership-leak";
const RETRY: &str = "exhausted-retry-input";

const HEARTBEAT: &str = r#"
export async function renew() {
    try { await fetch('/session') }
    finally { setTimeout(renew, 20000) }
}
export class Registry {
    private alarm?: ReturnType<typeof setTimeout>
    private readonly sessions = new Set<string>()
    apply(id: string) {
        this.sessions.add(id)
        clearTimeout(this.alarm)
        this.alarm = setTimeout(() => this.sessions.clear(), 60000)
    }
}
"#;

const OWNERS: &str = r#"
export function context() {
    let current: Frame | undefined
    class Frame {
        previous?: Frame
        hooks: (() => void)[] = []
        enter() {
            this.previous = current
            current = this
        }
        leave() {
            current = this.previous
            this.previous = undefined
        }
    }
    function attach(callback: () => void) {
        if (current) current.hooks.push(callback)
    }
    return { Frame, attach }
}
"#;

const TRANSACTION: &str = r#"
function transact(run: () => number[], commit: () => boolean) {
    const journal = new Map()
    while (true) {
        const batch = run()
        if (commit()) return batch
        journal.clear()
    }
}
export function submit(input: Iterable<number>, commit: () => boolean) {
    return transact(() => Array.from(input), commit)
}
"#;

#[test]
fn renewal_follows_the_timer_callback_and_duration() {
    assert_variant_survival(
        LEASE,
        Variants {
            inline: HEARTBEAT,
            alpha_renamed: &HEARTBEAT
                .replace("renew", "pulse")
                .replace("apply", "accept")
                .replace("sessions", "owners")
                .replace("alarm", "handle"),
            helper_name: "schedule",
            helper: "function schedule(cb: () => void, seconds: number) { return setTimeout(cb, seconds * 1000) }",
            caller: &HEARTBEAT
                .replace("setTimeout(renew, 20000)", "schedule(renew, 20)")
                .replace("setTimeout(() => this.sessions.clear(), 60000)", "schedule(() => this.sessions.clear(), 60)"),
            hardened: &HEARTBEAT
                .replace("await fetch('/session')", "await (await fetch('/session', { signal: AbortSignal.timeout(4000) })).text()")
                .replace("setTimeout(renew, 20000)", "setTimeout(() => { void renew() }, 5000)"),
        },
    );
}

#[test]
fn restoration_uses_the_predecessor_of_the_exiting_owner() {
    let splice = r#"if (current === this) current = this.previous
            else {
                let node = current
                while (node) {
                    if (node.previous === this) {
                        node.previous = this.previous
                        break
                    }
                    node = node.previous
                }
            }"#;
    assert_variant_survival(
        SCOPE,
        Variants {
            inline: OWNERS,
            alpha_renamed: &OWNERS
                .replace("current", "active")
                .replace("Frame", "Context")
                .replace("previous", "prior")
                .replace("enter", "open")
                .replace("leave", "close")
                .replace("hooks", "tasks"),
            helper_name: "restore",
            helper: "function restore<T>(node: { previous?: T }) { const saved = node.previous; node.previous = undefined; return saved }",
            caller: &OWNERS.replace("current = this.previous\n            this.previous = undefined", "current = restore(this)"),
            hardened: &OWNERS.replace("current = this.previous", splice),
        },
    );
}

#[test]
fn retry_follows_the_consumed_input_through_the_callback() {
    assert_variant_survival(
        RETRY,
        Variants {
            inline: TRANSACTION,
            alpha_renamed: &TRANSACTION
                .replace("transact", "attempt")
                .replace("submit", "collect")
                .replace("input", "source")
                .replace("journal", "writes")
                .replace("commit", "accept"),
            helper_name: "collect",
            helper: "function collect(seq: Iterable<number>) { return Array.from(seq) }",
            caller: &TRANSACTION.replace("Array.from(input)", "collect(input)"),
            hardened: &TRANSACTION
                .replace("return transact(() => Array.from(input)", "const copy = Array.from(input); return transact(() => copy"),
        },
    );
}

#[test]
fn equal_contracts_keep_all_distinct_sites() {
    let dir = tempfile::tempdir().unwrap();
    for i in 0..67 {
        let source = format!("{HEARTBEAT}{OWNERS}{TRANSACTION}")
            .replace("renew", &format!("pulse{i}"))
            .replace("sessions", &format!("owners{i}"))
            .replace("Frame", &format!("Context{i}"))
            .replace("submit", &format!("collect{i}"));
        support::write(dir.path(), &format!("src/site{i}.ts"), &source);
    }
    let (_, report) = support::json(dir.path(), &["--fail-on", "none"]);
    for rule in [LEASE, SCOPE, RETRY] {
        let paths: Vec<_> =
            report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == rule).map(|f| f["path"].as_str().unwrap()).collect();
        assert_eq!(paths.len(), 67, "{rule}");
        assert_eq!(paths.into_iter().collect::<std::collections::BTreeSet<_>>().len(), 67, "{rule}");
    }
}

#[test]
fn shared_retry_loop_keeps_callers_separate_and_excludes_later_traversals() {
    let dir = tempfile::tempdir().unwrap();
    let (runtime, submit) = TRANSACTION.split_once("export function submit").unwrap();
    support::write(dir.path(), "src/runtime.ts", &format!("{runtime}\nexport {{ transact }}"));
    support::write(dir.path(), "src/barrel.ts", "export { transact as run } from './runtime.js'");
    let source = format!(
        r#"
import {{ run as transact }} from './barrel.js'
export function first{submit}
export function second{submit}
export function after(input: Iterable<number>, commit: () => boolean) {{
    transact(() => [1], commit)
    return Array.from(input)
}}
"#
    );
    support::write(dir.path(), "src/main.ts", &source);
    let (_, report) = support::json(dir.path(), &["--fail-on", "none"]);
    let lines: Vec<_> =
        report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == RETRY).map(|f| f["span"]["line"].as_u64().unwrap()).collect();
    assert_eq!(lines, [3, 7]);
}

#[test]
fn imported_clock_and_timer_agree_on_units_through_a_barrel() {
    let dir = tempfile::tempdir().unwrap();
    support::write(
        dir.path(),
        "src/primitives.ts",
        r#"
export function clock() { return Date.now() }
export function post(path: string) { return fetch(path) }
export const seconds = 20
export function arm(cb: () => void, period: number) { return setTimeout(cb, period * 1000) }
"#,
    );
    support::write(
        dir.path(),
        "src/index.ts",
        "export { clock as now, arm as schedule, post as send, seconds as rate } from './primitives.js'",
    );
    support::write(
        dir.path(),
        "src/main.ts",
        r#"
import { now, schedule, send, rate } from './index.js'
export async function renew() {
    try { await send('/session') }
    finally { schedule(renew, rate) }
}
export class Registry {
    private until = 0
    apply() { this.until = now() + 60000 }
    expired() { return now() >= this.until }
}
"#,
    );
    let (_, report) = support::json(dir.path(), &["--fail-on", "none"]);
    let lease = report["findings"].as_array().unwrap().iter().find(|f| f["rule"] == LEASE).unwrap();
    assert!(lease["message"].as_str().unwrap().contains("20000"));
}
