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

const COMPLETION: &str = "orphaned-response-completion";
const COUNTDOWN: &str = "clamped-timer-reset-cycle";
const BODIES: &str = "unread-response-body-leak";

const SERVE: &str = r#"
export function serve(out: ServerResponse) {
    return new Promise<void>(resolve => {
        out.once('finish', resolve)
        out.end()
    })
}
"#;
const SCHEDULE: &str = r#"
export function schedule(ms: number, done: () => void) {
    const wait = Math.min(ms, 2147483647)
    setTimeout(() => {
        if (ms > wait) schedule(ms, done)
        else done()
    }, wait)
}
"#;
const READ: &str = r#"
export async function read(url: string) {
    const res = await fetch(url)
    if (!res.ok) throw new Error('status')
    return res.text()
}
"#;

#[test]
fn completion_follows_listener_registration() {
    assert_variant_survival(
        COMPLETION,
        Variants {
            inline: SERVE,
            alpha_renamed: &SERVE.replace("serve", "respond").replace("out", "channel").replace("resolve", "settle"),
            helper_name: "listen",
            helper: "function listen(s: ServerResponse, cb: () => void) { s.once('finish', cb) }",
            caller: &SERVE.replace("out.once('finish', resolve)", "listen(out, resolve)"),
            hardened: &SERVE.replace("out.end()", "out.once('close', resolve)\n        out.end()"),
        },
    );
}

#[test]
fn countdown_follows_timer_registration() {
    assert_variant_survival(
        COUNTDOWN,
        Variants {
            inline: SCHEDULE,
            alpha_renamed: &SCHEDULE.replace("schedule", "defer").replace("ms", "remaining").replace("wait", "part"),
            helper_name: "arm",
            helper: "function arm(cb: () => void, n: number) { setTimeout(cb, n) }",
            caller: &SCHEDULE.replace("setTimeout", "arm"),
            hardened: &SCHEDULE.replace("schedule(ms, done)", "schedule(ms - wait, done)"),
        },
    );
}

#[test]
fn ownership_follows_the_returned_response() {
    assert_variant_survival(
        BODIES,
        Variants {
            inline: READ,
            alpha_renamed: &READ.replace("read", "load").replace("res", "reply").replace("url", "target"),
            helper_name: "openUrl",
            helper: "async function openUrl(target: string) { return fetch(target) }",
            caller: &READ.replace("fetch(url)", "openUrl(url)"),
            hardened: &READ
                .replace("throw new Error('status')", "{ await res.body?.cancel().catch(() => undefined); throw new Error('status') }"),
        },
    );
}

#[test]
fn shadowed_platform_bindings_are_not_sources() {
    let dir = tempfile::tempdir().unwrap();
    let source = format!("declare const Promise: any, fetch: any, setTimeout: any;\n{SERVE}{READ}{SCHEDULE}");
    support::write(dir.path(), "src/shadow.ts", &source);
    let (_, report) = support::json(dir.path(), &["--fail-on", "none"]);
    for rule in [COMPLETION, COUNTDOWN, BODIES] {
        assert!(!support::rules(&report).iter().any(|id| id == rule), "{rule}");
    }
}

#[test]
fn all_sites_survive_in_one_scan() {
    let dir = tempfile::tempdir().unwrap();
    for i in 0..67 {
        support::write(dir.path(), &format!("src/site{i}.ts"), &format!("{SERVE}{READ}{SCHEDULE}"));
    }
    let (_, report) = support::json(dir.path(), &["--fail-on", "none"]);
    for rule in [COMPLETION, COUNTDOWN, BODIES] {
        let mut paths: Vec<_> =
            report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == rule).map(|f| f["path"].as_str().unwrap()).collect();
        assert_eq!(paths.len(), 67, "{rule}");
        paths.sort_unstable();
        paths.dedup();
        assert_eq!(paths.len(), 67, "{rule}");
    }
}

#[test]
fn barrel_helpers_must_invoke_the_resolver_and_consume_the_owned_response() {
    let dir = tempfile::tempdir().unwrap();
    support::write(dir.path(), "src/index.ts", "export { wire as attach, consume as finish } from './effects.js'");
    support::write(
        dir.path(),
        "src/effects.ts",
        r#"
export function wire(stream: ServerResponse, cb: () => void) { stream.once('close', cb) }
export function consume(reply: Response) { return reply.body?.cancel().catch(() => undefined) }
"#,
    );
    let source = r#"
import { attach, finish } from './index.js'
export function send(out: ServerResponse) {
    return new Promise<void>(resolve => {
        out.once('finish', resolve)
        attach(out, resolve)
        out.end()
    })
}
export async function receive(url: string, other: Response) {
    const reply = await fetch(url)
    if (!reply.ok) {
        await finish(reply)
        throw new Error('status')
    }
    return reply.text()
}
"#;
    for (input, expected) in [
        (source.to_owned(), 0),
        (source.replace("attach(out, resolve)", "attach(out, () => resolve)").replace("finish(reply)", "finish(other)"), 1),
    ] {
        support::write(dir.path(), "src/main.ts", &input);
        let (_, report) = support::json(dir.path(), &["--fail-on", "none"]);
        let findings = support::rules(&report);
        for rule in [COMPLETION, BODIES] {
            assert_eq!(findings.iter().filter(|id| *id == rule).count(), expected, "{rule}");
        }
    }
}

#[test]
fn container_returns_and_then_drains_do_not_false_positive_while_discarding_then_does() {
    let dir = tempfile::tempdir().unwrap();
    support::write(
        dir.path(),
        "src/transfer.ts",
        r#"
export async function tuplePromiseAll(url: string, other: () => Promise<number>) {
    const [response, count] = await Promise.all([fetch(url), other()])
    return [count, response]
}
export function arrayOfFetches(url: string) {
    return [fetch(url), fetch(url)]
}
export function drainedInThen(url: string) {
    return fetch(url).then((r) => r.text())
}
"#,
    );
    support::write(
        dir.path(),
        "src/discard.ts",
        r#"
export function discardedInThen(url: string) {
    return fetch(url).then(() => undefined)
}
"#,
    );
    let (_, report) = support::json(dir.path(), &["--fail-on", "none"]);
    let body_leaks: Vec<&str> =
        report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == BODIES).map(|f| f["path"].as_str().unwrap()).collect();
    assert_eq!(body_leaks, vec!["src/discard.ts"]);
}
