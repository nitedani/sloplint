#[path = "support/mod.rs"]
mod cli;
#[path = "support/variant.rs"]
mod variant;

use variant::{Variants, assert_variant_survival};

const RULE: &str = "async-generator-cancel-deadlock";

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

fn check(files: &[(&str, &str)], expected: usize) {
    let dir = tempfile::tempdir().unwrap();
    for (path, code) in files {
        support::write(dir.path(), path, code);
    }
    let (exit, report) = support::json(dir.path(), &["--fail-on", "none"]);
    assert_eq!(exit, 0);
    assert_eq!(support::rules(&report).iter().filter(|id| *id == RULE).count(), expected, "{:?}", support::rules(&report));
}

const INLINE: &str = r#"
export async function* stream(signal: AbortSignal) {
  const state: { closed: boolean, waiter?: () => void } = { closed: false }
  signal.addEventListener('abort', () => { state.closed = true }, { once: true })
  while (!state.closed) {
    await new Promise<void>(resolve => { state.waiter = resolve })
    if (!state.closed) yield 1
  }
}
"#;

#[test]
fn suspension_survives_renaming_and_waiter_extraction() {
    let alpha_renamed = r#"
export async function* a(s: AbortSignal) {
  const b: { n: boolean, c?: () => void } = { n: false }
  s.addEventListener('abort', () => { b.n = true }, { once: true })
  while (!b.n) {
    await new Promise<void>(r => { b.c = r })
    if (!b.n) yield 1
  }
}
"#;
    let helper = "function park(x: { waiter?: () => void }) {
  return new Promise<void>(r => { x.waiter = r })
}";
    let caller = INLINE.replace("new Promise<void>(resolve => { state.waiter = resolve })", "park(state)");
    let hardened = INLINE.replace("state.closed = true", "state.closed = true; state.waiter?.()");
    assert_variant_survival(
        RULE,
        Variants { inline: INLINE, alpha_renamed, helper_name: "park", helper, caller: &caller, hardened: &hardened },
    );
}

#[test]
fn imported_terminal_must_wake_the_same_slot() {
    let producer = format!("import {{ step as end }} from './index.js'\n{}", INLINE.replace("state.closed = true", "end(state)"));
    let barrel = "export { finish as step } from './action.js'";
    for (effect, expected) in [("x.other?.()", 1), ("x.waiter?.()", 0)] {
        let helper = format!("export function finish(x: any) {{ x.closed = true; {effect} }}");
        check(&[("src/main.ts", &producer), ("src/index.ts", barrel), ("src/action.ts", &helper)], expected);
    }
}

#[test]
fn manual_iterator_return_must_drain_the_resolver_queue() {
    let source = r#"
export function sequence() {
  const q: (() => void)[] = []
  let b = false
  return { [Symbol.asyncIterator]() {
    return {
      async next() {
        if (!b) await new Promise<void>(r => { q.push(r) })
        return { done: b, value: 1 }
      },
      async return() { b = true; return { done: true, value: 0 } }
    }
  } }
}
"#;
    check(&[("src/main.ts", source)], 1);
    let fixed = source.replace("b = true;", "b = true; for (const r of q.splice(0)) r();");
    check(&[("src/main.ts", &fixed)], 0);
}

#[test]
fn deferred_pairs_and_opaque_sources_do_not_share_wakes() {
    let source = r#"
export async function* events(s: AbortSignal) {
  let b = false
  const { promise: p, resolve: r } = Promise.withResolvers<void>()
  s.addEventListener('abort', () => { b = true }, { once: true })
  if (!b) await p
  yield 1
}
"#;
    check(&[("src/events.ts", source)], 1);
    for safe in [
        source.replace("b = true", "b = true; r()"),
        source.replace("await p", "await fetch('/')"),
        INLINE.replace("stream(signal:", "stream(Promise: any, signal:"),
        INLINE.replace("state.closed = true", "console.log('offline')"),
        INLINE.replace("state.waiter = resolve", "state.waiter = resolve; resolve()"),
    ] {
        check(&[("src/events.ts", &safe)], 0);
    }
}

#[test]
fn the_last_reference_can_end_the_loop_but_finally_cannot_wake_it() {
    let source = r#"
export async function* a(s: AbortSignal) {
  let n = 0
  let b = false
  let c: (() => void) | undefined
  function take() {
    ++n
    return () => {
      if (--n === 0) { b = true }
    }
  }
  s.addEventListener('abort', take(), { once: true })
  try {
    while (!b) {
      await new Promise<void>(r => { c = r })
      yield 1
    }
  } finally { c?.() }
}
"#;
    check(&[("src/a.ts", source)], 1);
    check(&[("src/a.ts", &source.replace("b = true", "b = true; c?.()"))], 0);
    check(&[("src/a.ts", &source.replace("let n = 0", "let n = 1"))], 0);
}

#[test]
fn all_independent_wait_sites_are_reported() {
    let source: String = (0..35).map(|i| INLINE.replace("stream(", &format!("events{i}("))).collect();
    check(&[("src/events.ts", &source)], 35);
}

#[test]
fn queued_return_cannot_enable_a_later_wake() {
    let source = r#"
export async function a(x: AsyncGenerator<string>, s: AbortSignal, f: () => void) {
  const d = Promise.withResolvers<void>()
  s.addEventListener('abort', async () => { await x.return(undefined); d.resolve() }, { once: true })
  try {
    while (true) {
      const r = await Promise.race([x.next(), d.promise])
      if (!r || r.done) break
    }
  } finally { f() }
}
"#;
    check(&[("src/a.ts", source)], 1);
    check(&[("src/a.ts", &source.replace("await x.return(undefined); d.resolve()", "d.resolve(); await x.return(undefined)"))], 0);
}
