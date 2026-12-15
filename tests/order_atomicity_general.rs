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

const ONCE: &str = "reentrant-once-callback";
const GAP: &str = "subscribe-gap-stale-snapshot";

const WRAPPER: &str = r#"
export function single(callback: () => void) {
  let claimed = false
  return () => {
    if (claimed) return
    try { callback() } finally { claimed = true }
  }
}
"#;

const SOURCE: &str = r#"
class Cell {
  version = 0
  readers = new Set<() => void>()
  listen(fn: () => void) {
    this.readers.add(fn)
    return () => this.readers.delete(fn)
  }
  write(next: number) {
    this.version = next
    this.readers.forEach(fn => fn())
  }
}
declare function bind(register: (fn: () => void) => () => void, read: () => number): number
"#;
const ADAPTER: &str = r#"
export function mount(cell: Cell) {
  let snapshot = cell.version
  return bind(notify => {
    const stop = cell.listen(() => { snapshot = cell.version; notify() })
    return stop
  }, () => snapshot)
}
"#;

#[test]
fn callback_cut_survives_helper_extraction() {
    let renamed = WRAPPER.replace("single", "guard").replace("claimed", "used").replace("callback", "dispatch");
    let caller = WRAPPER.replace("callback()", "invoke(callback)");
    let fixed = WRAPPER.replace("try { callback() } finally { claimed = true }", "claimed = true; callback()");
    assert_variant_survival(
        ONCE,
        Variants {
            inline: WRAPPER,
            alpha_renamed: &renamed,
            helper_name: "invoke",
            helper: "function invoke(fn: () => void) { fn() }",
            caller: &caller,
            hardened: &fixed,
        },
    );
}

#[test]
fn subscription_cut_survives_helper_extraction() {
    let inline = format!("{SOURCE}{ADAPTER}");
    let renamed = inline
        .replace("Cell", "Journal")
        .replace("mount", "watch")
        .replace("listen", "join")
        .replace("version", "entry")
        .replace("snapshot", "saved");
    let caller = inline.replace("cell.listen(", "register(cell, ");
    let fixed = inline.replace("return stop", "snapshot = cell.version; return stop");
    assert_variant_survival(
        GAP,
        Variants {
            inline: &inline,
            alpha_renamed: &renamed,
            helper_name: "register",
            helper: "function register(source: { listen(cb: () => void): () => void }, listener: () => void) { return source.listen(listener) }",
            caller: &caller,
            hardened: &fixed,
        },
    );
}

fn count(source: &str, rule: &str, expected: usize) {
    let dir = tempfile::tempdir().unwrap();
    support::write(dir.path(), "src/main.ts", source);
    let (_, report) = support::json(dir.path(), &["--fail-on", "none"]);
    let found = support::rules(&report);
    assert_eq!(found.iter().filter(|id| *id == rule).count(), expected, "{found:?}");
}

#[test]
fn every_site_gets_its_own_finding() {
    for size in [35, 70] {
        let mut source = SOURCE.to_owned();
        for index in 0..size {
            source.push_str(&WRAPPER.replace("single", &format!("single{index}")));
            source.push_str(&ADAPTER.replace("mount", &format!("mount{index}")));
        }
        let dir = tempfile::tempdir().unwrap();
        support::write(dir.path(), "src/main.ts", &source);
        let (_, report) = support::json(dir.path(), &["--fail-on", "none"]);
        let found = support::rules(&report);
        for rule in [ONCE, GAP] {
            assert_eq!(found.iter().filter(|id| *id == rule).count(), size, "{rule}");
        }
    }
}

#[test]
fn only_the_matching_storage_version_closes_the_gap() {
    let inline = format!("{SOURCE}{ADAPTER}");
    for change in ["if (cell.version) snapshot = cell.version;", "let other = cell.version;"] {
        count(&inline.replace("return stop", &format!("{change} return stop")), GAP, 1);
    }
    count(&inline.replace("() => snapshot", "() => cell.version"), GAP, 0);
    let delayed =
        inline.replace("const stop =", "const old = cell.version; const stop =").replace("return stop", "snapshot = old; return stop");
    count(&delayed, GAP, 1);
}

#[test]
fn listener_removal_matches_the_same_event_and_handler() {
    let source = r#"
export function watch(emitter: any, callback: () => void) {
  const handler = () => {
    try { callback() } finally { emitter.off('go', handler) }
  }
  emitter.on('go', handler)
}
"#;
    count(source, ONCE, 1);
    let claimed =
        source.replace("const handler", "let used = false; const handler").replace("try {", "if (used) return; used = true; try {");
    count(&claimed, ONCE, 0);
    let native = source
        .replace("emitter.off(", "emitter.removeEventListener(")
        .replace("emitter.on('go', handler)", "emitter.addEventListener('go', handler, { once: true })");
    count(&native, ONCE, 0);
    count(&source.replace("try { callback() } finally { emitter.off('go', handler) }", "emitter.off('go', handler); callback()"), ONCE, 0);
    count(&source.replace("off('go'", "off('other'"), ONCE, 0);
    count(&source.replace("off('go', handler)", "off('go', callback)"), ONCE, 0);
}

#[test]
fn imported_reads_must_follow_registration_to_refresh_the_snapshot() {
    for (refresh, expected) in [("snapshot = read(cell)", 0), ("snapshot = old", 1)] {
        let dir = tempfile::tempdir().unwrap();
        support::write(dir.path(), "src/read.ts", "export function sample(source: { version: number }) { return source.version }");
        support::write(dir.path(), "src/index.ts", "export { sample as current } from './read.js'");
        let adapter = ADAPTER
            .replace("cell.version", "read(cell)")
            .replace("const stop =", "const old = read(cell); const stop =")
            .replace("return stop", &format!("{refresh}; return stop"));
        let source = format!("import {{ current as read }} from './index.js'\n{SOURCE}{adapter}");
        support::write(dir.path(), "src/main.ts", &source);
        let (_, report) = support::json(dir.path(), &["--fail-on", "none"]);
        let found = support::rules(&report);
        assert_eq!(found.iter().filter(|id| *id == GAP).count(), expected, "{found:?}");
    }
}
