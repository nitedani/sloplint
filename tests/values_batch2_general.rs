//! Value contracts survive changes to local bindings and module boundaries.
#[path = "support/mod.rs"]
mod cli;
#[path = "support/variant.rs"]
mod variant;

use variant::{Variants, assert_variant_survival};

mod support {
    pub use super::cli::{rules, write};
    use serde_json::Value;
    use std::{path::Path, process::Command};

    pub fn json(dir: &Path, args: &[&str]) -> (i32, Value) {
        let scan = |workers: &str| {
            let out = Command::new(env!("CARGO_BIN_EXE_slopzero"))
                .env("RAYON_NUM_THREADS", workers)
                .current_dir(dir)
                .args(args)
                .args(["--format", "json"])
                .output()
                .unwrap();
            assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
            serde_json::from_slice::<Value>(&out.stdout).unwrap()
        };
        let report = scan("1");
        assert_eq!(report["findings"], scan("4")["findings"]);
        (0, report)
    }
}

const ELAPSED: &str = "dst-elapsed-time-drift";
const INVALIDATION: &str = "array-length-string-invalidation";
const SLOT: &str = "thenable-slot-release";

const SHIFT: &str = r#"export function advance(start: number, n: number) {
    const d = new Date(start)
    return d.setHours(d.getHours() + n)
}"#;

#[test]
fn civil_clock_delta() {
    assert_variant_survival(
        ELAPSED,
        Variants {
            inline: SHIFT,
            alpha_renamed: &SHIFT.replace("advance", "shift").replace("const d ", "const clock ").replace("d.", "clock."),
            helper_name: "offset",
            helper: "function offset(clock: Date, delta: number) { return clock.getHours() + delta }",
            caller: &SHIFT.replace("d.getHours() + n", "offset(d, n)"),
            hardened: &SHIFT.replace("Hours", "UTCHours"),
        },
    );
}

const TRAP: &str = r#"export function observe(source: unknown[], update: () => void, listeners: Map<PropertyKey, () => void>) {
    return new Proxy(source, {
        get(obj, prop, recv): unknown {
            listeners.set(prop, update)
            return Reflect.get(obj, prop, recv)
        },
        set(obj, prop, next, recv) {
            const ok = Reflect.set(obj, prop, next, recv)
            if (prop === 'length' && Array.isArray(obj)) {
                listeners.forEach((notify, index) => {
                    if (index >= next) notify()
                })
            }
            return ok
        }
    })
}"#;

#[test]
fn reactive_truncation() {
    assert_variant_survival(
        INVALIDATION,
        Variants {
            inline: TRAP,
            alpha_renamed: &TRAP.replace("next", "value").replace("index", "key").replace("listeners", "effects"),
            helper_name: "removed",
            helper: "function removed(k: string, limit: string) { return k >= limit }",
            caller: &TRAP.replace("index >= next", "removed(index, next)"),
            hardened: &TRAP.replace("index >=", "Number(index) >="),
        },
    );
}

const LIMITER: &str = r#"export class Gate {
    active = 0
    run(work: () => unknown) {
        if (this.active >= 2) throw new Error('busy')
        this.active++
        const result = work()
        if (result instanceof Promise) {
            return result.finally(() => { this.active-- })
        }
        this.active--
        return result
    }
}"#;

#[test]
fn native_only_retention() {
    assert_variant_survival(
        SLOT,
        Variants {
            inline: LIMITER,
            alpha_renamed: &LIMITER.replace("active", "pending").replace("result", "item").replace("Gate", "Pool"),
            helper_name: "native",
            helper: "function native(v: unknown) { return v instanceof Promise }",
            caller: &LIMITER.replace("result instanceof Promise", "native(result)"),
            hardened: r#"export class Gate {
                active = 0
                run(work: () => unknown) {
                    if (this.active >= 2) throw new Error('busy')
                    this.active++
                    return Promise.resolve(work()).finally(() => { this.active-- })
                }
            }"#,
        },
    );
}

fn scan(source: &str) -> Vec<String> {
    let dir = tempfile::tempdir().unwrap();
    support::write(dir.path(), "values.ts", source);
    support::rules(&support::json(dir.path(), &["--fail-on", "none"]).1)
}

#[test]
fn structural_fallback_retains_non_native_thenables() {
    let source = LIMITER
        .replace("() => unknown", "() => PromiseLike<number> | null")
        .replace("result instanceof Promise", "result instanceof Promise || typeof result?.then === 'function'")
        .replace("result.finally(() => { this.active-- })", "result.then(() => { this.active-- }, () => { this.active-- })");
    assert!(!scan(&source).iter().any(|id| id == SLOT));
    assert!(scan(&source.replace(" || ", " && ")).iter().any(|id| id == SLOT));
}

#[test]
fn repeated_contracts_keep_all_sites() {
    let dir = tempfile::tempdir().unwrap();
    for i in 0..67 {
        support::write(dir.path(), &format!("part{i}.ts"), &format!("{SHIFT}\n{TRAP}\n{LIMITER}"));
    }
    let rules = support::rules(&support::json(dir.path(), &["--fail-on", "none"]).1);
    for id in [ELAPSED, INVALIDATION, SLOT] {
        assert_eq!(rules.iter().filter(|rule| *rule == id).count(), 67, "{id}");
    }
}

#[test]
fn shadowed_intrinsics_and_unrelated_state_are_silent() {
    for source in [
        SHIFT.replace("start: number", "Date: DateConstructor, start: number"),
        TRAP.replace("source: unknown[]", "Reflect: typeof globalThis.Reflect, source: unknown[]"),
        TRAP.replace("source: unknown[]", "Array: ArrayConstructor, source: unknown[]"),
        format!("import {{ check }} from 'external'\n{}", TRAP.replace("Array.isArray", "check")),
        LIMITER.replace("run(work:", "run(Promise: PromiseConstructor, work:"),
        LIMITER.replace("this.active--", "this.completed--").replace("active = 0", "active = 0; completed = 0"),
        TRAP.replace("index >= next", "index >= obj.length"),
    ] {
        let rules = scan(&source);
        assert!(!rules.iter().any(|id| [ELAPSED, INVALIDATION, SLOT].contains(&id.as_str())), "{rules:?}");
    }
}

#[test]
fn local_clock_setters_and_epoch_controls() {
    for suffix in ["Minutes", "Date"] {
        let source = SHIFT.replace("Hours", suffix);
        assert!(scan(&source).iter().any(|id| id == ELAPSED));
        let utc = SHIFT.replace("Hours", &format!("UTC{suffix}"));
        assert!(!scan(&utc).iter().any(|id| id == ELAPSED));
    }
}

#[test]
fn release_in_an_imported_helper() {
    let dir = tempfile::tempdir().unwrap();
    support::write(dir.path(), "release.ts", "export function free(pool: {active: number}) { pool.active-- }");
    support::write(dir.path(), "index.ts", "export { free as release } from './release.js'");
    support::write(
        dir.path(),
        "run.ts",
        &format!("import {{ release as done }} from './index.js'\n{}", LIMITER.replace("this.active--", "done(this)")),
    );
    let rules = support::rules(&support::json(dir.path(), &["--fail-on", "none"]).1);
    assert_eq!(rules.iter().filter(|id| *id == SLOT).count(), 1);
}
