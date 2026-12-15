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

const CAPTURE: &str = "captured-generated-constant";
const SETTER: &str = "namespace-default-substitution";
const HISTOGRAM: &str = "histogram-bucket-conservation";

const REWRITE: &str = r#"export function rewrite(buffer: { overwrite(a: number, b: number, text: string): void }, start: number, end: number, value: unknown) {
    buffer.overwrite(start, end, value === undefined ? 'undefined' : String(value))
}"#;

#[test]
fn generated_constant_flows_into_a_range_edit() {
    assert_variant_survival(
        CAPTURE,
        Variants {
            inline: REWRITE,
            alpha_renamed: &REWRITE.replace("rewrite", "patch").replace("buffer", "target").replace("value", "item"),
            helper_name: "render",
            helper: "function render(input: unknown) { return input === undefined ? 'undefined' : String(input) }",
            caller: &REWRITE.replace("value === undefined ? 'undefined' : String(value)", "render(value)"),
            hardened: &REWRITE
                .replace("'undefined' : String(value)", "'void 0' : Number.isNaN(value) ? '0/0' : Number(value) > 0 ? '1/0' : '-1/0'"),
        },
    );
}

const REGISTER: &str = r#"export function bundle(target: string) {
    return `System.register([], function() {
        var ${target} = {};
        return { setters: [function(ns) { ${target}.default = ns.default || ns; }], execute: function() {} };
    });`
}"#;

#[test]
fn generated_setter_flows_into_the_registered_module() {
    assert_variant_survival(
        SETTER,
        Variants {
            inline: REGISTER,
            alpha_renamed: &REGISTER.replace("bundle", "build").replace("target", "binding").replace("ns", "dep"),
            helper_name: "assign",
            helper: "function assign(slot: string) { return `${slot}.default = ns.default || ns;` }",
            caller: &REGISTER.replace("${target}.default = ns.default || ns;", "${assign(target)}"),
            hardened: &REGISTER.replace("ns.default || ns", "'default' in ns ? ns.default : ns"),
        },
    );
}

const DISTRIBUTION: &str = r#"export function distribution(cuts: number[]) {
    const slots = new Array<number>(cuts.length + 1).fill(0)
    let total = 0
    return {
        add(x: number) {
            let i = 0
            while (i < cuts.length && x > cuts[i]) i++
            slots[i]++
            total++
        },
        read() {
            const pairs: [number, number][] = []
            let sum = 0
            for (let i = 0; i < cuts.length; i++) {
                sum += slots[i]
                pairs.push([cuts[i], sum])
            }
            return { pairs, total }
        }
    }
}

export function encode(snapshot: {pairs: [number, number][], total: number}) {
    const limits: number[] = [], counts: number[] = []
    let previous = 0
    for (const [cut, count] of snapshot.pairs) {
        if (!Number.isFinite(cut)) continue
        limits.push(cut)
        counts.push(count - previous)
        previous = count
    }
    counts.push(snapshot.total)
    return { limits, counts, total: snapshot.total }
}"#;

#[test]
fn overflow_must_exclude_the_last_cumulative_count() {
    assert_variant_survival(
        HISTOGRAM,
        Variants {
            inline: DISTRIBUTION,
            alpha_renamed: &DISTRIBUTION
                .replace("pairs", "rows")
                .replace("slots", "bins")
                .replace("total", "observations")
                .replace("encode", "write"),
            helper_name: "append",
            helper: "function append(output: number[], total: number) { output.push(total) }",
            caller: &DISTRIBUTION
                .replace("counts.push(count - previous)", "append(counts, count - previous)")
                .replace("counts.push(snapshot.total)", "append(counts, snapshot.total)"),
            hardened: &DISTRIBUTION.replace("counts.push(snapshot.total)", "counts.push(snapshot.total - previous)"),
        },
    );
}

#[test]
fn identical_contracts_keep_all_sites() {
    let dir = tempfile::tempdir().unwrap();
    for i in 0..67 {
        let source = format!("{REWRITE}\n{REGISTER}\n{DISTRIBUTION}")
            .replace("function rewrite(", &format!("function rewrite{i}("))
            .replace("function bundle(", &format!("function bundle{i}("))
            .replace("function distribution(", &format!("function distribution{i}("))
            .replace("function encode(", &format!("function encode{i}("));
        support::write(dir.path(), &format!("part{i}.ts"), &source);
    }
    let report = support::json(dir.path(), &["--fail-on", "none"]).1;
    for id in [CAPTURE, SETTER, HISTOGRAM] {
        let sites = report["findings"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|f| f["rule"] == id)
            .map(|f| f["path"].as_str().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(sites.len(), 67, "{id}");
        assert_eq!(sites.into_iter().collect::<std::collections::BTreeSet<_>>().len(), 67, "{id}");
    }
}

#[test]
fn shadowed_builtins_and_repaired_slots_are_silent() {
    let dir = tempfile::tempdir().unwrap();
    support::write(dir.path(), "formatter.ts", &REWRITE.replace("rewrite(", "rewrite(String: (v: unknown) => string, "));
    support::write(dir.path(), "metrics.ts", &DISTRIBUTION.replace("encode(", "encode(Number: {isFinite(n: number): boolean}, "));
    support::write(dir.path(), "setter.ts", &REGISTER.replace("|| ns;", "|| ns; ${target}.default = 'default' in ns ? ns.default : ns;"));
    let rules = support::rules(&support::json(dir.path(), &["--fail-on", "none"]).1);
    assert!(!rules.iter().any(|id| [CAPTURE, SETTER, HISTOGRAM].contains(&id.as_str())), "{rules:?}");
}
