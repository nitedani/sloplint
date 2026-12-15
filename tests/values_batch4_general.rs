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

const CLOCK: &str = "logical-clock-id-reuse";
const PARITY: &str = "fastpath-transcript-divergence";
const EXPORT: &str = "shadowed-conditional-export";
const EDIT: &str = "destructuring-elision-slot-shift";

const ISSUER: &str = r#"export function issuer() {
    let count = 0, last = Date.now()
    return function issue() {
        const now = Date.now()
        if (now > last) { last = now; count = 0 }
        else if (count > 16) { last++; count = 0 }
        return (BigInt(last) << 4n) | BigInt(count++ % 16)
    }
}"#;

#[test]
fn late_carry_through_a_predicate() {
    assert_variant_survival(
        CLOCK,
        Variants {
            inline: ISSUER,
            alpha_renamed: &ISSUER.replace("count", "serial").replace("last", "stamp").replace("issue", "mint"),
            helper_name: "full",
            helper: "function full(value: number) { return value > 16 }",
            caller: &ISSUER.replace("count > 16", "full(count)"),
            hardened: &ISSUER.replace("count > 16", "count >= 16"),
        },
    );
}

const RUNNER: &str = r#"import { execFile } from 'node:child_process'
declare function load(): ((args: string[], io: {stderr(line: string): void}) => Promise<number>) | undefined
function child(cmd: string, args: string[]): Promise<string> {
    return new Promise(resolve => {
        execFile(cmd, args, (error, out, err) => {
            if (!error) { resolve(out); return }
            resolve(err.trim().split('\n')[0])
        })
    })
}
export async function invoke(cmd: string, args: string[]) {
    const run = load()
    if (!run) return child(cmd, args)
    let buffer = ''
    const code = await run(args, {stderr: line => { buffer += line + '\n' }})
    if (code !== 0) return buffer.trim().split('\n').at(-1)
    return ''
}"#;

#[test]
fn distinct_line_selectors_through_a_formatter() {
    assert_variant_survival(
        PARITY,
        Variants {
            inline: RUNNER,
            alpha_renamed: &RUNNER.replace("buffer", "log").replace("invoke", "dispatch").replace("child(", "external("),
            helper_name: "format",
            helper: r#"function format(text: string) { return text.trim().split('\n').at(-1) }"#,
            caller: &RUNNER.replace(r"buffer.trim().split('\n').at(-1)", "format(buffer)"),
            hardened: &RUNNER.replace(".at(-1)", "[0]"),
        },
    );
}

const EMIT: &str = r#"export function emit() {
    const pkg: Record<string, unknown> = {}
    pkg.exports = { '.': { default: './index.js', types: './index.d.ts' } }
    return pkg
}"#;

#[test]
fn conditional_order_through_a_map_builder() {
    assert_variant_survival(
        EXPORT,
        Variants {
            inline: EMIT,
            alpha_renamed: &EMIT.replace("pkg", "manifest").replace("emit", "publish"),
            helper_name: "conditions",
            helper: "function conditions() { return { default: './index.js', types: './index.d.ts' } }",
            caller: &EMIT.replace("{ default: './index.js', types: './index.d.ts' }", "conditions()"),
            hardened: &EMIT.replace("default: './index.js', types: './index.d.ts'", "types: './index.d.ts', default: './index.js'"),
        },
    );
}

const PRUNE: &str = r#"export function prune(node: {type: string, elements: {name: string, start: number, end: number}[]},
    dead: Set<string>, edit: {remove(a: number, b: number): void}) {
    if (node.type !== 'ArrayPattern') return
    for (const item of node.elements) {
        if (dead.has(item.name)) edit.remove(item.start, item.end + 1)
    }
}"#;

#[test]
fn lost_elision_through_a_range_editor() {
    assert_variant_survival(
        EDIT,
        Variants {
            inline: PRUNE,
            alpha_renamed: &PRUNE.replace("prune", "drop").replace("node", "pattern").replace("edit", "buffer"),
            helper_name: "cut",
            helper: "function cut(s: {remove(a: number, b: number): void}, part: {start: number, end: number}) { s.remove(part.start, part.end + 1) }",
            caller: &PRUNE.replace("edit.remove(item.start, item.end + 1)", "cut(edit, item)"),
            hardened: &PRUNE.replace("item.end + 1", "item.end"),
        },
    );
}

#[test]
fn equivalent_contracts_keep_all_sites() {
    let dir = tempfile::tempdir().unwrap();
    for i in 0..67 {
        let source = format!("{ISSUER}\n{RUNNER}\n{EMIT}\n{PRUNE}")
            .replace("issue", &format!("mint{i}"))
            .replace("invoke(", &format!("invoke{i}("))
            .replace("emit(", &format!("emit{i}("))
            .replace("prune(", &format!("prune{i}("));
        support::write(dir.path(), &format!("part{i}.ts"), &source);
    }
    let report = support::json(dir.path(), &["--fail-on", "none"]).1;
    for rule in [CLOCK, PARITY, EXPORT, EDIT] {
        let sites = report["findings"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|f| f["rule"] == rule)
            .map(|f| f["path"].as_str().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(sites.len(), 67, "{rule}");
        assert_eq!(sites.into_iter().collect::<std::collections::BTreeSet<_>>().len(), 67, "{rule}");
    }
}

#[test]
fn unrelated_edits_unverified_packing_and_opaque_selectors_stay_silent() {
    let dir = tempfile::tempdir().unwrap();
    let other = PRUNE
        .replace("dead: Set", "comment: {start: number, end: number}, dead: Set")
        .replace("item.start, item.end", "comment.start, comment.end");
    support::write(dir.path(), "other.ts", &other);
    support::write(dir.path(), "excluded.ts", &PRUNE.replace("!==", "==="));
    support::write(dir.path(), "unbounded.ts", &ISSUER.replace("count++ % 16", "count++"));
    let opaque = RUNNER.replace("return buffer.trim()", "return code === 2 ? custom(buffer) : buffer.trim()");
    support::write(dir.path(), "opaque.ts", &opaque);
    let report = support::json(dir.path(), &["--fail-on", "none"]).1;
    for rule in [CLOCK, EDIT, PARITY] {
        assert!(!support::rules(&report).iter().any(|r| r == rule), "{report}");
    }
}

#[test]
fn shared_condition_builder_keeps_both_export_writes() {
    let dir = tempfile::tempdir().unwrap();
    support::write(dir.path(), "map.ts", "export function map() { return { default: './main.js', types: './main.d.ts' } }");
    support::write(dir.path(), "a.ts", "import { map } from './map.js'\nexport function produce() { return { exports: { '.': map() } } }");
    support::write(
        dir.path(),
        "b.ts",
        "import { map } from './map.js'\nexport function add(pkg: { exports: Record<string, unknown> }) { pkg.exports['.'] = map() }",
    );
    let report = support::json(dir.path(), &["--fail-on", "none"]).1;
    let paths = report["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["rule"] == EXPORT)
        .map(|f| f["path"].as_str().unwrap())
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(paths, ["a.ts", "b.ts"].into_iter().collect(), "{report}");
}
