//! Linked word, property and coordinate contracts on the default CLI.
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

const POINTER: &str = "json-pointer-resolution-bug";
const LOG: &str = "symbol-log-redaction-bypass";
const MAP: &str = "sourcemap-wrapper-offset-drift";

fn resolver(decode: &str) -> String {
    format!(
        r##"
interface Branch {{ [key: string]: Branch }}
export function locate(path: string, doc: Branch) {{
    if (!path.startsWith("#/")) return undefined
    for (const token of path.slice(2).split("/")) {{
        const key = {decode}
        if (!Object.hasOwn(doc, key)) return undefined
        doc = doc[key]
    }}
    return doc
}}
"##
    )
}

const REVERSED: &str = "token.replaceAll('~0', '~').replaceAll('~1', '/')";

#[test]
fn segment_order() {
    assert_variant_survival(
        POINTER,
        Variants {
            inline: &resolver(REVERSED),
            alpha_renamed: &resolver(REVERSED).replace("locate", "seek").replace("doc", "tree").replace("token", "piece"),
            helper_name: "decode",
            helper: &format!("function decode(token: string) {{ return {REVERSED} }}"),
            caller: &resolver("decode(token)"),
            hardened: &resolver("token.replaceAll('~1', '/').replaceAll('~0', '~')"),
        },
    );
}

fn logger(keys: &str) -> String {
    format!(
        r#"
import {{ inspect }} from 'node:util'
function clean(input: unknown, hidden: Set<PropertyKey>): unknown {{
    if (typeof input !== 'object' || input === null) return input
    const copy: Record<PropertyKey, unknown> = Object.assign({{}}, input)
    for (const k of {keys}) {{
        copy[k] = hidden.has(k) ? '***' : clean(copy[k], hidden)
    }}
    return copy
}}
export function write(value: unknown, hidden: Set<PropertyKey>) {{
    return inspect(clean(value, hidden))
}}
"#
    )
}

#[test]
fn formatter_sees_unvisited_properties() {
    let source = logger("Object.keys(input)");
    assert_variant_survival(
        LOG,
        Variants {
            inline: &source,
            alpha_renamed: &source.replace("clean", "project").replace("input", "item").replace("hidden", "denied"),
            helper_name: "list",
            helper: "function list(record: object) { return Object.keys(record) }",
            caller: &logger("list(input)"),
            hardened: &logger("Reflect.ownKeys(input)"),
        },
    );
}

fn wrapper(prefix: &str) -> String {
    format!("export function wrap(code: string) {{ return new Host({prefix}) }}\n")
}

const LOOKUP: &str = "
const Host = Object.getPrototypeOf(async function () {}).constructor
import { originalPositionFor } from '@jridgewell/trace-mapping'
export function lookup(map: unknown, row: number, col: number) {
    return originalPositionFor(map, { line: row - 2, column: col - 1 })
}";

#[test]
fn wrapper_width() {
    let source = wrapper("'/* 😀 */' + code") + LOOKUP;
    assert_variant_survival(
        MAP,
        Variants {
            inline: &source,
            alpha_renamed: &source.replace("wrap", "load").replace("code", "chunk").replace("row", "position"),
            helper_name: "prefix",
            helper: "function prefix(text: string) { return '/* 😀 */' + text }",
            caller: &(wrapper("prefix(code)") + LOOKUP),
            hardened: &source.replace("column: col - 1", "column: row === 3 ? col - 9 : col - 1"),
        },
    );
}

#[test]
fn mapping_adjustment() {
    let source = wrapper("'/* 😀 */' + code") + LOOKUP;
    assert_variant_survival(
        MAP,
        Variants {
            inline: &source,
            alpha_renamed: &source.replace("row", "r").replace("col -", "columnNumber -").replace("col:", "columnNumber:"),
            helper_name: "offset",
            helper: "function offset(x: number) { return x - 1 }",
            caller: &source.replace("col - 1", "offset(col)"),
            hardened: &source.replace("col - 1", "row === 3 ? col - 9 : col - 1"),
        },
    );
}

#[test]
fn shadowed_builtins_and_unrelated_outputs_are_silent() {
    let dir = tempfile::tempdir().unwrap();
    let source = logger("Object.keys(input)")
        .replace("return inspect(clean(value, hidden))", "clean(value, hidden); return inspect(value)")
        + &wrapper("'/* 😀 */' + code").replace("code: string", "code: string, Host: new (s: string) => unknown")
        + LOOKUP
        + &resolver(REVERSED).replace("doc: Branch", "doc: Branch, Object: { hasOwn(o: Branch, key: string): boolean }");
    support::write(dir.path(), "independent.ts", &source);
    let rules = support::rules(&support::json(dir.path(), &["--fail-on", "none"]).1);
    assert!(!rules.iter().any(|r| [POINTER, LOG, MAP].contains(&r.as_str())), "{rules:?}");
}

#[test]
fn every_site_sharing_a_contract_is_reported() {
    let mut source = format!("{LOOKUP}\nimport {{ inspect }} from 'node:util'\ninterface Branch {{ [key: string]: Branch }}\n");
    for i in 0..67 {
        source.push_str(&format!(
            r#"
export function walk{i}(s: string, root: Branch) {{
    return s.slice(2).split('/').reduce((n, token) => n[{REVERSED}], root)
}}
export function load{i}(s: string) {{ return new Host('/*x*/' + s) }}
function mask{i}(x: unknown, hidden: Set<string>): unknown {{
    if (!x || typeof x !== 'object') return x
    const copy: Record<string, unknown> = Object.assign({{}}, x)
    for (const k in copy) copy[k] = hidden.has(k) ? '***' : mask{i}(copy[k], hidden)
    return copy
}}
export function show{i}(x: unknown, h: Set<string>) {{ return inspect(mask{i}(x,h)) }}
"#
        ));
    }
    let dir = tempfile::tempdir().unwrap();
    support::write(dir.path(), "many.ts", &source);
    let rules = support::rules(&support::json(dir.path(), &["--fail-on", "none"]).1);
    for rule in [POINTER, LOG, MAP] {
        assert_eq!(rules.iter().filter(|id| *id == rule).count(), 67, "{rule}");
    }
}
