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

const LIMIT: &str = "sql-dropped-limit-zero";
const RANGE: &str = "half-open-range-rounding";
const FOLD: &str = "same-value-zero-folding";

fn page(fragment: &str) -> String {
    format!("export function page(count?: number) {{ return `SELECT * FROM items${{{fragment}}}` }}")
}

#[test]
fn optional_page_size() {
    let inline = page("count ? ` LIMIT ${count}` : ''");
    assert_variant_survival(
        LIMIT,
        Variants {
            inline: &inline,
            alpha_renamed: &inline.replace("count", "rows").replace("page", "query"),
            helper_name: "cap",
            helper: "function cap(n?: number) { return n ? ` LIMIT ${n}` : '' }",
            caller: &page("cap(count)"),
            hardened: &page("count != null ? ` LIMIT ${count}` : ''"),
        },
    );
}

const SAMPLE: &str = "/** Uniform in [lo, hi) */\nexport function sample(lo: number, hi: number) { return Math.random() * (hi - lo) + lo }";

#[test]
fn scaled_draw() {
    assert_variant_survival(
        RANGE,
        Variants {
            inline: SAMPLE,
            alpha_renamed: &SAMPLE.replace("sample", "roll").replace("lo", "a").replace("hi", "b"),
            helper_name: "scale",
            helper: "function scale(u: number, width: number) { return u * width }",
            caller: &SAMPLE.replace("Math.random() * (hi - lo)", "scale(Math.random(), hi - lo)"),
            hardened: &SAMPLE.replace("return Math", "const n = Math").replace("+ lo }", "+ lo; return n < hi ? n : lo }"),
        },
    );
}

const EVAL: &str = r#"export function fold(node: { type: string, value: number, operator: string, argument: { value: number } }) {
    const pool = new Set<number>()
    switch (node.type) {
        case 'Literal': pool.add(node.value); break
        case 'UnaryExpression': if (node.operator === '-') pool.add(-node.argument.value); break
    }
    return pool.size === 1 ? [...pool][0] : undefined
}"#;

const TAGGED: &str = r#"const neg = Symbol()
export function fold(node: { type: string, value: number, operator: string, argument: { value: number } }) {
    const pool = new Set<number | symbol>()
    switch (node.type) {
        case 'Literal': pool.add(tag(node.value)); break
        case 'UnaryExpression': if (node.operator === '-') pool.add(tag(-node.argument.value)); break
    }
    if (pool.size !== 1) return undefined
    const [key] = pool
    return key === neg ? -0 : key
}
function tag(n: number) {
    return Object.is(n, -0) ? neg : n
}
"#;

#[test]
fn constant_keys() {
    assert_variant_survival(
        FOLD,
        Variants {
            inline: EVAL,
            alpha_renamed: &EVAL.replace("pool", "keys").replace("node", "ast").replace("fold", "evaluate"),
            helper_name: "insert",
            helper: "function insert(out: Set<number>, x: number) { out.add(x) }",
            caller: &EVAL.replace("pool.add(", "insert(pool, "),
            hardened: TAGGED,
        },
    );
}

fn scan(source: &str) -> Vec<String> {
    let dir = tempfile::tempdir().unwrap();
    support::write(dir.path(), "values.ts", source);
    support::rules(&support::json(dir.path(), &["--fail-on", "none"]).1)
}

#[test]
fn map_keys_preserve_the_same_distinction() {
    let source = EVAL
        .replace("new Set<number>()", "new Map<number, boolean>()")
        .replace("pool.add(node.value)", "pool.set(node.value, true)")
        .replace("pool.add(-node.argument.value)", "pool.set(-node.argument.value, true)")
        .replace("[...pool]", "[...pool.keys()]");
    assert!(scan(&source).iter().any(|id| id == FOLD));
    assert!(!scan(&source.replace("pool.keys()", "pool.values()")).iter().any(|id| id == FOLD));
}

#[test]
fn shadowed_builtins_and_integer_draws_are_silent() {
    let rules = scan(&format!(
        "{}\n{}\n{}\n{}\n{}",
        SAMPLE.replace("sample", "rounded").replace("return Math", "return Math.round(Math").replace("+ lo }", "+ lo) }"),
        TAGGED
            .replace("function fold", "function protectedFold")
            .replace("function tag(n: number)", "function tag(n: number, Object: ObjectConstructor = globalThis.Object)")
            .replace("key === neg ? -0 : key", "key"),
        SAMPLE.replace("hi: number", "hi: number, Math: { random(): number }"),
        SAMPLE.replace("sample", "integer").replace("return Math", "return Math.floor(Math").replace("+ lo }", "+ lo) }"),
        EVAL.replace("fold(node:", "fold(Set: SetConstructor, node:")
    ));
    assert!(!rules.iter().any(|id| [LIMIT, RANGE, FOLD].contains(&id.as_str())), "{rules:?}");
}

#[test]
fn every_site_survives_the_same_contract() {
    let mut source = String::new();
    let query = page("count ? ` LIMIT ${count}` : ''");
    for i in 0..67 {
        for (src, name) in [(query.as_str(), "page"), (SAMPLE, "sample"), (EVAL, "fold")] {
            source.push_str(&src.replace(name, &format!("{name}{i}")));
            source.push('\n');
        }
    }
    let rules = scan(&source);
    for id in [LIMIT, RANGE, FOLD] {
        assert_eq!(rules.iter().filter(|rule| *rule == id).count(), 67, "{id}");
    }
}
