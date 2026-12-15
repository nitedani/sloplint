//! Schema composition, multi-value codecs and incremental line starts through linked helpers.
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

const SCHEMA: &str = "schema-allof-false-accept";
const FIELDS: &str = "multivalue-field-loss";
const LINES: &str = "incremental-line-break-drift";

const MERGE: &str = "({ properties: { ...a.properties, ...b.properties } })";
fn importer(combine: &str) -> String {
    format!(
        r#"
export function compile(doc: Spec): Spec {{
    if (doc.allOf) return doc.allOf.map(compile).reduce((a,b) => {combine})
    return doc.additionalProperties === false
        ? {{ properties: doc.properties, additionalProperties: false }}
        : {{ properties: doc.properties }}
}}
"#
    )
}

#[test]
fn open_merge() {
    let source = importer(MERGE);
    assert_variant_survival(
        SCHEMA,
        Variants {
            inline: &source,
            alpha_renamed: &source.replace("compile", "translate").replace("doc", "spec"),
            helper_name: "combine",
            helper: &format!("function combine(a: Spec, b: Spec) {{ return {MERGE} }}"),
            caller: &importer("combine(a,b)"),
            hardened: &importer("({ allOf: [a,b] })"),
        },
    );
}

const WRITE: &str = "out.set(key, value)";
fn codec(write: &str) -> String {
    format!(
        r#"
export function pack(data: URLSearchParams) {{ return Array.from(data.entries()) }}
export function unpack(pairs: [string, string][]) {{
    const out = new URLSearchParams()
    for (const [key, value] of pairs) {write}
    return out
}}
"#
    )
}

#[test]
fn repeated_field() {
    let source = codec(WRITE);
    assert_variant_survival(
        FIELDS,
        Variants {
            inline: &source,
            alpha_renamed: &source.replace("pack", "transfer").replace("out", "query").replace("key", "field"),
            helper_name: "put",
            helper: &format!("function put(out: URLSearchParams, key: string, value: string) {{ {WRITE} }}"),
            caller: &codec("put(out, key, value)"),
            hardened: &codec("out.append(key, value)"),
        },
    );
}

const SCAN: &str = r#"
function scan(s: string, initial: boolean, base = 0) {
    const starts = initial ? [base] : []
    for (let k = 0; k < s.length; k++) {
        const c = s.charCodeAt(k)
        if (c === 13 || c === 10) {
            if (c === 13 && s.charCodeAt(k+1) === 10) k++
            starts.push(base + k + 1)
        }
    }
    return starts
}
"#;
const SPLICE: &str = "a.splice(lo + 1, hi - lo, ...added)";
fn document(splice: &str) -> String {
    format!(
        r#"
export function make(text: string): {{
    text: string
    cache?: number[]
    read(): number[]
    edit(i: number, j: number, t: string, rows: [number, number]): void
}} {{
    return {{
        text, cache: undefined,
        read() {{
            if (this.cache !== undefined) return this.cache
            this.cache = scan(this.text, true)
            return this.cache
        }},
        edit(i: number, j: number, t: string, [lo, hi]: [number, number]) {{
            this.text = this.text.slice(0,i) + t + this.text.slice(j)
            const a = this.cache
            if (!a) return
            const added = scan(t, false, i)
            {splice}
            const d = t.length - (j-i)
            for (let k = lo+1+added.length; k < a.length; k++) a[k] += d
        }}
    }}
}}
"#
    )
}

#[test]
fn joined_delimiters() {
    let source = format!("{SCAN}{}", document(SPLICE));
    let guard = r#"const end = i + t.length
            if ((this.text[i-1] === '\r' && this.text[i] === '\n') ||
                (this.text[end-1] === '\r' && this.text[end] === '\n')) {
                this.cache = undefined
                return
            }"#;
    assert_variant_survival(
        LINES,
        Variants {
            inline: &source,
            alpha_renamed: &source.replace("scan", "offsets").replace("cache", "index").replace("make", "create"),
            helper_name: "patch",
            helper: &format!("function patch(a: number[], lo: number, hi: number, added: number[]) {{ {SPLICE} }}"),
            caller: &format!("{SCAN}{}", document("patch(a,lo,hi,added)")),
            hardened: &source.replace("const a =", &format!("{guard}\n            const a =")),
        },
    );
}

#[test]
fn all_sites_sharing_a_contract() {
    let dir = tempfile::tempdir().unwrap();
    let mut source = SCAN.to_owned();
    for i in 0..67 {
        source.push_str(&importer(MERGE).replace("compile", &format!("compile{i}")));
        source.push_str(&codec(WRITE).replace("pack", &format!("pack{i}")));
        source.push_str(&document(SPLICE).replace("make", &format!("make{i}")));
    }
    support::write(dir.path(), "many.ts", &source);
    let rules = support::rules(&support::json(dir.path(), &["--fail-on", "none"]).1);
    for rule in [SCHEMA, FIELDS, LINES] {
        assert_eq!(rules.iter().filter(|id| *id == rule).count(), 67, "{rule}");
    }
}

#[test]
fn linked_first_value_projection_and_complete_bucket() {
    let dir = tempfile::tempdir().unwrap();
    let helpers = r#"
export function project(data: FormData) {
    const values: Record<string, unknown> = {}
    for (const key of new Set(data.keys())) values[key] = data.get(key)
    return values
}
"#;
    let codec = r#"
import { save as encode } from './api.js'
export function store(data: FormData) { return encode(data) }
export function restore(record: Record<string,string | string[]>) {
    const form = new FormData()
    for (const [k,v] of Object.entries(record)) {
        if (Array.isArray(v)) {
            for (const item of v) form.append(k,item)
        } else form.append(k,v)
    }
    return form
}
"#;
    support::write(dir.path(), "api.ts", "export { project as save } from './helper.js'");
    support::write(dir.path(), "codec.ts", codec);
    for (read, expected) in [("get", 1), ("getAll", 0)] {
        support::write(dir.path(), "helper.ts", &helpers.replace("data.get(", &format!("data.{read}(")));
        let found = support::rules(&support::json(dir.path(), &["--fail-on", "none"]).1);
        assert_eq!(found.iter().filter(|id| *id == FIELDS).count(), expected);
        let report = cli::run_proof_study(dir.path(), "fields", None);
        assert_eq!(report["cases"][0]["status"], if expected == 0 { "exhaustive_within_scope" } else { "witness" });
    }
}

#[test]
fn linked_invalidation_checks_both_joins() {
    let dir = tempfile::tempdir().unwrap();
    support::write(dir.path(), "joins.ts", r#"export function crlf(s: string, i: number) { return s[i-1] === '\r' && s[i] === '\n' }"#);
    support::write(dir.path(), "api.ts", "export { crlf as pair } from './joins.js'");
    let source = format!("import {{ pair as inside }} from './api.js'\n{SCAN}{}", document(SPLICE));
    for (test, expected) in
        [("inside(this.text, i)", "witness"), ("inside(this.text, i) || inside(this.text, i + t.length)", "exhaustive_within_scope")]
    {
        let guard = format!("if ({test}) {{ this.cache = undefined; return }}\n            const a =");
        support::write(dir.path(), "main.ts", &source.replace("const a =", &guard));
        let report = cli::run_proof_study(dir.path(), "line-break", None);
        assert_eq!(report["cases"][0]["status"], expected, "{report}");
    }
}

#[test]
fn shadowed_container_is_not_a_platform_codec() {
    let dir = tempfile::tempdir().unwrap();
    let source = format!("class URLSearchParams {{}}\n{}", codec(WRITE));
    support::write(dir.path(), "custom.ts", &source);
    let found = support::rules(&support::json(dir.path(), &["--fail-on", "none"]).1);
    assert!(!found.iter().any(|id| id == FIELDS));
}

#[test]
fn copying_distinct_keys_preserves_only_an_appended_bucket() {
    let dir = tempfile::tempdir().unwrap();
    for (write, expected) in [
        ("out.set(key, data.get(key) as string)", "witness"),
        ("for (const v of data.getAll(key)) out.set(key, v)", "witness"),
        ("for (const v of data.getAll(key)) out.append(key, v)", "exhaustive_within_scope"),
    ] {
        let source = format!(
            r#"
export function copy(data: FormData) {{
    const out = new FormData()
    for (const key of new Set(data.keys())) {write}
    return out
}}
"#
        );
        support::write(dir.path(), "copy.ts", &source);
        let report = cli::run_proof_study(dir.path(), "fields", None);
        assert_eq!(report["cases"][0]["status"], expected, "{write}: {report}");
    }
}

#[test]
fn narrowed_container_only_uses_the_matching_branch() {
    let dir = tempfile::tempdir().unwrap();
    support::write(
        dir.path(),
        "codec.ts",
        r#"
export function store(data: unknown) {
    if (data instanceof FormData) return Object.fromEntries(data)
    return data
}
export function unpack(record: Record<string, string>) {
    const out = new FormData()
    for (const [k,v] of Object.entries(record)) out.append(k,v)
    return out
}
"#,
    );
    let found = support::rules(&support::json(dir.path(), &["--fail-on", "none"]).1);
    assert_eq!(found.iter().filter(|id| *id == FIELDS).count(), 1);
}
