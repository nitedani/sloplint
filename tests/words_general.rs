//! Word contracts survive changes to local bindings and module boundaries.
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

#[test]
fn decoded_form_value() {
    let encoder = "export function pack(q: string) { return new URLSearchParams({q}).toString() }";
    let codec = |expression: &str| {
        format!(
            "{encoder}\nexport function read(wire: string) {{
        const value = new URLSearchParams(wire).get('q') ?? ''
        return {expression}
    }}"
        )
    };
    assert_variant_survival(
        "form-value-redecode",
        Variants {
            inline: &codec("decodeURIComponent(value)"),
            alpha_renamed: &codec("decodeURIComponent(value)").replace("value", "atom").replace("wire", "data").replace("read", "parse"),
            helper_name: "convert",
            helper: "function convert(input: string) { return decodeURIComponent(input) }",
            caller: &codec("convert(value)"),
            hardened: &codec("decodeURIComponent(encodeURIComponent(value))"),
        },
    );
}

#[test]
fn replacement_string() {
    assert_variant_survival(
        "replacement-template-drift",
        Variants {
            inline: "export function inject(x: string) { return 'a SLOT b'.replace('SLOT', JSON.stringify(x)) }",
            alpha_renamed: "export function fill(raw: string) { return 'a TOKEN b'.replaceAll('TOKEN', JSON.stringify(raw)) }",
            helper_name: "format",
            helper: "function format(input: string) { return JSON.stringify(input) }",
            caller: "export function inject(x: string) { return 'a SLOT b'.replace(/SLOT/g, format(x)) }",
            hardened: r#"export function inject(x: string) { return 'a SLOT b'.replace(/SLOT/g, JSON.stringify(x).replace(/\$/g, '$$$$')) }"#,
        },
    );
}

#[test]
fn quoted_description() {
    assert_variant_survival(
        "quoted-metric-description-loss",
        Variants {
            inline: r#"export function write(h: Headers, text: string) { h.set('Server-Timing', `m;desc="${text}"`) }"#,
            alpha_renamed: r#"export function emit(out: Headers, raw: string) { out.append('server-timing', 't;desc="' + raw + '"') }"#,
            helper_name: "metric",
            helper: r#"function metric(s: string) { return `m;desc="${s}"` }"#,
            caller: "export function write(h: Headers, text: string) { h.set('Server-Timing', metric(text)) }",
            hardened: r#"export function write(h: Headers, text: string) { h.set('Server-Timing', `m;desc="${text.replace(/["\\]/g, '\\$&')}"`) }"#,
        },
    );
}

fn scan(source: &str) -> Vec<String> {
    let dir = tempfile::tempdir().unwrap();
    support::write(dir.path(), "words.ts", source);
    support::rules(&support::json(dir.path(), &["--fail-on", "none"]).1)
}

#[test]
fn shadowed_builtins_and_literal_callbacks_are_silent() {
    let rules = scan(
        r#"
export function read(data: FormData, decodeURIComponent: (s: string) => string) {
    const value = data.get('q')
    return typeof value === 'string' ? decodeURIComponent(value) : value
}
export function other(URLSearchParams: new (s: string) => Map<string,string>, text: string) {
    return decodeURI(new URLSearchParams(text).get('q') ?? '')
}
export function inject(x: string) {
    return 'SLOT'.replaceAll('SLOT', () => x)
}
export function write(h: Headers, text: string) {
    const quote = (raw: string) => raw.replaceAll('\\', '\\\\').replaceAll('"', '\\"')
    h.set('Server-Timing', 'm;desc="' + quote(text) + '"')
}
"#,
    );
    assert!(rules.is_empty(), "{rules:?}");
}

#[test]
fn every_site_survives_the_same_contract() {
    let mut source = String::new();
    for i in 0..67 {
        source.push_str(&format!(
            r#"
export function record{i}(data: FormData, h: Headers, text: string) {{
    const field = data.get('q')
    h.append('Server-Timing', `m;desc="${{text}}"`)
    return ['SLOT'.replaceAll('SLOT', text), typeof field === 'string' ? decodeURI(field) : field]
}}
"#
        ));
    }
    let rules = scan(&source);
    for rule in ["form-value-redecode", "quoted-metric-description-loss", "replacement-template-drift"] {
        assert_eq!(rules.iter().filter(|id| *id == rule).count(), 67, "{rule}");
    }
}
