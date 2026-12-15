//! Pathname, marker and media-range contracts through linked helpers.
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

const ROUTE: &str = "route-hook-pathname-mismatch";
const HYDRATION: &str = "ssr-hydration-marker-mismatch";
const NEGOTIATION: &str = "http-negotiation-specificity-bug";

const PATH: &str = r#"
function capture(pattern: string, value: string) {
    const re = new RegExp("^" + pattern.replace(/\/:([\w-]+)/g, "/([^\\/]+)") + "\\/*$", "i")
    const hit = value.match(re)
    return hit ? hit[1].replace(/%2F/g, "/") : null
}
export function active(pattern: string) {
    return capture(pattern, window.location.pathname)
}
"#;
const DECODE: &str = r#"path.split('/').map(x => decodeURIComponent(x).replaceAll('/', '%2F')).join('/')"#;

fn router(expr: &str) -> String {
    format!("{PATH}\nexport function select(pattern: string) {{ const path = window.location.pathname; return capture(pattern, {expr}) }}")
}

#[test]
fn pathname_pipeline() {
    let source = router(DECODE);
    assert_variant_survival(
        ROUTE,
        Variants {
            inline: &source,
            alpha_renamed: &source.replace("select", "choose").replace("capture", "check").replace("pattern", "spec"),
            helper_name: "normalize",
            helper: &format!("function normalize(path: string) {{ return {DECODE} }}"),
            caller: &router("normalize(path)"),
            hardened: &source.replace(
                "return capture(pattern, window.location.pathname)",
                &format!("const path = window.location.pathname; return capture(pattern, {DECODE})"),
            ),
        },
    );
}

const OPEN: &str = r#"`<!--start:${JSON.stringify(error)}-->`"#;
fn emitter(open: &str) -> String {
    format!(
        "export function render(out: string[], error: unknown, child: () => void) {{ out.push({open}); child(); out.push('<!--end-->') }}\n"
    )
}
const WALK: &str = r#"
export function skip(node: ChildNode | null) {
    let depth = 0
    while (node) {
        if (node.nodeType === 8) {
            const text = node.nodeValue
            if (text === 'end') {
                if (depth === 0) return node
                depth--
            } else if (text === 'start:') depth++
        }
        node = node.nextSibling
    }
    return null
}
"#;

#[test]
fn payload_marker() {
    let source = emitter(OPEN) + WALK;
    assert_variant_survival(
        HYDRATION,
        Variants {
            inline: &source,
            alpha_renamed: &source.replace("skip", "advance").replace("error", "payload").replace("depth", "level"),
            helper_name: "opening",
            helper: &format!("function opening(error: unknown) {{ return {OPEN} }}"),
            caller: &(emitter("opening(error)") + WALK),
            hardened: &source.replace("text === 'start:'", "text?.startsWith('start:')"),
        },
    );
}

const MATCHES: &str = "token.toLowerCase() === offer.toLowerCase() || (token.endsWith('/*') && token.split('/')[0].toLowerCase() === offer.split('/')[0].toLowerCase())";
fn selector(predicate: &str) -> String {
    format!(
        r#"
export function choose(entries: {{ token: string, weight: number }}[], offered: string[]) {{
    const ordered = entries.filter(x => x.weight > 0).sort((a,b) => b.weight - a.weight)
    for (const item of ordered) {{
        const token = item.token
        const hit = offered.find(offer => {predicate})
        if (hit) return hit
    }}
    return undefined
}}
"#
    )
}

#[test]
fn effective_quality() {
    let source = selector(MATCHES);
    let guarded = selector(&format!("({MATCHES}) && (!token.endsWith('/*') || !explicit.has(offer.toLowerCase()))")).replace(
        "const ordered",
        "const explicit = new Set(entries.filter(x => !x.token.endsWith('/*')).map(x => x.token.toLowerCase()))\n    const ordered",
    );
    assert_variant_survival(
        NEGOTIATION,
        Variants {
            inline: &source,
            alpha_renamed: &source.replace("choose", "resolve").replace("weight", "score").replace("token", "range"),
            helper_name: "covers",
            helper: &format!("function covers(token: string, offer: string) {{ return {MATCHES} }}"),
            caller: &selector("covers(token, offer)"),
            hardened: &guarded,
        },
    );
}

#[test]
fn all_sites_sharing_a_contract() {
    let mut source = format!("{PATH}\n{}", emitter(OPEN));
    for i in 0..67 {
        source.push_str(&router(DECODE)[PATH.len()..].replace("select", &format!("select{i}")));
        source.push_str(&WALK.replace("skip", &format!("skip{i}")));
        source.push_str(&selector(MATCHES).replace("choose", &format!("choose{i}")));
    }
    let dir = tempfile::tempdir().unwrap();
    support::write(dir.path(), "many.ts", &source);
    let rules = support::rules(&support::json(dir.path(), &["--fail-on", "none"]).1);
    for rule in [ROUTE, HYDRATION, NEGOTIATION] {
        assert_eq!(rules.iter().filter(|id| *id == rule).count(), 67, "{rule}");
    }
}

#[test]
fn linked_walker_predicate_and_range_ranking() {
    let dir = tempfile::tempdir().unwrap();
    support::write(
        dir.path(),
        "policy.ts",
        r#"
export function opening(data: string | null) { return data === 'start:' }
export function rank(items: { token: string, weight: number }[]) {
    return items.filter(entry => entry.weight > 0).sort((a,b) => b.weight - a.weight)
}
"#,
    );
    support::write(dir.path(), "barrel.ts", "export { opening as enters, rank as order } from './policy.js'");
    let source = "import { enters as test, order as arrange } from './barrel.js'\n".to_string()
        + &emitter(OPEN)
        + &WALK.replace("text === 'start:'", "test(text)")
        + &selector(MATCHES).replace("entries.filter(x => x.weight > 0).sort((a,b) => b.weight - a.weight)", "arrange(entries)");
    support::write(dir.path(), "main.ts", &source);
    let found = support::rules(&support::json(dir.path(), &["--fail-on", "none"]).1);
    for rule in [HYDRATION, NEGOTIATION] {
        assert_eq!(found.iter().filter(|id| *id == rule).count(), 1, "{rule}");
    }
}

#[test]
fn shadowed_decoder_is_not_a_uri_operation() {
    let dir = tempfile::tempdir().unwrap();
    let source = router(DECODE).replace("select(pattern: string)", "select(pattern: string, decodeURIComponent: (s: string) => string)");
    support::write(dir.path(), "shadow.ts", &source);
    let rules = support::rules(&support::json(dir.path(), &["--fail-on", "none"]).1);
    assert!(!rules.iter().any(|id| id == ROUTE));
}
