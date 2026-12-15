//! Server-Timing description round trips through a request-scoped metric buffer.

mod support;

use serde_json::{Value, json};
use support::{assert_default_cli_proof_rule_roundtrip, commit, default_cli_proof_findings, repo, run_proof_study, write};
use tempfile::TempDir;

const RULE: &str = "quoted-metric-description-loss";
const PARENT: &str = r#"
export async function timing(c: Context, next: () => Promise<void>, enabled: boolean) {
  const headers: string[] = []
  c.set('metric', { headers })
  await next()
  if (enabled) c.res.headers.append('Server-Timing', headers.join(', '))
}

export const setMetric = (c: Context, name: string, value: number | string | undefined, description?: string, precision?: number) => {
  const metrics = c.get('metric')
  if (!metrics) return
  if (typeof value === 'number') {
    const dur = value.toFixed(precision ?? 1)
    const metric = description ? `${name};dur=${dur};desc="${description}"` : `${name};dur=${dur}`
    metrics.headers.push(metric)
  } else {
    const metric = value ? `${name};desc="${value}"` : `${name}`
    metrics.headers.push(metric)
  }
}
"#;

fn helper(escape: &str) -> String {
    let source = PARENT.replace(r#""${description}""#, "${quote(description)}").replace(r#""${value}""#, "${quote(value)}");
    format!("const quote = (s: string) => `\"${{s.{escape}}}\"`\n{source}")
}

fn case(dir: &TempDir, diff: Option<&str>) -> Value {
    let doc = run_proof_study(dir.path(), "metric-quoting", diff);
    assert_eq!(doc["cases"].as_array().unwrap().len(), 1, "{doc}");
    doc["cases"][0].clone()
}

#[test]
fn parent_and_renamed_emitters_lose_quoted_descriptions() {
    let renamed = PARENT
        .replace("metric", "sample")
        .replace("headers", "items")
        .replace("res.items", "res.headers")
        .replace("value", "amount")
        .replace("description", "label")
        .replace("setMetric", "record")
        .replace("Server-Timing", "sErVeR-tImInG")
        .replace("append(", "set(");
    for (path, src) in [("src/middleware/timing/timing.ts", PARENT), ("lib/measure.ts", renamed.as_str())] {
        let dir = TempDir::new().unwrap();
        write(dir.path(), path, src);
        let proof = case(&dir, None);
        assert_eq!(proof["status"], "witness", "{proof}");
        let data = &proof["interactive"];
        assert_eq!(data["total_cases"], 2730);
        assert_eq!(data["failures_by_overload"], json!([1302, 1302]));
        assert_eq!(data["failures"], 2604);
        assert_eq!(data["witness"], json!({"description":"\"", "with_duration":false, "header":"m;desc=\"\"\"", "parsed":""}));
        let (exit, findings) = default_cli_proof_findings(dir.path(), RULE, None);
        assert_eq!(exit, 1);
        assert_eq!(findings.len(), 1);
        assert_eq!(findings[0]["priority"], "P1");
        assert_eq!(findings[0]["path"], path);
        if src == PARENT {
            assert_default_cli_proof_rule_roundtrip(dir.path(), RULE, None);
        }
    }
}

#[test]
fn global_replacements_preserve_every_description() {
    let dir = repo(&[("timing.ts", PARENT)]);
    for escape in [
        r#"replace(/[\\"]/g, '\\$&')"#,
        r#"replace(/["\\]/g, '\\$&')"#,
        r#"replace(/(["\\])/g, '\\$1')"#,
        r#"replaceAll('\\', '\\\\').replaceAll('"', '\\"')"#,
    ] {
        write(dir.path(), "timing.ts", &helper(escape));
        commit(dir.path(), "escape every special character");
        let proof = case(&dir, Some("main..HEAD"));
        assert_eq!(proof["status"], "exhaustive_within_scope", "{escape}: {proof}");
        let data = &proof["interactive"];
        assert_eq!(data["total_cases"], 2730);
        assert_eq!(data["failures"], 0);
        assert_eq!(data["diff_contrast"], json!({"base_failures":2604, "head_failures":0}));
        assert!(default_cli_proof_findings(dir.path(), RULE, None).1.is_empty());
    }
}

#[test]
fn missing_global_flag_loses_the_second_quote() {
    let dir = repo(&[("timing.ts", &helper(r#"replace(/(["\\])/g, '\\$1')"#))]);
    write(dir.path(), "timing.ts", &helper(r#"replace(/(["\\])/, '\\$1')"#));
    commit(dir.path(), "drop global flag");
    let proof = case(&dir, Some("main..HEAD"));
    assert_eq!(proof["status"], "witness", "{proof}");
    let data = &proof["interactive"];
    assert_eq!(data["total_cases"], 2730);
    assert_eq!(data["failures"], 2088);
    assert_eq!(data["witness"]["description"], "\"\"");
    assert_eq!(data["witness"]["parsed"], "\"");
    assert_eq!(default_cli_proof_findings(dir.path(), RULE, Some("main..HEAD")).1.len(), 1);
}

#[test]
fn concatenation_and_one_sided_escaping_follow_the_actual_buffer() {
    let source = r#"
        export function send(h: Headers, text: string) {
            const out = []
            out.push('m;desc="' + text + '"')
            h.set('Server-Timing', out.join(','))
        }
    "#;
    let dir = TempDir::new().unwrap();
    for (escape, witness) in [(r#"text.replace(/"/g, '\\"')"#, "\\"), (r#"text.replaceAll('\\', '\\\\')"#, "\"")] {
        write(dir.path(), "send.ts", &source.replace("+ text +", &format!("+ {escape} +")));
        let proof = case(&dir, None);
        assert_eq!(proof["interactive"]["total_cases"], 1365, "{proof}");
        assert_eq!(proof["interactive"]["witness"]["description"], witness);
    }
}

#[test]
fn unproved_flows_are_unknown_and_silent() {
    let controls = [
        ("Server-Timing", "Other-Timing"),
        ("${description}", "${encode(description)}"),
        ("headers.join(', ')", "repair(headers.join(', '))"),
        ("await next()", "await next(); transform(headers)"),
        ("if (!metrics) return", "if (!metrics) return; transform(metrics.headers)"),
        ("if (enabled)", "if (false)"),
        ("if (enabled)", "const opts = { active: false }; if (opts.active)"),
        ("c.get('metric')", "c.get('other')"),
        ("metrics.headers", "metrics.unrelated"),
        ("const metrics", "if (!valid(description)) return; const metrics"),
        ("description?: string", "description?: 'a' | 'b'"),
        ("export async", "String.prototype.replace = custom; export async"),
    ];
    let dir = TempDir::new().unwrap();
    for (i, (from, to)) in controls.iter().enumerate() {
        write(dir.path(), &format!("case{i}.ts"), &PARENT.replace(from, to));
    }
    let doc = run_proof_study(dir.path(), "metric-quoting", None);
    let cases = doc["cases"].as_array().unwrap();
    assert_eq!(cases.len(), controls.len());
    for proof in cases {
        assert_eq!(proof["status"], "unknown", "{proof}");
    }
    assert!(default_cli_proof_findings(dir.path(), RULE, None).1.is_empty());
}
