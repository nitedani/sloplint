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

const MEMO: &str = "memo-cache-key-omission";
const EQUALITY: &str = "reused-equality-match";
const UPSERT: &str = "sql-upsert-conflict-truncation";

const RENDER: &str = r#"
export class Printer {
  private readonly store = new Map<string,string>()
  render(text: string, loud: boolean) {
    const token = text
    const prior = this.store.get(token)
    if (prior !== undefined) return prior
    const output = loud ? text.toUpperCase() : text
    this.store.set(token, output)
    return output
  }
}
"#;

#[test]
fn omitted_dimension_in_key_and_computation_helpers() {
    let renamed =
        RENDER.replace("render", "display").replace("loud", "flag").replace("text", "word").replace("token", "id").replace("store", "pool");
    let fixed = RENDER.replace("token = text", "token = JSON.stringify([text,loud])");
    for (helper, caller) in [
        ("function project(s:string, _mode:boolean) { return s }", RENDER.replace("token = text", "token = project(text,loud)")),
        (
            "function project(s:string, mode:boolean) { return mode ? s.toUpperCase() : s }",
            RENDER.replace("loud ? text.toUpperCase() : text", "project(text,loud)"),
        ),
    ] {
        assert_variant_survival(
            MEMO,
            Variants { inline: RENDER, alpha_renamed: &renamed, helper_name: "project", helper, caller: &caller, hardened: &fixed },
        );
    }
}

const SEARCH: &str = r#"
type Item = { code: number }
export function equivalent(first: Set<Item>, second: Set<Item>) {
  if (first.size !== second.size) return false
  const pool = Array.from(second)
  for (const x of first) {
    let found = false
    for (let i=0; i<pool.length; ++i) {
      if (x.code === pool[i].code) {
        pool.pop()
        found = true
        break
      }
    }
    if (!found) return false
  }
  return true
}
"#;

#[test]
fn structural_predicate_and_wrong_consumption_helpers() {
    let renamed =
        SEARCH.replace("equivalent", "compare").replace("first", "a").replace("second", "b").replace("pool", "items").replace("code", "id");
    let fixed = SEARCH.replace("pool.pop()", "pool.splice(i,1)");
    for (helper, caller) in [
        (
            "function check(a:{code:number}, b:{code:number}) {return a.code === b.code}",
            SEARCH.replace("x.code === pool[i].code", "check(x,pool[i])"),
        ),
        ("function check(values:unknown[], _index:number){ values.pop() }", SEARCH.replace("pool.pop()", "check(pool,i)")),
    ] {
        assert_variant_survival(
            EQUALITY,
            Variants { inline: SEARCH, alpha_renamed: &renamed, helper_name: "check", helper, caller: &caller, hardened: &fixed },
        );
    }
}

const PLAN: &str = r#"
export class Plan {
  state: { clauses?: string } = {}
  skip() { this.state.clauses = "do nothing"; return this }
  merge(key:string) { this.state.clauses = `(${key}) do update set n=1`; return this }
  emit() { return `insert into t values(1) on conflict ${this.state.clauses}` }
}
"#;

#[test]
fn fluent_builder_and_formatter_helpers() {
    let renamed = PLAN
        .replace("Plan", "Query")
        .replace("clauses", "actions")
        .replace("skip", "ignore")
        .replace("merge", "fold")
        .replace("state", "settings");
    let fixed = PLAN
        .replace("clauses?: string } = {}", "clauses: string[] } = {clauses: []}")
        .replace("clauses = \"do nothing\"", "clauses.push(\"on conflict do nothing\")")
        .replace("clauses = `(${key}) do update set n=1`", "clauses.push(`on conflict (${key}) do update set n=1`)")
        .replace(" on conflict ${this.state.clauses}", " ${this.state.clauses.join(' ')}");
    let caller = PLAN
        .replace("this.state.clauses = \"do nothing\"", "apply(this.state, 'do nothing')")
        .replace("this.state.clauses = `(${key}) do update set n=1`", "apply(this.state, `(${key}) do update set n=1`)");
    assert_variant_survival(
        UPSERT,
        Variants {
            inline: PLAN,
            alpha_renamed: &renamed,
            helper_name: "apply",
            helper: "function apply(s:{clauses?:string},part:string){s.clauses=part}",
            caller: &caller,
            hardened: &fixed,
        },
    );
    let reversed = fixed.replace("clauses.join", "clauses.reverse().join");
    let caller = fixed.replace("this.state.clauses.join(' ')", "combine(this.state.clauses)");
    assert_variant_survival(
        UPSERT,
        Variants {
            inline: &reversed,
            alpha_renamed: &reversed.replace("clauses", "handlers").replace("Plan", "Builder"),
            helper_name: "combine",
            helper: "function combine(parts:string[]){return parts.reverse().join(' ')}",
            caller: &caller,
            hardened: &fixed,
        },
    );
}

#[test]
fn distinct_sites_share_proofs_without_a_reporting_cap() {
    let dir = tempfile::tempdir().unwrap();
    let source = format!("{RENDER}\n{SEARCH}\n{PLAN}");
    for i in 0..67 {
        support::write(dir.path(), &format!("src/unit{i}.ts"), &source);
    }
    let (_, report) = support::json(dir.path(), &["--fail-on", "none"]);
    for rule in [MEMO, EQUALITY, UPSERT] {
        let paths: Vec<_> =
            report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == rule).map(|f| f["path"].as_str().unwrap()).collect();
        assert_eq!(paths.len(), 67, "{rule}");
        assert_eq!(paths.into_iter().collect::<std::collections::BTreeSet<_>>().len(), 67, "{rule}");
    }
}

#[test]
fn linked_controls_and_consumption_policy_follow_the_implementation() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let caller = SEARCH.replace("pool.pop()", "remove(pool, i)");
    let memo = RENDER.replace("token = text", "token = Number(text, loud)");
    let source = format!("import {{ consume as remove, encode as Number }} from './api.js'\n{caller}\n{memo}");
    support::write(root, "main.ts", &source);
    support::write(root, "api.ts", "export { apply as consume, key as encode } from './methods.js'");
    let methods = r#"
export function apply(pool: unknown[], i: number) { pool.pop() }
export function key(text: string, loud: boolean) { return JSON.stringify([text,loud]) }
"#;
    support::write(root, "methods.ts", methods);
    let study = cli::run_proof_study(root, "equality-match", None);
    assert_eq!(study["cases"][0]["interactive"]["set_wrong"], 1230);
    support::write(root, "methods.ts", &methods.replace("pool.pop()", "pool.splice(i,1)"));
    let (_, report) = support::json(root, &["--fail-on", "none"]);
    let rules = support::rules(&report);
    assert!(!rules.iter().any(|rule| matches!(rule.as_str(), MEMO | EQUALITY)), "{rules:?}");
}
