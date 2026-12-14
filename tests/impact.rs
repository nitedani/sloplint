//! The one impact model ranks every list: a traced production bug above an example script's P1 and
//! a 30-finding style cluster, a 20-file cycle above five unused exports, a root declaration's 21
//! casts above any one of them, and target, cluster and plan node #1 in the same currency. The
//! crate has no library target, so its modules are mounted here as they are in `src/main.rs`.
#![allow(dead_code, reason = "the binary's entry points are not called from here")]

#[path = "../src/cli.rs"]
mod cli;
#[path = "../src/closure.rs"]
mod closure;
#[path = "../src/config.rs"]
mod config;
#[path = "../src/correspondence.rs"]
mod correspondence;
#[path = "../src/diff.rs"]
mod diff;
#[path = "../src/finding.rs"]
mod finding;
#[path = "../src/flow/mod.rs"]
mod flow;
#[path = "../src/front/mod.rs"]
mod front;
#[path = "../src/gate.rs"]
mod gate;
#[path = "../src/graph.rs"]
mod graph;
#[path = "../src/history.rs"]
mod history;
#[path = "../src/impact.rs"]
mod impact;
#[path = "../src/markdown.rs"]
mod markdown;
#[path = "../src/model.rs"]
mod model;
#[path = "../src/output.rs"]
mod output;
#[path = "../src/plan/mod.rs"]
mod plan;
#[path = "../src/program/mod.rs"]
mod program;
#[path = "../src/rules/mod.rs"]
mod rules;
#[path = "../src/snapshot.rs"]
mod snapshot;
#[path = "../src/study/mod.rs"]
mod study;
#[path = "../src/targets.rs"]
mod targets;
#[path = "../src/update.rs"]
mod update;
#[path = "../src/view.rs"]
mod view;
#[path = "../src/workspace.rs"]
mod workspace;

mod support;

use config::{Filters, Policy};
use diff::Reported;
use finding::{Finding, Span, Status, TraceStep};
use model::{Program, RepoPath};
use rules::{Priority, Rule};
use support::{json, write};
use tempfile::TempDir;

struct Fixture {
    program: Program,
}

fn fixture() -> Fixture {
    let snapshot = snapshot::Snapshot::from_texts(&[
        ("package.json", "{ \"name\": \"app\", \"private\": true, \"type\": \"module\", \"main\": \"src/main.ts\" }\n"),
        (
            "src/main.ts",
            "import { save } from './store'\nimport { load } from './load'\n\nexport function main() {\n  return save(load())\n}\n",
        ),
        ("src/load.ts", "import { save } from './store'\n\nexport function load() {\n  return save(1)\n}\n"),
        ("src/store.ts", "export function save(value: unknown) {\n  return value\n}\n"),
        ("src/style.ts", "export const a = 1\n"),
        ("examples/server.ts", "async function startServer() {}\n\nstartServer()\n"),
    ]);
    let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
    Fixture { program: program::analyze(&snapshot, &policy).unwrap().program }
}

fn rule(id: &str) -> &'static Rule {
    rules::RULES.iter().copied().find(|r| r.id == id).unwrap()
}

fn at(rule: &'static Rule, path: &str, anchor: &str, line: u32) -> Reported {
    let span = Span { start: 0, end: 1, line, column: 1 };
    let finding = Finding::new(rule, &RepoPath::new(path), span, anchor, &format!("{path}:{line}"), String::new());
    Reported { priority: rule.priority, finding, status: Status::New, base_measure: 0 }
}

fn traced(mut r: Reported) -> Reported {
    let step = |line| TraceStep { path: r.finding.path.clone(), span: Span { start: 0, end: 1, line, column: 1 }, note: String::new() };
    r.finding.trace = vec![step(1), step(2)];
    r
}

fn measured(mut r: Reported, measure: u32) -> Reported {
    r.finding.measure = measure;
    r
}

#[test]
fn a_traced_production_bug_outranks_an_example_script_and_a_style_cluster() {
    let fx = fixture();
    let model = impact::Model::new(&fx.program);
    let bug = model.impact(&traced(at(rule("floating-promise"), "src/store.ts", "save", 2)));
    let example = model.impact(&at(rule("floating-promise"), "examples/server.ts", "<module>", 3));
    let cluster: u64 = (1..=30).map(|line| model.impact(&at(rule("boolean-naming"), "src/style.ts", "a", line))).sum();
    assert!(bug > example, "{bug} > {example}");
    assert!(bug > cluster, "{bug} > {cluster}");
}

#[test]
fn a_twenty_file_cycle_outranks_five_unused_exports() {
    let fx = fixture();
    let model = impact::Model::new(&fx.program);
    let cycle = model.impact(&measured(at(rule("module-cycle"), "src/load.ts", "<module>", 1), 20));
    let unused: u64 = (1..=5).map(|line| model.impact(&at(rule("unused-export"), "src/style.ts", "a", line))).sum();
    assert!(cycle > unused, "{cycle} > {unused}");
}

#[test]
fn a_root_declaration_with_21_casts_outranks_any_one_cast() {
    let fx = fixture();
    let model = impact::Model::new(&fx.program);
    let casts: Vec<u64> = (1..=21).map(|line| model.impact(&at(rule("double-cast"), "src/main.ts", "main", line))).collect();
    let root: u64 = casts.iter().sum();
    assert!(casts.iter().all(|&one| root > one), "{root} against {casts:?}");
}

#[test]
fn blast_counts_production_users_and_halves_example_scripts() {
    let fx = fixture();
    let model = impact::Model::new(&fx.program);
    let used = model.impact(&at(rule("double-cast"), "src/store.ts", "save", 2));
    let unused = model.impact(&at(rule("double-cast"), "src/style.ts", "a", 1));
    let example = model.impact(&at(rule("double-cast"), "examples/server.ts", "startServer", 1));
    assert!(used > unused && unused > example, "{used} > {unused} > {example}");
}

/// Two files in a cycle, one of them with a long ternary chain, and a lone unused export.
fn repo_fixture() -> TempDir {
    let td = TempDir::new().unwrap();
    let dir = td.path();
    write(dir, "package.json", "{ \"name\": \"app\", \"private\": true, \"type\": \"module\", \"main\": \"src/main.ts\" }\n");
    write(dir, "src/main.ts", "import { a } from './a'\n\nexport function main() {\n  return a()\n}\n");
    write(dir, "src/a.ts", "import { b } from './b'\n\nexport function a(): number {\n  return b()\n}\n\nexport const unused = 1\n");
    write(dir, "src/b.ts", "import { a } from './a'\n\nexport function b(): number {\n  return a() == 1 ? 0 : 1\n}\n");
    td
}

#[test]
fn every_list_is_sorted_by_one_currency_and_keeps_every_item() {
    let td = repo_fixture();
    let (_, report) = json(td.path(), &["--fail-on", "none"]);
    assert_eq!(report["schema"], 6);
    let findings = report["findings"].as_array().unwrap();
    let impact_of = |key: &str| findings.iter().find(|f| f["key"] == key).unwrap()["impact"].as_u64().unwrap();
    let targets = report["targets"].as_array().unwrap();
    assert!(!targets.is_empty(), "{report}");
    for t in targets {
        let causes: u64 = t["causes"].as_array().unwrap().iter().map(|k| impact_of(k.as_str().unwrap())).sum();
        assert!(t["score"].as_u64().unwrap() >= causes, "a target's score sums its causes and the findings inside it");
    }
    let scores: Vec<u64> = targets.iter().map(|t| t["score"].as_u64().unwrap()).collect();
    assert!(scores.windows(2).all(|w| w[0] >= w[1]), "{scores:?}");
    let clusters: Vec<u64> = report["clusters"].as_array().unwrap().iter().map(|c| c["score"].as_u64().unwrap()).collect();
    assert!(clusters.windows(2).all(|w| w[0] >= w[1]), "{clusters:?}");
    let moves = report["moves"].as_array().unwrap();
    let score = |index: usize| {
        let row = &moves[index]["score"];
        let score = impact::Score {
            band: row["band"].as_u64().unwrap(),
            value: row["value"].as_u64().unwrap(),
            expense: row["expense"].as_u64().unwrap(),
            source: row["source"].as_str().unwrap().to_owned(),
        };
        assert_eq!(moves[index]["roi"], score.value / score.expense);
        (score, std::cmp::Reverse(index))
    };
    let roots: Vec<_> =
        report["plan"]["groups"].as_array().unwrap().iter().map(|g| score(g[0]["move"].as_u64().unwrap() as usize)).collect();
    assert!(roots.windows(2).all(|w| w[0] >= w[1]), "{roots:?}");
    for m in moves {
        let cured: u64 = m["clears"].as_array().unwrap().iter().map(|k| impact_of(k.as_str().unwrap())).sum();
        assert_eq!(m["value"].as_u64().unwrap(), cured, "a move's value is the impact it cures");
    }
    let by_priority: Vec<Priority> = findings
        .iter()
        .filter(|f| f["lane"] == "local")
        .map(|f| match f["priority"].as_str().unwrap() {
            "P1" => Priority::P1,
            "P2" => Priority::P2,
            "P3" => Priority::P3,
            _ => Priority::P4,
        })
        .collect();
    assert!(by_priority.windows(2).all(|w| w[0] <= w[1]), "local findings stay grouped by priority");
}

#[test]
fn json_is_identical_across_runs() {
    let td = repo_fixture();
    let normalize = |mut v: serde_json::Value| {
        if let Some(budget) = v.pointer_mut("/plan/budget").and_then(serde_json::Value::as_object_mut) {
            budget.insert("analysis_ms".into(), serde_json::json!(0));
            budget.insert("planning_ms".into(), serde_json::json!(0));
        }
        v
    };
    let first = normalize(json(td.path(), &["--fail-on", "none"]).1);
    for _ in 0..2 {
        assert_eq!(normalize(json(td.path(), &["--fail-on", "none"]).1), first);
    }
}
