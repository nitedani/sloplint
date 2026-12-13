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
#[path = "../src/targets.rs"]
mod targets;
#[path = "../src/update.rs"]
mod update;
#[path = "../src/view.rs"]
mod view;
#[path = "../src/workspace.rs"]
mod workspace;

use config::{Filters, Policy};
use finding::{Finding, Span};
use model::{Program, RepoPath};
use snapshot::Snapshot;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::process::Command;
use std::sync::Arc;

const PKG: (&str, &str) =
    ("package.json", r#"{ "name": "app", "private": true, "type": "module", "main": "src/main.ts" }"#);
const TSCONFIG: (&str, &str) = ("tsconfig.json", r#"{ "compilerOptions": { "strict": true } }"#);

fn policy(snapshot: &Snapshot) -> Policy {
    Policy::load(snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap()
}

fn apply(base: &Snapshot, set: &[(&str, &str)], remove: &[&str]) -> Snapshot {
    let mut changes: BTreeMap<RepoPath, Option<Arc<str>>> = BTreeMap::new();
    for &(path, text) in set {
        changes.insert(RepoPath::new(path), Some(Arc::from(text)));
    }
    for &path in remove {
        changes.insert(RepoPath::new(path), None);
    }
    base.with_changes(&changes).unwrap()
}

type FindingRecord = (String, &'static str, RepoPath, Span, u32, String);

fn record(findings: &[Finding]) -> Vec<FindingRecord> {
    let mut rows: Vec<FindingRecord> = findings
        .iter()
        .map(|f| (f.key().as_str().to_owned(), f.rule.name(), f.path.clone(), f.span, f.measure, f.message.clone()))
        .collect();
    rows.sort();
    rows
}

fn assert_rebuild_equals_build(base: &Program, edited: &Snapshot, changed: &[&str]) -> Program {
    let edited_policy = policy(edited);
    let (cold_prog, cold_raw) = program::build(edited, &edited_policy).unwrap();
    let cold_raw_rec = record(&cold_raw);
    let changed_set: BTreeSet<RepoPath> = changed.iter().map(|p| RepoPath::new(*p)).collect();
    let (warm_prog, warm_raw) = program::rebuild(base, edited, &edited_policy, &changed_set).unwrap();

    assert_eq!(record(&warm_raw), cold_raw_rec, "raw findings mismatch with changed hint {changed:?}");
    let cold_gated = gate::gate(&cold_prog, cold_raw, &edited_policy);
    let warm_gated = gate::gate(&warm_prog, warm_raw, &edited_policy);
    assert_eq!(record(&warm_gated), record(&cold_gated), "gated findings mismatch with changed hint {changed:?}");

    assert_eq!(warm_prog.files.len(), cold_prog.files.len());
    for (w, c) in warm_prog.files.iter().zip(&cold_prog.files) {
        assert_eq!(w.path, c.path);
        assert_eq!(w.oracle_types, c.oracle_types, "oracle_types mismatch in {}", w.path);
    }
    assert_eq!(warm_prog.summaries, cold_prog.summaries, "summaries mismatch");
    assert_eq!(warm_prog.docs.len(), cold_prog.docs.len(), "docs count mismatch");
    assert_eq!(warm_prog.evolution.blobs_read, cold_prog.evolution.blobs_read);
    assert_eq!(warm_prog.evolution.blobs_skipped, cold_prog.evolution.blobs_skipped);
    assert_eq!(warm_prog.evolution.lineages.len(), cold_prog.evolution.lineages.len());
    assert_eq!(warm_prog.installed.library.entries, cold_prog.installed.library.entries);
    assert_eq!(warm_prog.installed.library.summaries, cold_prog.installed.library.summaries);

    // An empty hint set must still yield the exact same result as a cold build.
    let (unhinted_prog, unhinted_raw) = program::rebuild(base, edited, &edited_policy, &BTreeSet::new()).unwrap();
    assert_eq!(record(&unhinted_raw), cold_raw_rec, "raw findings mismatch without hint");
    assert_eq!(unhinted_prog.summaries, cold_prog.summaries);

    warm_prog
}

#[test]
fn rebuild_matches_build_on_editing_existing_ts_file_and_docs() {
    let base_snap = Snapshot::from_texts(&[
        PKG,
        TSCONFIG,
        ("README.md", "# Notes\n\n| a | b |\n| --- |\n| 1 | 2 |\n"),
        ("src/source.ts", "export function getValue(): string { return 'ok' }\n"),
        ("src/main.ts", "import { getValue } from './source'\nexport function main() { return getValue().length }\n"),
    ]);
    let (base, _) = program::build(&base_snap, &policy(&base_snap)).unwrap();

    // Edit an existing .ts file while Markdown docs remain untouched.
    let edited_ts = apply(&base_snap, &[("src/source.ts", "export function getValue(): string | null { return null }\n")], &[]);
    let after_ts = assert_rebuild_equals_build(&base, &edited_ts, &["src/source.ts"]);

    // Edit the Markdown doc while .ts files remain untouched.
    let edited_md = apply(&edited_ts, &[("README.md", "# Notes\n\n| a | b |\n| --- | --- |\n| 1 | 2 |\n")], &[]);
    assert_rebuild_equals_build(&after_ts, &edited_md, &["README.md"]);
}

#[test]
fn rebuild_matches_build_on_adding_new_ts_file_like_split_module() {
    let base_snap = Snapshot::from_texts(&[
        PKG,
        TSCONFIG,
        ("src/main.ts", "import { work } from './worker'\nexport function run(x: string) { return work(x) }\n"),
        (
            "src/worker.ts",
            "function format(x: string) { return x.trim().toUpperCase() }\nexport function work(x: string) { return format(x) }\n",
        ),
    ]);
    let (base, _) = program::build(&base_snap, &policy(&base_snap)).unwrap();

    // Add a new file alphabetically before existing files so all FileIds shift.
    let split = apply(
        &base_snap,
        &[
            ("src/a_format.ts", "export function format(x: string) { return x.trim().toUpperCase() }\n"),
            ("src/worker.ts", "import { format } from './a_format'\nexport function work(x: string) { return format(x) }\n"),
        ],
        &[],
    );
    assert_rebuild_equals_build(&base, &split, &["src/a_format.ts", "src/worker.ts"]);
}

#[test]
fn rebuild_matches_build_on_deleting_unused_ts_file() {
    let base_snap = Snapshot::from_texts(&[
        PKG,
        TSCONFIG,
        ("src/a_unused.ts", "export function neverCalled(x: number) { return x + 1 }\n"),
        ("src/main.ts", "import { helper } from './z_helper'\nexport function run(n: number) { return helper(n) }\n"),
        ("src/z_helper.ts", "export function helper(n: number) { return n * 2 }\n"),
    ]);
    let (base, _) = program::build(&base_snap, &policy(&base_snap)).unwrap();

    let deleted = apply(&base_snap, &[], &["src/a_unused.ts"]);
    assert_rebuild_equals_build(&base, &deleted, &["src/a_unused.ts"]);
}

#[test]
fn rebuild_matches_build_on_adding_and_removing_functions() {
    let base_snap = Snapshot::from_texts(&[
        PKG,
        TSCONFIG,
        ("src/a.ts", "export function first(x: number) { return x + 1 }\n"),
        ("src/main.ts", "import { first } from './a'\nexport function run(x: number) { return first(x) }\n"),
    ]);
    let (base, _) = program::build(&base_snap, &policy(&base_snap)).unwrap();

    // Add a function in src/a.ts (shifting FunctionIds in src/main.ts).
    let added_fn = apply(
        &base_snap,
        &[(
            "src/a.ts",
            "export function zero(x: number) { return x * 2 }\nexport function first(x: number) { return zero(x) + 1 }\n",
        )],
        &[],
    );
    let after_add = assert_rebuild_equals_build(&base, &added_fn, &["src/a.ts"]);

    // Remove the added function again.
    let removed_fn = apply(&added_fn, &[("src/a.ts", "export function first(x: number) { return x + 1 }\n")], &[]);
    assert_rebuild_equals_build(&after_add, &removed_fn, &["src/a.ts"]);
}

#[test]
fn rebuild_matches_build_on_state_machine_and_unrelated_edits() {
    let sending = "export interface Sending {\n  sent?: string\n  start?: { prompt: string; title: string }\n  unsent?: string\n}\n\n\
         export async function send(sessions: string[], text: string): Promise<Sending> {\n  for (const session of sessions) {\n    \
         try {\n      await fetch(session)\n      return { sent: session }\n    } catch (error) {\n      return { unsent: String(error) }\n    }\n  }\n  \
         return { start: { prompt: text, title: 'Design' } }\n}\n";
    let main = "import { send } from './sending'\nimport { util } from './z_unrelated'\n\n\
         export async function run() {\n  const s = await send(['a'], 'hi')\n  return (s.sent ?? s.unsent ?? s.start?.title ?? '') + util(1)\n}\n";
    let unrelated = "export function util(n: number) { return String(n) }\n";

    let base_snap = Snapshot::from_texts(&[
        PKG,
        TSCONFIG,
        ("src/main.ts", main),
        ("src/sending.ts", sending),
        ("src/z_unrelated.ts", unrelated),
    ]);
    let (base, _) = program::build(&base_snap, &policy(&base_snap)).unwrap();

    // 1. Edit an unrelated file that does not import the state machine.
    let edit_unrelated = apply(&base_snap, &[("src/z_unrelated.ts", "export function util(n: number) { return String(n + 1) }\n")], &[]);
    let after_unrelated = assert_rebuild_equals_build(&base, &edit_unrelated, &["src/z_unrelated.ts"]);

    // 2. Add a new unrelated file alphabetically before src/sending.ts (shifts FileIds of MachineIndex).
    let add_unrelated = apply(&after_unrelated.snapshot, &[("src/a_extra.ts", "export const EXTRA = 42\n")], &[]);
    let after_add = assert_rebuild_equals_build(&after_unrelated, &add_unrelated, &["src/a_extra.ts"]);

    // 3. Edit a file participating in the state machine so a slot becomes mutated (opens the slot).
    let mutating_main = "import { send } from './sending'\nimport { util } from './z_unrelated'\n\n\
         export async function run() {\n  const s = await send(['a'], 'hi')\n  s.sent = 'forced'\n  return (s.sent ?? s.unsent ?? s.start?.title ?? '') + util(1)\n}\n";
    let edit_machine_user = apply(&after_add.snapshot, &[("src/main.ts", mutating_main)], &[]);
    assert_rebuild_equals_build(&after_add, &edit_machine_user, &["src/main.ts"]);
}

fn git(dir: &Path, args: &[&str]) {
    let out = Command::new("git").current_dir(dir).args(args).output().unwrap();
    assert!(out.status.success(), "git {:?} failed: {}", args, String::from_utf8_lossy(&out.stderr));
}

#[test]
fn rebuild_matches_build_with_git_evolution_history() {
    let td = tempfile::tempdir().unwrap();
    let dir = td.path();
    git(dir, &["init", "-q", "-b", "main"]);
    git(dir, &["config", "user.email", "test@example.com"]);
    git(dir, &["config", "user.name", "Test"]);

    let write_and_commit = |rel: &str, text: &str, msg: &str| {
        let full = dir.join(rel);
        fs::create_dir_all(full.parent().unwrap()).unwrap();
        fs::write(&full, text).unwrap();
        git(dir, &["add", "-A"]);
        git(dir, &["commit", "-q", "-m", msg]);
    };

    fs::write(dir.join("package.json"), PKG.1).unwrap();
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(dir.join("src/other.ts"), "export function other(x: number) { return x + 1 }\n").unwrap();
    let loader = |guards: &[&str]| {
        let gs: String = guards.iter().map(|g| format!("  {g}\n")).collect();
        format!(
            "export function load(read: (p: string) => string, p: string) {{\n{gs}  const text = read(p)\n  return text.trim()\n}}\n"
        )
    };
    write_and_commit("src/load.ts", &loader(&[]), "init");
    write_and_commit("src/load.ts", &loader(&["if (!p) return ''"]), "guard 1");
    write_and_commit("src/load.ts", &loader(&["if (!p) return ''", "if (p.endsWith('/')) return ''"]), "guard 2");
    write_and_commit(
        "src/load.ts",
        &loader(&["if (!p) return ''", "if (p.endsWith('/')) return ''", "if (p.startsWith('http')) return ''"]),
        "guard 3",
    );

    let mut base_snap = Snapshot::from_worktree(&snapshot::locate(dir).unwrap()).unwrap();
    base_snap.history = history::load(dir, "HEAD", None);
    let (base, _) = program::build(&base_snap, &policy(&base_snap)).unwrap();
    assert!(base.evolution.blobs_read > 0);

    // 1. Edit an unrelated file (history untouched, load.ts untouched).
    let edit_other = apply(&base_snap, &[("src/other.ts", "export function other(x: number) { return x + 2 }\n")], &[]);
    let after_other = assert_rebuild_equals_build(&base, &edit_other, &["src/other.ts"]);

    // 2. Edit src/load.ts itself (head text changes while git history stays the same).
    let edit_load = apply(&after_other.snapshot, &[("src/load.ts", &loader(&["if (!p) return ''"]))], &[]);
    assert_rebuild_equals_build(&after_other, &edit_load, &["src/load.ts"]);
}

#[test]
fn rebuild_matches_build_with_installed_node_modules() {
    let td = tempfile::tempdir().unwrap();
    let dir = td.path();
    let lib = dir.join("node_modules/mylib");
    fs::create_dir_all(&lib).unwrap();
    fs::write(lib.join("package.json"), r#"{ "name": "mylib", "main": "index.js" }"#).unwrap();
    fs::write(lib.join("index.js"), "exports.assign = function (target, value) { target.value = value }\n").unwrap();
    fs::write(dir.join("package.json"), PKG.1).unwrap();
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(
        dir.join("src/app.ts"),
        "import { assign } from 'mylib'\nexport function setIt(o: { value?: number }) { assign(o, 1) }\n",
    )
    .unwrap();
    fs::write(dir.join("src/helper.ts"), "export function helper(x: number) { return x + 1 }\n").unwrap();

    let base_snap = Snapshot::from_worktree(&snapshot::locate(dir).unwrap()).unwrap();
    let (base, _) = program::build(&base_snap, &policy(&base_snap)).unwrap();
    assert_eq!(base.installed.library.entries.len(), 1);

    // 1. Edit an unrelated file.
    let edit_helper = apply(&base_snap, &[("src/helper.ts", "export function helper(x: number) { return x + 2 }\n")], &[]);
    let after_helper = assert_rebuild_equals_build(&base, &edit_helper, &["src/helper.ts"]);

    // 2. Add a file alphabetically before src/app.ts (shifts FileIds and FunctionIds in LibrarySummaries).
    let add_file = apply(&after_helper.snapshot, &[("src/a_first.ts", "export function alpha(x: number) { return x }\n")], &[]);
    let after_add = assert_rebuild_equals_build(&after_helper, &add_file, &["src/a_first.ts"]);

    // 3. Edit the disk node_modules file and verify rebuild detects the change.
    fs::write(lib.join("index.js"), "exports.assign = function (target, value) { return target.value + value }\n").unwrap();
    assert_rebuild_equals_build(&after_add, &add_file, &[]);
}
