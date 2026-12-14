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

use config::{Filters, Policy};
use model::{Program, RepoPath};
use plan::patch::{FileOp, Patch, materialize};
use plan::{Board, Edit, PlanCx};
use snapshot::Snapshot;
use std::fs;
use std::io::Write;
use std::process::{Command, Stdio};

const APP: (&str, &str) = ("package.json", r#"{"private":true,"name":"app","main":"src/main.ts","type":"module"}"#);

fn analyze(files: &[(&str, &str)]) -> (Program, Policy, Vec<diff::Reported>) {
    let snapshot = Snapshot::from_texts(files);
    let policy = policy(&snapshot);
    let a = program::analyze(&snapshot, &policy).unwrap();
    let reported = diff::full_scan(&a.program, a.findings, &policy);
    (a.program, policy, reported)
}
fn policy(s: &Snapshot) -> Policy {
    Policy::load(s, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap()
}
fn targets() -> targets::Targets {
    targets::Targets { list: Vec::new(), of: Vec::new(), health: None }
}

fn keys(s: &Snapshot) -> Vec<(String, u32, finding::Span)> {
    let a = program::analyze(s, &policy(s)).unwrap();
    let mut keys: Vec<_> = a.findings.into_iter().map(|f| (f.key().as_str().to_string(), f.measure, f.span)).collect();
    keys.sort();
    keys
}

/// Apply the same bytes via independent paths. The directory has no git history and
/// shares no parser, resolver, Policy, or Program with the in-memory revision.
fn replay(base: &Snapshot, patch: &Patch) -> Snapshot {
    let dir = tempfile::tempdir().unwrap();
    for (path, text) in base.texts() {
        let dest = dir.path().join(path.as_str());
        fs::create_dir_all(dest.parent().unwrap()).unwrap();
        fs::write(dest, text.as_bytes()).unwrap();
    }
    let overlay = patch.apply(base).unwrap();
    assert!(!patch.files.is_empty());
    let mut git =
        Command::new("git").args(["apply", "--whitespace=nowarn", "-"]).current_dir(dir.path()).stdin(Stdio::piped()).spawn().unwrap();
    let mut input = git.stdin.take().unwrap();
    for c in &patch.files {
        assert_eq!(base.text(&c.path), c.before.as_ref());
        input.write_all(c.unified.as_bytes()).unwrap();
    }
    drop(input);
    assert!(git.wait().unwrap().success(), "{patch:#?}");
    for c in &patch.files {
        let path = dir.path().join(c.path.as_str());
        assert_eq!(fs::read_to_string(path).ok().as_deref(), c.after.as_deref());
    }
    let disk = Snapshot::from_worktree(&snapshot::locate(dir.path()).unwrap()).unwrap();
    assert_eq!(disk.paths(), overlay.paths());
    for path in disk.paths() {
        assert_eq!(disk.text(path), overlay.text(path));
    }
    let actual = keys(&disk);
    let before = program::analyze(base, &policy(base)).unwrap();
    let policy = policy(&overlay);
    let paths = patch.files.iter().map(|f| f.path.clone()).collect();
    let (rebuilt, raw) = program::rebuild(&before.program, &overlay, &policy, &paths).unwrap();
    let mut findings: Vec<_> =
        gate::gate(&rebuilt, raw, &policy).into_iter().map(|f| (f.key().as_str().to_string(), f.measure, f.span)).collect();
    findings.sort();
    assert_eq!(actual, findings);
    assert_eq!(actual, keys(&overlay));
    assert!(!actual.iter().any(|(key, ..)| key.starts_with("parse-error:")), "{patch:#?}");
    assert!(patch.apply(&overlay).is_err());
    let restored = Patch::between(&overlay, base).unwrap().apply(&overlay).unwrap();
    assert_eq!(restored.paths(), base.paths());
    for path in base.paths() {
        assert_eq!(restored.text(path), base.text(path));
    }
    overlay
}

fn decl(p: &Program, name: &str) -> usize {
    (0..p.symbols.decls.len()).find(|&d| p.decl(d).names.iter().any(|n| n == name)).unwrap()
}

#[test]
fn replay_cycle_split_and_inversion() {
    let (p, _, _) = analyze(&[
        APP,
        ("src/main.ts", "import { get } from './a'\nconsole.log(get())\n"),
        (
            "src/a.ts",
            "import { read } from './b'\nimport type { Item } from './type'\n/** keep this */\nexport function value(x: Item) { return x.n }\nexport function get() { return read() }\n",
        ),
        ("src/b.ts", "import { value } from './a'\nexport function read() { return value({ n: 1 }) }\n"),
        ("src/type.ts", "export type Item = { n: number }\n"),
    ]);
    let target = decl(&p, "value");
    let user = decl(&p, "read");
    let from = p.symbols.decls[target].0;
    for to in [p.files.len(), p.symbols.decls[user].0] {
        let patch = materialize(&p, &[Edit::Move { decls: vec![target], from, to }]).unwrap();
        let after = replay(&p.snapshot, &patch);
        let moved = after.text(&patch.mapping[&target]).unwrap();
        assert!(moved.contains("/** keep this */\nexport function value") && moved.contains("import type { Item }"), "{moved}");
        if to == p.files.len() {
            assert!(patch.files.iter().any(|f| f.unified.starts_with("--- /dev/null")));
        }
        assert!(!keys(&after).iter().any(|(k, ..)| k.starts_with("module-cycle:")));
    }
    let patch = materialize(&p, &[Edit::Invert { user, target }]).unwrap();
    let after = replay(&p.snapshot, &patch);
    assert!(after.text(&RepoPath::new("src/b.ts")).unwrap().contains("read(value: typeof import("));
    assert!(after.text(&RepoPath::new("src/a.ts")).unwrap().contains("read(value)"));
}

#[test]
fn replay_retarget_and_cut_keep_sibling_type_and_effect() {
    let (p, _, _) = analyze(&[
        APP,
        ("src/main.ts", "import { id as get, type Item } from './barrel'\nconst item: Item = { n: get() }\nconsole.log(item)\n"),
        ("src/barrel.ts", "export { id } from './helper'\nexport type Item = { n: number }\nconsole.log('init')\n"),
        ("src/helper.ts", "export function id() { return 1 }\n"),
    ]);
    let file = |s| p.file(&RepoPath::new(s)).unwrap();
    let importer = file("src/main.ts");
    let via = file("src/barrel.ts");
    let patch = materialize(&p, &[Edit::Retarget { importer, via, decls: vec![decl(&p, "id")] }, Edit::CutImport { file: via, import: 0 }])
        .unwrap();
    let after = replay(&p.snapshot, &patch);
    let main = after.text(&p.files[importer].path).unwrap();
    assert!(main.contains("id as get } from './helper'") && main.contains("type Item") && main.contains("'./barrel'"), "{main}");
    assert!(after.text(&p.files[via].path).unwrap().contains("console.log('init')"));
}

#[test]
fn replay_delete_and_rewrite_preserve_initializer_and_asi() {
    let (p, _, _) = analyze(&[
        APP,
        (
            "src/main.ts",
            "console.log('begin')\nconst unused = run()\n;[1].forEach(console.log)\nfunction run() { console.log('once'); return 3 }\n",
        ),
    ]);
    let patch = materialize(&p, &[Edit::Delete { decls: vec![decl(&p, "unused")] }]).unwrap();
    let after = replay(&p.snapshot, &patch);
    let text = after.text(&RepoPath::new("src/main.ts")).unwrap();
    assert!(text.contains(";(run());\n;[1]"), "{text}");
    let (p, _, _) = analyze(&[("src/a.ts", "export const x = 1\r\n")]);
    let patch =
        materialize(&p, &[Edit::Rewrite { file: 0, span: finding::Span { start: 0, end: 7, line: 1, column: 1 }, text: String::new() }])
            .unwrap();
    assert_eq!(replay(&p.snapshot, &patch).text(&p.files[0].path).unwrap().as_ref(), "const x = 1\r\n");
}

#[test]
fn replay_delete_export_checks_the_entire_class() {
    let (p, policy, r) = analyze(&[
        APP,
        ("src/main.ts", "import { ready } from './client'\nconsole.log(ready())\n"),
        (
            "src/client.ts",
            "export class Client {\n  available = true\n  // one\n  // two\n  // three\n  // four\n  // five\n  ready() { return this.available }\n}\nexport function ready() { return new Client().ready() }\n",
        ),
    ]);
    let aim = r.iter().position(|f| f.finding.rule.name() == "unused-export").unwrap();
    let file = p.file(&r[aim].finding.path).unwrap();
    let bare = Patch::from_ops(&p.snapshot, vec![FileOp::Replace(p.files[file].path.clone(), 0..7, "".into())]).unwrap();
    assert!(r.iter().all(|f| f.finding.rule.name() != "long-comment"));
    let after = replay(&p.snapshot, &bare);
    assert!(keys(&after).iter().any(|(key, _, span)| key.starts_with("long-comment:") && span.line == 3));
    let (_, raw) = program::build(&p.snapshot, &policy).unwrap();
    let plan = plan::run(&p, &policy, &r, &targets(), raw);
    assert!(plan.moves.iter().all(|m| !m.clears.contains(&aim)));
    assert!(
        plan.advice.iter().any(|a| a.aims.contains(&aim) && a.classification == "real_regression" && a.reason.contains("long-comment")),
        "{:?}",
        plan.advice
    );
}

fn demand(files: &[(&str, &str)], rule: &str) {
    let (p, policy, r) = analyze(files);
    let aim = r.iter().position(|f| f.finding.rule.name() == rule).unwrap_or_else(|| panic!("{rule} absent"));
    let targets = targets();
    let cx = PlanCx { program: &p, policy: &policy, reported: &r, targets: &targets, budget: crate::plan::Budget::unlimited() };
    let board = Board::new(&p);
    let proposal =
        plan::GENERATORS.iter().flat_map(|g| g.seeds(&cx).into_iter().chain(g.on(&board, &cx))).find(|m| m.aims.contains(&aim)).unwrap();
    let patch = materialize(&p, &proposal.edits).unwrap_or_else(|e| panic!("{rule} {e:?}: {proposal:#?}"));
    if let [Edit::Unite { file, .. }] = proposal.edits.as_slice() {
        let mut edits = proposal.edits.clone();
        let change = &patch.files[0];
        let before = change.before.as_deref().unwrap();
        edits.push(Edit::Rewrite {
            file: *file,
            span: finding::Span { start: 0, end: before.len() as u32, line: 1, column: 1 },
            text: change.after.as_deref().unwrap().into(),
        });
        let atomic = materialize(&p, &edits).unwrap();
        assert_eq!(atomic.ops.len(), 1);
        assert_eq!(atomic.files[0].after, change.after);
    }
    let after = replay(&p.snapshot, &patch);
    assert!(!keys(&after).iter().any(|(k, ..)| k == r[aim].finding.key().as_str()), "{rule}: {patch:#?}");
}

#[test]
fn replay_closed_signature_prop_and_member() {
    let cases = [
        (
            "speculative-option",
            "export function wrap(x: number, tag?: string) { return tag ?? String(x) }\n",
            "import { wrap } from './lib'\nfunction main() { return [wrap(1),wrap(2),wrap(3)] }\nmain()\n",
        ),
        (
            "dead-default",
            "export function wrap(x: number, n: number = 2) { return n+x }\n",
            "import { wrap } from './lib'\nfunction main() { return [wrap(1,3),wrap(2,4),wrap(3,5)] }\nmain()\n",
        ),
        (
            "write-only-field",
            "interface Row {\n id: number\n stamp?: number\n}\nexport function rows(i: number): Row[] { return [{ id: i, stamp: i }] }\n",
            "import { rows } from './lib'\nconsole.log(rows(0).map(row => row.id))\n",
        ),
        (
            "phantom-option-member",
            "interface Options {\n level?: string\n color?: boolean\n}\nexport function log(text: string, { level = 'info', color = false }: Options = {}) { return color ? level : text }\n",
            "import { log } from './lib'\nfunction main() { log('a', { level: 'warn' }); log('b', {}); log('c') }\nmain()\n",
        ),
    ];
    for (rule, lib, main) in cases {
        demand(&[APP, ("src/lib.ts", lib), ("src/main.ts", main)], rule);
    }
    demand(
        &[
            APP,
            ("src/main.ts", "import { page } from './page'\npage()\n"),
            (
                "src/page.tsx",
                "import { Card } from './Card'\nexport function page() { return <><Card title='a' /><Card title='b' /><Card title='c' /></> }\n",
            ),
            ("src/Card.tsx", "export function Card({ title, note }: { title: string; note?: string }) { return <p>{title}{note}</p> }\n"),
        ],
        "unpassed-prop",
    );
}

#[test]
fn replay_duplicate() {
    let body = "(key: string) {\n  const parts = key.split(':')\n  const head = parts[0] ?? ''\n  const tail = parts.slice(1).join(':')\n  const left = head.trim().toLowerCase()\n  const right = tail.trim().toUpperCase()\n  return left + '/' + right\n}\n";
    demand(
        &[
            APP,
            ("src/a.ts", &format!("export function fromA{body}")),
            ("src/b.ts", &format!("export function fromB{body}")),
            ("src/main.ts", "import { fromA } from './a'\nimport { fromB } from './b'\nconsole.log(fromA('a'),fromB('b'))\n"),
        ],
        "duplicate-code",
    );
}

#[test]
fn replay_preimage_digest_rename_and_collision() {
    let s = Snapshot::from_texts(&[("a.ts", "one"), ("b.ts", "two")]);
    let a = RepoPath::new("a.ts");
    let mut patch =
        Patch::from_ops(&s, vec![FileOp::Rename(a.clone(), RepoPath::new("c.ts")), FileOp::Remove(RepoPath::new("b.ts"))]).unwrap();
    let head = replay(&s, &patch);
    assert!(head.text(&a).is_none());
    *patch.preimage.get_mut(&a).unwrap() ^= 1;
    assert!(patch.apply(&s).is_err());
    assert!(Patch::from_ops(&s, vec![FileOp::Create(RepoPath::new("A.ts"), "bad".into())]).is_err());
    assert!(Patch::from_ops(&s, vec![FileOp::Replace(a.clone(), 0..2, "x".into()), FileOp::Replace(a, 1..3, "y".into())]).is_err());
}

const REPLY: &str = "export interface Reply {\n  ok: boolean\n  data?: string\n  error?: string\n}\n";
const USES_REPLIES: &str = "import { load } from './a'\nimport { fail } from './b'\nimport { empty } from './c'\nimport { retry } from './d'\n\n\
    const replies = [load(), fail(), empty, retry()]\nexport const said = replies.map((r) => (r.ok ? r.data : r.error))\n";

/// `Reply` declared in `types.ts` and built in four other files.
fn replies() -> Vec<(&'static str, String)> {
    vec![
        ("package.json", APP.1.to_string()),
        ("src/main.ts", USES_REPLIES.to_string()),
        ("src/types.ts", REPLY.to_string()),
        (
            "src/a.ts",
            "import type { Reply } from './types'\n\nexport function load(): Reply {\n  return { ok: true, data: 'x' }\n}\n".to_string(),
        ),
        (
            "src/b.ts",
            "import type { Reply } from './types'\n\nexport function fail(): Reply {\n  return { ok: false, error: 'boom' }\n}\n"
                .to_string(),
        ),
        ("src/c.ts", "import type { Reply } from './types'\n\nexport const empty: Reply = { ok: true }\n".to_string()),
        ("src/d.ts", "import type { Reply } from './types'\n\nexport function retry(): Reply {\n  return { ok: false }\n}\n".to_string()),
    ]
}

#[test]
fn replay_object_union_with_constructors_in_other_modules() {
    let files = replies();
    let files: Vec<_> = files.iter().map(|(p, s)| (*p, s.as_str())).collect();
    demand(&files, "impossible-states");
}

#[test]
fn replay_keyword_removal_credits_the_export_outside_the_edit() {
    let (p, policy, r) = analyze(&[
        APP,
        ("src/main.ts", "import { get } from './values'\nconsole.log(get())\n"),
        ("src/values.ts", "export const privateValue = 1\nexport function get() { return privateValue }\n"),
    ]);
    let aim = r.iter().position(|f| f.finding.rule.name() == "unused-export").unwrap();
    let (_, raw) = program::build(&p.snapshot, &policy).unwrap();
    let plan = plan::run(&p, &policy, &r, &targets(), raw);
    let id = plan.moves.iter().position(|m| m.clears.contains(&aim)).unwrap_or_else(|| panic!("{:?}", plan.advice));
    let [FileOp::Replace(_, range, _)] = &plan.patches[id].ops[..] else { panic!() };
    assert!(range.end < r[aim].finding.span.start as usize);
    assert!(plan.endstate.included.contains(&id));
    let after = replay(&p.snapshot, &plan.endstate.patch);
    assert!(!keys(&after).iter().any(|(key, ..)| key.starts_with("unused-export:")));
}

#[test]
fn replay_empty_files_spaces_crlf_and_nested_collisions() {
    let a = RepoPath::new("a file.ts");
    let b = RepoPath::new("b file.ts");
    let s = Snapshot::from_texts(&[("a file.ts", ""), ("c.ts", "const name='λ'\r\nconsole.log(name)")]);
    let patch = Patch::from_ops(&s, vec![FileOp::Rename(a, b), FileOp::Replace(RepoPath::new("c.ts"), 12..14, "雪".into())]).unwrap();
    replay(&s, &patch);
    let at = |s: &str| FileOp::Create(RepoPath::new(s), "".into());
    assert!(Patch::from_ops(&s, vec![at("A FILE.TS/child.ts")]).is_err());
    assert!(Patch::from_ops(&s, vec![at("dir"), at("dir/child.ts")]).is_err());
}

#[test]
fn replay_three_deletions_need_a_remaining_reader() {
    let (p, policy, r) = analyze(&[
        APP,
        ("src/main.ts", "import { get } from './values'\nimport { read } from './other'\nconsole.log(get(), read())\n"),
        (
            "src/values.ts",
            "const shared = 1\nexport function a() { return shared }\nexport function b() { return shared + 1 }\nexport function c() { return shared + 2 }\nexport function get() { return 7 }\n",
        ),
        ("src/other.ts", "export const spare = 2\nexport function read() { return 9 }\n"),
    ]);
    let (_, raw) = program::build(&p.snapshot, &policy).unwrap();
    let plan = plan::run(&p, &policy, &r, &targets(), raw);
    let readers: Vec<_> = plan
        .patches
        .iter()
        .enumerate()
        .filter(|(_, patch)| patch.files.iter().any(|f| f.path.as_str() == "src/values.ts"))
        .map(|(i, _)| i)
        .collect();
    assert_eq!(readers.len(), 3, "{:?}", plan.advice);
    for &omit in &readers {
        let ops = readers.iter().copied().filter(|i| *i != omit).flat_map(|i| plan.patches[i].ops.clone()).collect();
        let patch = Patch::from_ops(&p.snapshot, ops).unwrap();
        assert!(!keys(&patch.apply(&p.snapshot).unwrap()).iter().any(|(k, ..)| k.starts_with("unused-binding:")));
    }
    assert!(plan.dag.forbidden.iter().any(|f| f.all == readers && f.absent.is_empty()), "{:?}", plan.dag.forbidden);
    assert_eq!(plan.endstate.included.len(), 3);
    assert_eq!(plan.endstate.included.iter().filter(|id| readers.contains(id)).count(), 2);
    assert!(plan.endstate.verified_zero_regressions);
    replay(&p.snapshot, &plan.endstate.patch);
}

#[test]
fn replay_named_and_inline_records_and_literal_unions() {
    let a = "export interface Box { x: number; y: number; w: number; h: number }\nexport function width(box: Box) { return box.w }\n";
    let anon = "export function width(box: { x: number; y: number; w: number; h: number }) { return box.w }\n";
    let b = "export function height(box: { x: number; y: number; w: number; h: number }) { return box.h }\n";
    for src in [a, anon] {
        demand(
            &[
                APP,
                ("src/a.ts", src),
                ("src/b.ts", b),
                ("src/main.ts", "import { width } from './a'\nimport { height } from './b'\nconsole.log(width, height)\n"),
            ],
            "duplicate-type-shape",
        );
    }
    demand(
        &[
            APP,
            ("src/a.ts", "export type Phase = 'start' | 'finish' | 'cancel'\n"),
            ("src/b.ts", "export type Event = 'start' | 'finish' | 'cancel'\n"),
            (
                "src/main.ts",
                "import type { Phase } from './a'\nimport type { Event } from './b'\nexport function event(p: Phase): Event { return p }\n",
            ),
        ],
        "duplicate-union",
    );
}

#[test]
fn replay_move_redirects_a_listed_alias_without_a_dead_facade() {
    let (p, _, _) = analyze(&[
        APP,
        ("src/main.ts", "import { read } from './b'\nconsole.log(read())\n"),
        ("src/a.ts", "export { value as get, helper }\nfunction value() { return 1 }\nfunction helper() { return 2 }\n"),
        ("src/b.ts", "import { get, helper } from './a'\nexport function read() { return get() + helper() }\n"),
    ]);
    let d = decl(&p, "value");
    let from = p.symbols.decls[d].0;
    let patch = materialize(&p, &[Edit::Move { decls: vec![d], from, to: p.files.len() }]).unwrap();
    let after = replay(&p.snapshot, &patch);
    let at = |path| after.text(&RepoPath::new(path)).unwrap().as_ref();
    assert!(!at("src/a.ts").contains("value"));
    assert!(at("src/a.ts").contains("helper"));
    assert!(at("src/b.ts").contains("value as get"), "{patch:#?}");
    assert!(!keys(&after).iter().any(|(k, ..)| k.starts_with("unused-export:") || k.starts_with("unresolved-import:")));
}

#[test]
fn replay_renamed_clones_requires_every_literal_and_call_mode() {
    let a = "export function duration(ms: number): string {\n  const seconds = Math.max(0, Math.floor(ms / 1000))\n  if (seconds < 60) return `${seconds}s`\n  const minutes = Math.floor(seconds / 60)\n  if (minutes < 60) return `${minutes}m ${seconds % 60}s`\n  return `${Math.floor(minutes / 60)}h ${minutes % 60}m`\n}\n";
    let b = a.replace("duration", "elapsed").replace("seconds", "s").replace("minutes", "m");
    let main = "import { duration } from './a'\nimport { elapsed } from './b'\nconsole.log(duration(1), elapsed(2))\n";
    demand(&[APP, ("src/main.ts", main), ("src/a.ts", a), ("src/b.ts", &b)], "duplicate-code");
    for (first, other) in [
        (a.to_string(), b.replace("1000", "1001")),
        (a.to_string(), b.replace("}s", "}ms")),
        (a.to_string(), b.replace("function", "async function").replace(": string", ": Promise<string>")),
        (format!("const scale = 1000\n{}", a.replace("1000", "scale")), format!("const scale = 1001\n{}", b.replace("1000", "scale"))),
    ] {
        let (p, policy, reports) = analyze(&[APP, ("src/main.ts", main), ("src/a.ts", &first), ("src/b.ts", &other)]);
        let aim =
            reports.iter().position(|f| f.finding.rule.name() == "duplicate-code").expect("similarity alone should still find a clone");
        let targets = targets();
        let cx = PlanCx { program: &p, policy: &policy, reported: &reports, targets: &targets, budget: crate::plan::Budget::unlimited() };
        let board = Board::new(&p);
        assert!(plan::GENERATORS.iter().flat_map(|g| g.on(&board, &cx)).filter(|m| m.aims.contains(&aim)).all(|m| m.edits.is_empty()));
    }
}

#[test]
fn replay_option_preserves_later_defaults_and_directives() {
    let (p, policy, reports) = analyze(&[
        APP,
        (
            "src/main.ts",
            "import { get } from './lib'\nfunction main() { return [get(1), get(2, undefined, 'extra'), get(3, undefined, 'other')] }\nmain()\n",
        ),
        (
            "src/lib.ts",
            "const events: string[] = []\nfunction mark(name: string) { events.push(name); return name }\nexport function get(n: number, tag: string = mark('tag'), suffix: string = mark('suffix')) {\n  'use server'\n  return [n, tag, suffix, events]\n}\n",
        ),
    ]);
    let aim = reports.iter().position(|f| f.finding.rule.name() == "speculative-option").unwrap();
    let targets = targets();
    let cx = PlanCx { program: &p, policy: &policy, reported: &reports, targets: &targets, budget: crate::plan::Budget::unlimited() };
    let proposal = plan::GENERATORS.iter().flat_map(|g| g.seeds(&cx)).find(|m| m.aims.contains(&aim)).unwrap();
    let patch = materialize(&p, &proposal.edits).unwrap();
    let after = replay(&p.snapshot, &patch);
    let lib = after.text(&RepoPath::new("src/lib.ts")).unwrap();
    let main = after.text(&RepoPath::new("src/main.ts")).unwrap();
    assert!(lib.contains("...remaining: [suffix?: string | undefined]"), "{lib}");
    assert!(lib.contains("const [suffix = mark('suffix')] = remaining"), "{lib}");
    assert!(lib.find("'use server'").unwrap() < lib.find("mark('tag')").unwrap());
    assert!(lib.find("mark('tag')").unwrap() < lib.find("mark('suffix')").unwrap());
    assert!(main.contains("get(2, 'extra')") && main.contains("get(3, 'other')"), "{main}");
    assert!(keys(&after).iter().all(|(key, ..)| !key.starts_with("speculative-option:")));
}

#[test]
fn replay_option_refuses_a_default_captured_by_a_body_local() {
    let (p, policy, reports) = analyze(&[
        APP,
        ("src/main.ts", "import { get } from './lib'\nfunction main() { return [get(1), get(2), get(3)] }\nmain()\n"),
        (
            "src/lib.ts",
            "const label = 'module'\nexport function get(n: number, tag: string = label) {\n  const label = 'local'\n  return [n, tag, label]\n}\n",
        ),
    ]);
    let aim = reports.iter().position(|f| f.finding.rule.name() == "speculative-option").unwrap();
    let targets = targets();
    let cx = PlanCx { program: &p, policy: &policy, reported: &reports, targets: &targets, budget: crate::plan::Budget::unlimited() };
    let proposal = plan::GENERATORS.iter().flat_map(|g| g.seeds(&cx)).find(|m| m.aims.contains(&aim)).unwrap();
    assert!(proposal.edits.is_empty(), "{proposal:?}");
}

#[test]
fn replay_adaptive_batching_commits_clean_moves_and_bisects_failing_culprit() {
    // 20 disjoint clean fixes should verify in a handful of batched judge calls.
    let mut clean_files = vec![("package.json".to_string(), APP.1.to_string())];
    let mut clean_main = String::new();
    for i in 0..20 {
        clean_main.push_str(&format!("import {{ read{i} }} from './values{i}'\nconsole.log(read{i}())\n"));
        clean_files
            .push((format!("src/values{i}.ts"), format!("export const value{i} = {i}\nexport function read{i}() {{ return value{i} }}\n")));
    }
    clean_files.push(("src/main.ts".to_string(), clean_main));
    let refs: Vec<(&str, &str)> = clean_files.iter().map(|(p, t)| (p.as_str(), t.as_str())).collect();
    let (p, policy, r) = analyze(&refs);
    let (_, raw) = program::build(&p.snapshot, &policy).unwrap();
    let plan = plan::run(&p, &policy, &r, &targets(), raw);
    assert_eq!(plan.moves.len(), 20);
    assert_eq!(plan.endstate.included.len(), 20);
    assert!(plan.endstate.verified_zero_regressions);
    assert!(plan.budget.complete);
    assert_eq!(plan.budget.found, 20);
    assert_eq!(plan.budget.checked, 20);
    assert_eq!(plan.budget.rejected, 0);
    assert_eq!(plan.budget.not_reached, 0);
    assert!(plan.budget.judge_runs <= 6, "expected batched verification, got {} judge runs", plan.budget.judge_runs);
    replay(&p.snapshot, &plan.endstate.patch);

    // 15 clean fixes + 1 culprit whose export removal unshadows `long-comment`:
    // batching bisects the failing batch, commits all 15 clean moves, and rejects the culprit.
    let mut mixed_files = vec![("package.json".to_string(), APP.1.to_string())];
    let mut mixed_main = String::from("import { ready } from './client'\nconsole.log(ready())\n");
    for i in 0..15 {
        mixed_main.push_str(&format!("import {{ read{i} }} from './values{i}'\nconsole.log(read{i}())\n"));
        mixed_files
            .push((format!("src/values{i}.ts"), format!("export const value{i} = {i}\nexport function read{i}() {{ return value{i} }}\n")));
    }
    mixed_files.push((
        "src/client.ts".to_string(),
        "export class Client {\n  available = true\n  // one\n  // two\n  // three\n  // four\n  // five\n  ready() { return this.available }\n}\nexport function ready() { return new Client().ready() }\n"
            .to_string(),
    ));
    mixed_files.push(("src/main.ts".to_string(), mixed_main));
    let refs: Vec<(&str, &str)> = mixed_files.iter().map(|(p, t)| (p.as_str(), t.as_str())).collect();
    let (p, policy, r) = analyze(&refs);
    let culprit_aim =
        r.iter().position(|f| f.finding.rule.name() == "unused-export" && f.finding.path.as_str() == "src/client.ts").unwrap();
    let (_, raw) = program::build(&p.snapshot, &policy).unwrap();
    let plan = plan::run(&p, &policy, &r, &targets(), raw);
    assert_eq!(plan.moves.len(), 15, "advice: {:?}", plan.advice);
    assert_eq!(plan.endstate.included.len(), 15);
    assert!(plan.endstate.verified_zero_regressions);
    assert!(plan.moves.iter().all(|m| !m.clears.contains(&culprit_aim)));
    assert!(
        plan.advice
            .iter()
            .any(|a| a.aims.contains(&culprit_aim) && a.classification == "real_regression" && a.reason.contains("long-comment")),
        "{:?}",
        plan.advice
    );
    assert!(plan.budget.complete);
    assert_eq!(plan.budget.found, 16);
    assert_eq!(plan.budget.checked, 15);
    assert_eq!(plan.budget.rejected, 1);
    assert_eq!(plan.budget.not_reached, 0);
    assert_eq!(plan.budget.found, plan.budget.checked + plan.budget.rejected + plan.budget.not_reached);
    assert!(plan.budget.judge_runs < 15, "expected O(log k) bisect savings, got {} judge runs", plan.budget.judge_runs);
    replay(&p.snapshot, &plan.endstate.patch);
}
