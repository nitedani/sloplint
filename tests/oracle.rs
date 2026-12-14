//! The type oracle on in-memory programs: what the TypeScript checker answers for a span, reduced to an
//! `OracleType`, and the spans `program::analyze` fills in. The crate has no library target, so its
//! modules are mounted here as they are in `src/main.rs`.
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
mod support;
#[path = "../src/targets.rs"]
mod targets;
#[path = "../src/update.rs"]
mod update;
#[path = "../src/view.rs"]
mod view;
#[path = "../src/workspace.rs"]
mod workspace;

use config::{Filters, Policy};
use front::oracle::{self, Queries};
use model::{FileId, Literal, Nullability, OracleType, Program, TyTag};
use snapshot::Snapshot;

fn program(files: &[(&str, &str)]) -> Program {
    analyze(&Snapshot::from_texts(files))
}

fn analyze(snapshot: &Snapshot) -> Program {
    let policy = Policy::load(snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
    program::analyze(snapshot, &policy).unwrap().program
}

fn file(program: &Program, path: &str) -> FileId {
    program.files.iter().position(|f| f.path.as_str() == path).unwrap_or_else(|| panic!("no file {path}"))
}

/// The span of the first `needle` after the first `after` in `path`.
fn span(program: &Program, path: &str, needle: &str, after: &str) -> (u32, u32) {
    let text = program.snapshot.texts().find(|(p, _)| p.as_str() == path).unwrap().1;
    let from = text.find(after).unwrap_or_else(|| panic!("no {after:?} in {path}"));
    let start = from + text[from..].find(needle).unwrap_or_else(|| panic!("no {needle:?} after {after:?}"));
    (start as u32, (start + needle.len()) as u32)
}

/// The type of the first `needle` after the first `after` in `path`, asked on its own.
fn ask(program: &Program, path: &str, needle: &str, after: &str) -> OracleType {
    let file = file(program, path);
    let at = span(program, path, needle, after);
    let mut found = oracle::types(program, &Queries::from([(file, vec![at])])).unwrap();
    found.remove(&file).and_then(|mut types| types.remove(&at)).unwrap_or_else(|| panic!("no type for {needle:?}"))
}

/// The type the program stored for the first `needle` after the first `after` in `path`.
fn stored(program: &Program, path: &str, needle: &str, after: &str) -> OracleType {
    let at = span(program, path, needle, after);
    program.files[file(program, path)].oracle_types.get(&at).cloned().unwrap_or_else(|| panic!("nothing stored for {needle:?}"))
}

const CONTAINERS: &str =
    "export function f(xs: number[], pair: [string, number], m: Map<string, number>, s: Set<string>, r: Record<string, Date>, k: string) {
  const first = xs[0]
  const second = pair[1]
  const hit = m.get(k)
  const date = r[k]
  return [first, second, hit, date, xs, pair, m, s, r, new Error('x')]
}
";

#[test]
fn arrays_tuples_and_records() {
    let p = program(&[("src/a.ts", CONTAINERS)]);
    let ask = |needle, after| ask(&p, "src/a.ts", needle, after);
    let xs = ask("xs", "date, ");
    assert_eq!((xs.tag, xs.tuple, xs.index_element_nullable), (TyTag::Array, None, true));
    let pair = ask("pair", "date, ");
    assert_eq!((pair.tag, pair.tuple, pair.index_element_nullable), (TyTag::Array, Some(2), false));
    // `noUncheckedIndexedAccess` is off: the element keeps its declared type.
    let first = ask("xs[0]", "const first");
    assert_eq!((first.tag, first.nullability, first.index_element_nullable), (TyTag::Number, Nullability::NonNull, false));
    assert_eq!(ask("pair[1]", "const second").tag, TyTag::Number);
    let r = ask("r", "m, s, ");
    assert_eq!((r.tag, r.index_element_nullable), (TyTag::PlainObject, true));
    assert_eq!((ask("r[k]", "const date").tag, ask("r[k]", "const date").nullability), (TyTag::Date, Nullability::NonNull));
    assert_eq!(ask("m", "pair, ").tag, TyTag::Map);
    assert_eq!(ask("s", "m, ").tag, TyTag::Set);
    assert_eq!(ask("new Error('x')", "return").tag, TyTag::Error);
}

#[test]
fn map_get_may_be_undefined() {
    let p = program(&[("src/a.ts", CONTAINERS)]);
    let hit = ask(&p, "src/a.ts", "m.get(k)", "const hit");
    assert_eq!((hit.tag, hit.nullability), (TyTag::Number, Nullability::MaybeUndefined));
    assert!(hit.nullable());
}

const NULLS: &str = "type User = { name: string; nick?: string }
export function g(o: User, a: User | null, b: User | null | undefined, j: any, u: unknown, w: object, flag: boolean) {
  return [ o.nick, o.name, a, b, j, u, w, flag, [1, 2].find((n) => n > 1)]
}
";

#[test]
fn nullability_and_the_types_that_claim_nothing() {
    let p = program(&[("src/a.ts", NULLS)]);
    // Each name where it stands in the returned array.
    let ask = |needle: &str| ask(&p, "src/a.ts", needle, &format!(" {needle},"));
    let nick = ask("o.nick");
    assert_eq!((nick.tag, nick.nullability), (TyTag::String, Nullability::MaybeUndefined));
    assert_eq!(ask("o.name").nullability, Nullability::NonNull);
    let a = ask("a");
    assert_eq!((a.tag, a.nullability), (TyTag::PlainObject, Nullability::NullOnly));
    assert_eq!(ask("b").nullability, Nullability::Nullable);
    assert_eq!(crate::ask(&p, "src/a.ts", "[1, 2].find((n) => n > 1)", "flag, ").nullability, Nullability::MaybeUndefined);
    let j = ask("j");
    assert_eq!((j.is_any, j.is_unknown, j.nullability, j.index_element_nullable), (true, false, Nullability::NonNull, false));
    let u = ask("u");
    assert_eq!((u.is_any, u.is_unknown, u.tag), (false, true, TyTag::Unknown));
    assert_eq!(ask("w").tag, TyTag::Unknown, "`object` names no prototype");
    assert_eq!(ask("flag").literals, [Literal::Bool(false), Literal::Bool(true)]);
}

const LITERALS: &str = "type Status = 'idle' | 'loading' | 'done'
export function h(status: Status, level: 30 | 10 | 20 | undefined, name: string | 'a', big: 10n) {
  return [status, level, name, big]
}
";

#[test]
fn literal_unions_list_their_members() {
    let p = program(&[("src/a.ts", LITERALS)]);
    let ask = |needle| ask(&p, "src/a.ts", needle, "return");
    let status = ask("status");
    assert_eq!(status.tag, TyTag::String);
    assert_eq!(status.literals, ["done", "idle", "loading"].map(|s| Literal::String(s.into())));
    let level = ask("level");
    assert_eq!((level.tag, level.nullability), (TyTag::Number, Nullability::MaybeUndefined));
    assert_eq!(level.literals, [Literal::Number(10.0), Literal::Number(20.0), Literal::Number(30.0)]);
    // `string` absorbs `'a'`: the type is no literal.
    assert_eq!(ask("name").literals, []);
    assert_eq!(ask("big").literals, [Literal::BigInt("10".into())]);
}

const CALLS: &str = "export async function load(): Promise<string> { return 'x' }
function log(): void {}
function fail(): never { throw new Error('no') }
type Thenable = { then(done: (value: number) => void): void }
declare const later: Thenable
const twice = (n: number) => n * 2
export async function run() {
  const text = await load()
  return [load(), log(), later, twice(2), text, fail()]
}
";

#[test]
fn promises_and_synchronous_calls() {
    let p = program(&[("src/a.ts", CALLS)]);
    let ask = |needle, after| ask(&p, "src/a.ts", needle, after);
    let pending = ask("load()", "return [");
    assert_eq!((pending.tag, pending.nullability), (TyTag::Promise, Nullability::NonNull));
    assert_eq!(ask("await load()", "const text").tag, TyTag::String);
    assert_eq!(ask("log()", "return [").tag, TyTag::Undefined);
    assert_eq!(ask("later", "return [").tag, TyTag::Promise, "a thenable is awaited like a promise");
    assert_eq!(ask("twice(2)", "return [").tag, TyTag::Number);
    assert!(ask("fail()", "return [").is_never);
}

#[test]
fn a_call_names_the_declaration_it_resolves_to() {
    let p = program(&[("src/a.ts", CALLS)]);
    let a = file(&p, "src/a.ts");
    let text = CALLS;
    let at = |needle: &str| (a, text.find(needle).unwrap() as u32);
    assert_eq!(ask(&p, "src/a.ts", "load()", "return [").callee, Some(at("export async function load")));
    assert_eq!(ask(&p, "src/a.ts", "twice(2)", "return [").callee, Some(at("(n: number) => n * 2")));
    assert_eq!(ask(&p, "src/a.ts", "new Error('no')", "fail()").callee, None, "a declaration in the bundled lib is outside the program");
    assert_eq!(ask(&p, "src/a.ts", "later", "return [").callee, None, "only calls have a callee");
}

const USERS: &str = "export type User = { id: string; name: string }
const users: User[] = []
export function find(id: string): User | undefined {
  return users.find((u) => u.id === id)
}
export class Store {
  rows = new Map<string, User>()
}
";

const PAGE: &str = "import { find, Store } from './users'
export function page(store: Store) {
  const user = find('1')
  return [user, store.rows, new Store()]
}
";

#[test]
fn types_and_declarations_cross_files() {
    let p = program(&[("src/users.ts", USERS), ("src/page.ts", PAGE)]);
    let user = ask(&p, "src/page.ts", "find('1')", "const user");
    assert_eq!((user.tag, user.nullability, user.is_any), (TyTag::PlainObject, Nullability::MaybeUndefined, false));
    let users = file(&p, "src/users.ts");
    assert_eq!(user.callee, Some((users, USERS.find("export function find").unwrap() as u32)));
    let rows = ask(&p, "src/page.ts", "store.rows", "return");
    assert_eq!((rows.tag, rows.is_any), (TyTag::Map, false));
}

#[test]
fn a_workspace_package_resolves_without_node_modules() {
    let page = PAGE.replace("'./users'", "'@app/users'");
    let p = program(&[
        ("package.json", r#"{ "private": true, "workspaces": ["packages/*"] }"#),
        ("packages/users/package.json", r#"{ "name": "@app/users", "exports": "./src/users.ts" }"#),
        ("packages/users/src/users.ts", USERS),
        ("packages/web/package.json", r#"{ "name": "@app/web", "dependencies": { "@app/users": "workspace:*" } }"#),
        ("packages/web/src/page.ts", &page),
    ]);
    let user = ask(&p, "packages/web/src/page.ts", "find('1')", "const user");
    assert_eq!((user.tag, user.nullability, user.is_any), (TyTag::PlainObject, Nullability::MaybeUndefined, false));
}

#[test]
#[cfg(unix)]
fn a_commit_reads_its_own_symlinked_file() {
    let td = support::repo(&[
        ("src/real.ts", "export const version: string = '1'\n"),
        ("src/use.ts", "import { version } from './link'\nexport function f() {\n  return [version.trim()]\n}\n"),
    ]);
    std::os::unix::fs::symlink("real.ts", td.path().join("src/link.ts")).unwrap();
    support::commit(td.path(), "link");
    support::write(td.path(), "src/real.ts", "export const version: number = 1\n");
    let p = analyze(&Snapshot::from_tree(td.path(), "HEAD").unwrap());
    let trimmed = ask(&p, "src/use.ts", "version.trim()", "return");
    assert_eq!((trimmed.tag, trimmed.is_any), (TyTag::String, false), "the committed `string`, not the worktree's `number`");
}

const SCRIPT: &str = "export function total(prices) {
  const sums = new Map()
  const doubled = [1, 2].map((n) => n * 2)
  const parsed = JSON.parse('{}')
  return [prices, sums.get('a'), doubled, parsed, doubled.length]
}
";

#[test]
fn javascript_files_get_inferred_types() {
    let p = program(&[("src/a.js", SCRIPT)]);
    let ask = |needle| ask(&p, "src/a.js", needle, "return");
    assert!(ask("prices").is_any, "an unannotated parameter");
    let got = ask("sums.get('a')");
    assert_eq!((got.is_any, got.nullability), (true, Nullability::NonNull), "a `Map` built without type arguments holds `any`");
    assert_eq!(ask("doubled").tag, TyTag::Array);
    assert!(ask("parsed").is_any);
    assert_eq!(ask("doubled.length").tag, TyTag::Number);
}

const CHAIN: &str = "export function chain(xs: string[], key?: string) {
  const n = xs.map((x) => x.trim()).length
  return [n, key]
}
";

#[test]
fn analyze_stores_each_lowered_span_on_its_own() {
    let p = program(&[("src/a.ts", CHAIN)]);
    let stored = |needle, after| stored(&p, "src/a.ts", needle, after);
    // The two spans start at the same byte.
    assert_eq!(stored("xs.map((x) => x.trim())", "const n").tag, TyTag::Array);
    assert_eq!(stored("xs.map((x) => x.trim()).length", "const n").tag, TyTag::Number);
    let key = stored("key?: string", "chain(");
    assert_eq!((key.tag, key.nullability), (TyTag::String, Nullability::MaybeUndefined), "a parameter");
}

#[test]
fn a_broken_program_still_answers() {
    let p = program(&[
        ("tsconfig.json", "{ \"compilerOptions\": { \"strict\": "),
        ("src/broken.ts", "export const = ;\nfunction (\n"),
        ("src/a.ts", "import { gone } from './missing'\nexport function f(xs: number[]) {\n  return [xs, gone]\n}\n"),
    ]);
    assert_eq!(ask(&p, "src/a.ts", "xs", "return").tag, TyTag::Array);
    assert!(ask(&p, "src/a.ts", "gone", "return").is_any, "an import that resolves nowhere");
}

/// The fixture the determinism test checks, as many files as there are cores, each with every kind of span.
fn many() -> Vec<(String, String)> {
    (0..32)
        .map(|i| {
            (
                format!("src/m{i}.ts"),
                format!("import {{ find }} from './users'\n{CONTAINERS}{NULLS}{LITERALS}{CHAIN}export const u{i} = find('{i}')\n")
                    .replace("export function ", &format!("export function v{i}_")),
            )
        })
        .chain([("src/users.ts".to_string(), USERS.to_string())])
        .collect()
}

/// Prints what `analyze` stored for `many()`; run by `the_answers_do_not_depend_on_the_thread_count`.
#[test]
#[ignore = "run by the_answers_do_not_depend_on_the_thread_count with RAYON_NUM_THREADS set"]
fn print_stored_types() {
    let files = many();
    let files: Vec<(&str, &str)> = files.iter().map(|(p, t)| (p.as_str(), t.as_str())).collect();
    let p = program(&files);
    for f in &p.files {
        println!("oracle: {} {:?}", f.path, f.oracle_types);
    }
}

#[test]
fn the_answers_do_not_depend_on_the_thread_count() {
    let run = |threads: &str| {
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "print_stored_types", "--ignored", "--nocapture", "--test-threads", "1"])
            .env("RAYON_NUM_THREADS", threads)
            .output()
            .unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let stdout = String::from_utf8(out.stdout).unwrap();
        stdout.lines().filter_map(|line| line.split_once("oracle: ")).map(|(_, types)| types.to_string()).collect::<Vec<_>>()
    };
    let one = run("1");
    assert_eq!(one.len(), 33);
    assert!(one.iter().all(|line| line.contains("tag:")), "every file has stored types");
    assert_eq!(one, run("32"));
}

/// The messages of the flow findings of `kind` in `path`.
fn flow_findings(program: &Program, kind: model::FlowKind, path: &str) -> Vec<String> {
    let path = &program.files[file(program, path)].path;
    program
        .flow
        .findings
        .iter()
        .filter(|f| f.kind == kind && program.function_path(f.function) == path)
        .map(|f| f.message.clone())
        .collect()
}

#[test]
fn engine_one_reads_a_parameter_type_declared_in_another_file() {
    let p = program(&[
        ("src/cache.ts", "export type Cache = Map<string, number>\n"),
        ("src/save.ts", "import type { Cache } from './cache'\nexport function save(cache: Cache) {\n  return JSON.stringify(cache)\n}\n"),
    ]);
    let found = flow_findings(&p, model::FlowKind::LossyJsonStringify, "src/save.ts");
    assert_eq!(found, ["`JSON.stringify(cache)` serializes a `Map`, which becomes `{}`"]);
}

#[test]
fn engine_one_reads_the_return_type_of_a_call_it_cannot_resolve() {
    let p = program(&[
        ("src/store.ts", "export interface Store {\n  ids(): Set<string>\n}\n"),
        (
            "src/save.ts",
            "import type { Store } from './store'\nexport function save(store: Store) {\n  const ids = store.ids()\n  return JSON.stringify(ids)\n}\n",
        ),
    ]);
    let found = flow_findings(&p, model::FlowKind::LossyJsonStringify, "src/save.ts");
    assert_eq!(found, ["`JSON.stringify(ids)` serializes a `Set`, which becomes `{}`"]);
}
