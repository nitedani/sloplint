//! The false positives an audit of 18 open telefunc pull requests found, each rebuilt from its
//! cause, beside the true finding the same rule must keep.

mod support;

use std::path::Path;
use support::{commit, git, json, repo, write};
use tempfile::TempDir;

/// The `(line, message)` of each finding of `rule` in `dir`.
fn found(dir: &Path, args: &[&str], rule: &str) -> Vec<(u64, String)> {
    let (_, report) = json(dir, &[args, &["--only", rule, "--fail-on", "none"]].concat());
    let findings = report["findings"].as_array().unwrap().iter();
    findings.map(|f| (f["span"]["line"].as_u64().unwrap(), f["message"].as_str().unwrap().to_string())).collect()
}

/// The messages of `rule` when the worktree writes `head` over the `base` committed on `main`.
fn delta(base: &[(&str, &str)], head: &[(&str, &str)], rule: &str) -> Vec<String> {
    let td = repo(base);
    for (path, text) in head {
        write(td.path(), path, text);
    }
    found(td.path(), &["--diff", "main"], rule).into_iter().map(|(_, message)| message).collect()
}

/// A project of `files` with no history.
fn project(files: &[(&str, &str)]) -> TempDir {
    let td = TempDir::new().unwrap();
    for (path, text) in files {
        write(td.path(), path, text);
    }
    td
}

const ASSERT: &str = "export function assert(ok: boolean, message: string): asserts ok {\n  if (!ok) throw new Error(message)\n}\n";
const TAKE: &str = "import { assert } from './assert'

type Owner = { id: string } | null

export function take(owner: Owner) {
  assert(owner !== null, 'taken before it was owned')
  return owner.id
}
";

#[test]
fn a_check_moved_into_a_helper_the_function_calls_is_kept() {
    let base = [("src/stream.ts", TAKE), ("src/assert.ts", ASSERT)];
    let moved = "import { assert } from './assert'

type Owner = { id: string } | null

function bound(owner: Owner) {
  assert(owner !== null, 'taken before it was owned')
  return owner
}

export function take(owner: Owner) {
  return bound(owner).id
}
";
    assert_eq!(delta(&base, &[("src/stream.ts", moved)], "deleted-invariant"), Vec::<String>::new());
    let dropped = moved.replace("  assert(owner !== null, 'taken before it was owned')\n  return owner\n", "  return owner!\n");
    assert_eq!(
        delta(&base, &[("src/stream.ts", &dropped)], "deleted-invariant"),
        ["`take` lost 1 check(s) with nothing in their place: assert"],
        "a helper that checks nothing keeps nothing"
    );
}

const VERIFY: &str = "import { assert } from './assert'

export function verify(args: unknown, count: number) {
  assert(Array.isArray(args), 'the arguments are a list')
  assert(count >= 0, 'the count is not negative')
  return [args, count]
}
";

#[test]
fn a_check_the_parameter_type_now_guarantees_is_kept() {
    let base = [("src/shield.ts", VERIFY), ("src/assert.ts", ASSERT)];
    let typed =
        VERIFY.replace("args: unknown,", "args: unknown[],").replace("  assert(Array.isArray(args), 'the arguments are a list')\n", "");
    assert_eq!(delta(&base, &[("src/shield.ts", &typed)], "deleted-invariant"), Vec::<String>::new());
    let both = typed.replace("  assert(count >= 0, 'the count is not negative')\n", "");
    assert_eq!(
        delta(&base, &[("src/shield.ts", &both)], "deleted-invariant"),
        ["`verify` lost 1 check(s) with nothing in their place: assert"],
        "`count` kept its type, so its check is lost"
    );
}

const SCARRED: &str = "export function load(read: () => string) {\n  try {\n    return read()\n  } catch {}\n  try {\n    return read()\n  } catch {}\n  return ''\n}\n";

/// `patch-pileup` with the `swallowed-error` findings that mark the file turned on.
fn pileups(dir: &Path) -> usize {
    let (_, report) = json(dir, &["--diff", "main", "--only", "patch-pileup,swallowed-error", "--fail-on", "none"]);
    report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == "patch-pileup").count()
}

/// Commits `subjects` on the checked out branch, each changing `src/load.ts`.
fn commits(dir: &Path, subjects: &[&str]) {
    for (i, subject) in subjects.iter().enumerate() {
        write(dir, "src/load.ts", &format!("{SCARRED}// {subject} {i}\n"));
        commit(dir, subject);
    }
}

#[test]
fn the_change_under_review_counts_as_one_commit_of_history() {
    let fixes = ["fix: review comments", "fix: lint", "Fix the race", "fix: typo", "fix: tests", "hotfix"];
    let td = repo(&[("src/load.ts", SCARRED)]);
    commits(td.path(), &fixes);
    assert_eq!(pileups(td.path()), 0, "six review fixes on one branch merge as one change");

    let td = repo(&[("src/load.ts", SCARRED)]);
    git(td.path(), &["checkout", "-q", "main"]);
    commits(td.path(), &fixes);
    git(td.path(), &["checkout", "-q", "-b", "next"]);
    commits(td.path(), &["fix: another workaround"]);
    assert_eq!(pileups(td.path()), 1, "six fixes merged before the change are its file's history, which it adds to");
}

const PRICES: &str = "export function total(prices: number[]) {\n  return prices.reduce((sum, p) => sum + p, 0)\n}\n";
const TAGS: &str = "export const TAG_JOIN = 1\nexport const TAG_LEAVE = 2\nexport type Tag = 1 | 2\n";
const RELAYS: &str = "export function encodeRelays(relays: string[]) {\n  return relays.join(',')\n}\n";

#[test]
fn an_export_that_belongs_to_its_module_is_not_misplaced() {
    let base = [
        ("src/prices.ts", PRICES),
        ("src/tags.ts", TAGS),
        ("src/relays.ts", RELAYS),
        (
            "src/client.ts",
            "import { total } from './prices'\nimport { encodeRelays } from './relays'\n\nexport const sent = [total([1]), encodeRelays([])]\n",
        ),
    ];
    let internals = format!(
        "{PRICES}\nfunction rounded(value: number) {{\n  return Math.round(value * 100) / 100\n}}\n\nexport function net(prices: number[]) {{\n  return rounded(total(prices))\n}}\n"
    );
    let server = "import { net } from './prices'\nimport { TAG_PING } from './tags'\nimport { decodeRelays } from './relays'\n\nexport const read = [net([1]), TAG_PING, decodeRelays('a')]\n";
    let head = [
        ("src/prices.ts", internals.as_str()),
        ("src/tags.ts", &format!("{TAGS}export const TAG_PING = 3\n")),
        ("src/relays.ts", &format!("{RELAYS}\nexport function decodeRelays(text: string) {{\n  return text.split(',')\n}}\n")),
        ("src/server.ts", server),
    ];
    assert_eq!(delta(&base, &head, "misplaced-export"), Vec::<String>::new());
    let plain = format!("{PRICES}\nexport function net(prices: number[]) {{\n  return Math.round(total(prices))\n}}\n");
    let head = [("src/prices.ts", plain.as_str()), ("src/server.ts", "import { net } from './prices'\n\nexport const read = net([1])\n")];
    assert_eq!(delta(&base, &head, "misplaced-export"), ["`net` is new here, unused here, and only `src/server.ts` imports it"]);
}

#[test]
fn a_promise_that_is_not_new_or_already_handled_does_not_float() {
    let handled = "export function markHandled<T>(promise: Promise<T>): Promise<T> {\n  promise.catch(() => {})\n  return promise\n}\n";
    let main = "import { markHandled } from './handled'

declare const query: Promise<number>

export function track(load: () => Promise<number>) {
  Object.defineProperty(query, 'tag', { value: 1 })
  markHandled(load())
  load()
}
";
    let td = project(&[("src/handled.ts", handled), ("src/main.ts", main)]);
    let lines: Vec<u64> = found(td.path(), &[], "floating-promise").into_iter().map(|(line, _)| line).collect();
    assert_eq!(lines, [8]);
}

#[test]
fn a_callback_whose_rejection_is_handled_is_no_misused_promise() {
    let main = "declare function remove(id: string): Promise<void>
declare function report(error: unknown): void
declare const button: { addEventListener(type: string, listener: () => void): void }

export function wire() {
  button.addEventListener('click', () => remove('a').catch(report))
  button.addEventListener('click', async () => {
    await remove('b')
  })
}
";
    let td = project(&[("src/main.ts", main)]);
    let lines: Vec<u64> = found(td.path(), &[], "misused-promise").into_iter().map(|(line, _)| line).collect();
    assert_eq!(lines, [7]);
}

#[test]
fn passing_on_a_caught_error_is_no_reject_non_error() {
    let main = "export function load(read: () => string): Promise<string> {
  try {
    return Promise.resolve(read())
  } catch (error) {
    return Promise.reject(error)
  }
}

export function retry(attempt: () => Promise<string>): Promise<string> {
  return attempt().catch((error: unknown) => Promise.reject(error))
}

export function fail(): Promise<never> {
  return Promise.reject('failed')
}
";
    let td = project(&[("src/main.ts", main)]);
    let lines: Vec<u64> = found(td.path(), &[], "reject-non-error").into_iter().map(|(line, _)| line).collect();
    assert_eq!(lines, [14]);
}

#[test]
fn every_condition_of_a_subpath_import_is_an_entry() {
    let manifest = r##"{
  "name": "live",
  "version": "1.0.0",
  "exports": { ".": { "types": "./src/index.ts", "worker": { "import": "./src/index.worker.ts" }, "default": "./src/index.ts" } },
  "imports": { "#pg": { "types": "./src/pg.ts", "workerd": "./src/pg.workerd.ts", "default": "./src/pg.ts" } }
}
"##;
    let td = project(&[
        ("package.json", manifest),
        ("src/index.ts", "import { connect } from '#pg'\n\nexport const pool = connect()\n"),
        ("src/index.worker.ts", "export const worker = true\n"),
        ("src/pg.ts", "export function connect() {\n  return 'node'\n}\n"),
        ("src/pg.workerd.ts", "export function connect() {\n  return 'workerd'\n}\n"),
        ("src/orphan.ts", "export const orphan = 1\n"),
    ]);
    let (_, report) = json(td.path(), &["--only", "unused-file", "--fail-on", "none"]);
    let paths: Vec<&str> = report["findings"].as_array().unwrap().iter().map(|f| f["path"].as_str().unwrap()).collect();
    assert_eq!(paths, ["src/orphan.ts"]);
}
