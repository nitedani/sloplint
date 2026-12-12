//! What each function's summary proves, read through the rules that consume it: purity, mutation of
//! what a caller passed, writes to module state, throws and awaits, joined across files and through
//! mutual recursion. A call nothing resolves may do anything, so it is never pure.

mod support;

use std::path::Path;
use support::{json, write};
use tempfile::TempDir;

/// The findings of one rule, as `path:line`.
fn found(dir: &Path, rule: &str) -> Vec<String> {
    let (_, report) = json(dir, &["--only", rule, "--fail-on", "none"]);
    let list = report["findings"].as_array().unwrap();
    let mut out: Vec<String> = list.iter().map(|f| format!("{}:{}", f["path"].as_str().unwrap(), f["span"]["line"])).collect();
    out.sort();
    out
}

fn project(files: &[(&str, &str)]) -> TempDir {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", "{ \"name\": \"app\", \"exports\": { \".\": \"./src/index.ts\" } }\n");
    for (path, text) in files {
        write(td.path(), path, text);
    }
    td
}

#[test]
fn an_unresolved_call_is_not_pure() {
    let td = project(&[(
        "src/index.ts",
        "import { lookup } from 'some-package'\n\
         function double(n: number) {\n  return n * 2\n}\n\
         function find(key: string) {\n  return lookup(key)\n}\n\
         export function run(key: string) {\n  double(2)\n  find(key)\n  return key\n}\n",
    )]);
    // `double` is proved pure; `find` calls a function nothing resolves, which may do anything.
    assert_eq!(found(td.path(), "ignored-pure-return"), ["src/index.ts:9"]);
}

#[test]
fn a_destructured_parameter_is_the_callers() {
    // A module-private helper that pushes to a `headers` array it destructures from its parameter, and
    // an exported one that reverses a list it destructures from a parameter's field.
    let td = project(&[(
        "src/index.ts",
        "type Response = { statusCode: number; headers: [string, string][] }\n\
         const malformed: Response = { statusCode: 400, headers: [] }\n\
         function respond({ statusCode, headers }: Response, contentType: string) {\n\
         \x20 headers.push(['Content-Type', contentType])\n\
         \x20 return { statusCode, headers }\n}\n\
         export function newestFirst(options: { config: { stream: string[] } }) {\n\
         \x20 const { stream } = options.config\n\
         \x20 return stream.reverse()\n}\n\
         export function fail(contentType: string) {\n  return respond({ ...malformed }, contentType)\n}\n\
         export function order(options: { config: { stream: string[] } }) {\n  return newestFirst(options)\n}\n",
    )]);
    // `fail` hands `respond` a fresh copy; `order` hands on its own parameter.
    let expected = ["src/index.ts:15", "src/index.ts:4", "src/index.ts:9"];
    assert_eq!(found(td.path(), "param-mutation"), expected);
}

#[test]
fn a_mutation_reaches_every_caller_across_files() {
    let td = project(&[
        (
            "src/index.ts",
            "import { prepare } from './prepare'\nexport function render(options: { items: number[] }) {\n  prepare(options)\n}\n",
        ),
        (
            "src/prepare.ts",
            "import { fill } from './fill'\nexport function prepare(target: { items: number[] }, n = 1) {\n  fill(target, n)\n}\n",
        ),
        ("src/fill.ts", "export function fill(bag: { items: number[] }, n: number) {\n  bag.items.push(n)\n}\n"),
    ]);
    // `fill` says what it does; `prepare` names its parameter `target`, which exists to be written.
    assert_eq!(found(td.path(), "param-mutation"), ["src/index.ts:3"]);
}

#[test]
fn mutual_recursion_mutates_through_the_cycle() {
    let td = project(&[(
        "src/index.ts",
        "export function even(o: { odd?: boolean }, n: number): boolean {\n  return n === 0 || odd(o, n - 1)\n}\n\
         export function odd(o: { odd?: boolean }, n: number): boolean {\n  if (n === 1) {\n    o.odd = true\n    return true\n  }\n  return even(o, n - 1)\n}\n",
    )]);
    assert_eq!(found(td.path(), "param-mutation"), ["src/index.ts:2", "src/index.ts:6"]);
}

#[test]
fn a_change_to_a_parameter_reaches_a_query_across_files() {
    let td = project(&[
        ("src/index.ts", "import { ranked } from './rank'\nexport function getTop(scores: number[]) {\n  return ranked(scores)[0]\n}\n"),
        ("src/rank.ts", "import { order } from './order'\nexport function ranked(list: number[]) {\n  order(list)\n  return list\n}\n"),
        ("src/order.ts", "export function order(values: number[]) {\n  values.sort((a, b) => b - a)\n}\n"),
    ]);
    assert_eq!(found(td.path(), "mutating-query"), ["src/index.ts:2"]);
}

#[test]
fn a_throw_reaches_the_caller_across_files() {
    let td = project(&[
        (
            "src/index.ts",
            "import { total } from './total'\nimport { sum } from './sum'\n\
             export function run(xs: number[]) {\n  total(xs)\n  sum(1, 2)\n  return xs\n}\n",
        ),
        ("src/total.ts", "import { checked } from './check'\nexport function total(xs: number[]) {\n  return checked(xs.length)\n}\n"),
        ("src/check.ts", "export function checked(n: number) {\n  if (n > 100) throw new Error('too many')\n  return n\n}\n"),
        ("src/sum.ts", "export function sum(a: number, b: number) {\n  return a + b\n}\n"),
    ]);
    // A call kept for the error it may throw is not a thrown-away value.
    assert_eq!(found(td.path(), "ignored-pure-return"), ["src/index.ts:5"]);
}

#[test]
fn awaited_io_reaches_the_mapper_across_files() {
    let td = project(&[
        (
            "src/index.ts",
            "import { upload } from './upload'\nimport { double } from './double'\n\
             export async function all(urls: string[], ns: number[]) {\n\
             \x20 await Promise.all(ns.map((n) => double(n)))\n\
             \x20 return Promise.all(urls.map((url) => upload(url)))\n}\n",
        ),
        (
            "src/upload.ts",
            "export async function upload(url: string) {\n  const response = await fetch(url, { method: 'PUT' })\n  return response.status\n}\n",
        ),
        ("src/double.ts", "import { scale } from './scale'\nexport async function double(n: number) {\n  return scale(n, 2)\n}\n"),
        ("src/scale.ts", "export function scale(n: number, by: number) {\n  return n * by\n}\n"),
    ]);
    // `upload` opens a request per item; `double` computes, through `scale`, and opens nothing.
    assert_eq!(found(td.path(), "unbounded-concurrency"), ["src/index.ts:5"]);
}

#[test]
fn what_a_parameter_only_may_have_held_is_not_changed() {
    // `opened && new Outcome(opened)` is `opened` only where `opened` is falsy, a primitive; `remove`
    // rebinds `current` and leaves the `unsubscribe` it held alone; `starts.clear(id)` is no
    // collection's `clear()`. `primitive` hands a number to a helper that changes objects it is given.
    let td = project(&[(
        "src/index.ts",
        "class Outcome {\n  done = false\n  constructor(readonly until?: Outcome) {}\n  settle() {\n    this.done = true\n  }\n}\n\
         export function removedOnAbort({ unsubscribe, opened }: { unsubscribe: () => void; opened?: Outcome }) {\n\
         \x20 const outcome = opened && new Outcome(opened)\n\
         \x20 let current: (() => void) | undefined = unsubscribe\n\
         \x20 const remove = () => {\n    current = undefined\n    outcome?.settle()\n  }\n\
         \x20 remove()\n  return remove\n}\n\
         export function cancel(starts: { clear(id: string): void }, id: string) {\n  starts.clear(id)\n}\n\
         function hold(held: number | { refs: number }) {\n  if (typeof held === 'object') held.refs++\n}\n\
         export function primitive(bytes: number) {\n  hold(bytes)\n}\n\
         export function shared(held: { refs: number }) {\n  hold(held)\n}\n",
    )]);
    assert_eq!(found(td.path(), "param-mutation"), ["src/index.ts:28"]);
}
