//! Engine 3's protocols, settlement and await epochs, read through the findings and traces of one
//! rule at a time: what each proves before it speaks, and the path it shows.

mod support;

use support::{json, write};
use tempfile::TempDir;

/// The line and message of each finding, with its trace as `(line, note)`.
type Found = Vec<(u64, String, Vec<(u64, String)>)>;

fn run(rule: &str, files: &[(&str, &str)]) -> Found {
    let td = TempDir::new().unwrap();
    for (path, text) in files {
        write(td.path(), path, text);
    }
    let (_, report) = json(td.path(), &["--only", rule, "--fail-on", "none"]);
    let line = |v: &serde_json::Value| v["span"]["line"].as_u64().unwrap();
    report["findings"]
        .as_array()
        .unwrap()
        .iter()
        .map(|f| {
            let trace = f["trace"].as_array().unwrap().iter().map(|s| (line(s), s["note"].as_str().unwrap().to_string())).collect();
            (line(f), f["message"].as_str().unwrap().to_string(), trace)
        })
        .collect()
}

fn lines(found: &Found) -> Vec<u64> {
    found.iter().map(|(line, _, _)| *line).collect()
}

const DB: &str = "export declare function connect(): Promise<{ query(sql: string): Promise<unknown>; release(): void }>\n";

#[test]
fn ownership_needs_one_release() {
    let leaks = run(
        "resource-leak-on-error-path",
        &[
            ("db.ts", DB),
            (
                "query.ts",
                "import { connect } from './db'

export async function released(sql: string) {
  const client = await connect()
  const rows = await client.query(sql)
  client.release()
  return rows
}

export async function neverReleased(sql: string) {
  const client = await connect()
  return await client.query(sql)
}
",
            ),
        ],
    );
    assert_eq!(lines(&leaks), [4], "only the function that releases the handle owns it: {leaks:?}");
}

#[test]
fn a_leak_trace_shows_the_edge_and_the_release_it_skips() {
    let leaks = run(
        "resource-leak-on-error-path",
        &[
            ("db.ts", DB),
            (
                "query.ts",
                "import { connect } from './db'

export async function query(sql: string) {
  const client = await connect()
  await client.query('BEGIN')
  const rows = await client.query(sql)
  client.release()
  return rows
}
",
            ),
        ],
    );
    let [(4, message, trace)] = leaks.as_slice() else { panic!("{leaks:?}") };
    assert_eq!(message, "`client` from `connect()` is released on the normal path but not when an `await` rejects");
    let trace_lines: Vec<u64> = trace.iter().map(|(line, _)| *line).collect();
    assert_eq!(trace_lines, [4, 5, 5, 7]);
}

#[test]
fn a_delegated_resolver_is_settled() {
    let unsettled = run(
        "unsettled-promise",
        &[(
            "wait.ts",
            "const waiting: Array<() => void> = []

export function next() {
  return new Promise<void>((resolve) => {
    waiting.push(resolve)
  })
}

export function later(register: (done: () => void) => void) {
  return new Promise<void>((resolve) => {
    register(() => resolve())
  })
}

export function delay(ms: number, cancelled: boolean) {
  return new Promise<void>((resolve) => {
    if (cancelled) return
    setTimeout(resolve, ms)
  })
}
",
        )],
    );
    assert_eq!(lines(&unsettled), [16], "a resolver handed to other code is theirs to call: {unsettled:?}");
}

#[test]
fn an_unsettled_trace_shows_the_resolver_call_the_throw_skips() {
    let unsettled = run(
        "unsettled-promise",
        &[(
            "load.ts",
            "function deferred<T>() {
  let resolve: (value: T) => void = () => {}
  const promise = new Promise<T>((settle) => {
    resolve = settle
  })
  return { promise, resolve }
}

export async function load(cache: Map<string, Promise<number>>, key: string, run: () => Promise<number>) {
  const { promise, resolve } = deferred<number>()
  cache.set(key, promise)
  if (key === '') {
    resolve(0)
    return 0
  }
  const value = await run()
  resolve(value)
  return value
}
",
        )],
    );
    let [(10, _, trace)] = unsettled.as_slice() else { panic!("{unsettled:?}") };
    assert_eq!(trace.first().map(|(line, _)| *line), Some(10));
    assert_eq!(trace.last().map(|(line, _)| *line), Some(17), "the resolver call after the `await`, not the one before it: {trace:?}");
}

const AMBIENT: &str = "const globalObject: { pageContext: unknown } = { pageContext: null }

export function provide(pageContext: unknown) {
  globalObject.pageContext = pageContext
  setTimeout(() => {
    globalObject.pageContext = null
  }, 0)
}

export function current() {
  return globalObject.pageContext
}
";

#[test]
fn one_page_has_one_user() {
    assert_eq!(run("ambient-state-across-await", &[("context.ts", AMBIENT)]), [], "a module only a browser loads serves one page");
    let server = format!(
        "import {{ readFileSync }} from 'node:fs'\n\nexport const template = (path: string) => readFileSync(path, 'utf8')\n{AMBIENT}"
    );
    let found = run("ambient-state-across-await", &[("context.ts", &server)]);
    assert_eq!(lines(&found), [8], "{found:?}");
}

#[test]
fn an_interval_a_wrapper_hands_back_is_still_lost() {
    let unref = "function unrefTimer<T>(timer: T): T {\n  ;(timer as { unref?: () => void }).unref?.()\n  return timer\n}\n";
    let keep = "const timers: unknown[] = []\nfunction track<T>(timer: T): T {\n  timers.push(timer)\n  return timer\n}\n";
    let class = |wrapper: &str| {
        format!("export class Scanner {{\n  start() {{\n    {wrapper}(setInterval(() => this.scan(), 1000))\n  }}\n  scan() {{}}\n}}\n")
    };
    let found = |text: String| {
        let td = TempDir::new().unwrap();
        write(td.path(), "src/a.ts", &text);
        let (_, report) = json(td.path(), &["--only", "uncleared-interval", "--fail-on", "none"]);
        report["findings"].as_array().unwrap().iter().map(|f| f["span"]["line"].as_u64().unwrap()).collect::<Vec<_>>()
    };
    assert_eq!(found(format!("{unref}{}", class("unrefTimer"))), [7]);
    assert_eq!(found(format!("{keep}{}", class("track"))), Vec::<u64>::new());
}
