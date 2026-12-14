//! Pillar 2 first-principles bug rules: registry, corpus coverage, and edge-case precision tests.

mod support;

use std::path::Path;
use support::{json, rules, slopzero, write};

const PILLAR2_RULES: &[&str] = &[
    "promise-all-partial-resource-leak",
    "regexp-unescaped-dynamic-input",
    "stale-async-state-overwrite",
    "object-assign-proto-hijack",
    "date-month-zero-indexed-bug",
    "windows-drive-or-sep-slice",
];

fn check_only(rule: &str, filename: &str, source: &str) -> Vec<String> {
    let td = tempfile::tempdir().unwrap();
    write(td.path(), filename, source);
    rules(&json(td.path(), &["--only", rule, "--fail-on", "none"]).1)
}

#[test]
fn all_six_rules_registered_with_at_least_two_tp_and_fp_corpus_cases() {
    let corpus = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/corpus");
    let listed = String::from_utf8(slopzero(&corpus, &["--list-rules"]).stdout).unwrap();
    for id in PILLAR2_RULES {
        assert!(listed.lines().any(|l| l.split_whitespace().next() == Some(id)), "`{id}` is not registered");
        for side in ["tp", "fp"] {
            let cases = std::fs::read_dir(corpus.join(id).join(side)).map_or(0, Iterator::count);
            assert!(cases >= 2, "`{id}` needs at least 2 {side}/ corpus cases, found {cases}");
        }
    }
}

#[test]
fn promise_all_partial_resource_leak_edges() {
    let r = "promise-all-partial-resource-leak";

    // TP: pre-created promise variables in array literal
    assert_eq!(
        check_only(
            r,
            "a.ts",
            r#"
export async function boot(db: { createConnection(): Promise<unknown> }, cache: { connect(): Promise<unknown> }) {
  const p1 = db.createConnection()
  const p2 = cache.connect()
  return Promise.all([p1, p2])
}
"#
        ),
        vec![r]
    );

    // TP: mkdtemp in map callback
    assert_eq!(
        check_only(
            r,
            "a.ts",
            r#"
export async function makeWorkdirs(fs: { mkdtemp(p: string): Promise<string> }, prefixes: string[]) {
  return Promise.all(prefixes.map((p) => fs.mkdtemp(p)))
}
"#
        ),
        vec![r]
    );

    // FP: pure data fetches
    assert!(
        check_only(
            r,
            "a.ts",
            r#"
export async function loadAll(urls: string[], fs: { readFile(p: string): Promise<string>; stat(p: string): Promise<unknown> }) {
  const a = await Promise.all(urls.map((u) => fetch(u)))
  const b = await Promise.all([fs.readFile('a'), fs.stat('b')])
  return [a, b]
}
"#
        )
        .is_empty()
    );

    // FP: single-element array cannot partially leak
    assert!(
        check_only(
            r,
            "a.ts",
            r#"
export async function openOne(fs: { open(p: string): Promise<unknown> }) {
  return Promise.all([fs.open('a')])
}
"#
        )
        .is_empty()
    );

    // FP: per-element `.catch` handler
    assert!(
        check_only(
            r,
            "a.ts",
            r#"
export async function safePair(pool: { connect(): Promise<unknown> }) {
  return Promise.all([pool.connect().catch(() => null), pool.connect().catch(() => null)])
}
"#
        )
        .is_empty()
    );

    // FP: outer tracking array cleaned in catch
    assert!(
        check_only(
            r,
            "a.ts",
            r#"
export async function tracked(fs: { open(p: string): Promise<{ close(): Promise<void> }> }, paths: string[]) {
  const opened: { close(): Promise<void> }[] = []
  try {
    return await Promise.all(
      paths.map(async (p) => {
        const h = await fs.open(p)
        opened.push(h)
        return h
      }),
    )
  } catch (err) {
    await Promise.allSettled(opened.map((h) => h.close()))
    throw err
  }
}
"#
        )
        .is_empty()
    );
}

#[test]
fn regexp_unescaped_dynamic_input_edges() {
    let r = "regexp-unescaped-dynamic-input";

    // TP: member property host/domain/word
    assert_eq!(
        check_only(
            r,
            "a.ts",
            r#"
export function matchHost(url: { host: string }, target: string): boolean {
  return new RegExp(`^https://${url.host}/`).test(target)
}
"#
        ),
        vec![r]
    );

    // TP: string concatenation with delimiter
    assert_eq!(
        check_only(
            r,
            "a.ts",
            r#"
export function splitBy(delimiter: string, text: string): string[] {
  return text.split(new RegExp(delimiter + '\\s*'))
}
"#
        ),
        vec![r]
    );

    // FP: `.replace(...)` escaping inline or in local variable
    assert!(
        check_only(
            r,
            "a.ts",
            r#"
export function matchSafe(prefix: string, host: string, input: string): boolean {
  const cleanHost = host.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')
  const a = new RegExp(`^${prefix.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')}/`)
  const b = new RegExp(`^https://${cleanHost}/`)
  return a.test(input) && b.test(input)
}
"#
        )
        .is_empty()
    );

    // FP: regex fragment variable names and `.source`
    assert!(
        check_only(
            r,
            "a.ts",
            r#"
export function build(reA: RegExp, pattern: string, globPattern: string, rx: string): RegExp {
  return new RegExp(`^(${reA.source}|${pattern}|${globPattern}|${rx})$`)
}
"#
        )
        .is_empty()
    );

    // FP: const string literal binding
    assert!(
        check_only(
            r,
            "a.ts",
            r#"
const PREFIX = 'api'
export function matchConst(route: string): boolean {
  return new RegExp(`^/${PREFIX}/v1$`).test(route)
}
"#
        )
        .is_empty()
    );
}

#[test]
fn stale_async_state_overwrite_edges() {
    let r = "stale-async-state-overwrite";

    // TP: array spread from pre-await snapshot on parameter state
    assert_eq!(
        check_only(
            r,
            "a.ts",
            r#"
export async function appendItem(state: { items: string[] }, fetchItem: () => Promise<string>) {
  const list = state.items
  const item = await fetchItem()
  state.items = [...list, item]
}
"#
        ),
        vec![r]
    );

    // TP: compound assignment across await
    assert_eq!(
        check_only(
            r,
            "a.ts",
            r#"
let total = 0
export async function add(load: () => Promise<number>) {
  total += await load()
  return total
}
"#
        ),
        vec![r]
    );

    // TP: outer module let snapshot + derived local
    assert_eq!(
        check_only(
            r,
            "a.ts",
            r#"
let counter = 0
export async function bump(work: () => Promise<void>) {
  const prev = counter
  const next = prev + 1
  await work()
  counter = next
}
"#
        ),
        vec![r]
    );

    // FP: local let declared in the same function
    assert!(
        check_only(
            r,
            "a.ts",
            r#"
export async function localAccum(load: () => Promise<number>) {
  let acc = 0
  const prev = acc
  const delta = await load()
  acc = prev + delta
  return acc
}
"#
        )
        .is_empty()
    );

    // FP: overwriting with fresh result from await (does not use pre-await snapshot)
    assert!(
        check_only(
            r,
            "a.ts",
            r#"
export class Profile {
  name = ''
  async refresh(load: () => Promise<string>) {
    const oldName = this.name
    const fresh = await load()
    this.name = fresh
    return oldName
  }
}
"#
        )
        .is_empty()
    );

    // FP: inside mutex/lock wrapper
    assert!(
        check_only(
            r,
            "a.ts",
            r#"
declare function withLock<T>(fn: () => Promise<T>): Promise<T>
export class Counter {
  count = 0
  increment(load: () => Promise<number>) {
    return withLock(async () => {
      const prev = this.count
      const delta = await load()
      this.count = prev + delta
    })
  }
}
"#
        )
        .is_empty()
    );
}

#[test]
fn object_assign_proto_hijack_edges() {
    let r = "object-assign-proto-hijack";

    // TP: Hono-style `await c.req.json()`
    assert_eq!(
        check_only(
            r,
            "a.ts",
            r#"
interface Context { req: { json(): Promise<Record<string, unknown>> } }
export async function update(c: Context, target: Record<string, unknown>) {
  const data = await c.req.json()
  return Object.assign(target, data)
}
"#
        ),
        vec![r]
    );

    // TP: `Object.defineProperties(target, event.body)`
    assert_eq!(
        check_only(
            r,
            "a.ts",
            r#"
export function attach(target: Record<string, unknown>, event: { body: PropertyDescriptorMap }) {
  return Object.defineProperties(target, event.body)
}
"#
        ),
        vec![r]
    );

    // FP: `JSON.parse` with reviver function
    assert!(
        check_only(
            r,
            "a.ts",
            r#"
export function safeReviver(target: Record<string, unknown>, raw: string) {
  const parsed: unknown = JSON.parse(raw, (k, v: unknown) => (k === 'bad' ? undefined : v))
  return Object.assign(target, parsed)
}
"#
        )
        .is_empty()
    );

    // FP: plain object literal source
    assert!(
        check_only(
            r,
            "a.ts",
            r#"
export function mergeLiteral(target: Record<string, unknown>, name: string) {
  return Object.assign(target, { name })
}
"#
        )
        .is_empty()
    );

    // FP: `__proto__` guard present in function
    assert!(
        check_only(
            r,
            "a.ts",
            r#"
export function mergeGuarded(target: Record<string, unknown>, req: { body: Record<string, unknown> }) {
  if ('__proto__' in req.body || 'constructor' in req.body) {
    throw new Error('forbidden key')
  }
  return Object.assign(target, req.body)
}
"#
        )
        .is_empty()
    );
}

#[test]
fn date_month_zero_indexed_bug_edges() {
    let r = "date-month-zero-indexed-bug";

    // TP: template literal formatting getMonth without + 1
    assert_eq!(
        check_only(
            r,
            "a.ts",
            r#"
export function ymd(d: Date): string {
  return `${d.getFullYear()}-${d.getMonth()}-${d.getDate()}`
}
"#
        ),
        vec![r]
    );

    // TP: `getUTCMonth() === 12` comparison
    assert_eq!(
        check_only(
            r,
            "a.ts",
            r#"
export function isDecember(d: Date): boolean {
  return d.getUTCMonth() === 12
}
"#
        ),
        vec![r]
    );

    // TP: `setUTCMonth(12)`
    assert_eq!(
        check_only(
            r,
            "a.ts",
            r#"
export function toDec(d: Date): void {
  d.setUTCMonth(12)
}
"#
        ),
        vec![r]
    );

    // TP: `d.getMonth().toString().padStart(2, '0')`
    assert_eq!(
        check_only(
            r,
            "a.ts",
            r#"
export function mm(d: Date): string {
  return d.getMonth().toString().padStart(2, '0')
}
"#
        ),
        vec![r]
    );

    // FP: `setMonth(12, 0)` (last day of December idiom)
    assert!(
        check_only(
            r,
            "a.ts",
            r#"
export function endOfYear(d: Date): void {
  d.setMonth(12, 0)
}
"#
        )
        .is_empty()
    );

    // FP: local variable mutated with `+= 1` before formatting
    assert!(
        check_only(
            r,
            "a.ts",
            r#"
export function formatMutated(d: Date): string {
  let m = d.getMonth()
  m += 1
  return String(m).padStart(2, '0')
}
"#
        )
        .is_empty()
    );
}

#[test]
fn windows_drive_or_sep_slice_edges() {
    let r = "windows-drive-or-sep-slice";

    // TP: inline `fileUrl.replace(/^file:\/\//, '')`
    assert_eq!(
        check_only(
            r,
            "a.ts",
            r#"
export function stripInline(fileUrl: string): string {
  return fileUrl.replace(/^file:\/\//, '')
}
"#
        ),
        vec![r]
    );

    // TP: `url.slice('file://'.length)` and `fileUrl.slice(7)`
    assert_eq!(
        check_only(
            r,
            "a.ts",
            r#"
export function fromUrl(url: string): string {
  return url.slice('file://'.length)
}
"#
        ),
        vec![r]
    );

    assert_eq!(
        check_only(
            r,
            "a.ts",
            r#"
export function fromImportMeta(): string {
  return import.meta.url.slice(7)
}
"#
        ),
        vec![r]
    );

    // TP: `new URL(..., import.meta.url).pathname` passed directly to `readFileSync`
    assert_eq!(
        check_only(
            r,
            "a.ts",
            r#"
import { readFileSync } from 'node:fs'
export function loadCfg(): string {
  const cfgPath = new URL('./cfg.json', import.meta.url).pathname
  return readFileSync(cfgPath, 'utf8')
}
"#
        ),
        vec![r]
    );

    // TP: `import.meta.dirname.split('/')`
    assert_eq!(
        check_only(
            r,
            "a.ts",
            r#"
export function parts(): string[] {
  return import.meta.dirname.split('/')
}
"#
        ),
        vec![r]
    );

    // FP: `node:path/posix` explicit POSIX import
    assert!(
        check_only(
            r,
            "a.ts",
            r#"
import { join } from 'node:path/posix'
export function posixParts(a: string, b: string): string[] {
  return join(a, b).split('/')
}
"#
        )
        .is_empty()
    );

    // FP: HTTP request URL path splitting
    assert!(
        check_only(
            r,
            "a.ts",
            r#"
export function splitRoute(req: { url: string }, href: string): string[] {
  return [...req.url.split('/'), ...href.split('/')]
}
"#
        )
        .is_empty()
    );
}
