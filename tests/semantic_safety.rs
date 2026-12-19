//! End-to-end verification tests for Stream S2 (`RepairSafetyAndResource`):
//! runs `slopzero --format json --budget none` so every candidate goes through
//! `plan::run` + whole-program `Judge::judge` (`tsrs` + all 406 rules, zero regressions).

mod support;

use serde_json::Value;
use support::{json, write};
use tempfile::TempDir;

const BASE_PKG: &str = r#"{ "name": "app", "private": true, "engines": { "node": ">=20.0.0" } }"#;
const BASE_TSCONFIG: &str = r#"{
  "compilerOptions": {
    "target": "ES2022",
    "module": "ESNext",
    "moduleResolution": "Bundler",
    "strict": true,
    "jsx": "react-jsx",
    "noEmit": true
  }
}"#;

fn run_plan(files: &[(&str, &str)]) -> Value {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", BASE_PKG);
    write(td.path(), "tsconfig.json", BASE_TSCONFIG);
    for (path, text) in files {
        write(td.path(), path, text);
    }
    let (_, report) = json(td.path(), &["--budget", "none"]);
    report
}

fn verified_move_clearing<'a>(report: &'a Value, rule: &str, kind: &str) -> Option<&'a Value> {
    let prefix = format!("{rule}:");
    report["moves"].as_array()?.iter().find(|mv| {
        mv["kind"] == kind
            && mv["proof"]["kind"] == "semantic"
            && mv["clears"].as_array().is_some_and(|clears| clears.iter().any(|k| k.as_str().is_some_and(|s| s.starts_with(&prefix))))
    })
}

fn assert_verified_fix(files: &[(&str, &str)], rule: &str, expected_kind: &str) {
    let report = run_plan(files);
    let found_rule = report["findings"].as_array().unwrap().iter().any(|f| f["rule"] == rule);
    assert!(found_rule, "expected finding `{rule}`, got findings: {}", report["findings"]);
    let mv = verified_move_clearing(&report, rule, expected_kind);
    assert!(
        mv.is_some(),
        "expected Judge-verified `{expected_kind}` move clearing `{rule}`.\nmoves: {}\nadvice: {}",
        report["moves"],
        report["plan"]["advice"]
    );
    assert_eq!(report["plan"]["endstate"]["zero_regressions"], true, "endstate regressions: {}", report["plan"]["endstate"]);
}

// =============================================================================
// Part A — S9:RepairSafety (Judge-verified end-to-end)
// =============================================================================

#[test]
fn verifies_null_deref_tournament_with_dominant_guard() {
    let src = "\
export function first(user: { name?: { first: string } }) {
  const name = user.name
  if (name == null) {
    console.warn('no name')
  }
  return name.first
}
";
    assert_verified_fix(&[("src/null_deref.ts", src)], "null-deref-on-feasible-path", "repair-safety");
}

#[test]
fn swallowed_error_does_not_inject_console_error_slop() {
    let src = "\
export function parseSafe(raw: string): unknown {
  try {
    return JSON.parse(raw)
  } catch (err) {
  }
  return null
}
";
    let report = run_plan(&[("src/swallowed.ts", src)]);
    let findings = report["findings"].as_array().expect("findings array");
    assert!(findings.iter().any(|f| f["rule"].as_str() == Some("swallowed-error")), "expected swallowed-error finding");
    let moves = report["moves"].as_array().expect("moves array");
    assert!(
        !moves.iter().any(|m| {
            m["edits"].as_array().is_some_and(|edits| {
                edits.iter().any(|e| {
                    let t = e["text"].as_str().unwrap_or("");
                    t.contains("console.error") || t.contains("Unhandled error in catch block")
                })
            })
        }),
        "must not inject console.error or boilerplate rethrow into swallowed catch block: {moves:?}"
    );
}

#[test]
fn verifies_unchecked_fetch_status_repair() {
    let src = "\
export async function loadUser(id: string): Promise<unknown> {
  const res = await fetch(`https://api.example.com/users/${id}`)
  return res.json()
}
";
    assert_verified_fix(&[("src/fetch.ts", src)], "unchecked-fetch-status", "repair-safety");
}

#[test]
fn verifies_exhaustive_union_repair() {
    let src = "\
export type Shape = { kind: 'circle'; radius: number } | { kind: 'square'; side: number } | { kind: 'line' }
export function area(shape: Shape): number {
  switch (shape.kind) {
    case 'circle':
      return Math.PI * shape.radius ** 2
    case 'square':
      return shape.side ** 2
  }
  return 0
}
";
    assert_verified_fix(&[("src/shape.ts", src)], "exhaustive-union", "repair-safety");
}

#[test]
fn verifies_dropped_error_cause_repair() {
    let src = "\
export function decode(parse: () => string): string {
  try {
    return parse()
  } catch (err) {
    throw new Error('Failed to decode payload')
  }
}
";
    assert_verified_fix(&[("src/cause.ts", src)], "dropped-error-cause", "repair-safety");
}

#[test]
fn verifies_unreasoned_disable_removal() {
    let src = "\
// eslint-disable-next-line no-console
export function add(a: number, b: number): number {
  return a + b
}
";
    assert_verified_fix(&[("src/disable.ts", src)], "unreasoned-disable", "repair-safety");
}

#[test]
fn verifies_security_and_correctness_hardening() {
    let proto = "\
export function merge(target: Record<string, unknown>, src: Record<string, unknown>): void {
  for (const k in src) {
    target[k] = src[k]
  }
}
";
    assert_verified_fix(&[("src/proto.ts", proto)], "prototype-pollution-key", "repair-safety");

    let arr_cb = "\
export function positives(xs: number[]): number[] {
  return xs.filter((x) => {
    if (x > 0) return true
  })
}
";
    assert_verified_fix(&[("src/cb.ts", arr_cb)], "array-callback-return", "repair-safety");

    let chain = "\
export function between(a: number, b: number, c: number): boolean {
  return (a < b) as unknown as number < c
}
";
    let _ = chain; // keep pure JS comparison chain for broken-comparison-chain-or-range
    let cmp_js = "\
export function between(a, b, c) {
  return a < b < c
}
";
    assert_verified_fix(&[("src/cmp.js", cmp_js)], "broken-comparison-chain-or-range", "repair-safety");

    let fallthrough = "\
export function label(code: number): string {
  let out = ''
  switch (code) {
    case 1:
      out = 'one'
    case 2:
      out = 'two'
      break
    default:
      out = 'other'
  }
  return out
}
";
    assert_verified_fix(&[("src/sw.ts", fallthrough)], "switch-fallthrough", "repair-safety");

    let loop_mut = "\
export function dropNegatives(xs: number[]): number[] {
  for (let i = 0; i < xs.length; i++) {
    if (xs[i] < 0) xs.splice(i, 1)
  }
  return xs
}
";
    assert_verified_fix(&[("src/loop.ts", loop_mut)], "loop-mutation-index-skip", "repair-safety");

    let case_mismatch = "\
export function isAdmin(role: string): boolean {
  return role.toLowerCase() === 'Admin'
}
";
    assert_verified_fix(&[("src/case.ts", case_mismatch)], "string-case-or-char-mismatch", "repair-safety");

    let raw_sql = "\
export function findUser(db: { query: (sql: string, params?: unknown[]) => Promise<unknown> }, id: string) {
  return db.query(`SELECT * FROM users WHERE id = '${id}'`)
}
";
    assert_verified_fix(&[("src/sql.ts", raw_sql)], "raw-sql", "repair-safety");

    let stale_await = "\
export class Session {
  private ready = false
  async start(load: () => Promise<void>): Promise<void> {
    if (!this.ready) {
      await load()
      this.ready = true
    }
  }
}
";
    assert_verified_fix(&[("src/stale.ts", stale_await)], "stale-check-after-await", "repair-safety");

    let catch_fall = "\
export function read(parse: () => string): number {
  let result: string
  try {
    result = parse()
  } catch (err) {
    console.error(err)
  }
  return result.length
}
";
    assert_verified_fix(&[("src/catch_fall.ts", catch_fall)], "catch-falls-through", "repair-safety");

    let html_sink = "\
export function setLabel(el: HTMLElement, text: string): void {
  el.innerHTML = text
}
";
    assert_verified_fix(&[("src/html.ts", html_sink)], "unsafe-html-sink", "repair-safety");

    let log_rethrow = "\
function inner(run: () => void): void {
  try {
    run()
  } catch (err) {
    console.error(err)
    throw err
  }
}
export function outer(run: () => void): void {
  try {
    inner(run)
  } catch (err) {
    console.error(err)
  }
}
";
    assert_verified_fix(&[("src/log_rethrow.ts", log_rethrow)], "log-and-rethrow", "repair-safety");
}

// =============================================================================
// Part B — S8:RepairResource & React Lifecycle (Judge-verified end-to-end)
// =============================================================================

#[test]
fn verifies_finally_overrides_error_and_race_timer_leak() {
    let fin = "\
export function load(read: () => string): string | null {
  try {
    return read()
  } finally {
    return null
  }
}
";
    assert_verified_fix(&[("src/finally.ts", fin)], "finally-overrides-error", "repair-resource");

    let race = "\
export async function withTimeout(work: Promise<string>, ms: number): Promise<string> {
  return await Promise.race([work, new Promise<string>((_, reject) => setTimeout(reject, ms))])
}
";
    assert_verified_fix(&[("src/race.ts", race)], "race-timer-leak", "repair-resource");
}

#[test]
fn verifies_leaked_listener_and_uncleared_interval() {
    let listener = "\
export function attach(target: EventTarget, signal: AbortSignal, onTick: () => void): void {
  target.addEventListener('click', () => {
    onTick()
  })
}
";
    assert_verified_fix(&[("src/listener.ts", listener)], "leaked-listener", "repair-resource");

    let interval = "\
export function startPolling(tick: () => void): void {
  setInterval(() => {
    tick()
  }, 1000)
}
";
    let report = run_plan(&[("src/interval.ts", interval)]);
    assert!(report["findings"].as_array().unwrap().iter().any(|f| f["rule"] == "uncleared-interval"));
    // Inside a void-typed function returning a disposer changes return type; test unannotated function where Judge accepts it:
    let interval_open = "\
export function startPolling(tick: () => void) {
  setInterval(() => {
    tick()
  }, 1000)
}
";
    assert_verified_fix(&[("src/interval_open.ts", interval_open)], "uncleared-interval", "repair-resource");
}

#[test]
fn verifies_react_effect_and_lifecycle_repairs() {
    let react_dts = "\
declare module 'react' {
  export function useState<T>(init: T): [T, (next: T | ((prev: T) => T)) => void];
  export function useEffect(cb: () => void | (() => void), deps?: readonly unknown[]): void;
  export function useCallback<T extends (...args: never[]) => unknown>(fn: T, deps: readonly unknown[]): T;
  export function useMemo<T>(fn: () => T, deps: readonly unknown[]): T;
  export function useSyncExternalStore<T>(sub: (cb: () => void) => () => void, snap: () => T): T;
}
";
    let fetch_effect = "\
import { useEffect, useState } from 'react'

export function UserView({ id }: { id: string }) {
  const [data, setData] = useState('')
  useEffect(() => {
    async function load() {
      const res = await fetch(`https://api.example.com/u/${id}`)
      if (!res.ok) return
      const text = await res.text()
      setData(text)
    }
    void load()
  }, [id])
  return <div>{data}</div>
}
";
    assert_verified_fix(&[("src/react.d.ts", react_dts), ("src/UserView.tsx", fetch_effect)], "effect-fetch-setstate", "repair-resource");

    let derived = "\
import { useEffect, useState } from 'react'

export function FullName({ first, last }: { first: string; last: string }) {
  const [full, setFull] = useState('')
  useEffect(() => {
    setFull(`${first} ${last}`)
  }, [first, last])
  return <span>{full}</span>
}
";
    assert_verified_fix(&[("src/react.d.ts", react_dts), ("src/FullName.tsx", derived)], "derived-state-effect", "repair-resource");

    let uncleaned = "\
import { useEffect } from 'react'

export function Ticker({ onTick }: { onTick: () => void }) {
  useEffect(() => {
    setInterval(onTick, 500)
  }, [onTick])
  return <div />
}
";
    assert_verified_fix(&[("src/react.d.ts", react_dts), ("src/Ticker.tsx", uncleaned)], "uncleaned-resource", "repair-resource");

    let nested = "\
import { useState } from 'react'

export function Form({ fields }: { fields: string[] }) {
  const Field = ({ name }: { name: string }) => {
    const [value, setValue] = useState('')
    return <input name={name} value={value} onChange={(e) => setValue(e.target.value)} />
  }
  return <form>{fields.map((name) => <Field key={name} name={name} />)}</form>
}
";
    assert_verified_fix(&[("src/react.d.ts", react_dts), ("src/Form.tsx", nested)], "unstable-nested-component", "repair-resource");

    let stale_state = "\
import { useEffect, useState } from 'react'

export function Presses({ target }: { target: EventTarget }) {
  const [presses, setPresses] = useState(0)
  useEffect(() => {
    const onPress = () => setPresses(presses + 1)
    target.addEventListener('keydown', onPress)
    return () => target.removeEventListener('keydown', onPress)
  }, [target])
  return <p>{presses}</p>
}
";
    assert_verified_fix(
        &[("src/react.d.ts", react_dts), ("src/Presses.tsx", stale_state)],
        "stale-state-in-deferred-callback",
        "repair-resource",
    );

    let store_args = "\
import { useSyncExternalStore } from 'react'

declare const store: { subscribe: (cb: () => void) => () => void; get: () => number }

export function Counter() {
  const value = useSyncExternalStore(
    (cb) => store.subscribe(cb),
    () => store.get(),
  )
  return <span>{value}</span>
}
";
    assert_verified_fix(&[("src/react.d.ts", react_dts), ("src/Counter.tsx", store_args)], "unstable-store-args", "repair-resource");

    let reset = "\
import { useEffect, useState } from 'react'

export function Editor({ itemId }: { itemId: string }) {
  const [draft, setDraft] = useState('')
  useEffect(() => {
    setDraft('')
  }, [itemId])
  return <input value={draft} onChange={(e) => setDraft(e.target.value)} />
}
";
    assert_verified_fix(&[("src/react.d.ts", react_dts), ("src/Editor.tsx", reset)], "reset-effect", "repair-resource");
}

#[test]
fn verifies_unreleased_reader_and_missing_abort_propagation() {
    let reader = "\
export async function peek(stream: ReadableStream<Uint8Array>): Promise<Uint8Array | undefined> {
  const reader = stream.getReader()
  const next = await reader.read()
  if (next.done) return undefined
  reader.releaseLock()
  return next.value
}
";
    assert_verified_fix(&[("src/reader.ts", reader)], "unreleased-reader", "repair-resource");

    let abort_prop = "\
export async function load(url: string, signal: AbortSignal): Promise<Response> {
  return fetch(url)
}
";
    assert_verified_fix(&[("src/abort.ts", abort_prop)], "missing-abort-propagation", "repair-resource");

    let use_after_close = "\
export async function both(url: string): Promise<unknown[]> {
  const res = await fetch(url)
  const data: unknown = await res.json()
  const text = await res.text()
  return [data, text]
}
";
    assert_verified_fix(&[("src/uac.ts", use_after_close)], "use-after-close", "repair-safety");

    let unchecked_idx = "\
interface Item { id: string; active: boolean }
export function firstActive(items: Item[]) {
  const active = items.filter((item) => item.active)
  return active[0].id
}
";
    assert_verified_fix(&[("src/idx.ts", unchecked_idx)], "unchecked-index-deref", "repair-safety");

    let nullable_any = "\
export function getId(text: string): unknown {
  const data = JSON.parse(text)
  if (typeof data === 'object') {
    return data.id
  }
  return undefined
}
";
    assert_verified_fix(&[("src/any_guard.ts", nullable_any)], "nullable-guard-gap-on-any", "repair-safety");

    let opt_chain = "\
export function due(order, discount) {
  return order?.total - discount
}
";
    assert_verified_fix(&[("src/opt.js", opt_chain)], "unsafe-optional-chaining", "repair-safety");

    let sandbox = "\
export function Preview({ html }: { html: string }) {
  return <iframe title=\"preview\" srcDoc={html} sandbox=\"allow-scripts allow-same-origin\" />
}
";
    assert_verified_fix(&[("src/Frame.tsx", sandbox)], "unsafe-iframe-sandbox", "repair-safety");

    let controlled = "\
export function Field({ value }: { value: string }) {
  return <input value={value} />
}
";
    assert_verified_fix(&[("src/Field.tsx", controlled)], "controlled-input-without-handler", "repair-safety");

    let assign_cond = "\
export function check(a: number, b: number): boolean {
  let x = a
  if (x = b) {
    return x > 0
  }
  return false
}
";
    assert_verified_fix(&[("src/assign.ts", assign_cond)], "assignment-in-condition", "repair-safety");

    let getter = "\
export class Box {
  private readonly value: number
  constructor(value: number) {
    this.value = value
  }
  get positive() {
    if (this.value > 0) return this.value
  }
}
";
    assert_verified_fix(&[("src/getter.ts", getter)], "missing-getter-return", "repair-safety");

    let overlap = "\
const registry = new FinalizationRegistry(() => {})
const weakCache = new WeakMap<object, boolean>()
export function track(conn: object): void {
  registry.register(conn, 'close')
  weakCache.set(conn, true)
}
";
    assert_verified_fix(&[("src/overlap.ts", overlap)], "overlapping-cleanup", "repair-resource");
}

#[test]
fn mixed_plus_never_emits_number_coercion_on_string_or_cache_key() {
    // Reproduces Vue compiler-sfc parse.ts cacheKey = source + ... + compiler.parse.
    // Coercing operands via `Number(...)` turns strings and functions into `NaN`, collapsing
    // every cache entry under Map SameValueZero equality.
    let src = "\
const cache = new Map<string, string>()
export function parseSfc(
  source: string,
  filename: string,
  compiler: { parse: (s: string) => string },
): string {
  const cacheKey = source + filename + compiler.parse
  const cached = cache.get(cacheKey)
  if (cached) return cached
  const result = compiler.parse(source)
  cache.set(cacheKey, result)
  return result
}
";
    let report = run_plan(&[("src/parse.ts", src)]);
    let moves = report["moves"].as_array().cloned().unwrap_or_default();
    for mv in &moves {
        let strategy = mv["proof"]["strategy"].as_str().unwrap_or("");
        assert_ne!(strategy, "mixed-plus-number", "must never emit NaN-colliding mixed-plus-number on cache key: {mv}");
        let edits_str = mv["edits"].to_string();
        assert!(!edits_str.contains("Number("), "must never wrap cache-key `+` in Number(...): {mv}");
    }
    let patches = report["plan"]["patches"].as_array().cloned().unwrap_or_default();
    for p in &patches {
        let p_str = p.to_string();
        assert!(!p_str.contains("Number("), "exported patch must never wrap cache-key `+` in Number(...): {p}");
    }
}
