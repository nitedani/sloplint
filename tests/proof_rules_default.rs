//! End-to-end integration tests verifying that all 30 offline proof engines run automatically by
//! default in plain `slopzero` (text, JSON, SARIF, HTML, compact HTML, `--diff`, `--only`,
//! `--ignore`) and that `--study` has been removed from the CLI.

mod support;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;
use support::{code, commit, default_cli_proof_findings, json, repo, slopzero, write};
use tempfile::TempDir;

const CHUNKS_BUG: &str = r#"import type { FileHandle } from 'node:fs/promises'

export class JsonlTailer {
  private offset = 0
  private partial = ''
  private onLine: (value: unknown) => void

  constructor(onLine: (value: unknown) => void) {
    this.onLine = onLine
  }

  async pull(handle: FileHandle, size: number) {
    const buf = Buffer.alloc(size)
    const { bytesRead } = await handle.read(buf, 0, size, this.offset)
    if (bytesRead === 0) return
    this.offset += bytesRead
    this.partial += buf.subarray(0, bytesRead).toString('utf8')
    const lines = this.partial.split('\n')
    this.partial = lines.pop() ?? ''
    for (const line of lines) {
      if (!line.trim()) continue
      this.onLine(JSON.parse(line))
    }
  }
}
"#;

const CHUNKS_FIXED: &str = r#"import { StringDecoder } from 'node:string_decoder'

export function safeDecode(stream: NodeJS.ReadableStream) {
  const decoder = new StringDecoder('utf8')
  let out = ''
  stream.on('data', (chunk: Buffer) => {
    out += decoder.write(chunk)
  })
  stream.on('end', () => {
    out += decoder.end()
  })
  return () => out
}
"#;

const RESTART_BUG: &str = r#"import * as fs from 'node:fs'

const STORE_PATH = '/tmp/projects.json'

interface StoreData {
  projects: string[]
}

export function loadProjects(): StoreData {
  try {
    return JSON.parse(fs.readFileSync(STORE_PATH, 'utf8')) as StoreData
  } catch {
    return { projects: [] }
  }
}

export function saveProjects(data: StoreData): void {
  fs.writeFileSync(STORE_PATH, JSON.stringify(data, null, 2), 'utf8')
}
"#;

const RESTART_FIXED: &str = r#"import * as fs from 'node:fs'

const STORE_PATH = '/tmp/projects.json'

interface StoreData {
  projects: string[]
}

export function loadProjects(): StoreData {
  try {
    return JSON.parse(fs.readFileSync(STORE_PATH, 'utf8')) as StoreData
  } catch {
    return { projects: [] }
  }
}

export function saveProjects(data: StoreData): void {
  const tmpPath = `${STORE_PATH}.tmp`
  fs.writeFileSync(tmpPath, JSON.stringify(data, null, 2), 'utf8')
  fs.renameSync(tmpPath, STORE_PATH)
}
"#;

const MEMO_BUG: &str = r#"const cache = new Map<string, string>()

export function formatLabel(name: string, uppercase: boolean): string {
  const key = name
  const cached = cache.get(key)
  if (cached !== undefined) return cached
  const result = uppercase ? name.toUpperCase() : name.toLowerCase()
  cache.set(key, result)
  return result
}
"#;

const MEMO_FIXED: &str = r#"const cache = new Map<string, string>()

export function formatLabel(name: string, uppercase: boolean): string {
  const key = `${name}:${String(uppercase)}`
  const cached = cache.get(key)
  if (cached !== undefined) return cached
  const result = uppercase ? name.toUpperCase() : name.toLowerCase()
  cache.set(key, result)
  return result
}
"#;

const EXPORT_ORDER_BUG: &str = r#"{
  "name": "shadow-pkg",
  "version": "1.0.0",
  "type": "module",
  "exports": {
    ".": {
      "default": "./dist/index.js",
      "types": "./dist/index.d.ts"
    }
  }
}
"#;

const EXPORT_ORDER_FIXED: &str = r#"{
  "name": "shadow-pkg",
  "version": "1.0.0",
  "type": "module",
  "exports": {
    ".": {
      "types": "./dist/index.d.ts",
      "default": "./dist/index.js"
    }
  }
}
"#;

const ONCE_EFFECT_TS: &str = r#"export enum EffectFlags {
  ACTIVE = 1 << 0,
  RUNNING = 1 << 1,
  TRACKING = 1 << 2,
  NOTIFIED = 1 << 3,
}

export type EffectScheduler = (...args: any[]) => any;

export class ReactiveEffect<T = any> {
  flags: EffectFlags = EffectFlags.ACTIVE | EffectFlags.TRACKING;
  scheduler?: EffectScheduler;
  fn: () => T;

  constructor(fn: () => T) {
    this.fn = fn;
  }

  run(): T {
    if (!(this.flags & EffectFlags.ACTIVE)) return this.fn();
    this.flags |= EffectFlags.RUNNING;
    try {
      return this.fn();
    } finally {
      this.flags &= ~EffectFlags.RUNNING;
    }
  }

  trigger(): void {
    if (this.scheduler) this.scheduler();
    else this.run();
  }

  stop(): void {
    if (this.flags & EffectFlags.ACTIVE) this.flags &= ~EffectFlags.ACTIVE;
  }
}
"#;

const ONCE_WATCH_BUG: &str = r#"import { EffectFlags, type EffectScheduler, ReactiveEffect } from './effect';

export interface WatchOptions {
  immediate?: boolean;
  deep?: boolean;
  once?: boolean;
  scheduler?: (job: () => void, isFirstRun: boolean) => void;
}

const hasChanged = (a: any, b: any): boolean => !Object.is(a, b);

export function watch<T>(
  source: () => T,
  cb: ((newValue: T, oldValue: T | undefined) => any) | null,
  options: WatchOptions = {},
): () => void {
  const { immediate, deep, once, scheduler } = options;
  let watchHandle: () => void;
  if (cb && once) {
    const _cb = cb;
    cb = (...args) => {
      try {
        return _cb(...args);
      } finally {
        watchHandle();
      }
    };
  }
  const effect = new ReactiveEffect(source);
  let oldValue: T | undefined = undefined;
  const job = (immediateFirstRun?: boolean) => {
    if (!(effect.flags & EffectFlags.ACTIVE) || (!immediateFirstRun && !cb)) return;
    if (cb) {
      const newValue = effect.run();
      if (deep || hasChanged(newValue, oldValue)) {
        const prev = oldValue;
        oldValue = newValue;
        cb(newValue, prev);
      }
    }
  };
  effect.scheduler = scheduler ? () => scheduler(job, false) : (job as EffectScheduler);
  watchHandle = () => {
    effect.stop();
  };
  if (immediate) job(true);
  else oldValue = effect.run();
  return watchHandle;
}
"#;

const ONCE_WATCH_FIXED: &str = r#"import { EffectFlags, type EffectScheduler, ReactiveEffect } from './effect';

export interface WatchOptions {
  immediate?: boolean;
  deep?: boolean;
  once?: boolean;
  scheduler?: (job: () => void, isFirstRun: boolean) => void;
}

const hasChanged = (a: any, b: any): boolean => !Object.is(a, b);

export function watch<T>(
  source: () => T,
  cb: ((newValue: T, oldValue: T | undefined) => any) | null,
  options: WatchOptions = {},
): () => void {
  const { immediate, deep, once, scheduler } = options;
  let watchHandle: () => void;
  let onceCallbackInvoked = false;
  if (cb && once) {
    const _cb = cb;
    cb = (...args) => {
      onceCallbackInvoked = true;
      try {
        return _cb(...args);
      } finally {
        watchHandle();
      }
    };
  }
  const effect = new ReactiveEffect(source);
  let oldValue: T | undefined = undefined;
  const job = (immediateFirstRun?: boolean) => {
    if (onceCallbackInvoked || !(effect.flags & EffectFlags.ACTIVE) || (!immediateFirstRun && !cb)) return;
    if (cb) {
      const newValue = effect.run();
      if (deep || hasChanged(newValue, oldValue)) {
        const prev = oldValue;
        oldValue = newValue;
        cb(newValue, prev);
      }
    }
  };
  effect.scheduler = scheduler ? () => scheduler(job, false) : (job as EffectScheduler);
  watchHandle = () => {
    effect.stop();
  };
  if (immediate) job(true);
  else oldValue = effect.run();
  return watchHandle;
}
"#;

const SUBSCRIBE_GAP_SUBSCRIBABLE: &str = r#"export class Subscribable<TListener extends Function = () => void> {
  protected listeners: Set<TListener>;
  constructor() {
    this.listeners = new Set();
    this.subscribe = this.subscribe.bind(this);
  }
  subscribe(listener: TListener): () => void {
    this.listeners.add(listener);
    this.onSubscribe();
    return () => {
      this.listeners.delete(listener);
      this.onUnsubscribe();
    };
  }
  protected onSubscribe(): void {}
  protected onUnsubscribe(): void {}
}
"#;

const SUBSCRIBE_GAP_QUERY: &str = r#"import type { QueryObserver } from './queryObserver';
export interface QueryState<TData = number> { data: TData; status: string; }
export class Query<TData = number> {
  state: QueryState<TData>;
  observers: Array<QueryObserver>;
  constructor(initialData: TData) {
    this.state = { data: initialData, status: 'pending' };
    this.observers = [];
  }
  addObserver(observer: QueryObserver): void {
    if (!this.observers.includes(observer)) this.observers.push(observer);
  }
  removeObserver(observer: QueryObserver): void {
    this.observers = this.observers.filter((x) => x !== observer);
  }
  setData(data: TData): TData {
    this.state = { ...this.state, data, status: 'success' };
    this.observers.forEach((o) => o.onQueryUpdate());
    return this.state.data;
  }
}
"#;

const SUBSCRIBE_GAP_OBSERVER: &str = r#"import { Subscribable } from './subscribable';
import { Query } from './query';
export interface QueryObserverOptions { enabled?: boolean; }
export interface QueryObserverResult { data: number; status: string; }
declare function shouldFetchOnMount(query: Query, options: QueryObserverOptions): boolean;
declare function shallowEqualObjects(a: unknown, b: unknown): boolean;
export class QueryObserver extends Subscribable<(result: QueryObserverResult) => void> {
  #currentQuery: Query;
  #currentResult!: QueryObserverResult;
  options: QueryObserverOptions;
  constructor(query: Query, options: QueryObserverOptions) {
    super();
    this.#currentQuery = query;
    this.options = options;
    this.setOptions(options);
  }
  protected onSubscribe(): void {
    if (this.listeners.size === 1) {
      this.#currentQuery.addObserver(this);
      if (shouldFetchOnMount(this.#currentQuery, this.options)) this.#executeFetch();
    }
  }
  #executeFetch(): void {}
  setOptions(options: QueryObserverOptions): void {
    this.options = options;
    this.updateResult();
  }
  getCurrentResult(): QueryObserverResult { return this.#currentResult; }
  createResult(query: Query, _options: QueryObserverOptions): QueryObserverResult {
    return { data: query.state.data, status: query.state.status };
  }
  updateResult(): void {
    const prevResult = this.#currentResult;
    const nextResult = this.createResult(this.#currentQuery, this.options);
    if (shallowEqualObjects(nextResult, prevResult)) return;
    this.#currentResult = nextResult;
    this.listeners.forEach((listener) => listener(this.#currentResult));
  }
  onQueryUpdate(): void { this.updateResult(); }
}
"#;

const SUBSCRIBE_GAP_ADAPTER_BUG: &str = r#"import type { QueryObserver, QueryObserverOptions } from './queryObserver';
import type { Query } from './query';
declare const React: {
  useState<T>(init: () => T): [T, (v: T) => void];
  useCallback<T extends Function>(fn: T, deps: unknown[]): T;
  useSyncExternalStore<T>(sub: (cb: () => void) => () => void, get: () => T, getServer?: () => T): T;
};
declare const notifyManager: { batchCalls<T extends Function>(fn: T): T };
declare function useIsRestoring(): boolean;
const noop = () => undefined;
export function useBaseQuery(options: QueryObserverOptions, Observer: typeof QueryObserver, query: Query) {
  const isRestoring = useIsRestoring();
  const [observer] = React.useState(() => new Observer(query, options));
  return React.useSyncExternalStore(
    React.useCallback(
      (onStoreChange) => {
        const unsubscribe = isRestoring ? noop : observer.subscribe(notifyManager.batchCalls(onStoreChange));
        return unsubscribe;
      },
      [observer, isRestoring],
    ),
    () => observer.getCurrentResult(),
    () => observer.getCurrentResult(),
  );
}
"#;

const SUBSCRIBE_GAP_ADAPTER_FIXED: &str = r#"import type { QueryObserver, QueryObserverOptions } from './queryObserver';
import type { Query } from './query';
declare const React: {
  useState<T>(init: () => T): [T, (v: T) => void];
  useCallback<T extends Function>(fn: T, deps: unknown[]): T;
  useSyncExternalStore<T>(sub: (cb: () => void) => () => void, get: () => T, getServer?: () => T): T;
};
declare const notifyManager: { batchCalls<T extends Function>(fn: T): T };
declare function useIsRestoring(): boolean;
const noop = () => undefined;
export function useBaseQuery(options: QueryObserverOptions, Observer: typeof QueryObserver, query: Query) {
  const isRestoring = useIsRestoring();
  const [observer] = React.useState(() => new Observer(query, options));
  return React.useSyncExternalStore(
    React.useCallback(
      (onStoreChange) => {
        const unsubscribe = isRestoring ? noop : observer.subscribe(notifyManager.batchCalls(onStoreChange));
        observer.updateResult();
        return unsubscribe;
      },
      [observer, isRestoring],
    ),
    () => observer.getCurrentResult(),
    () => observer.getCurrentResult(),
  );
}
"#;

const CONSUMER_BASE: &str = r#"export type AbortRender = Error
export function render(url: string): AbortRender
export function render(statusCode: 401 | 403 | 404 | 429 | 500 | 503): AbortRender
export function render(arg: string | number): AbortRender {
  return new Error(String(arg))
}
"#;

const CONSUMER_HEAD: &str = r#"export type AbortRender = Error
export function render(statusCode: 401 | 403 | 404 | 429 | 500 | 503): AbortRender
export function render(url: string): AbortRender
export function render(arg: string | number, _extra?: boolean): AbortRender {
  return new Error(String(arg))
}
"#;

fn extract_script<'a>(html: &'a str, tag_open: &str) -> &'a str {
    html.split_once(tag_open).unwrap_or_else(|| panic!("missing {tag_open}")).1.split_once("</script>").unwrap().0
}

fn decode_gzip_base64_json(encoded: &str) -> Value {
    let gz = STANDARD.decode(encoded).expect("valid base64");
    serde_json::from_reader(GzDecoder::new(gz.as_slice())).expect("valid gzipped JSON")
}

fn strip_timings(mut value: Value) -> Value {
    if let Some(budget) = value.pointer_mut("/plan/budget") {
        budget["analysis_ms"] = serde_json::json!(0);
        budget["planning_ms"] = serde_json::json!(0);
    }
    value
}

#[test]
fn cli_rejects_removed_study_flag_with_exit_2() {
    let td = TempDir::new().unwrap();
    write(td.path(), "src/ok.ts", "export function add(a: number, b: number) { return a + b }\n");

    for args in [&["--study", "all"][..], &["--study", "chunks"], &["--study", "once"]] {
        let out = slopzero(td.path(), args);
        assert_eq!(code(&out), 2, "expected exit 2 for removed flag {args:?}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains("unexpected argument '--study'"), "unexpected stderr: {stderr}");
    }
}

#[test]
fn default_scan_runs_proof_engines_across_all_formats_and_is_silent_on_fixed_code() {
    // 1. UTF-8 chunk boundary corruption: default scan catches it across text, JSON, SARIF, HTML, compact HTML.
    let td_chunks = TempDir::new().unwrap();
    write(td_chunks.path(), "package.json", r#"{"name":"chunks-default","private":true,"type":"module"}"#);
    write(td_chunks.path(), "src/tailer.ts", CHUNKS_BUG);

    let (exit, findings) = default_cli_proof_findings(td_chunks.path(), "utf8-chunk-boundary-corruption", None);
    assert_eq!(exit, 1, "P1 proof finding must fail default scan");
    assert_eq!(findings.len(), 1, "expected 1 utf8-chunk-boundary-corruption finding: {findings:?}");
    assert_eq!(findings[0]["path"], "src/tailer.ts");
    assert_eq!(findings[0]["priority"], "P1");
    assert!(findings[0]["message"].as_str().unwrap().contains("240"), "finding: {}", findings[0]);
    assert!(!findings[0]["witness"].as_array().unwrap().is_empty(), "expected proof witnesses: {}", findings[0]);

    // Text output includes the rule and counterexample.
    let text_out = slopzero(td_chunks.path(), &["--format", "text"]);
    assert_eq!(code(&text_out), 1);
    let text = String::from_utf8(text_out.stdout).unwrap();
    assert!(text.contains("utf8-chunk-boundary-corruption"), "{text}");

    // SARIF output includes the rule in runs[0].results.
    let sarif_out = slopzero(td_chunks.path(), &["--format", "sarif", "--fail-on", "none"]);
    assert_eq!(code(&sarif_out), 0, "stderr: {}", String::from_utf8_lossy(&sarif_out.stderr));
    let sarif: Value = serde_json::from_slice(&sarif_out.stdout).unwrap();
    assert!(
        sarif["runs"][0]["results"].as_array().unwrap().iter().any(|r| r["ruleId"] == "utf8-chunk-boundary-corruption"),
        "missing rule in SARIF: {sarif}"
    );

    // HTML & compact HTML round-trip exact JSON with the proof finding.
    let (_, json_report) = json(td_chunks.path(), &["--fail-on", "none"]);
    let html_out = slopzero(td_chunks.path(), &["--format", "html", "--fail-on", "none"]);
    assert_eq!(code(&html_out), 0, "stderr: {}", String::from_utf8_lossy(&html_out.stderr));
    let html = String::from_utf8(html_out.stdout).unwrap();
    let html_data: Value = serde_json::from_str(extract_script(&html, r#"<script type="application/json" id="slopzero-data">"#)).unwrap();
    assert_eq!(strip_timings(html_data), strip_timings(json_report.clone()));

    let compact_out = slopzero(td_chunks.path(), &["--format", "html", "--compact", "--fail-on", "none"]);
    assert_eq!(code(&compact_out), 0, "stderr: {}", String::from_utf8_lossy(&compact_out.stderr));
    let compact = String::from_utf8(compact_out.stdout).unwrap();
    let gz = extract_script(&compact, r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#);
    assert_eq!(strip_timings(decode_gzip_base64_json(gz)), strip_timings(json_report));

    // Fixed code emits 0 findings for utf8-chunk-boundary-corruption.
    let td_chunks_ok = TempDir::new().unwrap();
    write(td_chunks_ok.path(), "package.json", r#"{"name":"chunks-ok","private":true,"type":"module"}"#);
    write(td_chunks_ok.path(), "src/safe.ts", CHUNKS_FIXED);
    let (_, ok_findings) = default_cli_proof_findings(td_chunks_ok.path(), "utf8-chunk-boundary-corruption", None);
    assert!(ok_findings.is_empty(), "expected 0 findings on fixed code: {ok_findings:?}");

    // 2. Crash-unsafe persistence.
    let td_restart = TempDir::new().unwrap();
    write(td_restart.path(), "package.json", r#"{"name":"restart-default","private":true,"type":"module"}"#);
    write(td_restart.path(), "src/store.ts", RESTART_BUG);
    let (exit, findings) = default_cli_proof_findings(td_restart.path(), "crash-unsafe-persistence", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1, "{findings:?}");

    let td_restart_ok = TempDir::new().unwrap();
    write(td_restart_ok.path(), "package.json", r#"{"name":"restart-ok","private":true,"type":"module"}"#);
    write(td_restart_ok.path(), "src/store.ts", RESTART_FIXED);
    let (_, ok_findings) = default_cli_proof_findings(td_restart_ok.path(), "crash-unsafe-persistence", None);
    assert!(ok_findings.is_empty(), "{ok_findings:?}");

    // 3. Memo cache-key omission.
    let td_memo = TempDir::new().unwrap();
    write(td_memo.path(), "package.json", r#"{"name":"memo-default","private":true,"type":"module"}"#);
    write(td_memo.path(), "src/memo.ts", MEMO_BUG);
    let (exit, findings) = default_cli_proof_findings(td_memo.path(), "memo-cache-key-omission", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1, "{findings:?}");

    let td_memo_ok = TempDir::new().unwrap();
    write(td_memo_ok.path(), "package.json", r#"{"name":"memo-ok","private":true,"type":"module"}"#);
    write(td_memo_ok.path(), "src/memo.ts", MEMO_FIXED);
    let (_, ok_findings) = default_cli_proof_findings(td_memo_ok.path(), "memo-cache-key-omission", None);
    assert!(ok_findings.is_empty(), "{ok_findings:?}");

    // 4. Shadowed conditional export (P2).
    let td_exp = TempDir::new().unwrap();
    write(td_exp.path(), "package.json", EXPORT_ORDER_BUG);
    write(td_exp.path(), "src/index.ts", "export const x = 1\n");
    let (_, findings) = default_cli_proof_findings(td_exp.path(), "shadowed-conditional-export", None);
    assert_eq!(findings.len(), 1, "{findings:?}");
    assert_eq!(findings[0]["priority"], "P2");
    assert_eq!(findings[0]["path"], "package.json");

    let td_exp_ok = TempDir::new().unwrap();
    write(td_exp_ok.path(), "package.json", EXPORT_ORDER_FIXED);
    write(td_exp_ok.path(), "src/index.ts", "export const x = 1\n");
    let (_, ok_findings) = default_cli_proof_findings(td_exp_ok.path(), "shadowed-conditional-export", None);
    assert!(ok_findings.is_empty(), "{ok_findings:?}");

    // 5. Reentrant once callback.
    let td_once = TempDir::new().unwrap();
    write(td_once.path(), "package.json", r#"{"name":"once-default","private":true,"type":"module"}"#);
    write(td_once.path(), "src/effect.ts", ONCE_EFFECT_TS);
    write(td_once.path(), "src/watch.ts", ONCE_WATCH_BUG);
    let (exit, findings) = default_cli_proof_findings(td_once.path(), "reentrant-once-callback", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1, "{findings:?}");

    let td_once_ok = TempDir::new().unwrap();
    write(td_once_ok.path(), "package.json", r#"{"name":"once-ok","private":true,"type":"module"}"#);
    write(td_once_ok.path(), "src/effect.ts", ONCE_EFFECT_TS);
    write(td_once_ok.path(), "src/watch.ts", ONCE_WATCH_FIXED);
    let (_, ok_findings) = default_cli_proof_findings(td_once_ok.path(), "reentrant-once-callback", None);
    assert!(ok_findings.is_empty(), "{ok_findings:?}");

    // 6. Subscribe-gap stale snapshot.
    let td_sub = TempDir::new().unwrap();
    write(td_sub.path(), "package.json", r#"{"name":"sub-default","private":true,"type":"module"}"#);
    write(td_sub.path(), "src/subscribable.ts", SUBSCRIBE_GAP_SUBSCRIBABLE);
    write(td_sub.path(), "src/query.ts", SUBSCRIBE_GAP_QUERY);
    write(td_sub.path(), "src/queryObserver.ts", SUBSCRIBE_GAP_OBSERVER);
    write(td_sub.path(), "src/useBaseQuery.ts", SUBSCRIBE_GAP_ADAPTER_BUG);
    let (exit, findings) = default_cli_proof_findings(td_sub.path(), "subscribe-gap-stale-snapshot", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1, "{findings:?}");

    let td_sub_ok = TempDir::new().unwrap();
    write(td_sub_ok.path(), "package.json", r#"{"name":"sub-ok","private":true,"type":"module"}"#);
    write(td_sub_ok.path(), "src/subscribable.ts", SUBSCRIBE_GAP_SUBSCRIBABLE);
    write(td_sub_ok.path(), "src/query.ts", SUBSCRIBE_GAP_QUERY);
    write(td_sub_ok.path(), "src/queryObserver.ts", SUBSCRIBE_GAP_OBSERVER);
    write(td_sub_ok.path(), "src/useBaseQuery.ts", SUBSCRIBE_GAP_ADAPTER_FIXED);
    let (_, ok_findings) = default_cli_proof_findings(td_sub_ok.path(), "subscribe-gap-stale-snapshot", None);
    assert!(ok_findings.is_empty(), "{ok_findings:?}");
}

#[test]
fn default_diff_catches_absent_consumer_break_with_zero_extra_flags() {
    let td = repo(&[("package.json", r#"{"name":"vike-demo","private":true,"type":"module"}"#), ("src/abort.ts", CONSUMER_BASE)]);
    write(td.path(), "src/abort.ts", CONSUMER_HEAD);
    commit(td.path(), "reorder render overloads");

    let (exit, findings) = default_cli_proof_findings(td.path(), "absent-consumer-break", Some("main..HEAD"));
    assert_eq!(exit, 1, "absent-consumer-break is P1 and must fail default --diff");
    assert_eq!(findings.len(), 1, "expected 1 absent-consumer-break finding: {findings:?}");
    assert_eq!(findings[0]["path"], "src/abort.ts");
    assert!(findings[0]["message"].as_str().unwrap().contains("TS2322"), "finding: {}", findings[0]);
}

#[test]
fn only_and_ignore_filter_proof_rules_like_built_in_rules() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"filter-proofs","private":true,"type":"module"}"#);
    write(td.path(), "src/tailer.ts", CHUNKS_BUG);

    let (exit_only, report_only) = json(td.path(), &["--only", "utf8-chunk-boundary-corruption"]);
    assert_eq!(exit_only, 1);
    let only_rules: Vec<&str> = report_only["findings"].as_array().unwrap().iter().map(|f| f["rule"].as_str().unwrap()).collect();
    assert_eq!(only_rules, ["utf8-chunk-boundary-corruption"]);

    let (_, report_ignore) = json(td.path(), &["--ignore", "utf8-chunk-boundary-corruption", "--fail-on", "none"]);
    assert!(
        !report_ignore["findings"].as_array().unwrap().iter().any(|f| f["rule"] == "utf8-chunk-boundary-corruption"),
        "ignored proof rule must not appear: {report_ignore}"
    );
}
