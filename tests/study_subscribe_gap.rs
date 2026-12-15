//! End-to-end integration tests for `--study subscribe-gap`
//! (Subscription-Gap Stale Snapshot Prover).

mod support;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;
use std::path::Path;
use std::process::Command;
use support::{code, commit, repo, slopzero, write};
use tempfile::TempDir;

const SUBSCRIBABLE_TS: &str = r#"
export class Subscribable<TListener extends Function = () => void> {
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

  hasListeners(): boolean {
    return this.listeners.size > 0;
  }

  protected onSubscribe(): void {}

  protected onUnsubscribe(): void {}
}
"#;

const QUERY_TS: &str = r#"
import type { QueryObserver } from './queryObserver';

export interface QueryState<TData = number> {
  data: TData;
  status: string;
}

export class Query<TData = number> {
  state: QueryState<TData>;
  observers: Array<QueryObserver>;

  constructor(initialData: TData) {
    this.state = { data: initialData, status: 'pending' };
    this.observers = [];
  }

  addObserver(observer: QueryObserver): void {
    if (!this.observers.includes(observer)) {
      this.observers.push(observer);
    }
  }

  removeObserver(observer: QueryObserver): void {
    this.observers = this.observers.filter((x) => x !== observer);
  }

  setData(data: TData): TData {
    this.dispatch({ type: 'success', data });
    return this.state.data;
  }

  private dispatch(action: { type: string; data: TData }): void {
    this.state = { ...this.state, data: action.data, status: 'success' };
    this.observers.forEach((observer) => {
      observer.onQueryUpdate();
    });
  }
}
"#;

const QUERY_OBSERVER_TS: &str = r#"
import { Subscribable } from './subscribable';
import { Query } from './query';

export interface QueryObserverOptions {
  enabled?: boolean;
}

export interface QueryObserverResult {
  data: number;
  status: string;
}

declare function shouldFetchOnMount(query: Query, options: QueryObserverOptions): boolean;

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
      if (shouldFetchOnMount(this.#currentQuery, this.options)) {
        this.#executeFetch();
      }
    }
  }

  #executeFetch(): void {}

  setOptions(options: QueryObserverOptions): void {
    this.options = options;
    this.updateResult();
  }

  getCurrentQuery(): Query {
    return this.#currentQuery;
  }

  getCurrentResult(): QueryObserverResult {
    return this.#currentResult;
  }

  createResult(query: Query, _options: QueryObserverOptions): QueryObserverResult {
    const { state } = query;
    return { data: state.data, status: state.status };
  }

  updateResult(_notifyOptions?: Record<string, unknown>): void {
    const prevResult = this.#currentResult;
    const nextResult = this.createResult(this.#currentQuery, this.options);
    if (shallowEqualObjects(nextResult, prevResult)) {
      return;
    }
    this.#currentResult = nextResult;
    this.#notify();
  }

  onQueryUpdate(): void {
    this.updateResult();
  }

  #notify(): void {
    this.listeners.forEach((listener) => {
      listener(this.#currentResult);
    });
  }
}

declare function shallowEqualObjects(a: unknown, b: unknown): boolean;
"#;

const USE_BASE_QUERY_PARENT_TS: &str = r#"
import type { QueryObserver, QueryObserverOptions } from './queryObserver';
import type { Query } from './query';

declare const React: {
  useState<T>(init: () => T): [T, (v: T) => void];
  useCallback<T extends Function>(fn: T, deps: unknown[]): T;
  useSyncExternalStore<T>(sub: (cb: () => void) => () => void, get: () => T, getServer?: () => T): T;
};
declare const notifyManager: { batchCalls<T extends Function>(fn: T): T };
declare function useIsRestoring(): boolean;
const noop = () => undefined;

export function useBaseQuery(
  options: QueryObserverOptions,
  Observer: typeof QueryObserver,
  query: Query,
) {
  const isRestoring = useIsRestoring();
  const [observer] = React.useState(() => new Observer(query, options));

  return React.useSyncExternalStore(
    React.useCallback(
      (onStoreChange) => {
        const unsubscribe = isRestoring
          ? noop
          : observer.subscribe(notifyManager.batchCalls(onStoreChange));

        return unsubscribe;
      },
      [observer, isRestoring],
    ),
    () => observer.getCurrentResult(),
    () => observer.getCurrentResult(),
  );
}
"#;

const USE_BASE_QUERY_FIXED_TS: &str = r#"
import type { QueryObserver, QueryObserverOptions } from './queryObserver';
import type { Query } from './query';

declare const React: {
  useState<T>(init: () => T): [T, (v: T) => void];
  useCallback<T extends Function>(fn: T, deps: unknown[]): T;
  useSyncExternalStore<T>(sub: (cb: () => void) => () => void, get: () => T, getServer?: () => T): T;
};
declare const notifyManager: { batchCalls<T extends Function>(fn: T): T };
declare function useIsRestoring(): boolean;
const noop = () => undefined;

export function useBaseQuery(
  options: QueryObserverOptions,
  Observer: typeof QueryObserver,
  query: Query,
) {
  const isRestoring = useIsRestoring();
  const [observer] = React.useState(() => new Observer(query, options));

  return React.useSyncExternalStore(
    React.useCallback(
      (onStoreChange) => {
        const unsubscribe = isRestoring
          ? noop
          : observer.subscribe(notifyManager.batchCalls(onStoreChange));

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

const USE_BASE_QUERY_FIXED_EMPTY_OPTS_TS: &str = r#"
import type { QueryObserver, QueryObserverOptions } from './queryObserver';
import type { Query } from './query';

declare const React: {
  useState<T>(init: () => T): [T, (v: T) => void];
  useCallback<T extends Function>(fn: T, deps: unknown[]): T;
  useSyncExternalStore<T>(sub: (cb: () => void) => () => void, get: () => T, getServer?: () => T): T;
};
declare const notifyManager: { batchCalls<T extends Function>(fn: T): T };
declare function useIsRestoring(): boolean;
const noop = () => undefined;

export function useBaseQuery(
  options: QueryObserverOptions,
  Observer: typeof QueryObserver,
  query: Query,
) {
  const isRestoring = useIsRestoring();
  const [observer] = React.useState(() => new Observer(query, options));

  return React.useSyncExternalStore(
    React.useCallback(
      (onStoreChange) => {
        const unsubscribe = isRestoring
          ? noop
          : observer.subscribe(notifyManager.batchCalls(onStoreChange));

        observer.updateResult({});

        return unsubscribe;
      },
      [observer, isRestoring],
    ),
    () => observer.getCurrentResult(),
    () => observer.getCurrentResult(),
  );
}
"#;

const USE_BASE_QUERY_GUARDED_TS: &str = r#"
import type { QueryObserver, QueryObserverOptions } from './queryObserver';
import type { Query } from './query';

declare const React: {
  useState<T>(init: () => T): [T, (v: T) => void];
  useCallback<T extends Function>(fn: T, deps: unknown[]): T;
  useSyncExternalStore<T>(sub: (cb: () => void) => () => void, get: () => T, getServer?: () => T): T;
};
declare const notifyManager: { batchCalls<T extends Function>(fn: T): T };
declare function useIsRestoring(): boolean;
const noop = () => undefined;

export function useBaseQuery(
  options: QueryObserverOptions,
  Observer: typeof QueryObserver,
  query: Query,
) {
  const isRestoring = useIsRestoring();
  const [observer] = React.useState(() => new Observer(query, options));

  return React.useSyncExternalStore(
    React.useCallback(
      (onStoreChange) => {
        const unsubscribe = isRestoring
          ? noop
          : observer.subscribe(notifyManager.batchCalls(onStoreChange));

        if (isRestoring) {
          observer.updateResult();
        }

        return unsubscribe;
      },
      [observer, isRestoring],
    ),
    () => observer.getCurrentResult(),
    () => observer.getCurrentResult(),
  );
}
"#;

const USE_BASE_QUERY_DIRECT_GETTER_TS: &str = r#"
import type { QueryObserver, QueryObserverOptions } from './queryObserver';
import type { Query } from './query';

declare const React: {
  useState<T>(init: () => T): [T, (v: T) => void];
  useCallback<T extends Function>(fn: T, deps: unknown[]): T;
  useSyncExternalStore<T>(sub: (cb: () => void) => () => void, get: () => T, getServer?: () => T): T;
};
declare function useIsRestoring(): boolean;
const noop = () => undefined;

export function useBaseQuery(
  options: QueryObserverOptions,
  Observer: typeof QueryObserver,
  query: Query,
) {
  const isRestoring = useIsRestoring();
  const [observer] = React.useState(() => new Observer(query, options));

  return React.useSyncExternalStore(
    React.useCallback(
      (onStoreChange) => {
        const unsubscribe = isRestoring ? noop : observer.subscribe(onStoreChange);
        return unsubscribe;
      },
      [observer, isRestoring],
    ),
    () => observer.getCurrentQuery().state.data,
    () => observer.getCurrentQuery().state.data,
  );
}
"#;

fn run_subscribe_gap_json(dir: &Path, extra_args: &[&str]) -> Value {
    let mut args = vec!["--study", "subscribe-gap", "--format", "json"];
    args.extend_from_slice(extra_args);
    let out = slopzero(dir, &args);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    serde_json::from_slice(&out.stdout).expect("valid JSON study report")
}

fn metric<'a>(case: &'a Value, label: &str) -> &'a str {
    case["summary_metrics"]
        .as_array()
        .unwrap()
        .iter()
        .find(|m| m[0].as_str() == Some(label))
        .and_then(|m| m[1].as_str())
        .unwrap_or_else(|| panic!("missing metric `{label}` in {case}"))
}

fn strip_timings(mut value: Value) -> Value {
    value["analysis_ms"] = serde_json::json!(0);
    value["study_ms"] = serde_json::json!(0);
    value
}

fn extract_script<'a>(html: &'a str, tag_open: &str) -> &'a str {
    html.split_once(tag_open).unwrap_or_else(|| panic!("missing {tag_open}")).1.split_once("</script>").unwrap().0
}

fn decode_gzip_base64_json(encoded: &str) -> Value {
    let gz = STANDARD.decode(encoded).expect("valid base64");
    serde_json::from_reader(GzDecoder::new(gz.as_slice())).expect("valid gzipped JSON")
}

fn write_tanstack_fixture(dir: &Path, use_base_query: &str, query_observer: &str, query: &str) {
    write(dir, "package.json", r#"{"name":"tq-fixture","private":true,"type":"module"}"#);
    write(dir, "src/subscribable.ts", SUBSCRIBABLE_TS);
    write(dir, "src/query.ts", query);
    write(dir, "src/queryObserver.ts", query_observer);
    write(dir, "src/useBaseQuery.ts", use_base_query);
}

#[test]
fn tanstack_shape_parent_fixed_guarded_attach_replay_and_direct_getter() {
    // 1. Parent (no refresh after subscribe): exact 3,098/6,652 stale at registration return,
    //    1,094 stale at end, 2,005/2,005 empty-gap controls clean.
    let td_parent = TempDir::new().unwrap();
    write_tanstack_fixture(td_parent.path(), USE_BASE_QUERY_PARENT_TS, QUERY_OBSERVER_TS, QUERY_TS);

    let p_report = run_subscribe_gap_json(td_parent.path(), &[]);
    assert_eq!(p_report["study"], "subscribe-gap");
    let p_cases = p_report["cases"].as_array().unwrap();
    assert_eq!(p_cases.len(), 1, "expected 1 case: {p_report}");
    let pc = &p_cases[0];
    assert_eq!(pc["study"], "subscribe-gap");
    assert_eq!(pc["status"], "witness");
    assert_eq!(metric(pc, "Stale reads at registration return"), "3098/6652");
    assert_eq!(metric(pc, "Stale reads at end"), "1094");
    assert_eq!(metric(pc, "Empty-gap controls clean"), "2005/2005");
    assert_eq!(metric(pc, "Total histories"), "6652/10000");
    assert_eq!(pc["input"], "construct at 0 -> write 1 (during gap) -> subscribe -> read returns 0 (store holds 1)");
    assert!(pc["interactive"].is_null());

    // 2. Fixed (dominating unconditional `observer.updateResult()` before returning disposer): 0/6,652 clean.
    let td_fixed = TempDir::new().unwrap();
    write_tanstack_fixture(td_fixed.path(), USE_BASE_QUERY_FIXED_TS, QUERY_OBSERVER_TS, QUERY_TS);

    let f_report = run_subscribe_gap_json(td_fixed.path(), &[]);
    let fc = &f_report["cases"][0];
    assert_eq!(fc["status"], "exhaustive_within_scope", "{fc}");
    assert_eq!(metric(fc, "Stale reads at registration return"), "0/6652");
    assert_eq!(metric(fc, "Stale reads at end"), "0");
    assert_eq!(metric(fc, "Empty-gap controls clean"), "2005/2005");

    // 3. Fixed passing empty options object (`observer.updateResult({})`): 0/6,652 clean.
    let td_opts = TempDir::new().unwrap();
    write_tanstack_fixture(td_opts.path(), USE_BASE_QUERY_FIXED_EMPTY_OPTS_TS, QUERY_OBSERVER_TS, QUERY_TS);
    let o_report = run_subscribe_gap_json(td_opts.path(), &[]);
    let oc = &o_report["cases"][0];
    assert_eq!(oc["status"], "exhaustive_within_scope", "{oc}");
    assert_eq!(metric(oc, "Stale reads at registration return"), "0/6652");
    assert_eq!(metric(oc, "Stale reads at end"), "0");

    // 4. Guarded-refresh broken mutation (`if (isRestoring) { observer.updateResult(); }`): restores 3,098 & 1,094!
    let td_guarded = TempDir::new().unwrap();
    write_tanstack_fixture(td_guarded.path(), USE_BASE_QUERY_GUARDED_TS, QUERY_OBSERVER_TS, QUERY_TS);
    let g_report = run_subscribe_gap_json(td_guarded.path(), &[]);
    let gc = &g_report["cases"][0];
    assert_eq!(gc["status"], "witness", "{gc}");
    assert_eq!(metric(gc, "Stale reads at registration return"), "3098/6652");
    assert_eq!(metric(gc, "Stale reads at end"), "1094");
    assert_eq!(metric(gc, "Empty-gap controls clean"), "2005/2005");
    assert!(metric(gc, "Subscribe refresh").contains("guarded"), "{gc}");

    // 5. Synchronous replay/refresh on attach (`onSubscribe` calls `this.updateResult()` unconditionally on first listener): 0/6,652 clean.
    let obs_attach_refresh = QUERY_OBSERVER_TS
        .replace("      this.#currentQuery.addObserver(this);", "      this.#currentQuery.addObserver(this);\n      this.updateResult();");
    let td_attach = TempDir::new().unwrap();
    write_tanstack_fixture(td_attach.path(), USE_BASE_QUERY_PARENT_TS, &obs_attach_refresh, QUERY_TS);
    let a_report = run_subscribe_gap_json(td_attach.path(), &[]);
    let ac = &a_report["cases"][0];
    assert_eq!(ac["status"], "exhaustive_within_scope", "{ac}");
    assert_eq!(metric(ac, "Stale reads at registration return"), "0/6652");
    assert_eq!(metric(ac, "Stale reads at end"), "0");

    // 6. Direct store getter control (`() => observer.getCurrentQuery().state.data`): 0/6,652 clean.
    let td_direct = TempDir::new().unwrap();
    write_tanstack_fixture(td_direct.path(), USE_BASE_QUERY_DIRECT_GETTER_TS, QUERY_OBSERVER_TS, QUERY_TS);
    let d_report = run_subscribe_gap_json(td_direct.path(), &[]);
    let dc = &d_report["cases"][0];
    assert_eq!(dc["status"], "exhaustive_within_scope", "{dc}");
    assert_eq!(metric(dc, "Stale reads at registration return"), "0/6652");
    assert_eq!(metric(dc, "Stale reads at end"), "0");
    assert!(metric(dc, "Snapshot source").contains("direct store"), "{dc}");
}

#[test]
fn renamed_files_classes_methods_and_generic_adapter_preserve_exact_verdicts() {
    let emitter_ts = r#"
export class ListenerHub<Fn extends Function = () => void> {
  protected sinks: Set<Fn>;

  constructor() {
    this.sinks = new Set();
  }

  attach(sink: Fn): () => void {
    this.sinks.add(sink);
    this.afterAttach();
    return () => {
      this.sinks.delete(sink);
    };
  }

  protected afterAttach(): void {}
}
"#;

    let cell_ts = r#"
import type { FeedWatcher } from './watcher';

export class DataCell {
  record: { val: number };
  watchers: Array<FeedWatcher>;

  constructor(initial: number) {
    this.record = { val: initial };
    this.watchers = [];
  }

  link(w: FeedWatcher): void {
    if (!this.watchers.includes(w)) {
      this.watchers.push(w);
    }
  }

  commit(nextVal: number): void {
    this.record = { val: nextVal };
    for (const w of this.watchers) {
      w.handleCellWrite();
    }
  }
}
"#;

    let watcher_ts = r#"
import { ListenerHub } from './emitter';
import { DataCell } from './cell';

export class FeedWatcher extends ListenerHub<() => void> {
  #cell: DataCell;
  #cached!: { val: number };

  constructor(cell: DataCell) {
    super();
    this.#cell = cell;
    this.recompute();
  }

  protected afterAttach(): void {
    if (this.sinks.size === 1) {
      this.#cell.link(this);
    }
  }

  readProjection(): { val: number } {
    return this.#cached;
  }

  recompute(): void {
    this.#cached = { val: this.#cell.record.val };
    this.sinks.forEach((fn) => fn());
  }

  handleCellWrite(): void {
    this.recompute();
  }
}
"#;

    let adapter_parent = r#"
import { FeedWatcher } from './watcher';
import type { DataCell } from './cell';

declare function bindSource<T>(sub: (cb: () => void) => () => void, snap: () => T): T;
const idle = () => undefined;

export function mountFeed(cell: DataCell, paused: boolean) {
  const watcher = new FeedWatcher(cell);
  return bindSource(
    (onTick) => {
      const stop = paused ? idle : watcher.attach(onTick);
      return stop;
    },
    () => watcher.readProjection(),
  );
}
"#;

    let adapter_fixed = adapter_parent.replace("      return stop;", "      watcher.recompute();\n      return stop;");
    let adapter_guarded =
        adapter_parent.replace("      return stop;", "      if (paused) {\n        watcher.recompute();\n      }\n      return stop;");

    // Renamed parent -> 3,098 / 1,094 / 2,005
    let td_p = TempDir::new().unwrap();
    write(td_p.path(), "package.json", r#"{"name":"renamed-p","private":true,"type":"module"}"#);
    write(td_p.path(), "src/emitter.ts", emitter_ts);
    write(td_p.path(), "src/cell.ts", cell_ts);
    write(td_p.path(), "src/watcher.ts", watcher_ts);
    write(td_p.path(), "src/adapter.ts", adapter_parent);

    let rp = run_subscribe_gap_json(td_p.path(), &[]);
    let cp = &rp["cases"][0];
    assert_eq!(cp["status"], "witness", "{rp}");
    assert_eq!(metric(cp, "Stale reads at registration return"), "3098/6652");
    assert_eq!(metric(cp, "Stale reads at end"), "1094");
    assert_eq!(metric(cp, "Empty-gap controls clean"), "2005/2005");

    // Renamed fixed -> 0/6,652
    let td_f = TempDir::new().unwrap();
    write(td_f.path(), "package.json", r#"{"name":"renamed-f","private":true,"type":"module"}"#);
    write(td_f.path(), "src/emitter.ts", emitter_ts);
    write(td_f.path(), "src/cell.ts", cell_ts);
    write(td_f.path(), "src/watcher.ts", watcher_ts);
    write(td_f.path(), "src/adapter.ts", &adapter_fixed);

    let rf = run_subscribe_gap_json(td_f.path(), &[]);
    let cf = &rf["cases"][0];
    assert_eq!(cf["status"], "exhaustive_within_scope", "{rf}");
    assert_eq!(metric(cf, "Stale reads at registration return"), "0/6652");
    assert_eq!(metric(cf, "Stale reads at end"), "0");

    // Renamed guarded -> 3,098 / 1,094
    let td_g = TempDir::new().unwrap();
    write(td_g.path(), "package.json", r#"{"name":"renamed-g","private":true,"type":"module"}"#);
    write(td_g.path(), "src/emitter.ts", emitter_ts);
    write(td_g.path(), "src/cell.ts", cell_ts);
    write(td_g.path(), "src/watcher.ts", watcher_ts);
    write(td_g.path(), "src/adapter.ts", &adapter_guarded);

    let rg = run_subscribe_gap_json(td_g.path(), &[]);
    let cg = &rg["cases"][0];
    assert_eq!(cg["status"], "witness", "{rg}");
    assert_eq!(metric(cg, "Stale reads at registration return"), "3098/6652");
    assert_eq!(metric(cg, "Stale reads at end"), "1094");
}

#[test]
fn soundness_blockers_emit_unknown_and_plain_code_emits_zero_cases() {
    // 1. Unresolved subscribe callback -> Unknown
    let unresolved_hook = r#"
import type { QueryObserver, QueryObserverOptions } from './queryObserver';
import type { Query } from './query';

declare const React: {
  useState<T>(init: () => T): [T, (v: T) => void];
  useSyncExternalStore<T>(sub: (cb: () => void) => () => void, get: () => T): T;
};

export function useExternal(
  options: QueryObserverOptions,
  Observer: typeof QueryObserver,
  query: Query,
  externalSubscribe: (cb: () => void) => () => void,
) {
  const [observer] = React.useState(() => new Observer(query, options));
  return React.useSyncExternalStore(externalSubscribe, () => observer.getCurrentResult());
}
"#;
    let td_unres = TempDir::new().unwrap();
    write_tanstack_fixture(td_unres.path(), unresolved_hook, QUERY_OBSERVER_TS, QUERY_TS);
    let r_unres = run_subscribe_gap_json(td_unres.path(), &[]);
    assert_eq!(r_unres["cases"][0]["status"], "unknown", "{r_unres}");
    assert!(r_unres["cases"][0]["unknown_reason"].as_str().unwrap().contains("unresolved"), "{r_unres}");

    // 2. Batched / async delivery affecting the cached value -> Unknown
    let async_query = QUERY_TS.replace(
        "    this.observers.forEach((observer) => {\n      observer.onQueryUpdate();\n    });",
        "    queueMicrotask(() => {\n      this.observers.forEach((observer) => {\n        observer.onQueryUpdate();\n      });\n    });",
    );
    let td_async = TempDir::new().unwrap();
    write_tanstack_fixture(td_async.path(), USE_BASE_QUERY_FIXED_TS, QUERY_OBSERVER_TS, &async_query);
    let r_async = run_subscribe_gap_json(td_async.path(), &[]);
    assert_eq!(r_async["cases"][0]["status"], "unknown", "{r_async}");
    assert!(r_async["cases"][0]["unknown_reason"].as_str().unwrap().contains("batched/async"), "{r_async}");

    // 3. Projection depending on external / non-deterministic state -> Unknown
    let ext_obs = QUERY_OBSERVER_TS
        .replace("return { data: state.data, status: state.status };", "return { data: state.data + Date.now(), status: state.status };");
    let td_ext = TempDir::new().unwrap();
    write_tanstack_fixture(td_ext.path(), USE_BASE_QUERY_FIXED_TS, &ext_obs, QUERY_TS);
    let r_ext = run_subscribe_gap_json(td_ext.path(), &[]);
    assert_eq!(r_ext["cases"][0]["status"], "unknown", "{r_ext}");
    assert!(r_ext["cases"][0]["unknown_reason"].as_str().unwrap().contains("Date.now"), "{r_ext}");

    // 4. Ordinary non-external-store code -> 0 cases
    let td_plain = TempDir::new().unwrap();
    write(td_plain.path(), "package.json", r#"{"name":"plain","private":true,"type":"module"}"#);
    write(td_plain.path(), "src/math.ts", "export function combine(a: () => number, b: () => number) { return a() + b(); }\n");
    let r_plain = run_subscribe_gap_json(td_plain.path(), &[]);
    assert_eq!(r_plain["cases"].as_array().unwrap().len(), 0, "{r_plain}");
}

#[test]
fn diff_contrast_output_formats_study_all_and_thread_determinism() {
    let td = repo(&[
        ("package.json", r#"{"name":"tq-diff","private":true,"type":"module"}"#),
        ("src/subscribable.ts", SUBSCRIBABLE_TS),
        ("src/query.ts", QUERY_TS),
        ("src/queryObserver.ts", QUERY_OBSERVER_TS),
        ("src/useBaseQuery.ts", USE_BASE_QUERY_PARENT_TS),
    ]);
    write(td.path(), "src/useBaseQuery.ts", USE_BASE_QUERY_FIXED_TS);
    commit(td.path(), "fix-subscribe-gap");

    // 1. `--diff HEAD~1..HEAD --study subscribe-gap` contrast + witness replay.
    let diff_report = run_subscribe_gap_json(td.path(), &["--diff", "HEAD~1..HEAD"]);
    assert!(diff_report["base"].is_string());
    assert!(diff_report["head"].is_string());
    let dc = &diff_report["cases"][0];
    assert_eq!(dc["status"], "exhaustive_within_scope");
    let contrast = metric(dc, "Diff contrast");
    assert!(contrast.contains("resolved") && contrast.contains("3098 -> 0") && contrast.contains("1094 -> 0"), "contrast: {contrast}");
    let obs = dc["observations"].as_array().unwrap().iter().filter_map(Value::as_str).collect::<Vec<_>>().join("\n");
    assert!(obs.contains("Witness replay") && obs.contains("base reads 0") && obs.contains("head reads 1 (fresh)"), "obs: {obs}");

    // 2. Text, JSON, HTML, compact HTML round-trip + `--study all`.
    let text_out = slopzero(td.path(), &["--study", "subscribe-gap", "--format", "text"]);
    assert_eq!(code(&text_out), 0);
    let text = String::from_utf8(text_out.stdout).unwrap();
    assert!(text.contains("[subscribe-gap]") && text.contains("0/6652"), "{text}");

    let json_head = run_subscribe_gap_json(td.path(), &[]);
    let html_out = slopzero(td.path(), &["--study", "subscribe-gap", "--format", "html"]);
    assert_eq!(code(&html_out), 0);
    let html = String::from_utf8(html_out.stdout).unwrap();
    let embedded: Value = serde_json::from_str(extract_script(&html, r#"<script type="application/json" id="slopzero-data">"#)).unwrap();
    assert_eq!(strip_timings(embedded), strip_timings(json_head.clone()));

    let compact_out = slopzero(td.path(), &["--study", "subscribe-gap", "--format", "html", "--compact"]);
    assert_eq!(code(&compact_out), 0);
    let compact = String::from_utf8(compact_out.stdout).unwrap();
    let gz = extract_script(&compact, r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#);
    assert_eq!(strip_timings(decode_gzip_base64_json(gz)), strip_timings(json_head));

    let all_out = slopzero(td.path(), &["--study", "all", "--format", "json"]);
    assert_eq!(code(&all_out), 0);
    let all_json: Value = serde_json::from_slice(&all_out.stdout).unwrap();
    assert!(all_json["cases"].as_array().unwrap().iter().any(|c| c["study"] == "subscribe-gap"), "expected subscribe-gap in --study all");

    // 3. 1-thread vs 4-thread determinism.
    let bin = env!("CARGO_BIN_EXE_slopzero");
    let run_with_threads = |n: &str| {
        let out = Command::new(bin)
            .env("RAYON_NUM_THREADS", n)
            .current_dir(td.path())
            .args(["--study", "subscribe-gap", "--format", "json"])
            .output()
            .unwrap();
        assert_eq!(code(&out), 0);
        strip_timings(serde_json::from_slice(&out.stdout).unwrap())
    };
    assert_eq!(run_with_threads("1"), run_with_threads("4"));
}
