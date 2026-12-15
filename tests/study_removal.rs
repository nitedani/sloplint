//! End-to-end integration tests for `--study removal` (Stale Removal Identity &
//! Observation Prover).

mod support;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;
use std::path::Path;
use std::process::Command;
use support::{code, commit, repo, slopzero, write};
use tempfile::TempDir;

const HANDLE_CACHE_PARENT: &str = r#"
interface EntryOptions {
  key: string;
}

interface EntryEvent {
  type: 'added' | 'removed';
  entry: Entry;
}

class Entry {
  readonly queryHash: string;
  destroyed = 0;

  constructor(opts: { queryHash: string }) {
    this.queryHash = opts.queryHash;
  }

  destroy(): void {
    this.destroyed += 1;
  }
}

export class HandleCache {
  #queries: Map<string, Entry>;
  private listeners = new Set<(event: EntryEvent) => void>();

  constructor() {
    this.#queries = new Map<string, Entry>();
  }

  build(options: EntryOptions): Entry {
    const queryHash = options.key;
    let query = this.get(queryHash);

    if (!query) {
      query = new Entry({ queryHash });
      this.add(query);
    }

    return query;
  }

  add(query: Entry): void {
    if (!this.#queries.has(query.queryHash)) {
      this.#queries.set(query.queryHash, query);
      this.notify({ type: 'added', entry: query });
    }
  }

  remove(query: Entry): void {
    const queryInMap = this.#queries.get(query.queryHash);

    if (queryInMap) {
      query.destroy();

      if (queryInMap === query) {
        this.#queries.delete(query.queryHash);
      }

      this.notify({ type: 'removed', entry: query });
    }
  }

  get(queryHash: string): Entry | undefined {
    return this.#queries.get(queryHash);
  }

  notify(event: EntryEvent): void {
    this.listeners.forEach((listener) => {
      listener(event);
    });
  }
}
"#;

const HANDLE_CACHE_FIXED: &str = r#"
interface EntryOptions {
  key: string;
}

interface EntryEvent {
  type: 'added' | 'removed';
  entry: Entry;
}

class Entry {
  readonly queryHash: string;
  destroyed = 0;

  constructor(opts: { queryHash: string }) {
    this.queryHash = opts.queryHash;
  }

  destroy(): void {
    this.destroyed += 1;
  }
}

export class HandleCache {
  #queries: Map<string, Entry>;
  private listeners = new Set<(event: EntryEvent) => void>();

  constructor() {
    this.#queries = new Map<string, Entry>();
  }

  build(options: EntryOptions): Entry {
    const queryHash = options.key;
    let query = this.get(queryHash);

    if (!query) {
      query = new Entry({ queryHash });
      this.add(query);
    }

    return query;
  }

  add(query: Entry): void {
    if (!this.#queries.has(query.queryHash)) {
      this.#queries.set(query.queryHash, query);
      this.notify({ type: 'added', entry: query });
    }
  }

  remove(query: Entry): void {
    const queryInMap = this.#queries.get(query.queryHash);

    if (queryInMap === query) {
      query.destroy();
      this.#queries.delete(query.queryHash);
      this.notify({ type: 'removed', entry: query });
    }
  }

  get(queryHash: string): Entry | undefined {
    return this.#queries.get(queryHash);
  }

  notify(event: EntryEvent): void {
    this.listeners.forEach((listener) => {
      listener(event);
    });
  }
}
"#;

fn run_json(dir: &Path, extra_args: &[&str]) -> Value {
    let mut args = vec!["--study", "removal", "--format", "json"];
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
        .unwrap_or_else(|| panic!("missing metric `{label}` in {case}"))[1]
        .as_str()
        .unwrap()
}

fn extract_script<'a>(html: &'a str, tag_open: &str) -> &'a str {
    html.split_once(tag_open).unwrap_or_else(|| panic!("missing {tag_open}")).1.split_once("</script>").unwrap().0
}

fn decode_gzip_base64_json(encoded: &str) -> Value {
    let gz = STANDARD.decode(encoded).expect("valid base64");
    serde_json::from_reader(GzDecoder::new(gz.as_slice())).expect("valid gzipped JSON")
}

fn strip_timings(mut value: Value) -> Value {
    value["analysis_ms"] = serde_json::json!(0);
    value["study_ms"] = serde_json::json!(0);
    value
}

#[test]
fn displaced_removal_proves_124_of_866_broken_0_of_866_fixed_reversed_and_presence_only() {
    // 1. Parent (broken): presence outer guard + identity inner guard on map delete.
    let broken = TempDir::new().unwrap();
    write(broken.path(), "src/cache.ts", HANDLE_CACHE_PARENT);

    let report = run_json(broken.path(), &[]);
    assert_eq!(report["study"], "removal");
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected 1 case, got: {report}");
    let c = &cases[0];
    assert_eq!(c["study"], "removal");
    assert_eq!(c["status"], "witness");
    assert!(c["interactive"].is_null(), "interactive must be None for buildCard rendering");
    assert_eq!(metric(c, "Wrong removals"), "124/866");
    assert_eq!(metric(c, "Displaced removals"), "124");
    assert_eq!(metric(c, "Wrong map deletes"), "0");
    assert_eq!(metric(c, "Redundant destroys"), "124");
    assert_eq!(metric(c, "False notifications"), "124");
    assert_eq!(metric(c, "Live controls clean"), "438/438");
    assert_eq!(metric(c, "Empty controls clean"), "304/304");
    assert_eq!(c["input"], "[build(k0) -> A, remove(A), build(k0) -> B, remove(A)]");

    let obs = c["observations"].as_array().unwrap().iter().map(|v| v.as_str().unwrap()).collect::<Vec<_>>().join("\n");
    assert!(obs.contains("742/742 clean (438/438 live handle + 304/304 empty slot)"), "observations: {obs}");
    assert!(obs.contains("retains B"), "observations: {obs}");

    // 2. Fixed: all 3 effects under `queryInMap === query`.
    let fixed = TempDir::new().unwrap();
    write(fixed.path(), "src/cache.ts", HANDLE_CACHE_FIXED);

    let rep_fix = run_json(fixed.path(), &[]);
    let cf = &rep_fix["cases"].as_array().unwrap()[0];
    assert_eq!(cf["status"], "exhaustive_within_scope");
    assert_eq!(metric(cf, "Wrong removals"), "0/866");
    assert_eq!(metric(cf, "Displaced removals"), "124");
    assert_eq!(metric(cf, "Wrong map deletes"), "0");
    assert_eq!(metric(cf, "Redundant destroys"), "0");
    assert_eq!(metric(cf, "False notifications"), "0");
    assert_eq!(metric(cf, "Live controls clean"), "438/438");
    assert_eq!(metric(cf, "Empty controls clean"), "304/304");

    // 3. Reversed equality (`query === queryInMap`) passes cleanly.
    let reversed = TempDir::new().unwrap();
    write(reversed.path(), "src/cache.ts", &HANDLE_CACHE_FIXED.replace("if (queryInMap === query)", "if (query === queryInMap)"));
    let rep_rev = run_json(reversed.path(), &[]);
    let cr = &rep_rev["cases"].as_array().unwrap()[0];
    assert_eq!(cr["status"], "exhaustive_within_scope");
    assert_eq!(metric(cr, "Wrong removals"), "0/866");

    // 4. Presence-only guard (`if (queryInMap)`) without inner identity guard proves 124 wrong map deletes too!
    let presence_only = TempDir::new().unwrap();
    write(presence_only.path(), "src/cache.ts", &HANDLE_CACHE_FIXED.replace("if (queryInMap === query)", "if (queryInMap)"));
    let rep_pres = run_json(presence_only.path(), &[]);
    let cp = &rep_pres["cases"].as_array().unwrap()[0];
    assert_eq!(cp["status"], "witness");
    assert_eq!(metric(cp, "Wrong removals"), "124/866");
    assert_eq!(metric(cp, "Wrong map deletes"), "124");
    assert_eq!(metric(cp, "Redundant destroys"), "124");
    assert_eq!(metric(cp, "False notifications"), "124");
    assert_eq!(metric(cp, "Live controls clean"), "438/438");
    assert_eq!(metric(cp, "Empty controls clean"), "304/304");
}

#[test]
fn renamed_classes_methods_keys_and_record_store_preserve_exact_verdict() {
    let renamed_broken = r#"
class SessionToken {
  readonly slotKey: string;
  constructor(slotKey: string) {
    this.slotKey = slotKey;
  }
  dispose(): void {}
}

export class SessionRegistry {
  #table: Record<string, SessionToken> = Object.create(null);
  #subs = new Set<(ev: { kind: 'registered' | 'evicted'; item: SessionToken }) => void>();

  acquire(slotKey: string): SessionToken {
    let tok = this.#table[slotKey];
    if (!tok) {
      tok = new SessionToken(slotKey);
      this.register(tok);
    }
    return tok;
  }

  register(tok: SessionToken): void {
    if (!(tok.slotKey in this.#table)) {
      this.#table[tok.slotKey] = tok;
      this.broadcast({ kind: 'registered', item: tok });
    }
  }

  evict(tok: SessionToken): void {
    const existing = this.#table[tok.slotKey];
    if (existing !== undefined) {
      tok.dispose();
      if (tok === existing) {
        delete this.#table[tok.slotKey];
      }
      this.broadcast({ kind: 'evicted', item: tok });
    }
  }

  broadcast(ev: { kind: 'registered' | 'evicted'; item: SessionToken }): void {
    for (const fn of this.#subs) {
      fn(ev);
    }
  }
}
"#;

    let td_bad = TempDir::new().unwrap();
    write(td_bad.path(), "src/registry.ts", renamed_broken);
    let rep_bad = run_json(td_bad.path(), &[]);
    let cb = &rep_bad["cases"].as_array().unwrap()[0];
    assert_eq!(cb["status"], "witness");
    assert_eq!(metric(cb, "Wrong removals"), "124/866");
    assert_eq!(metric(cb, "Wrong map deletes"), "0");
    assert_eq!(metric(cb, "Redundant destroys"), "124");
    assert_eq!(metric(cb, "False notifications"), "124");
    assert_eq!(cb["input"], "[acquire(k0) -> A, evict(A), acquire(k0) -> B, evict(A)]");

    // Early-return identity guard (`if (existing !== tok) return;`) proves 0/866!
    let renamed_fixed = renamed_broken.replace(
        r#"    if (existing !== undefined) {
      tok.dispose();
      if (tok === existing) {
        delete this.#table[tok.slotKey];
      }
      this.broadcast({ kind: 'evicted', item: tok });
    }"#,
        r#"    if (existing !== tok) return;
    tok.dispose();
    delete this.#table[tok.slotKey];
    this.broadcast({ kind: 'evicted', item: tok });"#,
    );
    let td_ok = TempDir::new().unwrap();
    write(td_ok.path(), "src/registry.ts", &renamed_fixed);
    let rep_ok = run_json(td_ok.path(), &[]);
    let cok = &rep_ok["cases"].as_array().unwrap()[0];
    assert_eq!(cok["status"], "exhaustive_within_scope");
    assert_eq!(metric(cok, "Wrong removals"), "0/866");
}

#[test]
fn soundness_blockers_return_unknown_and_never_condemn_private_cleanup() {
    // 1. Escaping internal map -> Unknown
    let escaping = HANDLE_CACHE_PARENT.replace(
        "  get(queryHash: string): Entry | undefined {",
        "  exposeStore(): Map<string, Entry> { return this.#queries; }\n  get(queryHash: string): Entry | undefined {",
    );
    let td_esc = TempDir::new().unwrap();
    write(td_esc.path(), "src/cache.ts", &escaping);
    let rep_esc = run_json(td_esc.path(), &[]);
    let ce = &rep_esc["cases"].as_array().unwrap()[0];
    assert_eq!(ce["status"], "unknown", "escaping map must be unknown: {ce}");
    assert!(ce["unknown_reason"].as_str().unwrap().contains("escapes"), "reason: {ce}");

    // 2. Reentrant destructor mutating the map -> Unknown
    let reentrant = r#"
class LiveHandle {
  readonly id: string;
  private owner: ReentrantPool;
  constructor(id: string, owner: ReentrantPool) {
    this.id = id;
    this.owner = owner;
  }
  destroy(): void {
    this.owner.remove(this);
  }
}

export class ReentrantPool {
  #items = new Map<string, LiveHandle>();
  #listeners = new Set<(e: { type: 'added' | 'removed'; item: LiveHandle }) => void>();

  build(id: string): LiveHandle {
    let item = this.#items.get(id);
    if (!item) {
      item = new LiveHandle(id, this);
      this.add(item);
    }
    return item;
  }

  add(item: LiveHandle): void {
    if (!this.#items.has(item.id)) {
      this.#items.set(item.id, item);
      this.notify({ type: 'added', item });
    }
  }

  remove(item: LiveHandle): void {
    const cur = this.#items.get(item.id);
    if (cur) {
      item.destroy();
      if (cur === item) {
        this.#items.delete(item.id);
      }
      this.notify({ type: 'removed', item });
    }
  }

  notify(e: { type: 'added' | 'removed'; item: LiveHandle }): void {
    this.#listeners.forEach((fn) => fn(e));
  }
}
"#;
    let td_reent = TempDir::new().unwrap();
    write(td_reent.path(), "src/reentrant.ts", reentrant);
    let rep_reent = run_json(td_reent.path(), &[]);
    let cre = &rep_reent["cases"].as_array().unwrap()[0];
    assert_eq!(cre["status"], "unknown", "reentrant destructor must be unknown: {cre}");
    assert!(cre["unknown_reason"].as_str().unwrap().contains("reentrantly"), "reason: {cre}");

    // 3. Mutable handle key field -> Unknown
    let mutable_key = HANDLE_CACHE_PARENT.replace(
        "  destroy(): void {",
        "  rekey(next: string): void { (this as { queryHash: string }).queryHash = next; }\n  destroy(): void {",
    );
    let td_mut = TempDir::new().unwrap();
    write(td_mut.path(), "src/cache.ts", &mutable_key);
    let rep_mut = run_json(td_mut.path(), &[]);
    let cm = &rep_mut["cases"].as_array().unwrap()[0];
    assert_eq!(cm["status"], "unknown", "mutable handle key must be unknown: {cm}");
    assert!(cm["unknown_reason"].as_str().unwrap().contains("mutated"), "reason: {cm}");

    // 4. WeakMap backing store -> Unknown
    let weak_store = r#"
class NodeHandle {
  readonly keyObj: object;
  constructor(keyObj: object) { this.keyObj = keyObj; }
  destroy(): void {}
}

export class WeakCache {
  #map = new WeakMap<object, NodeHandle>();
  build(keyObj: object): NodeHandle {
    let h = this.#map.get(keyObj);
    if (!h) {
      h = new NodeHandle(keyObj);
      this.add(h);
    }
    return h;
  }
  add(h: NodeHandle): void {
    if (!this.#map.has(h.keyObj)) {
      this.#map.set(h.keyObj, h);
      this.emit('added', h);
    }
  }
  remove(h: NodeHandle): void {
    const cur = this.#map.get(h.keyObj);
    if (cur) {
      h.destroy();
      if (cur === h) {
        this.#map.delete(h.keyObj);
      }
      this.emit('removed', h);
    }
  }
  emit(_t: string, _h: NodeHandle): void {}
}
"#;
    let td_weak = TempDir::new().unwrap();
    write(td_weak.path(), "src/weak.ts", weak_store);
    let rep_weak = run_json(td_weak.path(), &[]);
    let cw = &rep_weak["cases"].as_array().unwrap()[0];
    assert_eq!(cw["status"], "unknown", "WeakMap store must be unknown: {cw}");
    assert!(cw["unknown_reason"].as_str().unwrap().contains("WeakMap"), "reason: {cw}");

    // 5. Private cleanup with NO add/remove subscriber protocol -> Unknown (never Witness!)
    let no_protocol = HANDLE_CACHE_PARENT
        .replace("this.notify({ type: 'added', entry: query });", "")
        .replace("this.notify({ type: 'removed', entry: query });", "");
    let td_priv = TempDir::new().unwrap();
    write(td_priv.path(), "src/private_cleanup.ts", &no_protocol);
    let rep_priv = run_json(td_priv.path(), &[]);
    let cases_priv = rep_priv["cases"].as_array().unwrap();
    assert!(
        cases_priv.is_empty() || cases_priv[0]["status"] == "unknown",
        "must not condemn private cleanup without add/remove protocol: {rep_priv}"
    );

    // 6. Cross-file imported handle class with reentrant destructor -> Unknown
    let td_cross = TempDir::new().unwrap();
    write(
        td_cross.path(),
        "src/handle.ts",
        r#"
export class ResourceHandle {
  readonly key: string;
  private host: { remove: (h: ResourceHandle) => void };
  constructor(key: string, host: { remove: (h: ResourceHandle) => void }) {
    this.key = key;
    this.host = host;
  }
  destroy(): void {
    this.host.remove(this);
  }
}
"#,
    );
    write(
        td_cross.path(),
        "src/pool.ts",
        r#"
import { ResourceHandle } from './handle';

export class ResourcePool {
  #store = new Map<string, ResourceHandle>();
  #subs = new Set<(e: { type: 'added' | 'removed'; h: ResourceHandle }) => void>();

  build(key: string): ResourceHandle {
    let h = this.#store.get(key);
    if (!h) {
      h = new ResourceHandle(key, this);
      this.add(h);
    }
    return h;
  }

  add(h: ResourceHandle): void {
    if (!this.#store.has(h.key)) {
      this.#store.set(h.key, h);
      this.notify({ type: 'added', h });
    }
  }

  remove(h: ResourceHandle): void {
    const cur = this.#store.get(h.key);
    if (cur) {
      h.destroy();
      if (cur === h) {
        this.#store.delete(h.key);
      }
      this.notify({ type: 'removed', h });
    }
  }

  notify(e: { type: 'added' | 'removed'; h: ResourceHandle }): void {
    this.#subs.forEach((fn) => fn(e));
  }
}
"#,
    );
    let rep_cross = run_json(td_cross.path(), &[]);
    let ccross = &rep_cross["cases"].as_array().unwrap()[0];
    assert_eq!(ccross["status"], "unknown", "cross-file reentrant destructor must be unknown: {ccross}");
    assert!(ccross["unknown_reason"].as_str().unwrap().contains("reentrantly"), "reason: {ccross}");
}

#[test]
fn factory_closure_registry_proves_displaced_removal_and_fix() {
    let factory_src = r#"
export function createPool(emit: (tag: 'added' | 'removed', h: { id: string; close(): void }) => void) {
  const store = new Map<string, { id: string; close(): void }>();

  const build = (id: string) => {
    let h = store.get(id);
    if (!h) {
      h = { id, close() {} };
      store.set(id, h);
      emit('added', h);
    }
    return h;
  };

  const remove = (h: { id: string; close(): void }) => {
    const cur = store.get(h.id);
    if (cur) {
      h.close();
      if (cur === h) {
        store.delete(h.id);
      }
      emit('removed', h);
    }
  };

  return { build, remove };
}
"#;
    let td = TempDir::new().unwrap();
    write(td.path(), "src/factory.ts", factory_src);
    let rep = run_json(td.path(), &[]);
    let c = &rep["cases"].as_array().unwrap()[0];
    assert_eq!(c["status"], "witness");
    assert_eq!(metric(c, "Wrong removals"), "124/866");
    assert_eq!(metric(c, "Wrong map deletes"), "0");
    assert_eq!(metric(c, "Redundant destroys"), "124");
    assert_eq!(metric(c, "False notifications"), "124");
}

#[test]
fn diff_contrast_formats_all_and_thread_determinism() {
    // 1. `--diff HEAD~1..HEAD --study removal` (broken -> fixed) with witness replay
    let td = repo(&[("src/cache.ts", HANDLE_CACHE_PARENT)]);
    write(td.path(), "src/cache.ts", HANDLE_CACHE_FIXED);
    commit(td.path(), "guard destroy and notify with identity check");

    let diff_report = run_json(td.path(), &["--diff", "HEAD~1..HEAD"]);
    assert!(diff_report["base"].is_string());
    assert!(diff_report["head"].is_string());
    let dc = &diff_report["cases"].as_array().unwrap()[0];
    assert_eq!(dc["status"], "exhaustive_within_scope");
    let diff_metric = metric(dc, "Diff contrast");
    assert!(diff_metric.contains("fixed: 124/866 -> 0/866"), "diff metric: {diff_metric}");
    let obs = dc["observations"].as_array().unwrap().iter().map(|v| v.as_str().unwrap()).collect::<Vec<_>>().join("\n");
    assert!(obs.contains("Witness replay on [build(k0) -> A, remove(A), build(k0) -> B, remove(A)]"), "obs: {obs}");
    assert!(obs.contains("head fires [no effects]"), "obs: {obs}");

    // 2. Reverse direction (`--diff HEAD..HEAD~1`, clean -> broken regression)
    let reg_report = run_json(td.path(), &["--diff", "HEAD..HEAD~1"]);
    let rc = &reg_report["cases"].as_array().unwrap()[0];
    assert_eq!(rc["status"], "witness");
    let reg_metric = metric(rc, "Diff contrast");
    assert!(reg_metric.contains("regression: 0/866 -> 124/866"), "reg metric: {reg_metric}");

    // 3. Text, JSON, HTML, compact HTML round-trip, and `--study all`
    let td_broken = TempDir::new().unwrap();
    write(td_broken.path(), "src/cache.ts", HANDLE_CACHE_PARENT);

    let text_out = slopzero(td_broken.path(), &["--study", "removal", "--format", "text"]);
    assert_eq!(code(&text_out), 0);
    let text = String::from_utf8(text_out.stdout).unwrap();
    assert!(text.contains("[removal]") && text.contains("124/866"), "text: {text}");

    let json_ref = run_json(td_broken.path(), &[]);
    let html_out = slopzero(td_broken.path(), &["--study", "removal", "--format", "html"]);
    assert_eq!(code(&html_out), 0);
    let html = String::from_utf8(html_out.stdout).unwrap();
    assert!(html.contains("buildCard"));
    let embedded: Value = serde_json::from_str(extract_script(&html, r#"<script type="application/json" id="slopzero-data">"#)).unwrap();
    assert_eq!(strip_timings(embedded), strip_timings(json_ref.clone()));

    let compact_out = slopzero(td_broken.path(), &["--study", "removal", "--format", "html", "--compact"]);
    assert_eq!(code(&compact_out), 0);
    let compact = String::from_utf8(compact_out.stdout).unwrap();
    let gz = extract_script(&compact, r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#);
    assert_eq!(strip_timings(decode_gzip_base64_json(gz)), strip_timings(json_ref.clone()));

    let all_out = slopzero(td_broken.path(), &["--study", "all", "--format", "json"]);
    assert_eq!(code(&all_out), 0);
    let all_json: Value = serde_json::from_slice(&all_out.stdout).unwrap();
    assert!(
        all_json["cases"].as_array().unwrap().iter().any(|c| c["study"] == "removal" && c["status"] == "witness"),
        "expected removal witness in --study all: {all_json}"
    );

    // 4. 1-vs-4 thread determinism
    let run_with_threads = |threads: &str| -> Value {
        let out = Command::new(env!("CARGO_BIN_EXE_slopzero"))
            .env("RAYON_NUM_THREADS", threads)
            .args(["--study", "removal", "--format", "json"])
            .arg(td_broken.path())
            .output()
            .expect("run slopzero");
        assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
        strip_timings(serde_json::from_slice(&out.stdout).unwrap())
    };
    assert_eq!(run_with_threads("1"), run_with_threads("4"));
}
