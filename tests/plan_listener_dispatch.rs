//! End-to-end tests for `duplicate-listener-dispatch` and `ConsolidateListenerDispatch`:
//! - 6-loop Telefunc-shape cluster (2 channel `deliver` + 4 broadcast `visit`) with full Judge
//!   verification, `--fix` zero-regression re-scan, and Node.js differential trace execution across
//!   sync throw, sync abort, async reject, list clear during iteration, fresh catch closures, late
//!   field reads, and binary byte-view ownership (`forListener` last-listener view vs broadcast copy).
//! - Sibling helper module creation when no shared helper exists in the common directory.
//! - Negative controls: `<= 2` loops, `async` loop with `await`, incompatible `break` / accumulator,
//!   and import-cycle-blocked clusters.

mod support;

use serde_json::Value;
use std::process::Command;
use support::{json, write};
use tempfile::tempdir;

const APP_PKG: (&str, &str) = ("package.json", r#"{ "name": "channel-app", "private": true, "type": "module", "main": "src/index.ts" }"#);

const STRICT_TSCONFIG: (&str, &str) = (
    "tsconfig.json",
    r#"{
  "compilerOptions": {
    "strict": true,
    "exactOptionalPropertyTypes": true,
    "verbatimModuleSyntax": true,
    "allowImportingTsExtensions": true,
    "noEmit": true,
    "module": "esnext",
    "moduleResolution": "bundler",
    "target": "es2022"
  }
}"#,
);

fn scan(files: &[(&str, &str)], extra_args: &[&str]) -> (tempfile::TempDir, Value) {
    let dir = tempdir().unwrap();
    for (path, text) in files {
        write(dir.path(), path, text);
    }
    let mut args = vec!["--fail-on", "none"];
    args.extend_from_slice(extra_args);
    let (code, report) = json(dir.path(), &args);
    assert_eq!(code, 0, "slopzero failed: {report}");
    (dir, report)
}

fn rule_findings<'a>(report: &'a Value, rule: &str) -> Vec<&'a Value> {
    report["findings"].as_array().into_iter().flatten().filter(|f| f["rule"].as_str() == Some(rule)).collect()
}

fn verified_patch_files(report: &Value) -> Vec<(String, String)> {
    let patches = report["plan"]["patches"].as_array().cloned().unwrap_or_default();
    let mut out = Vec::new();
    for mv in report["moves"].as_array().unwrap_or(&Vec::new()) {
        let Some(pid) = mv["patchId"].as_str() else { continue };
        for patch in &patches {
            if patch["id"].as_str() == Some(pid) {
                for f in patch["files"].as_array().unwrap_or(&Vec::new()) {
                    let path = f["path"].as_str().unwrap_or_default().to_string();
                    let mut diff = String::new();
                    if let Some(h) = f["header"].as_str() {
                        diff.push_str(h);
                    }
                    for hunk in f["hunks"].as_array().unwrap_or(&Vec::new()) {
                        if let Some(u) = hunk.as_str() {
                            diff.push_str(u);
                            diff.push('\n');
                        }
                    }
                    out.push((path, diff));
                }
            }
        }
    }
    out
}

fn telefunc_cluster_files() -> Vec<(&'static str, &'static str)> {
    let is_promise_ts = r#"export function isPromise(val: unknown): val is Promise<unknown> {
  return typeof val === 'object' && val !== null && 'then' in val && typeof val.then === 'function';
}
"#;

    let listeners_ts = r#"const NO_LISTENERS: readonly never[] = [];

export class Listeners<T> {
  private byRegistration: Map<object, T> | null = null;
  private snapshot: readonly T[] | undefined = NO_LISTENERS;

  add(listener: T): () => void {
    const map = (this.byRegistration ??= new Map());
    const reg = {};
    map.set(reg, listener);
    this.snapshot = undefined;
    return () => {
      if (!map.delete(reg)) return;
      this.snapshot = undefined;
    };
  }

  clear(): void {
    this.byRegistration?.clear();
    this.snapshot = NO_LISTENERS;
  }

  list(): readonly T[] {
    if (this.snapshot !== undefined) return this.snapshot;
    const items = this.byRegistration ? [...this.byRegistration.values()] : [];
    this.snapshot = items;
    return items;
  }
}
"#;

    let listener_answer_ts = r#"export const HEADER = 4;

export function forListener<T>(value: T, listeners: readonly unknown[], i: number): T {
  if (!(value instanceof Uint8Array)) return value;
  const ownsBuffer = i === listeners.length - 1 && value.buffer.byteLength === value.byteLength + HEADER;
  return ownsBuffer ? value : (new Uint8Array(value) as T);
}

export async function listenerAnswer<T>(listeners: readonly ((data: T) => unknown)[], data: T): Promise<string | null> {
  let answer: unknown;
  for (const [i, cb] of listeners.entries()) {
    const value = await cb(forListener(data, listeners, i));
    if (value === undefined) continue;
    if (answer !== undefined) return null;
    answer = value;
  }
  return JSON.stringify(answer ?? null);
}
"#;

    let lifecycle_ts = r#"export interface Lifecycle {
  handleCallbackError(err: unknown): boolean;
}

export interface ReceiveCredit {
  onConsumed(bytes: number): void;
  onPublishConsumed(bytes: number): void;
}

export interface PublishInfo {
  seq: number;
}
"#;

    let client_channel_ts = r#"import { isPromise } from '../../utils/isPromise.ts';
import type { Listeners } from '../../utils/Listeners.ts';
import { forListener, listenerAnswer } from '../listenerAnswer.ts';
import type { Lifecycle, ReceiveCredit } from '../lifecycle.ts';

export class ClientChannel {
  lifecycle: Lifecycle;
  receiveCredit: ReceiveCredit;
  listeners: Listeners<(value: string) => unknown>;
  binaryListeners: Listeners<(value: Uint8Array) => unknown>;

  constructor(
    lifecycle: Lifecycle,
    receiveCredit: ReceiveCredit,
    listeners: Listeners<(value: string) => unknown>,
    binaryListeners: Listeners<(value: Uint8Array) => unknown>,
  ) {
    this.lifecycle = lifecycle;
    this.receiveCredit = receiveCredit;
    this.listeners = listeners;
    this.binaryListeners = binaryListeners;
  }

  onMessage(data: string, bytes: number): void {
    this.callListeners(this.listeners, data, bytes);
  }

  onBinaryMessage(data: Uint8Array, bytes: number): void {
    this.callListeners(this.binaryListeners, data, bytes);
  }

  onAckMessage(data: string): Promise<string | null> {
    return listenerAnswer(this.listeners.list(), data);
  }

  private callListeners<T>(listeners: Listeners<(value: T) => unknown>, value: T, bytes: number): void {
    const pending: Promise<unknown>[] = [];
    const list = listeners.list();
    for (const [i, cb] of list.entries()) {
      try {
        const result = cb(forListener(value, list, i));
        if (isPromise(result)) {
          pending.push(result.catch((err: unknown) => this.lifecycle.handleCallbackError(err)));
        }
      } catch (err) {
        if (this.lifecycle.handleCallbackError(err)) return;
      }
    }
    if (pending.length > 0) {
      void Promise.all(pending).finally(() => this.receiveCredit.onConsumed(bytes));
    } else {
      this.receiveCredit.onConsumed(bytes);
    }
  }
}
"#;

    let server_channel_ts = r#"import { isPromise } from '../../utils/isPromise.ts';
import type { Listeners } from '../../utils/Listeners.ts';
import { forListener } from '../listenerAnswer.ts';
import type { Lifecycle, ReceiveCredit } from '../lifecycle.ts';

export class ServerChannel {
  lifecycle: Lifecycle;
  receiveCredit: ReceiveCredit;
  listeners: Listeners<(value: string) => unknown>;
  binaryListeners: Listeners<(value: Uint8Array) => unknown>;

  constructor(
    lifecycle: Lifecycle,
    receiveCredit: ReceiveCredit,
    listeners: Listeners<(value: string) => unknown>,
    binaryListeners: Listeners<(value: Uint8Array) => unknown>,
  ) {
    this.lifecycle = lifecycle;
    this.receiveCredit = receiveCredit;
    this.listeners = listeners;
    this.binaryListeners = binaryListeners;
  }

  onMessage(data: string, bytes: number): void {
    this.callListeners(this.listeners, data, bytes);
  }

  onBinaryMessage(data: Uint8Array, bytes: number): void {
    this.callListeners(this.binaryListeners, data, bytes);
  }

  private callListeners<T>(listeners: Listeners<(value: T) => unknown>, value: T, bytes: number): void {
    const pending: Promise<unknown>[] = [];
    const list = listeners.list();
    for (const [i, cb] of list.entries()) {
      try {
        const result = cb(forListener(value, list, i));
        if (isPromise(result)) {
          pending.push(result.catch((err: unknown) => this.lifecycle.handleCallbackError(err)));
        }
      } catch (err) {
        if (this.lifecycle.handleCallbackError(err)) return;
      }
    }
    if (pending.length > 0) {
      void Promise.all(pending).finally(() => this.receiveCredit.onConsumed(bytes));
    } else {
      this.receiveCredit.onConsumed(bytes);
    }
  }
}
"#;

    let client_broadcast_ts = r#"import { isPromise } from '../../utils/isPromise.ts';
import type { Listeners } from '../../utils/Listeners.ts';
import type { Lifecycle, PublishInfo, ReceiveCredit } from '../lifecycle.ts';

export class ClientBroadcast {
  lifecycle: Lifecycle;
  receiveCredit: ReceiveCredit;
  broadcastListeners: Listeners<(value: string, info: PublishInfo) => unknown>;
  broadcastBinaryListeners: Listeners<(value: Uint8Array, info: PublishInfo) => unknown>;

  constructor(
    lifecycle: Lifecycle,
    receiveCredit: ReceiveCredit,
    broadcastListeners: Listeners<(value: string, info: PublishInfo) => unknown>,
    broadcastBinaryListeners: Listeners<(value: Uint8Array, info: PublishInfo) => unknown>,
  ) {
    this.lifecycle = lifecycle;
    this.receiveCredit = receiveCredit;
    this.broadcastListeners = broadcastListeners;
    this.broadcastBinaryListeners = broadcastBinaryListeners;
  }

  onPeerPublish(parsed: string, info: PublishInfo, bytes: number): void {
    for (const cb of this.broadcastListeners.list()) {
      try {
        const result = cb(parsed, info);
        if (isPromise(result)) {
          void result.catch((err: unknown) => this.lifecycle.handleCallbackError(err));
        }
      } catch (err) {
        if (this.lifecycle.handleCallbackError(err)) return;
      }
    }
    this.receiveCredit.onPublishConsumed(bytes);
  }

  onPeerPublishBinary(data: Uint8Array, info: PublishInfo, bytes: number): void {
    for (const cb of this.broadcastBinaryListeners.list()) {
      try {
        const result = cb(new Uint8Array(data), info);
        if (isPromise(result)) {
          void result.catch((err: unknown) => this.lifecycle.handleCallbackError(err));
        }
      } catch (err) {
        if (this.lifecycle.handleCallbackError(err)) return;
      }
    }
    this.receiveCredit.onPublishConsumed(bytes);
  }
}
"#;

    let server_broadcast_ts = r#"import { isPromise } from '../../utils/isPromise.ts';
import type { Listeners } from '../../utils/Listeners.ts';
import type { Lifecycle, PublishInfo } from '../lifecycle.ts';

export class ServerBroadcast {
  lifecycle: Lifecycle;
  peerSubscribedText: boolean;
  peerSubscribedBinary: boolean;
  broadcastListeners: Listeners<(value: string, info: PublishInfo) => unknown>;
  broadcastBinaryListeners: Listeners<(value: Uint8Array, info: PublishInfo) => unknown>;
  private readonly forward: (wire: string | Uint8Array) => void;

  constructor(
    lifecycle: Lifecycle,
    broadcastListeners: Listeners<(value: string, info: PublishInfo) => unknown>,
    broadcastBinaryListeners: Listeners<(value: Uint8Array, info: PublishInfo) => unknown>,
    forward: (wire: string | Uint8Array) => void,
  ) {
    this.lifecycle = lifecycle;
    this.peerSubscribedText = true;
    this.peerSubscribedBinary = true;
    this.broadcastListeners = broadcastListeners;
    this.broadcastBinaryListeners = broadcastBinaryListeners;
    this.forward = forward;
  }

  deliverBroadcastMessage(data: string, info: PublishInfo): void {
    for (const cb of this.broadcastListeners.list()) {
      try {
        const result = cb(data, info);
        if (isPromise(result)) {
          void result.catch((err: unknown) => this.lifecycle.handleCallbackError(err));
        }
      } catch (err) {
        if (this.lifecycle.handleCallbackError(err)) return;
      }
    }
    if (!this.peerSubscribedText) return;
    this.forward(data);
  }

  deliverBroadcastBinaryMessage(data: Uint8Array, info: PublishInfo): void {
    for (const cb of this.broadcastBinaryListeners.list()) {
      try {
        const result = cb(new Uint8Array(data), info);
        if (isPromise(result)) {
          void result.catch((err: unknown) => this.lifecycle.handleCallbackError(err));
        }
      } catch (err) {
        if (this.lifecycle.handleCallbackError(err)) return;
      }
    }
    if (!this.peerSubscribedBinary) return;
    this.forward(data);
  }
}
"#;

    let index_ts = r#"import { ClientBroadcast } from './channel/client/ClientBroadcast.ts';
import { ClientChannel } from './channel/client/ClientChannel.ts';
import { ServerBroadcast } from './channel/server/ServerBroadcast.ts';
import { ServerChannel } from './channel/server/ServerChannel.ts';
import { HEADER } from './channel/listenerAnswer.ts';
import { Listeners } from './utils/Listeners.ts';

export { ClientBroadcast, ClientChannel, HEADER, Listeners, ServerBroadcast, ServerChannel };
"#;

    vec![
        APP_PKG,
        STRICT_TSCONFIG,
        ("src/utils/isPromise.ts", is_promise_ts),
        ("src/utils/Listeners.ts", listeners_ts),
        ("src/channel/listenerAnswer.ts", listener_answer_ts),
        ("src/channel/lifecycle.ts", lifecycle_ts),
        ("src/channel/client/ClientChannel.ts", client_channel_ts),
        ("src/channel/server/ServerChannel.ts", server_channel_ts),
        ("src/channel/client/ClientBroadcast.ts", client_broadcast_ts),
        ("src/channel/server/ServerBroadcast.ts", server_broadcast_ts),
        ("src/index.ts", index_ts),
    ]
}

#[test]
fn telefunc_six_loop_cluster_verifies_clears_and_matches_differential_node_traces() {
    let files = telefunc_cluster_files();
    let (dir, report) = scan(&files, &[]);

    // 1. Exactly 1 `duplicate-listener-dispatch` finding covering all 6 loops (1 primary + 5 witnesses).
    let findings = rule_findings(&report, "duplicate-listener-dispatch");
    assert_eq!(findings.len(), 1, "expected 1 duplicate-listener-dispatch finding, got: {report:#}");
    assert_eq!(findings[0]["witness"].as_array().map_or(0, Vec::len), 5, "expected 5 witnesses for 6 loops: {findings:#?}");

    // 2. Judge-verified atomic multi-file patch touches listenerAnswer.ts + all 4 channel/broadcast files.
    let patched = verified_patch_files(&report);
    let touched: Vec<&str> = patched.iter().map(|(p, _)| p.as_str()).collect();
    for expected in [
        "src/channel/listenerAnswer.ts",
        "src/channel/client/ClientChannel.ts",
        "src/channel/server/ServerChannel.ts",
        "src/channel/client/ClientBroadcast.ts",
        "src/channel/server/ServerBroadcast.ts",
    ] {
        assert!(
            touched.contains(&expected),
            "expected verified patch to touch `{expected}`, touched={touched:?}, advice={:#?}",
            report["plan"]["advice"]
        );
    }

    // Copy unpatched tree into a sibling `before` directory for Node.js differential execution.
    let before_dir = tempdir().unwrap();
    for (path, text) in &files {
        write(before_dir.path(), path, text);
    }

    // 3. Apply `--fix` and re-scan with ALL rules: 0 `duplicate-listener-dispatch` and 0 regressions.
    let fix_out =
        Command::new(env!("CARGO_BIN_EXE_slopzero")).current_dir(dir.path()).args(["--fix", "--fail-on", "none"]).output().unwrap();
    assert_eq!(fix_out.status.code(), Some(0), "fix failed: {}", String::from_utf8_lossy(&fix_out.stderr));

    let (post_code, post_report) = json(dir.path(), &["--fail-on", "none"]);
    assert_eq!(post_code, 0, "post-fix scan failed: {post_report}");
    assert!(
        rule_findings(&post_report, "duplicate-listener-dispatch").is_empty(),
        "expected 0 duplicate-listener-dispatch findings after --fix, got: {post_report:#}"
    );
    let helper_after = std::fs::read_to_string(dir.path().join("src/channel/listenerAnswer.ts")).unwrap();
    assert!(helper_after.contains("export function visit<F>("), "expected visit helper in listenerAnswer.ts:\n{helper_after}");
    assert!(helper_after.contains("export function deliver<T>("), "expected deliver helper in listenerAnswer.ts:\n{helper_after}");
    assert!(helper_after.contains("export async function listenerAnswer"), "listenerAnswer must stay intact:\n{helper_after}");
    assert!(!helper_after.contains("async function visit"), "visit must NEVER be async:\n{helper_after}");
    assert!(!helper_after.contains("async function deliver"), "deliver must NEVER be async:\n{helper_after}");

    let cb_after = std::fs::read_to_string(dir.path().join("src/channel/client/ClientBroadcast.ts")).unwrap();
    assert!(!cb_after.contains("isPromise"), "unused isPromise import must be pruned:\n{cb_after}");
    assert!(cb_after.contains("new Uint8Array(data)"), "binary copy must stay inside visit invoke callback:\n{cb_after}");

    // 4. Differential Node.js execution probe: run identical scenario suite on `before` and `after` and assert
    //    bit-for-bit identical event traces across sync throw, sync abort, async reject, list clear, fresh catch
    //    closures, late field reads, and binary byte-view ownership!
    let harness = r#"
import assert from 'node:assert/strict';
import { pathToFileURL } from 'node:url';
import path from 'node:path';

const [beforeRoot, afterRoot] = process.argv.slice(2);

async function runSuite(root) {
  const mod = await import(pathToFileURL(path.join(root, 'src/index.ts')).href);
  const { ClientChannel, ServerChannel, ClientBroadcast, ServerBroadcast, Listeners, HEADER } = mod;
  const results = {};

  async function flushMicrotasks() {
    await Promise.resolve();
    await Promise.resolve();
    await Promise.resolve();
    await Promise.resolve();
  }

  // Scenario 1: Channel sync + async pending deferral + sync abort skips credit even with earlier pending promise.
  for (const [label, Ctor] of [['client', ClientChannel], ['server', ServerChannel]]) {
    // 1a. Empty list -> synchronous credit return
    {
      const log = [];
      const ch = new Ctor(
        { handleCallbackError: (e) => { log.push(`err:${e}`); return false; } },
        { onConsumed: (b) => log.push(`consumed:${b}`), onPublishConsumed: () => {} },
        new Listeners(),
        new Listeners(),
      );
      ch.onMessage('hello', 12);
      log.push('after-call');
      await flushMicrotasks();
      results[`${label}:empty`] = log;
    }

    // 1b. Earlier async pending promise followed by sync abort -> credit skipped, listener 3 skipped!
    {
      const log = [];
      let resolveFirst;
      const p1 = new Promise((r) => { resolveFirst = r; });
      const ls = new Listeners();
      ls.add((v) => { log.push(`cb1:${v}`); return p1; });
      ls.add(() => { log.push('cb2:throw-abort'); throw 'ABORT'; });
      ls.add((v) => { log.push(`cb3:${v}`); });
      const ch = new Ctor(
        { handleCallbackError: (e) => { log.push(`err:${e}`); return e === 'ABORT'; } },
        { onConsumed: (b) => log.push(`consumed:${b}`), onPublishConsumed: () => {} },
        ls,
        new Listeners(),
      );
      ch.onMessage('msg', 20);
      log.push('after-sync');
      resolveFirst();
      await flushMicrotasks();
      results[`${label}:pending-then-sync-abort`] = log;
    }

    // 1c. Async rejection cannot undo already-dispatched sync listener 2; credit deferred until settled!
    {
      const log = [];
      let rejectFirst;
      const p1 = new Promise((_, rej) => { rejectFirst = rej; });
      const ls = new Listeners();
      ls.add((v) => { log.push(`cb1:${v}`); return p1; });
      ls.add((v) => { log.push(`cb2:${v}`); });
      const ch = new Ctor(
        { handleCallbackError: (e) => { log.push(`err:${e}`); return e === 'ABORT'; } },
        { onConsumed: (b) => log.push(`consumed:${b}`), onPublishConsumed: () => {} },
        ls,
        new Listeners(),
      );
      ch.onMessage('msg', 30);
      log.push('after-sync');
      rejectFirst('ABORT');
      await flushMicrotasks();
      results[`${label}:async-reject-abort`] = log;
    }

    // 1d. List clear during iteration + late lifecycle/credit swap + non-aborting sync throw!
    {
      const log = [];
      const ls = new Listeners();
      const ch = new Ctor(
        { handleCallbackError: (e) => { log.push(`old-err:${e}`); return false; } },
        { onConsumed: (b) => log.push(`old-consumed:${b}`), onPublishConsumed: () => {} },
        ls,
        new Listeners(),
      );
      ls.add((v) => {
        log.push(`cb1:${v}`);
        ls.clear();
        ch.lifecycle = { handleCallbackError: (e) => { log.push(`new-err:${e}`); return false; } };
        ch.receiveCredit = { onConsumed: (b) => log.push(`new-consumed:${b}`), onPublishConsumed: () => {} };
        throw 'SOFT';
      });
      ls.add((v) => { log.push(`cb2:${v}`); });
      ch.onMessage('swap', 40);
      log.push('after-sync');
      await flushMicrotasks();
      results[`${label}:clear-and-late-swap`] = log;
    }

    // 1e. Binary byte-view ownership: dedicated buffer with HEADER -> listener 1 gets copy, last gets original!
    {
      const log = [];
      const raw = new ArrayBuffer(HEADER + 3);
      const view = new Uint8Array(raw, HEADER, 3);
      view.set([10, 20, 30]);
      const bls = new Listeners();
      bls.add((buf) => { log.push(`b1:${buf[0]}`); buf[0] = 99; });
      bls.add((buf) => { log.push(`b2:${buf[0]}`); buf[0] = 55; });
      const ch = new Ctor(
        { handleCallbackError: () => false },
        { onConsumed: (b) => log.push(`consumed:${b}`), onPublishConsumed: () => {} },
        new Listeners(),
        bls,
      );
      ch.onBinaryMessage(view, 3);
      log.push(`orig:${view[0]}`);
      results[`${label}:binary-forListener`] = log;
    }
  }

  // Scenario 2: ClientBroadcast immediate publish credit + binary copy isolation + fresh catch closures!
  {
    const log = [];
    const seenCatchFns = [];
    const makeThenable = (tag) => ({
      then() {},
      catch(fn) {
        seenCatchFns.push(fn);
        log.push(`catch-attached:${tag}`);
        return Promise.resolve();
      },
    });
    const textLs = new Listeners();
    textLs.add((v, info) => { log.push(`t1:${v}:${info.seq}`); return makeThenable('a'); });
    textLs.add((v, info) => { log.push(`t2:${v}:${info.seq}`); return makeThenable('b'); });
    const binLs = new Listeners();
    binLs.add((buf) => { log.push(`b1:${buf[0]}`); buf[0] = 77; });
    binLs.add((buf) => { log.push(`b2:${buf[0]}`); buf[0] = 88; });
    const cb = new ClientBroadcast(
      { handleCallbackError: (e) => { log.push(`err:${e}`); return e === 'ABORT'; } },
      { onConsumed: () => {}, onPublishConsumed: (b) => log.push(`pub-consumed:${b}`) },
      textLs,
      binLs,
    );
    cb.onPeerPublish('hello', { seq: 1 }, 5);
    const payload = new Uint8Array([10, 20]);
    cb.onPeerPublishBinary(payload, { seq: 2 }, 2);
    log.push(`orig:${payload[0]}`);
    assert.equal(seenCatchFns.length, 2);
    assert.notEqual(seenCatchFns[0], seenCatchFns[1], 'each callback must receive a fresh catch closure');
    results['client-broadcast'] = log;
  }

  // Scenario 3: ServerBroadcast conditional forwarding + sync abort skips forward + binary copy preserves forwarded bytes!
  {
    const log = [];
    const textLs = new Listeners();
    const binLs = new Listeners();
    binLs.add((buf) => { log.push(`sb1:${buf[0]}`); buf[0] = 99; });
    binLs.add((buf) => { log.push(`sb2:${buf[0]}`); buf[0] = 55; });
    const sb = new ServerBroadcast(
      { handleCallbackError: (e) => { log.push(`err:${e}`); return e === 'ABORT'; } },
      textLs,
      binLs,
      (wire) => log.push(wire instanceof Uint8Array ? `fwd-bin:${wire[0]}` : `fwd-text:${wire}`),
    );
    const data = new Uint8Array([10, 20]);
    sb.deliverBroadcastBinaryMessage(data, { seq: 3 });
    log.push(`orig:${data[0]}`);

    // Sync abort skips forwardPublish!
    textLs.add(() => { log.push('st1:abort'); throw 'ABORT'; });
    sb.deliverBroadcastMessage('drop-me', { seq: 4 });
    results['server-broadcast'] = log;
  }

  return results;
}

const before = await runSuite(beforeRoot);
const after = await runSuite(afterRoot);
assert.deepEqual(after, before, `differential trace mismatch:\nbefore=${JSON.stringify(before, null, 2)}\nafter=${JSON.stringify(after, null, 2)}`);
// Explicit key semantic invariants:
assert.deepEqual(after['client:binary-forListener'], ['b1:10', 'b2:10', 'consumed:3', 'orig:55']);
assert.deepEqual(after['server-broadcast'], ['sb1:10', 'sb2:10', 'fwd-bin:10', 'orig:10', 'st1:abort', 'err:ABORT']);
assert.equal(after['client:pending-then-sync-abort'].includes('consumed:20'), false);
assert.equal(after['client:async-reject-abort'].includes('cb2:msg'), true);
assert.equal(after['client:async-reject-abort'].includes('consumed:30'), true);
"#;

    let probe_dir = tempdir().unwrap();
    write(probe_dir.path(), "probe.mjs", harness);
    let node_out = Command::new("node").arg(probe_dir.path().join("probe.mjs")).arg(before_dir.path()).arg(dir.path()).output().unwrap();
    assert!(
        node_out.status.success(),
        "Node.js differential probe failed!\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&node_out.stdout),
        String::from_utf8_lossy(&node_out.stderr),
    );
}

#[test]
fn creates_new_sibling_helper_when_no_shared_leaf_exists() {
    let a_ts = r#"export function dispatchA(
  list: readonly ((x: string) => unknown)[],
  x: string,
  onErr: (e: unknown) => boolean,
  after: () => void,
): void {
  for (const cb of list) {
    try {
      const result = cb(x);
      if (result instanceof Promise) {
        void result.catch((e: unknown) => onErr(e));
      }
    } catch (e) {
      if (onErr(e)) return;
    }
  }
  after();
}
"#;
    let b_ts = r#"export function dispatchB(
  list: readonly ((x: number) => unknown)[],
  x: number,
  onErr: (e: unknown) => boolean,
  after: () => void,
): void {
  for (const cb of list) {
    try {
      const result = cb(x);
      if (result instanceof Promise) {
        void result.catch((e: unknown) => onErr(e));
      }
    } catch (e) {
      if (onErr(e)) return;
    }
  }
  after();
}
"#;
    let c_ts = r#"export function dispatchC(
  list: readonly ((x: Uint8Array) => unknown)[],
  x: Uint8Array,
  onErr: (e: unknown) => boolean,
  after: () => void,
): void {
  for (const cb of list) {
    try {
      const result = cb(new Uint8Array(x));
      if (result instanceof Promise) {
        void result.catch((e: unknown) => onErr(e));
      }
    } catch (e) {
      if (onErr(e)) return;
    }
  }
  after();
}
"#;
    let index_ts = r#"import { dispatchA } from './a.ts';
import { dispatchB } from './b.ts';
import { dispatchC } from './c.ts';

export { dispatchA, dispatchB, dispatchC };
"#;

    let files = [APP_PKG, STRICT_TSCONFIG, ("src/a.ts", a_ts), ("src/b.ts", b_ts), ("src/c.ts", c_ts), ("src/index.ts", index_ts)];
    let (dir, report) = scan(&files, &[]);
    let findings = rule_findings(&report, "duplicate-listener-dispatch");
    assert_eq!(findings.len(), 1, "expected 1 duplicate-listener-dispatch finding: {report:#}");

    let fix_out =
        Command::new(env!("CARGO_BIN_EXE_slopzero")).current_dir(dir.path()).args(["--fix", "--fail-on", "none"]).output().unwrap();
    assert_eq!(fix_out.status.code(), Some(0), "fix failed: {}", String::from_utf8_lossy(&fix_out.stderr));

    let created = dir.path().join("src/dispatchListeners.ts");
    assert!(created.is_file(), "expected new sibling helper src/dispatchListeners.ts to be created");

    let (post_code, post_report) = json(dir.path(), &["--fail-on", "none"]);
    assert_eq!(post_code, 0, "post-fix scan failed: {post_report}");
    assert!(rule_findings(&post_report, "duplicate-listener-dispatch").is_empty(), "expected 0 findings after --fix: {post_report:#}");
}

#[test]
fn negative_controls_produce_zero_findings() {
    // 1. Only 2 loops -> 0 findings.
    let two_loops = r#"export function d1(list: readonly ((x: string) => unknown)[], x: string, fail: (e: unknown) => boolean): void {
  for (const cb of list) {
    try {
      cb(x);
    } catch (e) {
      if (fail(e)) return;
    }
  }
}
export function d2(list: readonly ((x: number) => unknown)[], x: number, fail: (e: unknown) => boolean): void {
  for (const cb of list) {
    try {
      cb(x);
    } catch (e) {
      if (fail(e)) return;
    }
  }
}
"#;
    let (_, r1) = scan(&[APP_PKG, STRICT_TSCONFIG, ("src/index.ts", two_loops)], &["--only", "duplicate-listener-dispatch"]);
    assert!(rule_findings(&r1, "duplicate-listener-dispatch").is_empty(), "<= 2 loops must not fire: {r1:#}");

    // 2. Three async loops with `await` inside -> 0 findings.
    let async_loops = r#"export async function a1(list: readonly ((x: string) => unknown)[], x: string, fail: (e: unknown) => boolean): Promise<void> {
  for (const cb of list) {
    try {
      await cb(x);
    } catch (e) {
      if (fail(e)) return;
    }
  }
}
export async function a2(list: readonly ((x: string) => unknown)[], x: string, fail: (e: unknown) => boolean): Promise<void> {
  for (const cb of list) {
    try {
      await cb(x);
    } catch (e) {
      if (fail(e)) return;
    }
  }
}
export async function a3(list: readonly ((x: string) => unknown)[], x: string, fail: (e: unknown) => boolean): Promise<void> {
  for (const cb of list) {
    try {
      await cb(x);
    } catch (e) {
      if (fail(e)) return;
    }
  }
}
"#;
    let (_, r2) = scan(&[APP_PKG, STRICT_TSCONFIG, ("src/index.ts", async_loops)], &["--only", "duplicate-listener-dispatch"]);
    assert!(rule_findings(&r2, "duplicate-listener-dispatch").is_empty(), "async/await loops must not fire: {r2:#}");

    // 3. Three loops with incompatible `break` / accumulator semantics -> 0 findings.
    let break_and_acc = r#"export function b1(list: readonly ((x: string) => boolean)[], x: string, fail: (e: unknown) => void): number {
  let count = 0;
  for (const cb of list) {
    try {
      if (cb(x)) {
        count += 1;
        break;
      }
    } catch (e) {
      fail(e);
    }
  }
  return count;
}
export function b2(list: readonly ((x: string) => boolean)[], x: string, fail: (e: unknown) => void): number {
  let count = 0;
  for (const cb of list) {
    try {
      if (cb(x)) {
        count += 1;
        break;
      }
    } catch (e) {
      fail(e);
    }
  }
  return count;
}
export function b3(list: readonly ((x: string) => boolean)[], x: string, fail: (e: unknown) => void): number {
  let count = 0;
  for (const cb of list) {
    try {
      if (cb(x)) {
        count += 1;
        break;
      }
    } catch (e) {
      fail(e);
    }
  }
  return count;
}
"#;
    let (_, r3) = scan(&[APP_PKG, STRICT_TSCONFIG, ("src/index.ts", break_and_acc)], &["--only", "duplicate-listener-dispatch"]);
    assert!(rule_findings(&r3, "duplicate-listener-dispatch").is_empty(), "break/accumulator loops must not fire: {r3:#}");

    // 4. Import cycle blocker: `isPromise.ts` imports `a.ts`, so any shared helper importing `isPromise.ts`
    //    and imported by `a.ts` would form a cycle `a -> helper -> isPromise -> a` -> 0 findings!
    let cyc_is_promise = r#"import { TAG } from './a.ts';

export function isPromise(val: unknown): val is Promise<unknown> {
  return TAG.length > 0 && typeof val === 'object' && val !== null && 'then' in val && typeof val.then === 'function';
}
"#;
    let cyc_a = r#"import { isPromise } from './isPromise.ts';

export const TAG = 'a';

export function runA(list: readonly ((x: string) => unknown)[], x: string, fail: (e: unknown) => boolean): void {
  for (const cb of list) {
    try {
      const result = cb(x);
      if (isPromise(result)) {
        void result.catch((e: unknown) => fail(e));
      }
    } catch (e) {
      if (fail(e)) return;
    }
  }
}
"#;
    let cyc_b = r#"import { isPromise } from './isPromise.ts';

export function runB(list: readonly ((x: string) => unknown)[], x: string, fail: (e: unknown) => boolean): void {
  for (const cb of list) {
    try {
      const result = cb(x);
      if (isPromise(result)) {
        void result.catch((e: unknown) => fail(e));
      }
    } catch (e) {
      if (fail(e)) return;
    }
  }
}
"#;
    let cyc_c = r#"import { isPromise } from './isPromise.ts';

export function runC(list: readonly ((x: string) => unknown)[], x: string, fail: (e: unknown) => boolean): void {
  for (const cb of list) {
    try {
      const result = cb(x);
      if (isPromise(result)) {
        void result.catch((e: unknown) => fail(e));
      }
    } catch (e) {
      if (fail(e)) return;
    }
  }
}
"#;
    let cyc_index = r#"import { runA } from './a.ts';
import { runB } from './b.ts';
import { runC } from './c.ts';

export { runA, runB, runC };
"#;
    let (_, r4) = scan(
        &[
            APP_PKG,
            STRICT_TSCONFIG,
            ("src/isPromise.ts", cyc_is_promise),
            ("src/a.ts", cyc_a),
            ("src/b.ts", cyc_b),
            ("src/c.ts", cyc_c),
            ("src/index.ts", cyc_index),
        ],
        &["--only", "duplicate-listener-dispatch"],
    );
    assert!(rule_findings(&r4, "duplicate-listener-dispatch").is_empty(), "cycle-blocked cluster must not fire: {r4:#}");
}
