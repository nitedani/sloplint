//! CLI metamorphic variant gate and generalized queue/helper tests for
//! `reentrant-reviver-path-pollution`.

mod support;
#[path = "support/variant.rs"]
mod variant;

use support::{default_cli_proof_findings, json, rules, write};
use tempfile::TempDir;
use variant::{Variants, assert_variant_survival};

const RULE_ID: &str = "reentrant-reviver-path-pollution";

fn scan_rule(files: &[(&str, &str)]) -> Vec<serde_json::Value> {
    let dir = TempDir::new().unwrap();
    write(dir.path(), "package.json", r#"{"name":"reviver-general","private":true,"type":"module"}"#);
    for &(path, source) in files {
        write(dir.path(), path, source);
    }
    let (exit, report) = json(dir.path(), &["--fail-on", "none"]);
    assert_eq!(exit, 0, "{report}");
    report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == RULE_ID).cloned().collect()
}

#[test]
fn path_setter_survives_all_metamorphic_variants() {
    let inline = r#"
interface Codec { prefix: string; revive: (meta: unknown) => unknown }
interface Deferred { codec: Codec; meta: unknown; path: string[] }

export function createReviver(codecs: Codec[]) {
  const deferreds: Deferred[] = []
  const reviver = (path: string[], value: string, parser: (raw: string) => unknown) => {
    for (const codec of codecs) {
      if (!value.startsWith(codec.prefix)) continue
      const meta = parser(value.slice(codec.prefix.length))
      const entry: Deferred = { codec, meta, path }
      deferreds.push(entry)
      return { replacement: entry, resolved: true }
    }
    return undefined
  }
  return { reviver, deferreds }
}

export function resolveAll(target: any, deferreds: Deferred[]) {
  for (const entry of deferreds) {
    const subPath = entry.path.slice(1)
    let cur = target
    for (let i = 0; i < subPath.length - 1; i++) {
      cur = cur[subPath[i]!]
    }
    cur[subPath[subPath.length - 1]!] = entry.codec.revive(entry.meta)
  }
}
"#;

    let alpha_renamed = r#"
interface WireTag { marker: string; decode: (payload: unknown) => unknown }
interface QueuedPatch { tag: WireTag; payload: unknown; segments: string[] }

export function makeDecoder(tags: WireTag[]) {
  const pending: QueuedPatch[] = []
  const callback = (segments: string[], raw: string, parseNested: (src: string) => unknown) => {
    for (const tag of tags) {
      if (!raw.startsWith(tag.marker)) continue
      const payload = parseNested(raw.slice(tag.marker.length))
      const item: QueuedPatch = { tag, payload, segments }
      pending.push(item)
      return { replacement: item, resolved: true }
    }
    return undefined
  }
  return { callback, pending }
}

export function flushPending(envelope: any, pending: QueuedPatch[]) {
  for (const item of pending) {
    const tail = item.segments.slice(1)
    let node = envelope
    for (let idx = 0; idx < tail.length - 1; idx++) {
      node = node[tail[idx]!]
    }
    node[tail[tail.length - 1]!] = item.tag.decode(item.payload)
  }
}
"#;

    let helper = r#"
function assignPath(root: any, keys: readonly string[], value: unknown): void {
  let cursor = root
  for (let i = 0; i < keys.length - 1; i++) {
    cursor = cursor[keys[i]!]
  }
  cursor[keys[keys.length - 1]!] = value
}
"#;

    let caller = r#"
interface Codec { prefix: string; revive: (meta: unknown) => unknown }
interface Deferred { codec: Codec; meta: unknown; path: string[] }

export function createReviver(codecs: Codec[]) {
  const deferreds: Deferred[] = []
  const reviver = (path: string[], value: string, parser: (raw: string) => unknown) => {
    for (const codec of codecs) {
      if (!value.startsWith(codec.prefix)) continue
      const meta = parser(value.slice(codec.prefix.length))
      const entry: Deferred = { codec, meta, path }
      deferreds.push(entry)
      return { replacement: entry, resolved: true }
    }
    return undefined
  }
  return { reviver, deferreds }
}

export function resolveAll(target: any, deferreds: Deferred[]) {
  for (const entry of deferreds) {
    const subPath = entry.path.slice(1)
    assignPath(target, subPath, entry.codec.revive(entry.meta))
  }
}
"#;

    let hardened = r#"
const FORBIDDEN = new Set(['__proto__', 'constructor', 'prototype'])

interface NodeMap { [key: string]: unknown }
interface Codec { prefix: string; revive: (meta: unknown) => unknown }
interface Deferred { codec: Codec; meta: unknown; path: string[] }

function isRecord(value: unknown): value is NodeMap {
  return value != null && typeof value === 'object'
}

function assignPathSafe(root: NodeMap, keys: readonly string[], value: unknown): void {
  let cursor: unknown = root
  for (let i = 0; i < keys.length - 1; i++) {
    const k = keys[i]
    if (k === undefined || FORBIDDEN.has(k) || !isRecord(cursor) || !Object.hasOwn(cursor, k)) {
      throw new Error('blocked')
    }
    cursor = cursor[k]
  }
  const last = keys[keys.length - 1]
  if (last === undefined || FORBIDDEN.has(last) || !isRecord(cursor) || !Object.hasOwn(cursor, last)) {
    throw new Error('blocked')
  }
  cursor[last] = value
}

export function createReviver(codecs: Codec[]) {
  const deferreds: Deferred[] = []
  const reviver = (path: string[], value: string, _parser: (raw: string) => unknown) => {
    for (const codec of codecs) {
      if (!value.startsWith(codec.prefix)) continue
      const meta: unknown = JSON.parse(value.slice(codec.prefix.length))
      const entry: Deferred = { codec, meta, path }
      deferreds.push(entry)
      return { replacement: entry, resolved: true }
    }
    return undefined
  }
  return { reviver, deferreds }
}

export function resolveAll(target: NodeMap, deferreds: Deferred[]) {
  for (const entry of deferreds) {
    const subPath = entry.path.slice(1)
    assignPathSafe(target, subPath, entry.codec.revive(entry.meta))
  }
}
"#;

    assert_variant_survival(RULE_ID, Variants { inline, alpha_renamed, helper_name: "assignPath", helper, caller, hardened });
}

#[test]
fn reviver_helper_survives_all_metamorphic_variants() {
    let inline = r#"
interface Codec { prefix: string; revive: (meta: unknown) => unknown }
interface Deferred { codec: Codec; meta: unknown; path: string[] }

function setNested(root: any, keys: readonly string[], val: unknown) {
  let cur = root
  for (let i = 0; i < keys.length - 1; i++) cur = cur[keys[i]!]
  cur[keys[keys.length - 1]!] = val
}

export function buildReviver(codecs: Codec[]) {
  const queue: Deferred[] = []
  const reviver = (path: string[], value: string, parser: (raw: string) => unknown) => {
    for (const codec of codecs) {
      if (!value.startsWith(codec.prefix)) continue
      const meta = parser(value.slice(codec.prefix.length))
      const entry: Deferred = { codec, meta, path }
      queue.push(entry)
      return { replacement: entry, resolved: true }
    }
    return undefined
  }
  return { reviver, queue }
}

export function applyQueue(target: any, queue: Deferred[]) {
  for (const entry of queue) {
    setNested(target, entry.path.slice(1), entry.codec.revive(entry.meta))
  }
}
"#;

    let alpha_renamed = r#"
interface Tag { head: string; hydrate: (m: unknown) => unknown }
interface Task { tag: Tag; m: unknown; loc: string[] }

function putDeep(obj: any, parts: readonly string[], v: unknown) {
  let ptr = obj
  for (let i = 0; i < parts.length - 1; i++) ptr = ptr[parts[i]!]
  ptr[parts[parts.length - 1]!] = v
}

export function makeHook(tags: Tag[]) {
  const list: Task[] = []
  const hook = (loc: string[], text: string, subParse: (s: string) => unknown) => {
    for (const tag of tags) {
      if (!text.startsWith(tag.head)) continue
      const m = subParse(text.slice(tag.head.length))
      const task: Task = { tag, m, loc }
      list.push(task)
      return { replacement: task, resolved: true }
    }
    return undefined
  }
  return { hook, list }
}

export function drainTasks(root: any, list: Task[]) {
  for (const task of list) {
    putDeep(root, task.loc.slice(1), task.tag.hydrate(task.m))
  }
}
"#;

    let helper = r#"
function parseAndQueue(
  path: string[],
  value: string,
  parser: (raw: string) => unknown,
  codecs: Array<{ prefix: string; revive: (meta: unknown) => unknown }>,
  queue: Array<{ codec: { prefix: string; revive: (meta: unknown) => unknown }; meta: unknown; path: string[] }>,
) {
  for (const codec of codecs) {
    if (!value.startsWith(codec.prefix)) continue
    const meta = parser(value.slice(codec.prefix.length))
    const entry = { codec, meta, path }
    queue.push(entry)
    return { replacement: entry, resolved: true }
  }
  return undefined
}
"#;

    let caller = r#"
interface Codec { prefix: string; revive: (meta: unknown) => unknown }
interface Deferred { codec: Codec; meta: unknown; path: string[] }

function setNested(root: any, keys: readonly string[], val: unknown) {
  let cur = root
  for (let i = 0; i < keys.length - 1; i++) cur = cur[keys[i]!]
  cur[keys[keys.length - 1]!] = val
}

export function buildReviver(codecs: Codec[]) {
  const queue: Deferred[] = []
  const reviver = (path: string[], value: string, parser: (raw: string) => unknown) =>
    parseAndQueue(path, value, parser, codecs, queue)
  return { reviver, queue }
}

export function applyQueue(target: any, queue: Deferred[]) {
  for (const entry of queue) {
    setNested(target, entry.path.slice(1), entry.codec.revive(entry.meta))
  }
}
"#;

    let hardened = r#"
interface NodeMap { [key: string]: unknown }
interface Codec { prefix: string; revive: (meta: unknown) => unknown }
interface Deferred { codec: Codec; meta: unknown; path: string[] }

function isRecord(value: unknown): value is NodeMap {
  return value != null && typeof value === 'object'
}

function setNested(root: NodeMap, keys: readonly string[], val: unknown) {
  let cur: unknown = root
  for (let i = 0; i < keys.length - 1; i++) {
    const seg = keys[i]
    if (seg === undefined || !isRecord(cur)) return
    cur = cur[seg]
  }
  const last = keys[keys.length - 1]
  if (last === undefined || !isRecord(cur)) return
  cur[last] = val
}

export function buildReviver(codecs: Codec[]) {
  const queue: Deferred[] = []
  let depth = 0
  const reviver = (path: string[], value: string, parser: (raw: string) => unknown) => {
    if (depth > 0) return undefined
    for (const codec of codecs) {
      if (!value.startsWith(codec.prefix)) continue
      depth++
      let meta: unknown
      try {
        meta = parser(value.slice(codec.prefix.length))
      } finally {
        depth--
      }
      const entry: Deferred = { codec, meta, path }
      queue.push(entry)
      return { replacement: entry, resolved: true }
    }
    return undefined
  }
  return { reviver, queue }
}

export function applyQueue(target: NodeMap, queue: Deferred[]) {
  for (const entry of queue) {
    setNested(target, entry.path.slice(1), entry.codec.revive(entry.meta))
  }
}
"#;

    assert_variant_survival(RULE_ID, Variants { inline, alpha_renamed, helper_name: "parseAndQueue", helper, caller, hardened });
}

#[test]
fn non_array_deferred_queues_set_object_field_class_field_and_helper_fire() {
    let setter = r#"
export function writePath(root: any, segs: readonly string[], value: unknown): void {
  let cur = root
  for (let i = 0; i < segs.length - 1; i++) cur = cur[segs[i]!]
  cur[segs[segs.length - 1]!] = value
}
"#;

    // 1. Set.add deferred queue
    let set_queue = r#"
import { writePath } from './setter.js'
interface Codec { prefix: string; revive: (m: unknown) => unknown }
interface Entry { codec: Codec; meta: unknown; path: string[] }

export function createSetReviver(codecs: Codec[]) {
  const deferreds = new Set<Entry>()
  const reviver = (path: string[], value: string, parser: (s: string) => unknown) => {
    for (const codec of codecs) {
      if (!value.startsWith(codec.prefix)) continue
      const meta = parser(value.slice(codec.prefix.length))
      const entry: Entry = { codec, meta, path }
      deferreds.add(entry)
      return { replacement: entry, resolved: true }
    }
    return undefined
  }
  return { reviver, deferreds }
}

export function resolveSet(args: unknown[], deferreds: Set<Entry>) {
  for (const entry of deferreds) {
    writePath(args, entry.path.slice(1), entry.codec.revive(entry.meta))
  }
}
"#;
    let f_set = scan_rule(&[("src/setter.ts", setter), ("src/set_queue.ts", set_queue)]);
    assert_eq!(f_set.len(), 1, "Set queue must fire: {f_set:?}");

    // 2. Object-field deferred queue (`state.pending.push`)
    let obj_field_queue = r#"
import { writePath } from './setter.js'
interface Codec { prefix: string; revive: (m: unknown) => unknown }
interface Entry { codec: Codec; meta: unknown; path: string[] }

export function createStateReviver(codecs: Codec[]) {
  const state = { pending: [] as Entry[] }
  const reviver = (path: string[], value: string, parser: (s: string) => unknown) => {
    for (const codec of codecs) {
      if (!value.startsWith(codec.prefix)) continue
      const meta = parser(value.slice(codec.prefix.length))
      const entry: Entry = { codec, meta, path }
      state.pending.push(entry)
      return { replacement: entry, resolved: true }
    }
    return undefined
  }
  return { reviver, state }
}

export function resolveState(args: unknown[], state: { pending: Entry[] }) {
  for (const entry of state.pending) {
    writePath(args, entry.path.slice(1), entry.codec.revive(entry.meta))
  }
}
"#;
    let f_obj = scan_rule(&[("src/setter.ts", setter), ("src/obj_field.ts", obj_field_queue)]);
    assert_eq!(f_obj.len(), 1, "Object-field queue must fire: {f_obj:?}");

    // 3. Class-field deferred queue (`this.pending.push` + `for (const entry of this.pending)`)
    let class_field_queue = r#"
import { writePath } from './setter.js'
interface Codec { prefix: string; revive: (m: unknown) => unknown }
interface Entry { codec: Codec; meta: unknown; path: string[] }

export class EnvelopeReviver {
  pending: Entry[] = []
  constructor(private codecs: Codec[]) {}

  revive(path: string[], value: string, parser: (s: string) => unknown) {
    for (const codec of this.codecs) {
      if (!value.startsWith(codec.prefix)) continue
      const meta = parser(value.slice(codec.prefix.length))
      const entry: Entry = { codec, meta, path }
      this.pending.push(entry)
      return { replacement: entry, resolved: true }
    }
    return undefined
  }

  flush(target: unknown[]) {
    for (const entry of this.pending) {
      writePath(target, entry.path.slice(1), entry.codec.revive(entry.meta))
    }
  }
}
"#;
    let f_cls = scan_rule(&[("src/setter.ts", setter), ("src/class_queue.ts", class_field_queue)]);
    assert_eq!(f_cls.len(), 1, "Class-field queue must fire: {f_cls:?}");

    // 4. Helper function `enqueue(entry)` wrapping the queue (cross-file!)
    let enqueue_helper = r#"
export function enqueue<T>(bucket: Set<T>, item: T): void {
  bucket.add(item)
}
"#;
    let helper_queue = r#"
import { writePath } from './setter.js'
import { enqueue } from './queue_helper.js'
interface Codec { prefix: string; revive: (m: unknown) => unknown }
interface Entry { codec: Codec; meta: unknown; path: string[] }

export function createHelperReviver(codecs: Codec[]) {
  const deferreds = new Set<Entry>()
  const reviver = (path: string[], value: string, parser: (s: string) => unknown) => {
    for (const codec of codecs) {
      if (!value.startsWith(codec.prefix)) continue
      const meta = parser(value.slice(codec.prefix.length))
      const entry: Entry = { codec, meta, path }
      enqueue(deferreds, entry)
      return { replacement: entry, resolved: true }
    }
    return undefined
  }
  return { reviver, deferreds }
}

export function resolveHelper(args: unknown[], deferreds: Set<Entry>) {
  for (const entry of deferreds) {
    writePath(args, entry.path.slice(1), entry.codec.revive(entry.meta))
  }
}
"#;
    let f_helper = scan_rule(&[("src/setter.ts", setter), ("src/queue_helper.ts", enqueue_helper), ("src/helper_queue.ts", helper_queue)]);
    assert_eq!(f_helper.len(), 1, "Cross-file enqueue helper must fire: {f_helper:?}");

    // 5. Local 1-arg `enqueue(entry)` closure wrapping the queue
    let local_enqueue_queue = r#"
import { writePath } from './setter.js'
interface Codec { prefix: string; revive: (m: unknown) => unknown }
interface Entry { codec: Codec; meta: unknown; path: string[] }

export function createClosureEnqueueReviver(codecs: Codec[]) {
  const pending: Entry[] = []
  const enqueue = (entry: Entry) => {
    pending.push(entry)
  }
  const reviver = (path: string[], value: string, parser: (s: string) => unknown) => {
    for (const codec of codecs) {
      if (!value.startsWith(codec.prefix)) continue
      const meta = parser(value.slice(codec.prefix.length))
      const entry: Entry = { codec, meta, path }
      enqueue(entry)
      return { replacement: entry, resolved: true }
    }
    return undefined
  }
  return { reviver, pending }
}

export function resolveClosureEnqueue(args: unknown[], pending: Entry[]) {
  for (const entry of pending) {
    writePath(args, entry.path.slice(1), entry.codec.revive(entry.meta))
  }
}
"#;
    let f_local_enqueue = scan_rule(&[("src/setter.ts", setter), ("src/local_enqueue.ts", local_enqueue_queue)]);
    assert_eq!(f_local_enqueue.len(), 1, "Local 1-arg enqueue closure must fire: {f_local_enqueue:?}");
}

#[test]
fn reports_more_than_64_distinct_vulnerable_files_without_silent_caps() {
    let dir = TempDir::new().unwrap();
    write(dir.path(), "package.json", r#"{"name":"reviver-scale","private":true,"type":"module"}"#);
    write(
        dir.path(),
        "src/setter.ts",
        r#"
export function setDeep(root: any, segs: readonly string[], val: unknown): void {
  let cur = root
  for (let i = 0; i < segs.length - 1; i++) cur = cur[segs[i]!]
  cur[segs[segs.length - 1]!] = val
}
"#,
    );
    let template = r#"
import { setDeep } from './setter.js'
interface Codec { prefix: string; revive: (m: unknown) => unknown }
interface Entry { codec: Codec; meta: unknown; path: string[] }
export function makeReviver(codecs: Codec[]) {
  const q: Entry[] = []
  const reviver = (path: string[], value: string, parser: (s: string) => unknown) => {
    for (const codec of codecs) {
      if (!value.startsWith(codec.prefix)) continue
      const meta = parser(value.slice(codec.prefix.length))
      const entry: Entry = { codec, meta, path }
      q.push(entry)
      return { replacement: entry, resolved: true }
    }
    return undefined
  }
  return { reviver, q }
}
export function resolve(args: unknown[], q: Entry[]) {
  for (const entry of q) setDeep(args, entry.path.slice(1), entry.codec.revive(entry.meta))
}
"#;
    for i in 0..70 {
        write(dir.path(), &format!("src/site_{i:02}.ts"), template);
    }

    let (exit, findings) = default_cli_proof_findings(dir.path(), RULE_ID, None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 70, "all 70 vulnerable sites must be reported without silent 64-file cap");
}

#[test]
fn hardened_and_abstention_controls_stay_clean() {
    let dir = TempDir::new().unwrap();
    write(dir.path(), "package.json", r#"{"name":"reviver-controls","private":true,"type":"module"}"#);
    write(
        dir.path(),
        "src/clean.ts",
        r#"
export function inlineReviver() {
  return (path: string[], value: string, parser: (raw: string) => unknown) => {
    if (!value.startsWith('!ts:')) return undefined
    return { replacement: parser(value.slice(4)), resolved: true, path }
  }
}
"#,
    );
    let (exit, report) = json(dir.path(), &["--fail-on", "none"]);
    assert_eq!(exit, 0, "{report}");
    assert!(!rules(&report).iter().any(|r| r == RULE_ID), "inline reviver abstention must emit 0 findings: {report}");
}
