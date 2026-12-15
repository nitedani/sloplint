//! End-to-end and library-level proof tests for `reentrant-reviver-path-pollution`
//! (pure-Rust finite state-machine prototype-isolation prover across cross-file reviver,
//! deferred resolution loop, and multi-segment property-path setter).

mod support;

use serde_json::Value;
use support::{assert_default_cli_proof_rule_roundtrip, commit, default_cli_proof_findings, repo, run_proof_study, write};
use tempfile::TempDir;

const UNGUARDED_SET_TS: &str = r#"
export function set(root: any, segments: readonly string[], value: unknown): void {
  let current = root
  for (let i = 0; i < segments.length - 1; i++) current = current[segments[i]!]
  current[segments[segments.length - 1]!] = value
}
"#;

const PROTO_ONLY_SET_TS: &str = r#"
export function set(root: any, segments: readonly string[], value: unknown): void {
  let current = root
  for (let i = 0; i < segments.length - 1; i++) {
    const seg = segments[i]!
    if (seg === '__proto__') throw new Error('blocked __proto__')
    current = current[seg]
  }
  const last = segments[segments.length - 1]!
  if (last === '__proto__') throw new Error('blocked __proto__')
  current[last] = value
}
"#;

const HARDENED_SET_TS: &str = r#"
const FORBIDDEN_KEYS = new Set(['__proto__', 'constructor', 'prototype'])

export function set(root: any, segments: readonly string[], value: unknown): void {
  if (segments.length === 0) return
  let current = root
  for (let i = 0; i < segments.length - 1; i++) {
    const seg = segments[i]!
    if (FORBIDDEN_KEYS.has(seg)) throw new Error('forbidden key')
    if (current == null || typeof current !== 'object' || !Object.hasOwn(current, seg)) {
      throw new Error('missing own hop')
    }
    current = current[seg]
  }
  const last = segments[segments.length - 1]!
  if (FORBIDDEN_KEYS.has(last)) throw new Error('forbidden key')
  if (current == null || typeof current !== 'object' || !Object.hasOwn(current, last)) {
    throw new Error('missing own leaf')
  }
  current[last] = value
}
"#;

const VULNERABLE_REGISTRY_TS: &str = r#"
import { set } from '../../../../utils/set.js'

type Reviver = (path: string[], value: string, parser: (raw: string) => unknown) => { replacement: unknown; resolved: true } | undefined
interface ReviverType {
  prefix: string
  revive: (metadata: never, ctx: unknown) => unknown
}
interface DeferredRevival {
  type: ReviverType
  metadata: unknown
  path: string[]
}

declare const serverRequestTypes: ReviverType[]
declare function assertProtocol(cond: boolean, msg?: string): asserts cond
declare function assert(cond: boolean, msg?: string): asserts cond
declare function isObject(v: unknown): v is Record<string, unknown>

export function createRequestReviver(extensionTypes: ReviverType[]) {
  const deferreds: DeferredRevival[] = []
  const allTypes = [...serverRequestTypes, ...extensionTypes]
  const reviver: Reviver = (path, value, parser) => {
    for (const type of allTypes) {
      if (!value.startsWith(type.prefix)) continue
      assertProtocol(path[0] === 'args', 'expected args root')
      const metadata = parser(value.slice(type.prefix.length))
      assertProtocol(isObject(metadata), 'expected object metadata')
      const entry: DeferredRevival = { type, metadata, path }
      deferreds.push(entry)
      return { replacement: entry, resolved: true }
    }
    return undefined
  }
  return { reviver, deferreds }
}

export function resolveDeferredRevivals(
  args: unknown[],
  deferreds: DeferredRevival[],
  getContext: (subPath: string[]) => unknown,
  handOut: (v: unknown) => unknown,
): void {
  for (const entry of deferreds) {
    assert(entry.path[0] === 'args', 'expected args root')
    const subPath = entry.path.slice(1)
    const revived = entry.type.revive(entry.metadata as never, getContext(subPath))
    set(args, subPath, handOut(revived))
  }
}
"#;

const FIX_A_JSON_PARSE_REGISTRY_TS: &str = r#"
import { set } from '../../../../utils/set.js'

type Reviver = (path: string[], value: string, parser: (raw: string) => unknown) => { replacement: unknown; resolved: true } | undefined
interface ReviverType {
  prefix: string
  revive: (metadata: never, ctx: unknown) => unknown
}
interface DeferredRevival {
  type: ReviverType
  metadata: unknown
  path: string[]
}

declare const serverRequestTypes: ReviverType[]
declare function assertProtocol(cond: boolean, msg?: string): asserts cond
declare function assert(cond: boolean, msg?: string): asserts cond
declare function isObject(v: unknown): v is Record<string, unknown>

export function createRequestReviver(extensionTypes: ReviverType[]) {
  const deferreds: DeferredRevival[] = []
  const allTypes = [...serverRequestTypes, ...extensionTypes]
  const reviver: Reviver = (path, value, _parser) => {
    for (const type of allTypes) {
      if (!value.startsWith(type.prefix)) continue
      assertProtocol(path[0] === 'args', 'expected args root')
      const metadata = JSON.parse(value.slice(type.prefix.length))
      assertProtocol(isObject(metadata), 'expected object metadata')
      const entry: DeferredRevival = { type, metadata, path }
      deferreds.push(entry)
      return { replacement: entry, resolved: true }
    }
    return undefined
  }
  return { reviver, deferreds }
}

export function resolveDeferredRevivals(
  args: unknown[],
  deferreds: DeferredRevival[],
  getContext: (subPath: string[]) => unknown,
  handOut: (v: unknown) => unknown,
): void {
  for (const entry of deferreds) {
    assert(entry.path[0] === 'args', 'expected args root')
    const subPath = entry.path.slice(1)
    const revived = entry.type.revive(entry.metadata as never, getContext(subPath))
    set(args, subPath, handOut(revived))
  }
}
"#;

const FIX_A_DEPTH_GUARD_REGISTRY_TS: &str = r#"
import { set } from '../../../../utils/set.js'

type Reviver = (path: string[], value: string, parser: (raw: string) => unknown) => { replacement: unknown; resolved: true } | undefined
interface ReviverType {
  prefix: string
  revive: (metadata: never, ctx: unknown) => unknown
}
interface DeferredRevival {
  type: ReviverType
  metadata: unknown
  path: string[]
}

declare const serverRequestTypes: ReviverType[]
declare function assertProtocol(cond: boolean, msg?: string): asserts cond
declare function assert(cond: boolean, msg?: string): asserts cond
declare function isObject(v: unknown): v is Record<string, unknown>

export function createRequestReviver(extensionTypes: ReviverType[]) {
  const deferreds: DeferredRevival[] = []
  const allTypes = [...serverRequestTypes, ...extensionTypes]
  let parseDepth = 0
  const reviver: Reviver = (path, value, parser) => {
    if (parseDepth > 0) return undefined
    for (const type of allTypes) {
      if (!value.startsWith(type.prefix)) continue
      assertProtocol(path[0] === 'args', 'expected args root')
      parseDepth++
      let metadata: unknown
      try {
        metadata = parser(value.slice(type.prefix.length))
      } finally {
        parseDepth--
      }
      assertProtocol(isObject(metadata), 'expected object metadata')
      const entry: DeferredRevival = { type, metadata, path }
      deferreds.push(entry)
      return { replacement: entry, resolved: true }
    }
    return undefined
  }
  return { reviver, deferreds }
}

export function resolveDeferredRevivals(
  args: unknown[],
  deferreds: DeferredRevival[],
  getContext: (subPath: string[]) => unknown,
  handOut: (v: unknown) => unknown,
): void {
  for (const entry of deferreds) {
    assert(entry.path[0] === 'args', 'expected args root')
    const subPath = entry.path.slice(1)
    const revived = entry.type.revive(entry.metadata as never, getContext(subPath))
    set(args, subPath, handOut(revived))
  }
}
"#;

const FIX_B_PLACEHOLDER_IDENTITY_REGISTRY_TS: &str = r#"
import { set } from '../../../../utils/set.js'

type Reviver = (path: string[], value: string, parser: (raw: string) => unknown) => { replacement: unknown; resolved: true } | undefined
interface ReviverType {
  prefix: string
  revive: (metadata: never, ctx: unknown) => unknown
}
interface DeferredRevival {
  type: ReviverType
  metadata: unknown
  path: string[]
}

declare const serverRequestTypes: ReviverType[]
declare function assertProtocol(cond: boolean, msg?: string): asserts cond
declare function assert(cond: boolean, msg?: string): asserts cond
declare function isObject(v: unknown): v is Record<string, unknown>

export function createRequestReviver(extensionTypes: ReviverType[]) {
  const deferreds: DeferredRevival[] = []
  const allTypes = [...serverRequestTypes, ...extensionTypes]
  const reviver: Reviver = (path, value, parser) => {
    for (const type of allTypes) {
      if (!value.startsWith(type.prefix)) continue
      assertProtocol(path[0] === 'args', 'expected args root')
      const metadata = parser(value.slice(type.prefix.length))
      assertProtocol(isObject(metadata), 'expected object metadata')
      const entry: DeferredRevival = { type, metadata, path }
      deferreds.push(entry)
      return { replacement: entry, resolved: true }
    }
    return undefined
  }
  return { reviver, deferreds }
}

export function resolveDeferredRevivals(
  args: unknown[],
  deferreds: DeferredRevival[],
  getContext: (subPath: string[]) => unknown,
  handOut: (v: unknown) => unknown,
): void {
  for (const entry of deferreds) {
    assert(entry.path[0] === 'args', 'expected args root')
    const subPath = entry.path.slice(1)
    let slot: any = args
    for (const seg of subPath) {
      if (slot == null || typeof slot !== 'object' || !Object.hasOwn(slot, seg)) {
        throw new Error('missing own placeholder hop')
      }
      slot = slot[seg]
    }
    if (slot !== entry) throw new Error('placeholder identity mismatch')
    const revived = entry.type.revive(entry.metadata as never, getContext(subPath))
    set(args, subPath, handOut(revived))
  }
}
"#;

const FIX_D_DEFENSE_IN_DEPTH_REGISTRY_TS: &str = r#"
import { set } from '../../../../utils/set.js'

type Reviver = (path: string[], value: string, parser: (raw: string) => unknown) => { replacement: unknown; resolved: true } | undefined
interface ReviverType {
  prefix: string
  revive: (metadata: never, ctx: unknown) => unknown
}
interface DeferredRevival {
  type: ReviverType
  metadata: unknown
  path: string[]
}

declare const serverRequestTypes: ReviverType[]
declare function assertProtocol(cond: boolean, msg?: string): asserts cond
declare function assert(cond: boolean, msg?: string): asserts cond
declare function isObject(v: unknown): v is Record<string, unknown>

export function createRequestReviver(extensionTypes: ReviverType[]) {
  const deferreds: DeferredRevival[] = []
  const allTypes = [...serverRequestTypes, ...extensionTypes]
  const reviver: Reviver = (path, value, _parser) => {
    for (const type of allTypes) {
      if (!value.startsWith(type.prefix)) continue
      assertProtocol(path[0] === 'args', 'expected args root')
      const metadata = JSON.parse(value.slice(type.prefix.length))
      assertProtocol(isObject(metadata), 'expected object metadata')
      const entry: DeferredRevival = { type, metadata, path }
      deferreds.push(entry)
      return { replacement: entry, resolved: true }
    }
    return undefined
  }
  return { reviver, deferreds }
}

export function resolveDeferredRevivals(
  args: unknown[],
  deferreds: DeferredRevival[],
  getContext: (subPath: string[]) => unknown,
  handOut: (v: unknown) => unknown,
): void {
  for (const entry of deferreds) {
    assert(entry.path[0] === 'args', 'expected args root')
    const subPath = entry.path.slice(1)
    let slot: any = args
    for (const seg of subPath) {
      if (slot == null || typeof slot !== 'object' || !Object.hasOwn(slot, seg)) {
        throw new Error('missing own placeholder hop')
      }
      slot = slot[seg]
    }
    if (slot !== entry) throw new Error('placeholder identity mismatch')
    const revived = entry.type.revive(entry.metadata as never, getContext(subPath))
    set(args, subPath, handOut(revived))
  }
}
"#;

fn setup_files(files: &[(&str, &str)]) -> TempDir {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"reviver-pollution-fixture","private":true,"type":"module"}"#);
    for (rel, content) in files {
        write(td.path(), rel, content);
    }
    td
}

fn single_case(doc: &Value) -> &Value {
    let cases = doc["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1, "expected exactly 1 case, got: {doc}");
    &cases[0]
}

#[test]
fn cross_file_vulnerable_reviver_proves_witness_and_emits_default_cli_p1_finding() {
    let td = setup_files(&[("src/utils/set.ts", UNGUARDED_SET_TS), ("src/wire/values/server/request/registry.ts", VULNERABLE_REGISTRY_TS)]);

    let doc = run_proof_study(td.path(), "reviver-pollution", None);
    let case = single_case(&doc);
    assert_eq!(case["status"], "witness");
    assert_eq!(case["interactive"]["total_cases"], 1550);
    assert_eq!(case["interactive"]["non_reentrant_checked"], 775);
    assert_eq!(case["interactive"]["non_reentrant_failures"], 0);
    assert_eq!(case["interactive"]["failing_cases"], 105);
    assert_eq!(case["interactive"]["object_proto_failures"], 65);
    assert_eq!(case["interactive"]["string_proto_failures"], 10);
    assert_eq!(case["interactive"]["array_proto_failures"], 30);
    assert_eq!(case["interactive"]["constructor_proto_failures"], 70);
    assert_eq!(case["interactive"]["witness"]["target_proto"], "Object.prototype");
    assert_eq!(case["interactive"]["witness"]["entry_path"], serde_json::json!(["args", "0", "__proto__", "p"]));
    assert_eq!(case["interactive"]["string_proto_witness"]["target_proto"], "String.prototype");
    assert_eq!(case["interactive"]["constructor_proto_witness"]["via_constructor"], true);

    // Default CLI (zero extra flags) emits `reentrant-reviver-path-pollution` as P1 across all formats + 1 vs 4 threads.
    let (exit, findings) = default_cli_proof_findings(td.path(), "reentrant-reviver-path-pollution", None);
    assert_eq!(exit, 1, "P1 proof rule must fail default scan");
    assert_eq!(findings.len(), 1, "expected 1 reentrant-reviver-path-pollution finding: {findings:?}");
    assert_eq!(findings[0]["priority"], "P1");
    assert_eq!(findings[0]["path"], "src/wire/values/server/request/registry.ts");

    assert_default_cli_proof_rule_roundtrip(td.path(), "reentrant-reviver-path-pollution", None);
}

#[test]
fn renamed_files_and_identifiers_produce_identical_counts_and_p1_finding() {
    let renamed_writer = r#"
export const writeNested = (container: any, keys: readonly string[], replacement: unknown): void => {
  let cursor = container
  for (let idx = 0; idx < keys.length - 1; idx++) {
    cursor = cursor[keys[idx]!]
  }
  cursor[keys[keys.length - 1]!] = replacement
}
"#;
    let renamed_codec = r#"
import { writeNested } from '../helpers/deepWriter.js'

interface CodecSpec {
  marker: string
  hydrate: (rawMeta: unknown) => unknown
}
interface PendingPatch {
  codec: CodecSpec
  meta: unknown
  route: string[]
}

declare const builtinCodecs: CodecSpec[]
declare function ensure(ok: boolean): asserts ok

export function buildEnvelopeDecoder(extra: CodecSpec[]) {
  const queue: PendingPatch[] = []
  const specs = [...builtinCodecs, ...extra]
  const hook = (route: string[], raw: string, decodeNested: (s: string) => unknown) => {
    for (const codec of specs) {
      if (!raw.startsWith(codec.marker)) continue
      ensure(route[0] === 'payload')
      const meta = decodeNested(raw.slice(codec.marker.length))
      const item: PendingPatch = { codec, meta, route }
      queue.push(item)
      return { replacement: item, resolved: true }
    }
    return undefined
  }
  return { hook, queue }
}

export function applyPendingPatches(payload: unknown[], queue: PendingPatch[]): void {
  for (const item of queue) {
    ensure(item.route[0] === 'payload')
    const nestedKeys = item.route.slice(1)
    const hydrated = item.codec.hydrate(item.meta)
    writeNested(payload, nestedKeys, hydrated)
  }
}
"#;

    let td_orig =
        setup_files(&[("src/utils/set.ts", UNGUARDED_SET_TS), ("src/wire/values/server/request/registry.ts", VULNERABLE_REGISTRY_TS)]);
    let td_renamed = setup_files(&[("lib/helpers/deepWriter.ts", renamed_writer), ("lib/rpc/envelopeCodec.ts", renamed_codec)]);

    let orig_case = single_case(&run_proof_study(td_orig.path(), "reviver-pollution", None)).clone();
    let renamed_case = single_case(&run_proof_study(td_renamed.path(), "reviver-pollution", None)).clone();

    assert_eq!(renamed_case["status"], "witness");
    assert_eq!(renamed_case["interactive"]["total_cases"], orig_case["interactive"]["total_cases"]);
    assert_eq!(renamed_case["interactive"]["failing_cases"], orig_case["interactive"]["failing_cases"]);
    assert_eq!(renamed_case["interactive"]["object_proto_failures"], orig_case["interactive"]["object_proto_failures"]);
    assert_eq!(renamed_case["interactive"]["string_proto_failures"], orig_case["interactive"]["string_proto_failures"]);
    assert_eq!(renamed_case["interactive"]["constructor_proto_failures"], orig_case["interactive"]["constructor_proto_failures"]);
    assert_eq!(renamed_case["interactive"]["witness"]["entry_path"], serde_json::json!(["payload", "0", "__proto__", "p"]));

    let (exit, findings) = default_cli_proof_findings(td_renamed.path(), "reentrant-reviver-path-pollution", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1);
    assert_eq!(findings[0]["priority"], "P1");
    assert_eq!(findings[0]["path"], "lib/rpc/envelopeCodec.ts");
}

#[test]
fn incomplete_proto_only_guard_still_proves_constructor_prototype_bypass() {
    let td =
        setup_files(&[("src/utils/set.ts", PROTO_ONLY_SET_TS), ("src/wire/values/server/request/registry.ts", VULNERABLE_REGISTRY_TS)]);

    let doc = run_proof_study(td.path(), "reviver-pollution", None);
    let case = single_case(&doc);
    assert_eq!(case["status"], "witness");
    assert_eq!(case["interactive"]["setter"]["blocks_proto"], true);
    assert_eq!(case["interactive"]["setter"]["blocks_constructor"], false);
    assert_eq!(case["interactive"]["setter"]["blocks_prototype"], false);
    assert_eq!(case["interactive"]["setter"]["checks_own_hop"], false);

    assert_eq!(case["interactive"]["failing_cases"], 16);
    assert_eq!(case["interactive"]["constructor_proto_failures"], 16);
    assert_eq!(case["interactive"]["object_proto_failures"], 4);
    assert_eq!(case["interactive"]["string_proto_failures"], 4);
    assert_eq!(case["interactive"]["array_proto_failures"], 8);
    assert_eq!(case["interactive"]["witness"]["entry_path"], serde_json::json!(["args", "0", "constructor", "prototype", "p"]));

    let (exit, findings) = default_cli_proof_findings(td.path(), "reentrant-reviver-path-pollution", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1);
    assert_eq!(findings[0]["priority"], "P1");
}

#[test]
fn hardened_controls_and_diff_contrast_emit_zero_findings() {
    // Fix A1: isolated nested metadata parse via plain `JSON.parse`.
    let td_a1 = setup_files(&[
        ("src/utils/set.ts", UNGUARDED_SET_TS),
        ("src/wire/values/server/request/registry.ts", FIX_A_JSON_PARSE_REGISTRY_TS),
    ]);
    let case_a1 = single_case(&run_proof_study(td_a1.path(), "reviver-pollution", None)).clone();
    assert_eq!(case_a1["status"], "exhaustive_within_scope");
    assert_eq!(case_a1["interactive"]["failing_cases"], 0);
    let (_, f_a1) = default_cli_proof_findings(td_a1.path(), "reentrant-reviver-path-pollution", None);
    assert!(f_a1.is_empty(), "Fix A (JSON.parse) must emit 0 findings: {f_a1:?}");

    // Fix A2: isolated nested metadata parse via reentrancy depth guard.
    let td_a2 = setup_files(&[
        ("src/utils/set.ts", UNGUARDED_SET_TS),
        ("src/wire/values/server/request/registry.ts", FIX_A_DEPTH_GUARD_REGISTRY_TS),
    ]);
    let case_a2 = single_case(&run_proof_study(td_a2.path(), "reviver-pollution", None)).clone();
    assert_eq!(case_a2["status"], "exhaustive_within_scope");
    assert_eq!(case_a2["interactive"]["failing_cases"], 0);
    let (_, f_a2) = default_cli_proof_findings(td_a2.path(), "reentrant-reviver-path-pollution", None);
    assert!(f_a2.is_empty(), "Fix A (depth guard) must emit 0 findings: {f_a2:?}");

    // Fix B: placeholder identity verification (`slot === entry` via own-property walk).
    let td_b = setup_files(&[
        ("src/utils/set.ts", UNGUARDED_SET_TS),
        ("src/wire/values/server/request/registry.ts", FIX_B_PLACEHOLDER_IDENTITY_REGISTRY_TS),
    ]);
    let case_b = single_case(&run_proof_study(td_b.path(), "reviver-pollution", None)).clone();
    assert_eq!(case_b["status"], "exhaustive_within_scope");
    assert_eq!(case_b["interactive"]["failing_cases"], 0);
    assert_eq!(case_b["interactive"]["checks_placeholder_identity"], true);
    let (_, f_b) = default_cli_proof_findings(td_b.path(), "reentrant-reviver-path-pollution", None);
    assert!(f_b.is_empty(), "Fix B (placeholder identity) must emit 0 findings: {f_b:?}");

    // Fix C: hardened setter rejecting __proto__/constructor/prototype + Object.hasOwn + non-null object.
    let td_c =
        setup_files(&[("src/utils/set.ts", HARDENED_SET_TS), ("src/wire/values/server/request/registry.ts", VULNERABLE_REGISTRY_TS)]);
    let case_c = single_case(&run_proof_study(td_c.path(), "reviver-pollution", None)).clone();
    assert_eq!(case_c["status"], "exhaustive_within_scope");
    assert_eq!(case_c["interactive"]["failing_cases"], 0);
    let (_, f_c) = default_cli_proof_findings(td_c.path(), "reentrant-reviver-path-pollution", None);
    assert!(f_c.is_empty(), "Fix C (hardened setter) must emit 0 findings: {f_c:?}");

    // Fix D: defense-in-depth (A + B + C combined).
    let td_d = setup_files(&[
        ("src/utils/set.ts", HARDENED_SET_TS),
        ("src/wire/values/server/request/registry.ts", FIX_D_DEFENSE_IN_DEPTH_REGISTRY_TS),
    ]);
    let case_d = single_case(&run_proof_study(td_d.path(), "reviver-pollution", None)).clone();
    assert_eq!(case_d["status"], "exhaustive_within_scope");
    assert_eq!(case_d["interactive"]["failing_cases"], 0);
    let (_, f_d) = default_cli_proof_findings(td_d.path(), "reentrant-reviver-path-pollution", None);
    assert!(f_d.is_empty(), "Fix D (defense in depth) must emit 0 findings: {f_d:?}");

    // `--diff` contrast: vulnerable base -> hardened head.
    let td_diff = repo(&[
        ("package.json", r#"{"name":"reviver-diff","private":true,"type":"module"}"#),
        ("src/utils/set.ts", UNGUARDED_SET_TS),
        ("src/wire/values/server/request/registry.ts", VULNERABLE_REGISTRY_TS),
    ]);
    write(td_diff.path(), "src/utils/set.ts", HARDENED_SET_TS);
    write(td_diff.path(), "src/wire/values/server/request/registry.ts", FIX_D_DEFENSE_IN_DEPTH_REGISTRY_TS);
    commit(td_diff.path(), "fix: isolate nested reviver parse and harden path setter");

    let diff_case = single_case(&run_proof_study(td_diff.path(), "reviver-pollution", Some("main..HEAD"))).clone();
    assert_eq!(diff_case["status"], "exhaustive_within_scope");
    assert!(diff_case["interactive"]["diff_contrast"]["base_failing_cases"].as_u64().unwrap() > 0);
    assert_eq!(diff_case["interactive"]["diff_contrast"]["head_failing_cases"], 0);
}

#[test]
fn abstention_controls_return_unknown_and_emit_zero_cli_findings() {
    // 1. Inline reviver with no deferred queue.
    let inline_reviver = r#"
export function createInlineReviver() {
  return (path: string[], value: string, parser: (raw: string) => unknown) => {
    if (!value.startsWith('!date:')) return undefined
    const parsed = parser(value.slice(6))
    return { replacement: new Date(String(parsed)), resolved: true, path }
  }
}
"#;
    let td_inline = setup_files(&[("src/inline.ts", inline_reviver)]);
    let case_inline = single_case(&run_proof_study(td_inline.path(), "reviver-pollution", None)).clone();
    assert_eq!(case_inline["status"], "unknown");
    let (_, f_inline) = default_cli_proof_findings(td_inline.path(), "reentrant-reviver-path-pollution", None);
    assert!(f_inline.is_empty(), "inline reviver must emit 0 CLI findings: {f_inline:?}");

    // 2. External / opaque setter not in workspace.
    let external_setter = VULNERABLE_REGISTRY_TS.replace("../../../../utils/set.js", "@external/opaque-path-setter");
    let td_ext = setup_files(&[("src/wire/values/server/request/registry.ts", &external_setter)]);
    let case_ext = single_case(&run_proof_study(td_ext.path(), "reviver-pollution", None)).clone();
    assert_eq!(case_ext["status"], "unknown");
    let (_, f_ext) = default_cli_proof_findings(td_ext.path(), "reentrant-reviver-path-pollution", None);
    assert!(f_ext.is_empty(), "external setter must emit 0 CLI findings: {f_ext:?}");

    // 3. Single-segment flat property assignment.
    let flat_setter = r#"
export function set(root: any, segments: readonly string[], value: unknown): void {
  const key = segments[0]!
  root[key] = value
}
"#;
    let td_flat = setup_files(&[("src/utils/set.ts", flat_setter), ("src/wire/values/server/request/registry.ts", VULNERABLE_REGISTRY_TS)]);
    let case_flat = single_case(&run_proof_study(td_flat.path(), "reviver-pollution", None)).clone();
    assert_eq!(case_flat["status"], "unknown");
    let (_, f_flat) = default_cli_proof_findings(td_flat.path(), "reentrant-reviver-path-pollution", None);
    assert!(f_flat.is_empty(), "flat assignment must emit 0 CLI findings: {f_flat:?}");

    // 4. `Object.create(null)` target.
    let null_proto_caller = format!(
        "{VULNERABLE_REGISTRY_TS}\n\
export function decodeIntoNullProto(deferreds: DeferredRevival[]) {{\n\
  const target = Object.create(null)\n\
  resolveDeferredRevivals(target, deferreds, () => ({{}}), (v) => v)\n\
  return target\n\
}}\n"
    );
    let td_null =
        setup_files(&[("src/utils/set.ts", UNGUARDED_SET_TS), ("src/wire/values/server/request/registry.ts", &null_proto_caller)]);
    let case_null = single_case(&run_proof_study(td_null.path(), "reviver-pollution", None)).clone();
    assert_eq!(case_null["status"], "unknown");
    let (_, f_null) = default_cli_proof_findings(td_null.path(), "reentrant-reviver-path-pollution", None);
    assert!(f_null.is_empty(), "Object.create(null) target must emit 0 CLI findings: {f_null:?}");
}
