//! End-to-end integration tests for `backing-buffer-retention` (Hidden Backing-Buffer Retention Prover).

mod support;

use serde_json::Value;
use support::{assert_default_cli_proof_rule_roundtrip, commit, default_cli_proof_findings, repo, run_proof_study, write};
use tempfile::TempDir;

const TELEFUNC_BUGGY_DEMUXER: &str = r#"
interface StreamEntry {
  pending: Uint8Array[]
  waiter?: (chunk: Uint8Array) => void
}

export class FrameDemuxer {
  private streams = new Map<number, StreamEntry>()

  dispatch(index: number, frame: Uint8Array) {
    const payload = frame.subarray(5)
    let stream = this.streams.get(index)
    if (!stream) {
      stream = { pending: [] }
      this.streams.set(index, stream)
    }
    if (stream.waiter) {
      stream.waiter(payload)
    } else {
      stream.pending.push(payload)
    }
  }
}
"#;

const TELEFUNC_FIXED_NEW_UINT8: &str = r#"
interface StreamEntry {
  pending: Uint8Array[]
  waiter?: (chunk: Uint8Array) => void
}

export class FrameDemuxer {
  private streams = new Map<number, StreamEntry>()

  dispatch(index: number, frame: Uint8Array) {
    const payload = frame.subarray(5)
    let stream = this.streams.get(index)
    if (!stream) {
      stream = { pending: [] }
      this.streams.set(index, stream)
    }
    if (stream.waiter) {
      stream.waiter(payload)
    } else {
      stream.pending.push(new Uint8Array(payload))
    }
  }
}
"#;

const TELEFUNC_FIXED_SLICE_UINT8: &str = r#"
interface StreamEntry {
  pending: Uint8Array[]
}

export class FrameDemuxer {
  private streams = new Map<number, StreamEntry>()

  dispatch(index: number, frame: Uint8Array) {
    const payload = frame.subarray(5)
    let stream = this.streams.get(index)
    if (!stream) {
      stream = { pending: [] }
      this.streams.set(index, stream)
    }
    stream.pending.push(payload.slice())
  }
}
"#;

const TELEFUNC_FIXED_OWN_HELPER: &str = r#"
function ownIndexedPayload(payload: Uint8Array): Uint8Array {
  if (payload.byteOffset === 0 && payload.byteLength === payload.buffer.byteLength) {
    return payload
  }
  return new Uint8Array(payload)
}

interface StreamEntry {
  pending: Uint8Array[]
}

export class FrameDemuxer {
  private streams = new Map<number, StreamEntry>()

  dispatch(index: number, frame: Uint8Array) {
    const payload = frame.subarray(5)
    let stream = this.streams.get(index)
    if (!stream) {
      stream = { pending: [] }
      this.streams.set(index, stream)
    }
    stream.pending.push(ownIndexedPayload(payload))
  }
}
"#;

const NODE_BUFFER_SLICE_VIEW: &str = r#"
export class NodeBufferDemuxer {
  private queues = new Map<number, Buffer[]>()

  dispatch(index: number, frame: Buffer) {
    const payload = frame.slice(5)
    let q = this.queues.get(index)
    if (!q) {
      q = []
      this.queues.set(index, q)
    }
    q.push(payload)
  }
}
"#;

const ARRAY_BUFFER_CTOR_VIEW: &str = r#"
export class ArrayBufferDemuxer {
  private queues = new Map<number, Uint8Array[]>()

  dispatch(index: number, frame: Uint8Array) {
    const payload = new Uint8Array(frame.buffer, frame.byteOffset + 5, frame.byteLength - 5)
    let q = this.queues.get(index)
    if (!q) {
      q = []
      this.queues.set(index, q)
    }
    q.push(payload)
  }
}
"#;

const MAP_SET_VIEW: &str = r#"
export class FrameCache {
  private latest = new Map<number, Uint8Array>()

  store(id: number, chunk: Uint8Array) {
    const view = chunk.subarray(5, 6)
    this.latest.set(id, view)
  }
}
"#;

const SINGLE_QUEUE_VIEW: &str = r#"
export class SingleStreamQueue {
  private pending: Uint8Array[] = []

  enqueue(chunk: Uint8Array) {
    const payload = chunk.subarray(5)
    this.pending.push(payload)
  }
}
"#;

const NEGATIVE_CONTROLS: &str = r#"
export class SafeUint8Slice {
  private pending: Uint8Array[] = []
  enqueue(frame: Uint8Array) {
    this.pending.push(frame.slice(5))
  }
}

export class SafeBufferFrom {
  private pending: Buffer[] = []
  enqueue(frame: Uint8Array) {
    const view = frame.subarray(5)
    this.pending.push(Buffer.from(view))
  }
}

export class SafeAllocAndCopy {
  private pending: Buffer[] = []
  enqueue(frame: Buffer) {
    const view = frame.subarray(5)
    const owned = Buffer.allocUnsafe(view.length)
    view.copy(owned)
    this.pending.push(owned)
  }
}

export function nonEscapingLocalSubarray(chunk: Uint8Array): number {
  const header = chunk.subarray(0, 5)
  const payload = chunk.subarray(5)
  return header[0] + payload.byteLength
}

export function nonEscapingLocalArray(chunk: Uint8Array): number {
  const parts: Uint8Array[] = []
  parts.push(chunk.subarray(0, 4))
  parts.push(chunk.subarray(4, 8))
  return parts.reduce((acc, p) => acc + p.byteLength, 0)
}

export class NonBinaryArraySlice {
  private history: string[][] = []
  record(items: string[]) {
    this.history.push(items.slice(1))
  }
}
"#;

const CROSS_FILE_ENVELOPE: &str = r#"
export function decodeEnvelope(frame: Uint8Array) {
  return {
    index: frame[0],
    payload: frame.subarray(5),
  }
}
"#;

const CROSS_FILE_DEMUXER: &str = r#"
import { decodeEnvelope } from './envelope'

export class WireDemuxer {
  private queues = new Map<number, Uint8Array[]>()

  onFrame(frame: Uint8Array) {
    const { index, payload } = decodeEnvelope(frame)
    let q = this.queues.get(index)
    if (!q) {
      q = []
      this.queues.set(index, q)
    }
    q.push(payload)
  }
}
"#;

fn metric<'a>(case: &'a Value, name: &str) -> &'a str {
    case["summary_metrics"]
        .as_array()
        .unwrap()
        .iter()
        .find(|pair| pair[0] == name)
        .unwrap_or_else(|| panic!("missing metric {name} in {case}"))[1]
        .as_str()
        .unwrap()
}

#[test]
fn telefunc_demuxer_proves_256b_pins_8mib_and_copy_one_is_dominated() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"telefunc-demux","private":true,"type":"module"}"#);
    write(td.path(), "src/parse.ts", TELEFUNC_BUGGY_DEMUXER);

    let report = run_proof_study(td.path(), "buffers", None);
    assert_eq!(report["study"], "buffers");
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected 1 case: {report}");

    let c = &cases[0];
    assert_eq!(c["study"], "buffers");
    assert_eq!(c["status"], "witness");
    assert_eq!(metric(c, "Queued payload"), "256 B");
    assert_eq!(metric(c, "Distinct backing stores"), "128");
    assert_eq!(metric(c, "Reachable backing bytes"), "8,388,608 B (32,768x)");
    assert_eq!(metric(c, "Copy queue 0 only"), "8,388,736 B (+128 B, dominated)");
    assert_eq!(metric(c, "Copy both at enqueue"), "256 B (-8,388,352 B)");
    assert_eq!(metric(c, "Cancel before reading"), "0 B today vs 256 B copied early");

    let interactive = &c["interactive"];
    assert_eq!(interactive["kind"], "buffers");
    assert_eq!(interactive["topology"], "multi_queue_demux");
    assert_eq!(interactive["chunks"], 128);
    assert_eq!(interactive["chunk_capacity_bytes"], 65536);
    assert_eq!(interactive["payload_bytes"], 256);
    assert_eq!(interactive["separate_frames_bytes"], 1536);

    let schedules = interactive["schedules"].as_array().unwrap();
    assert_eq!(schedules.len(), 4);
    assert_eq!(schedules[0]["id"], "current");
    assert_eq!(schedules[0]["reachable_bytes"], 8_388_608);
    assert_eq!(schedules[0]["backing_stores"], 128);
    assert_eq!(schedules[1]["id"], "copy-queue-0");
    assert_eq!(schedules[1]["reachable_bytes"], 8_388_736);
    assert_eq!(schedules[1]["delta_bytes"], 128);
    assert_eq!(schedules[1]["dominated"], true);
    assert_eq!(schedules[2]["id"], "copy-both");
    assert_eq!(schedules[2]["reachable_bytes"], 256);
    assert_eq!(schedules[2]["delta_bytes"], -8_388_352);
    assert_eq!(schedules[2]["original_chunks_pinned"], 0);
    assert_eq!(schedules[3]["id"], "cancel");
    assert_eq!(schedules[3]["reachable_bytes"], 0);
    assert_eq!(schedules[3]["copied_bytes"], 256);
    assert_default_cli_proof_rule_roundtrip(td.path(), "backing-buffer-retention", None);
}

#[test]
fn fixed_patterns_prove_exhaustive_within_scope_with_256b_reachable() {
    for (name, src) in
        [("new-uint8", TELEFUNC_FIXED_NEW_UINT8), ("uint8-slice", TELEFUNC_FIXED_SLICE_UINT8), ("own-helper", TELEFUNC_FIXED_OWN_HELPER)]
    {
        let td = TempDir::new().unwrap();
        write(td.path(), "package.json", r#"{"name":"telefunc-fixed","private":true,"type":"module"}"#);
        write(td.path(), "src/parse.ts", src);

        let report = run_proof_study(td.path(), "buffers", None);
        let cases = report["cases"].as_array().unwrap();
        assert_eq!(cases.len(), 1, "{name} expected 1 case: {report}");

        let c = &cases[0];
        assert_eq!(c["status"], "exhaustive_within_scope", "{name}: {c}");
        assert_eq!(metric(c, "Queued payload"), "256 B", "{name}");
        assert_eq!(metric(c, "Original chunks pinned"), "0 / 128", "{name}");
        assert_eq!(metric(c, "Reachable backing bytes"), "256 B (1x)", "{name}");
        let (_, findings) = default_cli_proof_findings(td.path(), "backing-buffer-retention", None);
        assert!(findings.is_empty(), "{name}: expected 0 findings");
    }
}

#[test]
fn node_buffer_slice_and_arraybuffer_ctor_views_are_witnesses() {
    for (name, src) in [("node-buffer-slice", NODE_BUFFER_SLICE_VIEW), ("arraybuffer-ctor", ARRAY_BUFFER_CTOR_VIEW)] {
        let td = TempDir::new().unwrap();
        write(td.path(), "package.json", r#"{"name":"buffer-views","private":true,"type":"module"}"#);
        write(td.path(), "src/demux.ts", src);

        let report = run_proof_study(td.path(), "buffers", None);
        let cases = report["cases"].as_array().unwrap();
        assert_eq!(cases.len(), 1, "{name}: {report}");
        assert_eq!(cases[0]["status"], "witness", "{name}: {}", cases[0]);
        assert_eq!(metric(&cases[0], "Reachable backing bytes"), "8,388,608 B (32,768x)", "{name}");
        let (_, findings) = default_cli_proof_findings(td.path(), "backing-buffer-retention", None);
        assert_eq!(findings.len(), 1, "{name}: expected 1 finding");
    }
}

#[test]
fn map_set_view_produces_multi_queue_witness() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"map-set","private":true,"type":"module"}"#);
    write(td.path(), "src/cache.ts", MAP_SET_VIEW);

    let report = run_proof_study(td.path(), "buffers", None);
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "{report}");
    assert_eq!(cases[0]["status"], "witness");
    assert_eq!(cases[0]["interactive"]["topology"], "multi_queue_demux");
    assert_eq!(metric(&cases[0], "Reachable backing bytes"), "8,388,608 B (32,768x)");
    let (_, findings) = default_cli_proof_findings(td.path(), "backing-buffer-retention", None);
    assert_eq!(findings.len(), 1);
}

#[test]
fn single_queue_distinguishes_from_multi_queue_demux() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"single-queue","private":true,"type":"module"}"#);
    write(td.path(), "src/queue.ts", SINGLE_QUEUE_VIEW);

    let report = run_proof_study(td.path(), "buffers", None);
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "{report}");
    let c = &cases[0];
    assert_eq!(c["status"], "witness");
    assert_eq!(c["interactive"]["topology"], "single_queue");
    assert_eq!(metric(c, "Queued payload"), "128 B");
    assert_eq!(metric(c, "Reachable backing bytes"), "8,388,608 B (65,536x)");
    assert_eq!(metric(c, "Copy at enqueue"), "128 B (-8,388,480 B)");
    let (_, findings) = default_cli_proof_findings(td.path(), "backing-buffer-retention", None);
    assert_eq!(findings.len(), 1);
}

#[test]
fn cross_file_helper_view_propagates_to_demux_enqueue() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"cross-file","private":true,"type":"module"}"#);
    write(td.path(), "src/envelope.ts", CROSS_FILE_ENVELOPE);
    write(td.path(), "src/demux.ts", CROSS_FILE_DEMUXER);

    let report = run_proof_study(td.path(), "buffers", None);
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "{report}");
    assert_eq!(cases[0]["status"], "witness");
    assert_eq!(metric(&cases[0], "Reachable backing bytes"), "8,388,608 B (32,768x)");
    let (_, findings) = default_cli_proof_findings(td.path(), "backing-buffer-retention", None);
    assert_eq!(findings.len(), 1);
}

#[test]
fn negative_controls_produce_zero_witnesses() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"neg-controls","private":true,"type":"module"}"#);
    write(td.path(), "src/controls.ts", NEGATIVE_CONTROLS);

    let report = run_proof_study(td.path(), "buffers", None);
    let cases = report["cases"].as_array().unwrap();

    let witnesses: Vec<&Value> = cases.iter().filter(|c| c["status"] == "witness").collect();
    assert!(witnesses.is_empty(), "expected 0 witnesses on negative controls, got: {witnesses:?}");
    // Local non-escaping subarray, local temp array, and string[] slice must not produce cases at all.
    assert!(
        !cases.iter().any(|c| {
            let t = c["title"].as_str().unwrap_or("");
            t.contains("nonEscaping") || t.contains("NonBinaryArraySlice")
        }),
        "non-escaping or non-binary code should not emit cases: {cases:?}"
    );
    let (_, findings) = default_cli_proof_findings(td.path(), "backing-buffer-retention", None);
    assert!(findings.is_empty());
}

#[test]
fn diff_contrasts_retention_fix_and_regression() {
    let td = repo(&[("src/parse.ts", TELEFUNC_BUGGY_DEMUXER)]);
    write(td.path(), "src/parse.ts", TELEFUNC_FIXED_NEW_UINT8);
    commit(td.path(), "copy payload before enqueue");

    let report = run_proof_study(td.path(), "buffers", Some("main..HEAD"));
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1);
    assert_eq!(cases[0]["status"], "exhaustive_within_scope");
    assert_eq!(metric(&cases[0], "Diff vs base"), "fixed: 8,388,608 B -> 256 B (-8,388,352 B)");
    let (_, fixed_findings) = default_cli_proof_findings(td.path(), "backing-buffer-retention", Some("main..HEAD"));
    assert!(fixed_findings.is_empty());

    // Reverse regression: copy -> zero-copy view
    let td_reg = repo(&[("src/parse.ts", TELEFUNC_FIXED_NEW_UINT8)]);
    write(td_reg.path(), "src/parse.ts", TELEFUNC_BUGGY_DEMUXER);
    commit(td_reg.path(), "regress to zero-copy enqueue");

    let report_reg = run_proof_study(td_reg.path(), "buffers", Some("main..HEAD"));
    let reg_cases = report_reg["cases"].as_array().unwrap();
    assert_eq!(reg_cases.len(), 1);
    assert_eq!(reg_cases[0]["status"], "witness");
    assert_eq!(metric(&reg_cases[0], "Diff vs base"), "regression: 256 B -> 8,388,608 B (+8,388,352 B)");
    let (_, reg_findings) = default_cli_proof_findings(td_reg.path(), "backing-buffer-retention", Some("main..HEAD"));
    assert_eq!(reg_findings.len(), 1);
}

#[test]
fn default_cli_formats_round_trip_cleanly() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"buffers-html","private":true,"type":"module"}"#);
    write(td.path(), "src/parse.ts", TELEFUNC_BUGGY_DEMUXER);

    assert_default_cli_proof_rule_roundtrip(td.path(), "backing-buffer-retention", None);
}

#[test]
fn multi_hop_reader_to_dispatch_proves_telefunc_demux_retention() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"buffers-multihop","private":true,"type":"module"}"#);
    write(
        td.path(),
        "src/envelope.ts",
        r#"
export function decodeIndexedFrame(frameBody: Uint8Array): { index: number; payload: Uint8Array } {
  return { index: frameBody[0]!, payload: frameBody.subarray(1) };
}
"#,
    );
    write(
        td.path(),
        "src/reader.ts",
        r#"
import { decodeIndexedFrame } from './envelope';
export abstract class BaseReader {
  abstract readExact(n: number): Promise<Uint8Array>;
  async readNextFrame(): Promise<{ index: number; payload: Uint8Array } | null> {
    const frameData = await this.readExact(16);
    return decodeIndexedFrame(frameData);
  }
}
"#,
    );
    write(
        td.path(),
        "src/demux.ts",
        r#"
import type { BaseReader } from './reader';
class Fifo<T> {
  private items: T[] = [];
  push(item: T): void { this.items.push(item); }
}
export class FrameDemuxer {
  private pendingFrames = new Map<number, Fifo<Uint8Array>>();
  constructor(private streamReader: BaseReader) {}
  async ensureReading(): Promise<void> {
    const frame = await this.streamReader.readNextFrame();
    if (frame === null) return;
    this.dispatch(frame.index, frame.payload);
  }
  private dispatch(index: number, payload: Uint8Array): void {
    let pending = this.pendingFrames.get(index);
    if (!pending) this.pendingFrames.set(index, (pending = new Fifo()));
    pending.push(payload);
  }
}
"#,
    );

    let report = run_proof_study(td.path(), "buffers", None);
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected 1 multi-hop witness: {report}");
    assert_eq!(cases[0]["status"], "witness");
    assert_eq!(metric(&cases[0], "Queued payload"), "256 B");
    assert_eq!(metric(&cases[0], "Reachable backing bytes"), "8,388,608 B (32,768x)");
    assert_eq!(metric(&cases[0], "Copy queue 0 only"), "8,388,736 B (+128 B, dominated)");
    assert_eq!(metric(&cases[0], "Copy both at enqueue"), "256 B (-8,388,352 B)");
    let (_, findings) = default_cli_proof_findings(td.path(), "backing-buffer-retention", None);
    assert_eq!(findings.len(), 1);
}
