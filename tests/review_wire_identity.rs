mod support;

use serde_json::Value;
use support::{json, write};
use tempfile::tempdir;

const PKG_JSON: (&str, &str) = ("package.json", r#"{ "name": "wire-app", "private": true, "type": "module" }"#);

const TSCONFIG: (&str, &str) = (
    "tsconfig.json",
    r#"{
  "compilerOptions": {
    "strict": true,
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

fn verified_patch_diffs(report: &Value) -> Vec<(String, String)> {
    let patches = report["plan"]["patches"].as_array().cloned().unwrap_or_default();
    let mut out = Vec::new();
    for mv in report["moves"].as_array().unwrap_or(&Vec::new()) {
        let Some(pid) = mv["patchId"].as_str() else { continue };
        for patch in &patches {
            if patch["id"].as_str() == Some(pid) {
                for f in patch["files"].as_array().unwrap_or(&Vec::new()) {
                    let path = f["path"].as_str().unwrap_or_default().to_string();
                    let mut diff = String::new();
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

#[test]
fn telefunc_2e77cc673_multi_file_16bit_collision_and_verified_guard_fix() {
    let shared_ws = r#"export class ProtocolViolationError extends Error {}

export interface ReconcileEntry {
  id: string
  ix: number
  lastSeq: number
}

export interface ReconcilePayload {
  open: ReconcileEntry[]
}

function writeHeader(frame: Uint8Array, tag: number, index: number, seq: number): void {
  frame[0] = tag
  frame[1] = index & 0xff
  frame[2] = (index >> 8) & 0xff
  frame[3] = seq & 0xff
  frame[4] = (seq >> 8) & 0xff
  frame[5] = (seq >> 16) & 0xff
  frame[6] = (seq >> 24) & 0xff
}

function encodeTextFrame(tag: number, index: number, text: string, seq: number): Uint8Array {
  const payload = new TextEncoder().encode(text)
  const frame = new Uint8Array(7 + payload.byteLength)
  writeHeader(frame, tag, index, seq)
  frame.set(payload, 7)
  return frame
}

export const encode = {
  text: (index: number, text: string, seq: number): Uint8Array => encodeTextFrame(1, index, text, seq),
}

export function validateReconcile(payload: ReconcilePayload): void {
  for (const entry of payload.open) {
    if (!Number.isInteger(entry.ix) || entry.ix < 0) throw new ProtocolViolationError()
    if (!Number.isInteger(entry.lastSeq) || entry.lastSeq < 0) throw new ProtocolViolationError()
  }
}
"#;

    let indexed_peer = r#"import { encode } from '../shared-ws'

export interface PeerSender {
  send(frame: Uint8Array): void
}

export class IndexedPeer {
  constructor(
    private sender: PeerSender,
    private index: number,
  ) {}

  sendText(data: string, seq: number): void {
    const frame = encode.text(this.index, data, seq)
    this.sender.send(frame)
  }
}
"#;

    let mux = r#"import { IndexedPeer, type PeerSender } from './IndexedPeer'
import type { ReconcileEntry } from '../shared-ws'

export class ServerMux {
  private peers = new Map<number, IndexedPeer>()

  attach(entry: ReconcileEntry, sender: PeerSender): IndexedPeer {
    return this.attachChannel(entry.ix, sender)
  }

  private attachChannel(ix: number, sender: PeerSender): IndexedPeer {
    const peer = new IndexedPeer(sender, ix)
    this.peers.set(ix, peer)
    return peer
  }
}
"#;

    let files =
        [PKG_JSON, TSCONFIG, ("src/shared-ws.ts", shared_ws), ("src/server/IndexedPeer.ts", indexed_peer), ("src/server/mux.ts", mux)];

    let (dir, report) = scan(&files, &["--only", "wire-identity-truncation-collision"]);
    let findings = rule_findings(&report, "wire-identity-truncation-collision");
    assert_eq!(findings.len(), 1, "expected 1 wire-identity finding, got {findings:?}");
    assert_eq!(findings[0]["path"].as_str(), Some("src/shared-ws.ts"));
    let msg = findings[0]["message"].as_str().unwrap();
    assert!(msg.contains("16-bit"), "expected 16-bit in message: {msg}");
    assert!(msg.contains("0 and 65536"), "expected colliding pair 0 and 65536 in message: {msg}");
    assert!(msg.contains("<= 65535"), "expected upper bound <= 65535 in message: {msg}");

    let diffs = verified_patch_diffs(&report);
    assert_eq!(diffs.len(), 1, "expected 1 verified guard move, report={report}");
    assert_eq!(diffs[0].0, "src/shared-ws.ts");
    assert!(diffs[0].1.contains("|| entry.ix > 0xffff"), "expected `|| entry.ix > 0xffff` in patch diff:\n{}", diffs[0].1);

    // Apply `--fix` and confirm the finding clears cleanly with zero regressions.
    let (fix_code, _) = json(dir.path(), &["--only", "wire-identity-truncation-collision", "--fix", "--fail-on", "none"]);
    assert_eq!(fix_code, 0);
    let (_, after) = json(dir.path(), &["--only", "wire-identity-truncation-collision", "--fail-on", "none"]);
    assert!(
        rule_findings(&after, "wire-identity-truncation-collision").is_empty(),
        "expected finding to clear after verified fix, got: {after}"
    );
}

#[test]
fn renamed_acceptance_predicate_16bit_recovers_width_without_hardcoding_ix_and_fixes_with_le_0xffff() {
    let source = r#"interface RouteEntry {
  routeKey: number
}

export function isValidRouteEntry(entry: RouteEntry): boolean {
  return Number.isInteger(entry.routeKey) && entry.routeKey >= 0
}

export function serializeRoute(entry: RouteEntry): Uint8Array {
  const buf = new Uint8Array(2)
  buf[0] = (entry.routeKey >> 8) & 0xff
  buf[1] = entry.routeKey & 0xff
  return buf
}
"#;

    let (dir, report) = scan(&[PKG_JSON, TSCONFIG, ("src/route.ts", source)], &["--only", "wire-identity-truncation-collision"]);
    let findings = rule_findings(&report, "wire-identity-truncation-collision");
    assert_eq!(findings.len(), 1, "expected 1 finding, got {findings:?}");
    let msg = findings[0]["message"].as_str().unwrap();
    assert!(msg.contains("16-bit"), "msg={msg}");
    assert!(msg.contains("0 and 65536"), "msg={msg}");
    assert!(msg.contains("<= 65535"), "msg={msg}");

    let diffs = verified_patch_diffs(&report);
    assert_eq!(diffs.len(), 1, "expected 1 verified move, report={report}");
    assert!(diffs[0].1.contains("&& entry.routeKey <= 0xffff"), "expected `&& entry.routeKey <= 0xffff` in patch diff:\n{}", diffs[0].1);

    let (fix_code, _) = json(dir.path(), &["--only", "wire-identity-truncation-collision", "--fix", "--fail-on", "none"]);
    assert_eq!(fix_code, 0);
    let (_, after) = json(dir.path(), &["--only", "wire-identity-truncation-collision", "--fail-on", "none"]);
    assert!(rule_findings(&after, "wire-identity-truncation-collision").is_empty(), "after={after}");
}

#[test]
fn renamed_8bit_dataview_set_uint8_recovers_8bit_collision_0_and_256_and_fixes_with_0xff() {
    let source = r#"export function encodeSlotFrame(slotId: number, body: Uint8Array): Uint8Array {
  if (!Number.isInteger(slotId) || slotId < 0) {
    throw new RangeError('bad slotId')
  }
  const frame = new Uint8Array(1 + body.byteLength)
  const view = new DataView(frame.buffer)
  view.setUint8(0, slotId)
  frame.set(body, 1)
  return frame
}
"#;

    let (dir, report) = scan(&[PKG_JSON, TSCONFIG, ("src/slot.ts", source)], &["--only", "wire-identity-truncation-collision"]);
    let findings = rule_findings(&report, "wire-identity-truncation-collision");
    assert_eq!(findings.len(), 1, "expected 1 finding, got {findings:?}");
    let msg = findings[0]["message"].as_str().unwrap();
    assert!(msg.contains("8-bit"), "msg={msg}");
    assert!(msg.contains("0 and 256"), "msg={msg}");
    assert!(msg.contains("<= 255"), "msg={msg}");

    let diffs = verified_patch_diffs(&report);
    assert_eq!(diffs.len(), 1, "expected 1 verified move, report={report}");
    assert!(diffs[0].1.contains("|| slotId > 0xff"), "expected `|| slotId > 0xff` in patch diff:\n{}", diffs[0].1);

    let (fix_code, _) = json(dir.path(), &["--only", "wire-identity-truncation-collision", "--fix", "--fail-on", "none"]);
    assert_eq!(fix_code, 0);
    let (_, after) = json(dir.path(), &["--only", "wire-identity-truncation-collision", "--fail-on", "none"]);
    assert!(rule_findings(&after, "wire-identity-truncation-collision").is_empty(), "after={after}");
}

#[test]
fn negative_controls_bounded_ids_wraparound_seq_and_color_bytes_produce_zero_findings() {
    let telefunc_fixed = r#"export interface ReconcileEntry {
  ix: number
}

function writeHeader(frame: Uint8Array, index: number): void {
  frame[0] = index & 0xff
  frame[1] = (index >> 8) & 0xff
}

export function validateFixed(open: ReconcileEntry[]): void {
  const indexes = new Set<number>()
  for (const entry of open) {
    if (!Number.isInteger(entry.ix) || entry.ix < 0 || entry.ix > 0xffff || indexes.has(entry.ix)) {
      throw new RangeError('bad ix')
    }
    indexes.add(entry.ix)
    const buf = new Uint8Array(2)
    writeHeader(buf, entry.ix)
  }
}

export function validateLt65536(channelId: number): Uint8Array {
  if (!Number.isInteger(channelId) || channelId < 0 || channelId >= 65536) {
    throw new RangeError('bad channelId')
  }
  const buf = new Uint8Array(2)
  writeHeader(buf, channelId)
  return buf
}

export function validateShiftAndPowBounds(peerId: number, streamId: number): Uint8Array {
  const buf = new Uint8Array(4)
  if (Number.isInteger(peerId) && peerId >= 0 && peerId < (1 << 16)) {
    buf[0] = (peerId >> 8) & 0xff
    buf[1] = peerId & 0xff
  }
  if (Number.isInteger(streamId) && streamId >= 0 && streamId < 2 ** 16) {
    buf[2] = (streamId >> 8) & 0xff
    buf[3] = streamId & 0xff
  }
  return buf
}

export function validate8BitBound(slotId: number): Uint8Array | null {
  if (Number.isInteger(slotId) && slotId >= 0 && slotId <= 255) {
    const buf = new Uint8Array(1)
    new DataView(buf.buffer).setUint8(0, slotId)
    return buf
  }
  return null
}

export function wraparoundAndNonIdentity(seq: number, color: number, byteVal: number, explicitWrapId: number): Uint8Array {
  if (!Number.isInteger(seq) || seq < 0) throw new RangeError('seq')
  if (!Number.isInteger(color) || color < 0) throw new RangeError('color')
  if (!Number.isInteger(byteVal) || byteVal < 0) throw new RangeError('byteVal')
  if (!Number.isInteger(explicitWrapId) || explicitWrapId < 0) throw new RangeError('wrap')
  const buf = new Uint8Array(6)
  buf[0] = (seq >> 8) & 0xff
  buf[1] = seq & 0xff
  buf[2] = color & 0xff
  buf[3] = byteVal & 0xff
  writeHeader(buf, explicitWrapId & 0xffff)
  return buf
}
"#;

    let (_, report) = scan(&[PKG_JSON, TSCONFIG, ("src/controls.ts", telefunc_fixed)], &["--only", "wire-identity-truncation-collision"]);
    let findings = rule_findings(&report, "wire-identity-truncation-collision");
    assert!(findings.is_empty(), "expected 0 findings on negative controls, got: {findings:?}");
}
