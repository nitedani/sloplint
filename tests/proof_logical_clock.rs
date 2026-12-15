//! End-to-end and library-level proof tests for `logical-clock-id-reuse`
//! (O(1)-run-summarized logical-clock / Snowflake ID collision prover over 132 clock histories).

mod support;

use serde_json::Value;
use support::{assert_default_cli_proof_rule_roundtrip, commit, default_cli_proof_findings, repo, run_proof_study, write};
use tempfile::TempDir;

const EFFECT_SNOWFLAKE_PARENT: &str = r#"
export type Snowflake = bigint & { readonly _brand: 'Snowflake' }
export type MachineId = number & { readonly _brand: 'MachineId' }

export interface Clock {
  currentTimeMillisUnsafe(): number
}

export interface Generator {
  setMachineId(id: MachineId): void
  nextUnsafe(): Snowflake
}

export const constEpochMillis: number = Date.UTC(2025, 0, 1)
const constBigInt12 = BigInt(12)
const constBigInt22 = BigInt(22)

export const make = (options: {
  readonly machineId: MachineId
  readonly sequence: number
  readonly timestamp: number
}): Snowflake =>
  (BigInt(options.timestamp - constEpochMillis) << constBigInt22
    | (BigInt(options.machineId % 1024) << constBigInt12)
    | BigInt(options.sequence % 4096)) as Snowflake

export function makeGenerator(clock: Clock): Generator {
  let machineId = Math.floor(Math.random() * 1024) as MachineId
  let sequence = 0
  let sequenceAt = Math.floor(clock.currentTimeMillisUnsafe())

  return {
    setMachineId(newMachineId) {
      machineId = newMachineId
    },
    nextUnsafe() {
      let now = Math.floor(clock.currentTimeMillisUnsafe())

      if (now < sequenceAt) {
        now = sequenceAt
      } else if (now > sequenceAt) {
        sequence = 0
        sequenceAt = now
      } else if (sequence >= 4096) {
        sequenceAt++
        sequence = 0
      }

      return make({
        machineId,
        sequence: sequence++,
        timestamp: sequenceAt,
      })
    },
  }
}
"#;

const EFFECT_SNOWFLAKE_FIX: &str = r#"
export type Snowflake = bigint & { readonly _brand: 'Snowflake' }
export type MachineId = number & { readonly _brand: 'MachineId' }

export interface Clock {
  currentTimeMillisUnsafe(): number
}

export interface Generator {
  setMachineId(id: MachineId): void
  nextUnsafe(): Snowflake
}

export const constEpochMillis: number = Date.UTC(2025, 0, 1)
const constBigInt12 = BigInt(12)
const constBigInt22 = BigInt(22)

export const make = (options: {
  readonly machineId: MachineId
  readonly sequence: number
  readonly timestamp: number
}): Snowflake =>
  (BigInt(options.timestamp - constEpochMillis) << constBigInt22
    | (BigInt(options.machineId % 1024) << constBigInt12)
    | BigInt(options.sequence % 4096)) as Snowflake

export function makeGenerator(clock: Clock): Generator {
  let machineId = Math.floor(Math.random() * 1024) as MachineId
  let sequence = 0
  let sequenceAt = Math.floor(clock.currentTimeMillisUnsafe())

  return {
    setMachineId(newMachineId) {
      machineId = newMachineId
    },
    nextUnsafe() {
      const now = Math.floor(clock.currentTimeMillisUnsafe())

      if (now > sequenceAt) {
        sequence = 0
        sequenceAt = now
      } else if (sequence >= 4096) {
        sequenceAt++
        sequence = 0
      }

      return make({
        machineId,
        sequence: sequence++,
        timestamp: sequenceAt,
      })
    },
  }
}
"#;

fn setup_single_file(rel: &str, src: &str) -> TempDir {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"logical-clock-fixture","private":true,"type":"module"}"#);
    write(td.path(), rel, src);
    td
}

fn single_case(doc: &Value) -> &Value {
    let cases = doc["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1, "expected exactly 1 case, got: {doc}");
    &cases[0]
}

#[test]
fn effect_snowflake_parent_proves_52_of_132_and_emits_default_cli_finding() {
    let td = setup_single_file("src/Snowflake.ts", EFFECT_SNOWFLAKE_PARENT);

    let doc = run_proof_study(td.path(), "logical-clock", None);
    let case = single_case(&doc);
    assert_eq!(case["status"], "witness");
    assert_eq!(case["interactive"]["total_histories"], 132);
    assert_eq!(case["interactive"]["failing_histories"], 52);
    assert_eq!(case["interactive"]["behind_total"], 42);
    assert_eq!(case["interactive"]["behind_failures"], 33);
    assert_eq!(case["interactive"]["ahead_total"], 84);
    assert_eq!(case["interactive"]["ahead_failures"], 18);
    assert_eq!(case["interactive"]["held_total"], 6);
    assert_eq!(case["interactive"]["held_failures"], 1);
    assert_eq!(case["interactive"]["witness"]["prefix_len"], 0);
    assert_eq!(case["interactive"]["witness"]["offset"], -1);
    assert_eq!(case["interactive"]["witness"]["suffix_len"], 4_097);
    assert_eq!(case["interactive"]["witness"]["first_call"], 1);
    assert_eq!(case["interactive"]["witness"]["second_call"], 4_097);
    assert_eq!(case["interactive"]["witness"]["packed_id"], "0");

    // Default CLI (zero extra flags) emits `logical-clock-id-reuse` as P1 and round-trips across formats + 1 vs 4 threads.
    let (exit, findings) = default_cli_proof_findings(td.path(), "logical-clock-id-reuse", None);
    assert_eq!(exit, 1, "P1 proof rule must fail default scan");
    assert_eq!(findings.len(), 1, "expected 1 logical-clock-id-reuse finding: {findings:?}");
    assert_eq!(findings[0]["priority"], "P1");
    assert_eq!(findings[0]["path"], "src/Snowflake.ts");
    let msg = findings[0]["message"].as_str().unwrap();
    assert!(msg.contains("52 / 132"), "message: {msg}");
    assert!(msg.contains("4,097"), "message: {msg}");

    assert_default_cli_proof_rule_roundtrip(td.path(), "logical-clock-id-reuse", None);
}

#[test]
fn effect_snowflake_fix_safe_gt_4095_sequential_clamp_and_diff_contrast_are_clean() {
    // 1. Effect fix (`>= 4096`) -> 0 / 132 -> 0 CLI findings.
    let td_fix = setup_single_file("src/Snowflake.ts", EFFECT_SNOWFLAKE_FIX);
    let doc_fix = run_proof_study(td_fix.path(), "logical-clock", None);
    let case_fix = single_case(&doc_fix);
    assert_eq!(case_fix["status"], "exhaustive_within_scope");
    assert_eq!(case_fix["interactive"]["total_histories"], 132);
    assert_eq!(case_fix["interactive"]["failing_histories"], 0);
    let (_, fix_findings) = default_cli_proof_findings(td_fix.path(), "logical-clock-id-reuse", None);
    assert!(fix_findings.is_empty(), "fix must emit 0 CLI findings: {fix_findings:?}");

    // 2. Safe strict control (`> 4095`) -> 0 / 132 -> 0 CLI findings.
    let safe_strict = EFFECT_SNOWFLAKE_FIX.replace("sequence >= 4096", "sequence > 4095");
    let td_strict = setup_single_file("src/Snowflake.ts", &safe_strict);
    let doc_strict = run_proof_study(td_strict.path(), "logical-clock", None);
    let case_strict = single_case(&doc_strict);
    assert_eq!(case_strict["status"], "exhaustive_within_scope");
    assert_eq!(case_strict["interactive"]["failing_histories"], 0);
    let (_, strict_findings) = default_cli_proof_findings(td_strict.path(), "logical-clock-id-reuse", None);
    assert!(strict_findings.is_empty(), "safe `> 4095` control must emit 0 CLI findings: {strict_findings:?}");

    // 3. Safe sequential clamp (separate `if (now < sequenceAt) { now = sequenceAt }` before `if (now > sequenceAt) ... else if (sequence >= 4096)`).
    let sequential_clamp = EFFECT_SNOWFLAKE_PARENT.replace("} else if (now > sequenceAt) {", "}\n      if (now > sequenceAt) {");
    let td_seq = setup_single_file("src/Snowflake.ts", &sequential_clamp);
    let doc_seq = run_proof_study(td_seq.path(), "logical-clock", None);
    let case_seq = single_case(&doc_seq);
    assert_eq!(case_seq["status"], "exhaustive_within_scope");
    assert_eq!(case_seq["interactive"]["failing_histories"], 0);
    let (_, seq_findings) = default_cli_proof_findings(td_seq.path(), "logical-clock-id-reuse", None);
    assert!(seq_findings.is_empty(), "sequential clamp must emit 0 CLI findings: {seq_findings:?}");

    // 4. `--diff` contrast: parent (52/132) -> fix (0/132).
    let td_diff = repo(&[
        ("package.json", r#"{"name":"snowflake-diff","private":true,"type":"module"}"#),
        ("src/Snowflake.ts", EFFECT_SNOWFLAKE_PARENT),
    ]);
    write(td_diff.path(), "src/Snowflake.ts", EFFECT_SNOWFLAKE_FIX);
    commit(td_diff.path(), "fix: check sequence exhaustion on backward clock");

    let diff_doc = run_proof_study(td_diff.path(), "logical-clock", Some("main..HEAD"));
    let diff_case = single_case(&diff_doc);
    assert_eq!(diff_case["status"], "exhaustive_within_scope");
    assert_eq!(diff_case["interactive"]["diff_contrast"]["base_failing"], 52);
    assert_eq!(diff_case["interactive"]["diff_contrast"]["head_failing"], 0);
    assert_eq!(diff_case["interactive"]["diff_contrast"]["base_behind"], 33);
    assert_eq!(diff_case["interactive"]["diff_contrast"]["base_ahead"], 18);
    assert_eq!(diff_case["interactive"]["diff_contrast"]["base_held"], 1);
}

#[test]
fn carry_one_call_late_gt_4096_mutation_proves_99_of_132() {
    let late = EFFECT_SNOWFLAKE_FIX.replace("sequence >= 4096", "sequence > 4096");
    let td = setup_single_file("src/Snowflake.ts", &late);

    let doc = run_proof_study(td.path(), "logical-clock", None);
    let case = single_case(&doc);
    assert_eq!(case["status"], "witness");
    assert_eq!(case["interactive"]["total_histories"], 132);
    assert_eq!(case["interactive"]["failing_histories"], 99);
    assert_eq!(case["interactive"]["behind_failures"], 36);
    assert_eq!(case["interactive"]["ahead_failures"], 60);
    assert_eq!(case["interactive"]["held_failures"], 3);
    assert_eq!(case["interactive"]["witness"]["first_call"], 1);
    assert_eq!(case["interactive"]["witness"]["second_call"], 4_097);

    let (exit, findings) = default_cli_proof_findings(td.path(), "logical-clock-id-reuse", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1);
}

#[test]
fn renamed_files_and_identifiers_preserve_exact_counts() {
    let renamed = r#"
interface Ticker {
  readMillis(): number
}

const ORIGIN_MS = Date.UTC(2024, 5, 1)
const SHIFT_A = BigInt(12)
const SHIFT_B = BigInt(22)

const assembleToken = (parts: { readonly nodeSlot: number; readonly tickIdx: number; readonly wallMs: number }): bigint =>
  (BigInt(parts.wallMs - ORIGIN_MS) << SHIFT_B)
  | (BigInt(parts.nodeSlot % 1024) << SHIFT_A)
  | BigInt(parts.tickIdx % 4096)

export function createIssuer(ticker: Ticker) {
  const slot = Math.floor(Math.random() * 1024)
  let counter = 0
  let watermark = Math.floor(ticker.readMillis())

  return {
    issue(): bigint {
      let current = Math.floor(ticker.readMillis())
      if (current < watermark) {
        current = watermark
      } else if (current > watermark) {
        counter = 0
        watermark = current
      } else if (counter >= 4096) {
        watermark++
        counter = 0
      }
      return assembleToken({
        nodeSlot: slot,
        tickIdx: counter++,
        wallMs: watermark,
      })
    },
  }
}
"#;
    let td = setup_single_file("src/ids/customIssuer.ts", renamed);

    let doc = run_proof_study(td.path(), "logical-clock", None);
    let case = single_case(&doc);
    assert_eq!(case["status"], "witness");
    assert_eq!(case["interactive"]["failing_histories"], 52);
    assert_eq!(case["interactive"]["behind_failures"], 33);
    assert_eq!(case["interactive"]["ahead_failures"], 18);
    assert_eq!(case["interactive"]["held_failures"], 1);
    assert_eq!(case["interactive"]["witness"]["first_call"], 1);
    assert_eq!(case["interactive"]["witness"]["second_call"], 4_097);

    let (exit, findings) = default_cli_proof_findings(td.path(), "logical-clock-id-reuse", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1);
    assert_eq!(findings[0]["path"], "src/ids/customIssuer.ts");
}

#[test]
fn cross_file_imported_constants_and_class_generator_are_proved() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"cross-file-snowflake","private":true,"type":"module"}"#);
    write(
        td.path(),
        "src/layout.ts",
        r#"
export const EPOCH = 1700000000000
export const SEQ_BITS = BigInt(12)
export const TS_SHIFT = BigInt(22)
export const SEQ_MOD = 4096

export function encodeId(ts: number, worker: number, seq: number): bigint {
  return (BigInt(ts - EPOCH) << TS_SHIFT) | (BigInt(worker & 1023) << SEQ_BITS) | BigInt(seq & 4095)
}
"#,
    );
    write(
        td.path(),
        "src/generator.ts",
        r#"
import { encodeId, SEQ_MOD } from './layout'

export class IdGenerator {
  private lastMs = Date.now()
  private seq = 0
  private readonly worker: number

  constructor(worker: number) {
    this.worker = worker
  }

  next(): bigint {
    let now = Date.now()
    if (now < this.lastMs) {
      now = this.lastMs
    } else if (now > this.lastMs) {
      this.seq = 0
      this.lastMs = now
    } else if (this.seq >= SEQ_MOD) {
      this.lastMs++
      this.seq = 0
    }
    return encodeId(this.lastMs, this.worker, this.seq++)
  }
}
"#,
    );

    let doc = run_proof_study(td.path(), "logical-clock", None);
    let case = single_case(&doc);
    assert_eq!(case["status"], "witness");
    assert_eq!(case["interactive"]["failing_histories"], 52);
    assert_eq!(case["interactive"]["behind_failures"], 33);
    assert_eq!(case["interactive"]["ahead_failures"], 18);
    assert_eq!(case["interactive"]["held_failures"], 1);

    let (exit, findings) = default_cli_proof_findings(td.path(), "logical-clock-id-reuse", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1);
    assert_eq!(findings[0]["path"], "src/generator.ts");
}

#[test]
fn wrapping_counters_without_id_packing_emit_zero_findings() {
    let counter_src = r#"
export function makeRingTag() {
  let tag = 0
  let lastSeen = Date.now()
  return {
    nextTag(): number {
      const now = Date.now()
      if (now < lastSeen) {
        return tag++ % 256
      }
      if (now > lastSeen) {
        lastSeen = now
        tag = 0
      }
      return tag++ % 256
    },
  }
}
"#;
    let td = setup_single_file("src/ringTag.ts", counter_src);
    let doc = run_proof_study(td.path(), "logical-clock", None);
    assert!(doc["cases"].as_array().unwrap().is_empty(), "non-ID wrapping counter must produce 0 cases: {doc}");
    let (_, findings) = default_cli_proof_findings(td.path(), "logical-clock-id-reuse", None);
    assert!(findings.is_empty(), "wrapping counter must emit 0 findings: {findings:?}");
}

#[test]
fn unknown_soundness_blockers_emit_zero_cli_findings() {
    // 1. External reset mutating sequence/clock state outside `nextUnsafe`.
    let external_reset = EFFECT_SNOWFLAKE_PARENT.replace(
        "setMachineId(newMachineId) {\n      machineId = newMachineId\n    },",
        "setMachineId(newMachineId) {\n      machineId = newMachineId\n      sequence = 0\n    },",
    );

    // 2. Dynamic machine reassignment per call inside `nextUnsafe`.
    let dynamic_machine = EFFECT_SNOWFLAKE_PARENT.replace("machineId,", "machineId: Math.floor(Math.random() * 1024) as MachineId,");

    // 3. Truncated high bits: 32-bit JS number shift without BigInt.
    let truncated_32bit = r#"
export function make32BitId(clock: { now(): number }) {
  let seq = 0
  let lastTs = clock.now()
  return () => {
    let now = clock.now()
    if (now < lastTs) {
      now = lastTs
    } else if (now > lastTs) {
      seq = 0
      lastTs = now
    } else if (seq >= 4096) {
      lastTs++
      seq = 0
    }
    return ((lastTs - 1700000000000) << 22) | (seq++ & 4095)
  }
}
"#;

    // 4. Shadowed intrinsic `BigInt`.
    let shadowed_bigint = format!("const BigInt = (v: number) => globalThis.BigInt(v)\n{}", EFFECT_SNOWFLAKE_PARENT);

    // 5. Sequence width > 13 bits (`% 16384`).
    let wide_sequence = EFFECT_SNOWFLAKE_PARENT
        .replace("BigInt(12)", "BigInt(14)")
        .replace("BigInt(22)", "BigInt(24)")
        .replace("% 4096", "% 16384")
        .replace(">= 4096", ">= 16384");

    for (label, src) in [
        ("external-reset", external_reset.as_str()),
        ("dynamic-machine", dynamic_machine.as_str()),
        ("truncated-32bit", truncated_32bit),
        ("shadowed-bigint", shadowed_bigint.as_str()),
        ("wide-sequence", wide_sequence.as_str()),
    ] {
        let td = setup_single_file("src/blocker.ts", src);
        let doc = run_proof_study(td.path(), "logical-clock", None);
        let case = single_case(&doc);
        assert_eq!(case["status"], "unknown", "{label} must be Unknown, got: {case}");
        assert!(case["unknown_reason"].as_str().is_some_and(|s| !s.is_empty()), "{label} missing unknown_reason: {case}");

        let (_, findings) = default_cli_proof_findings(td.path(), "logical-clock-id-reuse", None);
        assert!(findings.is_empty(), "{label} (Unknown) must emit 0 CLI findings: {findings:?}");
    }
}
