mod support;

use serde_json::Value;
use std::process::Command;
use support::{json, write};
use tempfile::tempdir;

const APP_PKG: (&str, &str) = ("package.json", r#"{ "name": "app", "private": true, "type": "module", "main": "src/cli.ts" }"#);

const STRICT_TSCONFIG: (&str, &str) = (
    "tsconfig.json",
    r#"{
  "compilerOptions": {
    "strict": true,
    "exactOptionalPropertyTypes": true,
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

#[test]
fn openagent_shaped_multi_file_batch_remove_verifies_and_preserves_reference_identity() {
    let state_ts = r#"export interface State {
  enabled: Record<string, boolean>;
  disabled?: Record<string, boolean>;
  schedules?: Record<string, string>;
  lastTick?: number;
}

export function withoutName(state: State, name: string): State {
  let next: State | undefined;
  if (name in state.enabled) {
    const { [name]: _removed, ...rest } = state.enabled;
    next = { ...(next ?? state), enabled: rest };
  }
  if (state.disabled && name in state.disabled) {
    const copy = { ...state.disabled };
    delete copy[name];
    next ??= { ...state };
    if (Object.keys(copy).length === 0) {
      delete next.disabled;
    } else {
      next.disabled = copy;
    }
  }
  if (state.schedules && name in state.schedules) {
    const entries = Object.entries(state.schedules);
    const kept = entries.filter(([k]) => k !== name);
    if (kept.length !== entries.length) {
      next ??= { ...state };
      if (kept.length === 0) {
        delete next.schedules;
      } else {
        next.schedules = Object.fromEntries(kept);
      }
    }
  }
  return next ?? state;
}
"#;

    let scheduler_ts = r#"import { withoutName } from './state.ts';
import type { State } from './state.ts';

export interface GoneEntry {
  command: string;
  onThisMachine: boolean;
}

export function pruneGivenUp(s: State, givenUp: readonly string[]): State {
  return givenUp.reduce(withoutName, s);
}

export function pruneAfterTick(s: State, gone: readonly GoneEntry[], decided: number): State {
  return gone.reduce(
    (acc, entry) => (entry.onThisMachine ? withoutName(acc, entry.command) : acc),
    { ...s, lastTick: decided },
  );
}
"#;

    let cli_ts = r#"import { pruneAfterTick, pruneGivenUp } from './scheduler.ts';
import { withoutName } from './state.ts';
import type { GoneEntry, State } from './state.ts';

export function forgetOne(s: State, name: string, writeState: (next: State) => void): State {
  const next = withoutName(s, name);
  if (next !== s) writeState(next);
  return next;
}

export function runBatch(s: State, givenUp: readonly string[], writeState: (next: State) => void): State {
  const next = pruneGivenUp(s, givenUp);
  if (next !== s) writeState(next);
  return next;
}

export function finishTick(
  s: State,
  gone: readonly GoneEntry[],
  decided: number,
  writeState: (next: State) => void,
): State {
  const next = pruneAfterTick(s, gone, decided);
  if (next !== s) writeState(next);
  return next;
}
"#;

    let (dir, report) =
        scan(&[APP_PKG, STRICT_TSCONFIG, ("src/state.ts", state_ts), ("src/scheduler.ts", scheduler_ts), ("src/cli.ts", cli_ts)], &[]);

    // 1. Program rule `repeated-immutable-map-rebuild` fires on both `.reduce(...)` call sites in `scheduler.ts`.
    let findings = rule_findings(&report, "repeated-immutable-map-rebuild");
    assert_eq!(findings.len(), 2, "expected 2 repeated-immutable-map-rebuild findings, got: {report:#}");
    assert!(
        findings.iter().all(|f| f["path"].as_str() == Some("src/scheduler.ts")),
        "expected findings on src/scheduler.ts: {findings:#?}"
    );
    assert!(
        findings.iter().all(|f| f["witness"][0]["path"].as_str() == Some("src/state.ts")),
        "expected witness pointing to src/state.ts: {findings:#?}"
    );

    // 2. `BatchRemove` produces one atomic multi-file move verified by `Judge::judge` (0 TS / rule regressions).
    let patched = verified_patch_files(&report);
    let touched_paths: Vec<&str> = patched.iter().map(|(p, _)| p.as_str()).collect();
    assert!(
        touched_paths.contains(&"src/state.ts") && touched_paths.contains(&"src/scheduler.ts"),
        "expected atomic multi-file verified patch touching state.ts and scheduler.ts, got moves={:#?}, advice={:#?}",
        report["moves"],
        report["plan"]["advice"]
    );
    assert!(
        patched.iter().any(|(p, d)| p == "src/state.ts" && d.contains("withoutNameBatch")),
        "expected withoutNameBatch in state.ts diff: {patched:#?}"
    );
    assert!(
        patched.iter().any(|(p, d)| p == "src/scheduler.ts" && d.contains("withoutNameBatch(s, givenUp)")),
        "expected batched call in scheduler.ts diff: {patched:#?}"
    );

    // 3. Apply `--fix` and re-scan: 0 `repeated-immutable-map-rebuild` findings remain and 0 new findings introduced.
    let fix_out =
        Command::new(env!("CARGO_BIN_EXE_slopzero")).current_dir(dir.path()).args(["--fix", "--fail-on", "none"]).output().unwrap();
    assert_eq!(fix_out.status.code(), Some(0), "fix failed: {}", String::from_utf8_lossy(&fix_out.stderr));

    let (post_code, post_report) = json(dir.path(), &["--fail-on", "none"]);
    assert_eq!(post_code, 0, "post-fix scan failed: {post_report}");
    assert!(
        rule_findings(&post_report, "repeated-immutable-map-rebuild").is_empty(),
        "expected 0 repeated-immutable-map-rebuild findings after --fix, got: {post_report:#}"
    );
    assert_eq!(
        post_report["findings"].as_array().map_or(0, Vec::len),
        0,
        "expected 0 total findings after --fix (zero regressions), got: {post_report:#}"
    );

    // 4. Execute the patched TypeScript modules in Node.js to prove runtime semantics & exact reference identity!
    let harness = r#"
import assert from 'node:assert/strict';
import { runBatch, forgetOne, finishTick } from './src/cli.ts';
import { withoutName, withoutNameBatch } from './src/state.ts';

// Case A: miss on non-empty state -> exact reference identity `next === s`, zero writes!
const base = {
  enabled: { alpha: true, beta: true, gamma: false },
  disabled: { legacy: true },
  schedules: { alpha: '0 * * * *' },
  lastTick: 10,
};
let writes = 0;
const afterMiss = runBatch(base, ['missing-1', 'missing-2'], () => { writes += 1; });
assert.equal(afterMiss, base, 'miss must return exact original state reference (===)');
assert.equal(writes, 0, 'miss must NOT trigger writeState');

// Case B: empty batch -> exact reference identity `next === s`, zero writes!
const afterEmpty = runBatch(base, [], () => { writes += 1; });
assert.equal(afterEmpty, base, 'empty batch must return exact original reference');
assert.equal(writes, 0);

// Case C: originally empty optional map on miss -> untouched and NOT deleted!
const withEmptyOpt = { enabled: { keep: true }, schedules: {} };
const afterEmptyOptMiss = runBatch(withEmptyOpt, ['nope'], () => { writes += 1; });
assert.equal(afterEmptyOptMiss, withEmptyOpt, 'originally empty optional map must keep root ===');
assert.equal(afterEmptyOptMiss.schedules, withEmptyOpt.schedules);
assert.equal('schedules' in afterEmptyOptMiss, true);
assert.equal(writes, 0);

// Case D: partial hit -> copies only changed maps, keeps untouched map `===`, preserves insertion order, deletes emptied optional map!
const afterHit = runBatch(base, ['alpha', 'nope'], () => { writes += 1; });
assert.notEqual(afterHit, base);
assert.equal(writes, 1);
assert.deepEqual(Object.keys(afterHit.enabled), ['beta', 'gamma'], 'key insertion order preserved');
assert.equal(afterHit.disabled, base.disabled, 'untouched map keeps exact original reference');
assert.equal('schedules' in afterHit, false, 'emptied optional map is deleted just like withoutName');

// Case E: batch output matches sequential `withoutName` reduction across multi-key deletion + single helper still works!
const seq = ['alpha', 'legacy'].reduce(withoutName, base);
const batched = withoutNameBatch(base, ['alpha', 'legacy']);
assert.deepEqual(batched, seq);
assert.equal('disabled' in batched, false);
assert.equal('schedules' in batched, false);

// Original single-item helper in cli.ts still works and preserves miss identity.
let singleWrites = 0;
assert.equal(forgetOne(base, 'absent', () => { singleWrites += 1; }), base);
assert.equal(singleWrites, 0);

// Conditional reduce rewrite (`pruneAfterTick`) preserves unconditional `{ ...s, lastTick: decided }` root and filters onThisMachine.
let tickWrites = 0;
const ticked = finishTick(
  base,
  [
    { command: 'alpha', onThisMachine: true },
    { command: 'beta', onThisMachine: false },
  ],
  42,
  () => { tickWrites += 1; },
);
assert.equal(tickWrites, 1);
assert.equal(ticked.lastTick, 42);
assert.deepEqual(Object.keys(ticked.enabled), ['beta', 'gamma']);
console.log('IDENTITY-PROOF-OK');
"#;
    write(dir.path(), "verify.mjs", harness);
    let node_out = Command::new("node").current_dir(dir.path()).arg("verify.mjs").output().unwrap();
    assert_eq!(
        node_out.status.code(),
        Some(0),
        "Node identity verification failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&node_out.stdout),
        String::from_utf8_lossy(&node_out.stderr)
    );
    assert!(String::from_utf8_lossy(&node_out.stdout).contains("IDENTITY-PROOF-OK"));
}

#[test]
fn delegated_first_word_helper_and_for_of_loop_batch_rewrite() {
    let state_ts = r#"export interface State {
  enabled?: Record<string, boolean>;
  schedules?: Record<string, string>;
}

const MAP_FIELDS = ['enabled', 'schedules'] as const;

export function withoutCommand(state: State, command: string): State {
  let next: State | undefined;
  for (const field of MAP_FIELDS) {
    const map = state[field];
    if (!map || !(command in map)) continue;
    const entries = Object.entries(map);
    const kept = entries.filter(([k]) => k !== command);
    if (kept.length === entries.length) continue;
    next ??= { ...state };
    if (kept.length === 0) {
      delete next[field];
    } else {
      next[field] = Object.fromEntries(kept);
    }
  }
  return next ?? state;
}

export function withoutName(state: State, name: string): State {
  const keys = new Set<string>();
  for (const field of MAP_FIELDS) {
    const map = state[field];
    if (!map) continue;
    for (const k of Object.keys(map)) {
      if (k.split(' ')[0] === name) {
        keys.add(k);
      }
    }
  }
  let next = state;
  for (const k of keys) {
    next = withoutCommand(next, k);
  }
  return next;
}
"#;

    let runner_ts = r#"import { withoutCommand, withoutName } from './state.ts';
import type { State } from './state.ts';

export function dropExpired(initial: State, expired: readonly string[]): State {
  let state = initial;
  for (const name of expired) {
    state = withoutName(state, name);
  }
  return state;
}

export function dropSingle(state: State, command: string): State {
  return withoutCommand(withoutName(state, command), command);
}
"#;

    let (dir, report) = scan(
        &[
            ("package.json", r#"{ "name": "app", "private": true, "type": "module", "main": "src/runner.ts" }"#),
            STRICT_TSCONFIG,
            ("src/state.ts", state_ts),
            ("src/runner.ts", runner_ts),
        ],
        &["--only", "repeated-immutable-map-rebuild"],
    );

    let findings = rule_findings(&report, "repeated-immutable-map-rebuild");
    assert_eq!(findings.len(), 1, "expected 1 finding on for..of loop: {report:#}");
    let patched = verified_patch_files(&report);
    assert!(
        patched.iter().any(|(p, d)| p == "src/state.ts" && d.contains("withoutNameBatch")),
        "expected withoutNameBatch in state.ts: {patched:#?}"
    );
    assert!(
        patched.iter().any(|(p, d)| p == "src/runner.ts" && d.contains("state = withoutNameBatch(state, expired)")),
        "expected batched for..of replacement in runner.ts: {patched:#?}"
    );

    let fix_out = Command::new(env!("CARGO_BIN_EXE_slopzero"))
        .current_dir(dir.path())
        .args(["--fix", "--only", "repeated-immutable-map-rebuild", "--fail-on", "none"])
        .output()
        .unwrap();
    assert_eq!(fix_out.status.code(), Some(0));

    let harness = r#"
import assert from 'node:assert/strict';
import { dropExpired } from './src/runner.ts';

const s = {
  enabled: { 'triage quick': true, triageX: true },
  schedules: { 'triage quick': '*/5 * * * *', keep: '0 0 * * *' },
};
assert.equal(dropExpired(s, ['missing']), s, 'miss must return ===');
const out = dropExpired(s, ['triage']);
assert.deepEqual(out, {
  enabled: { triageX: true },
  schedules: { keep: '0 0 * * *' },
});
console.log('FIRST-WORD-OK');
"#;
    write(dir.path(), "verify.mjs", harness);
    let node_out = Command::new("node").current_dir(dir.path()).arg("verify.mjs").output().unwrap();
    assert_eq!(node_out.status.code(), Some(0), "Node verification failed: {}", String::from_utf8_lossy(&node_out.stderr));
    assert!(String::from_utf8_lossy(&node_out.stdout).contains("FIRST-WORD-OK"));
}

#[test]
fn direct_single_map_helper_same_file_reduce_batches_cleanly() {
    let index_ts = r#"export function withoutKey<V>(map: Record<string, V>, key: string): Record<string, V> {
  if (!(key in map)) return map;
  const copy = { ...map };
  delete copy[key];
  return copy;
}

export function pruneMap<V>(map: Record<string, V>, keys: readonly string[]): Record<string, V> {
  return keys.reduce(withoutKey, map);
}
"#;
    let (dir, report) = scan(
        &[
            ("package.json", r#"{ "name": "app", "private": true, "type": "module", "main": "src/index.ts" }"#),
            STRICT_TSCONFIG,
            ("src/index.ts", index_ts),
        ],
        &[],
    );
    assert_eq!(rule_findings(&report, "repeated-immutable-map-rebuild").len(), 1, "{report:#}");
    let patched = verified_patch_files(&report);
    assert!(
        patched.iter().any(|(p, d)| p == "src/index.ts" && d.contains("withoutKeyBatch")),
        "expected same-file batch helper: {patched:#?}"
    );

    let fix_out =
        Command::new(env!("CARGO_BIN_EXE_slopzero")).current_dir(dir.path()).args(["--fix", "--fail-on", "none"]).output().unwrap();
    assert_eq!(fix_out.status.code(), Some(0));

    let harness = r#"
import assert from 'node:assert/strict';
import { pruneMap } from './src/index.ts';

const orig = { a: 1, b: 2, c: 3 };
assert.equal(pruneMap(orig, ['z']), orig, 'miss returns exact original map');
assert.deepEqual(pruneMap(orig, ['b']), { a: 1, c: 3 });
console.log('DIRECT-MAP-OK');
"#;
    write(dir.path(), "verify.mjs", harness);
    let node_out = Command::new("node").current_dir(dir.path()).arg("verify.mjs").output().unwrap();
    assert_eq!(node_out.status.code(), Some(0), "{}", String::from_utf8_lossy(&node_out.stderr));
    assert!(String::from_utf8_lossy(&node_out.stdout).contains("DIRECT-MAP-OK"));
}

#[test]
fn negative_controls_produce_zero_findings() {
    // 1. Single direct call (not in `.reduce` or loop).
    let (_, r1) = scan(
        &[
            APP_PKG,
            STRICT_TSCONFIG,
            (
                "src/state.ts",
                r#"export interface State { enabled: Record<string, boolean> }
export function withoutName(state: State, name: string): State {
  if (!(name in state.enabled)) return state;
  const { [name]: _removed, ...rest } = state.enabled;
  return { ...state, enabled: rest };
}
"#,
            ),
            (
                "src/cli.ts",
                r#"import { withoutName } from './state';
import type { State } from './state';
export function dropOne(s: State, name: string): State {
  return withoutName(s, name);
}
"#,
            ),
        ],
        &["--only", "repeated-immutable-map-rebuild"],
    );
    assert!(rule_findings(&r1, "repeated-immutable-map-rebuild").is_empty(), "single direct call must not fire: {r1:#}");

    // 2. Helper with side effects (`console.log` / `writeFile`).
    let (_, r2) = scan(
        &[
            APP_PKG,
            STRICT_TSCONFIG,
            (
                "src/state.ts",
                r#"export interface State { enabled: Record<string, boolean> }
export function withoutName(state: State, name: string): State {
  if (!(name in state.enabled)) return state;
  console.log('removing', name);
  const { [name]: _removed, ...rest } = state.enabled;
  return { ...state, enabled: rest };
}
"#,
            ),
            (
                "src/cli.ts",
                r#"import { withoutName } from './state';
import type { State } from './state';
export function dropAll(s: State, names: string[]): State {
  return names.reduce(withoutName, s);
}
"#,
            ),
        ],
        &["--only", "repeated-immutable-map-rebuild"],
    );
    assert!(rule_findings(&r2, "repeated-immutable-map-rebuild").is_empty(), "side-effecting helper must not fire: {r2:#}");

    // 3. Loop containing `await`.
    let (_, r3) = scan(
        &[
            APP_PKG,
            STRICT_TSCONFIG,
            (
                "src/state.ts",
                r#"export interface State { enabled: Record<string, boolean> }
export function withoutName(state: State, name: string): State {
  if (!(name in state.enabled)) return state;
  const { [name]: _removed, ...rest } = state.enabled;
  return { ...state, enabled: rest };
}
"#,
            ),
            (
                "src/cli.ts",
                r#"import { withoutName } from './state';
import type { State } from './state';
export async function dropAsync(s: State, names: string[], audit: (n: string) => Promise<void>): Promise<State> {
  let next = s;
  for (const name of names) {
    await audit(name);
    next = withoutName(next, name);
  }
  return next;
}
"#,
            ),
        ],
        &["--only", "repeated-immutable-map-rebuild"],
    );
    assert!(rule_findings(&r3, "repeated-immutable-map-rebuild").is_empty(), "loop with await must not fire: {r3:#}");

    // 4. Already-batched `Set`-based helper.
    let (_, r4) = scan(
        &[
            APP_PKG,
            STRICT_TSCONFIG,
            (
                "src/state.ts",
                r#"export interface State { enabled: Record<string, boolean> }
export function withoutNames(state: State, names: ReadonlySet<string>): State {
  if (names.size === 0) return state;
  const entries = Object.entries(state.enabled);
  const kept = entries.filter(([k]) => !names.has(k));
  return kept.length === entries.length ? state : { ...state, enabled: Object.fromEntries(kept) };
}
"#,
            ),
            (
                "src/cli.ts",
                r#"import { withoutNames } from './state';
import type { State } from './state';
export function dropGroups(s: State, groups: ReadonlySet<string>[]): State {
  return groups.reduce(withoutNames, s);
}
"#,
            ),
        ],
        &["--only", "repeated-immutable-map-rebuild"],
    );
    assert!(rule_findings(&r4, "repeated-immutable-map-rebuild").is_empty(), "already-batched Set helper must not fire: {r4:#}");

    // 5. Helper mutating parameter in place.
    let (_, r5) = scan(
        &[
            APP_PKG,
            STRICT_TSCONFIG,
            (
                "src/state.ts",
                r#"export interface State { enabled: Record<string, boolean> }
export function withoutName(state: State, name: string): State {
  if (!(name in state.enabled)) return state;
  delete state.enabled[name];
  return state;
}
"#,
            ),
            (
                "src/cli.ts",
                r#"import { withoutName } from './state';
import type { State } from './state';
export function dropAll(s: State, names: string[]): State {
  return names.reduce(withoutName, s);
}
"#,
            ),
        ],
        &["--only", "repeated-immutable-map-rebuild"],
    );
    assert!(rule_findings(&r5, "repeated-immutable-map-rebuild").is_empty(), "in-place mutating helper must not fire: {r5:#}");

    // 6. Helper calling external I/O (`writeFile`) or wrapping state in `Proxy`.
    let (_, r6) = scan(
        &[
            APP_PKG,
            STRICT_TSCONFIG,
            (
                "src/state.ts",
                r#"export interface State { enabled: Record<string, boolean> }
declare function writeFile(path: string, data: string): void;
export function withoutWithIo(state: State, name: string): State {
  if (!(name in state.enabled)) return state;
  const { [name]: _removed, ...rest } = state.enabled;
  writeFile('state.json', name);
  return { ...state, enabled: rest };
}
export function withoutWithProxy(state: State, name: string): State {
  if (!(name in state.enabled)) return state;
  const { [name]: _removed, ...rest } = state.enabled;
  return new Proxy({ ...state, enabled: rest }, {});
}
"#,
            ),
            (
                "src/cli.ts",
                r#"import { withoutWithIo, withoutWithProxy } from './state';
import type { State } from './state';
export function dropBoth(s: State, names: string[]): State {
  return names.reduce(withoutWithProxy, names.reduce(withoutWithIo, s));
}
"#,
            ),
        ],
        &["--only", "repeated-immutable-map-rebuild"],
    );
    assert!(rule_findings(&r6, "repeated-immutable-map-rebuild").is_empty(), "I/O and Proxy helpers must not fire: {r6:#}");
}

#[test]
fn six_map_openagent_scale_passes_full_rules_and_preserves_proto_keys() {
    let state_ts = r#"export interface SixMapState {
  a?: Record<string, string>;
  b?: Record<string, string>;
  c?: Record<string, string>;
  d?: Record<string, string>;
  e?: Record<string, string>;
  f?: Record<string, string>;
}

const FIELDS = ['a', 'b', 'c', 'd', 'e', 'f'] as const;

export function withoutCommand(state: SixMapState, cmd: string): SixMapState {
  let next: SixMapState | undefined;
  for (const field of FIELDS) {
    const map = state[field];
    if (!map || !(cmd in map)) continue;
    const entries = Object.entries(map);
    const kept = entries.filter(([k]) => k !== cmd);
    if (kept.length === entries.length) continue;
    next ??= { ...state };
    if (kept.length === 0) {
      delete next[field];
    } else {
      next[field] = Object.fromEntries(kept);
    }
  }
  return next ?? state;
}
"#;

    let cli_ts = r#"import { withoutCommand } from './state.ts';
import type { SixMapState } from './state.ts';

export function dropMany(initial: SixMapState, cmds: readonly string[]): SixMapState {
  let state = initial;
  for (let i = 0; i < cmds.length; i++) {
    state = withoutCommand(state, cmds[i]);
  }
  return state;
}

export function dropOne(state: SixMapState, cmd: string): SixMapState {
  return withoutCommand(state, cmd);
}
"#;

    let (dir, report) = scan(&[APP_PKG, STRICT_TSCONFIG, ("src/state.ts", state_ts), ("src/cli.ts", cli_ts)], &[]);
    assert_eq!(rule_findings(&report, "repeated-immutable-map-rebuild").len(), 1, "{report:#}");
    let patched = verified_patch_files(&report);
    assert!(
        patched.iter().any(|(p, d)| p == "src/state.ts" && d.contains("withoutCommandBatch") && d.contains("setOptionalRecord")),
        "expected 6-field batch helper using setOptionalRecord (low cognitive complexity): {patched:#?}"
    );

    let fix_out =
        Command::new(env!("CARGO_BIN_EXE_slopzero")).current_dir(dir.path()).args(["--fix", "--fail-on", "none"]).output().unwrap();
    assert_eq!(fix_out.status.code(), Some(0));

    let (post_code, post_report) = json(dir.path(), &["--fail-on", "none"]);
    assert_eq!(post_code, 0);
    assert_eq!(
        post_report["findings"].as_array().map_or(0, Vec::len),
        0,
        "6-map generated helper must introduce 0 findings across all 439 rules: {post_report:#}"
    );

    let harness = r#"
import assert from 'node:assert/strict';
import { dropMany } from './src/cli.ts';

const protoMap = JSON.parse('{"__proto__":"kept","drop":"gone"}');
const state = { a: protoMap, b: { only: '1' }, c: { stay: 'ok' } };
assert.equal(dropMany(state, ['miss']), state, 'miss preserves ===');
const out = dropMany(state, ['drop', 'only']);
assert.notEqual(out, state);
assert.equal(out.c, state.c, 'untouched map keeps ===');
assert.equal('b' in out, false, 'emptied optional map deleted');
assert.equal(Object.hasOwn(out.a, '__proto__'), true, '__proto__ own property preserved');
assert.equal(out.a['__proto__'], 'kept');
console.log('SIX-MAP-PROTO-OK');
"#;
    write(dir.path(), "verify.mjs", harness);
    let node_out = Command::new("node").current_dir(dir.path()).arg("verify.mjs").output().unwrap();
    assert_eq!(node_out.status.code(), Some(0), "{}", String::from_utf8_lossy(&node_out.stderr));
    assert!(String::from_utf8_lossy(&node_out.stdout).contains("SIX-MAP-PROTO-OK"));
}

#[test]
fn four_param_with_pick_and_functional_flatmap_reduce_delegation_batches_cleanly() {
    let state_ts = r#"export interface State {
  on: boolean;
  switches?: Record<string, string>;
  paces?: Record<string, string>;
  agents?: Record<string, number>;
}

const PICKS = ['switches', 'paces', 'agents'] as const;
type PickKey = (typeof PICKS)[number];

export function withPick<K extends PickKey>(
  state: State,
  key: K,
  command: string,
  pick: NonNullable<State[K]>[string] | undefined,
): State {
  const picks: Record<string, unknown> = state[key] ?? {};
  if (pick === undefined && !Object.hasOwn(picks, command)) return state;
  const { [command]: _previous, ...others } = picks;
  const kept = pick === undefined ? others : { ...picks, [command]: pick };
  const next = { ...state };
  if (Object.keys(kept).length) Object.assign(next, { [key]: kept });
  else delete next[key];
  return next;
}

export function withoutCommand(state: State, command: string): State {
  return PICKS.reduce((rest, key) => withPick(rest, key, command, undefined), state);
}

export function withoutName(state: State, name: string): State {
  const named = PICKS.flatMap(key => Object.keys(state[key] ?? {})).filter(command => command.split(' ')[0] === name);
  return named.reduce(withoutCommand, state);
}
"#;

    let scheduler_ts = r#"import { withoutName } from './state.ts';
import type { State } from './state.ts';

export function pruneGivenUp(state: State, givenUp: readonly string[]): State {
  return givenUp.reduce(withoutName, state);
}
"#;

    let (dir, report) = scan(
        &[APP_PKG, STRICT_TSCONFIG, ("src/state.ts", state_ts), ("src/scheduler.ts", scheduler_ts)],
        &["--only", "repeated-immutable-map-rebuild"],
    );
    assert_eq!(rule_findings(&report, "repeated-immutable-map-rebuild").len(), 1, "{report:#}");
    let patched = verified_patch_files(&report);
    assert!(
        patched.iter().any(|(p, d)| p == "src/state.ts" && d.contains("withoutNameBatch")),
        "expected withoutNameBatch in state.ts: {patched:#?}"
    );
    assert!(
        patched.iter().any(|(p, d)| p == "src/scheduler.ts" && d.contains("withoutNameBatch(state, givenUp)")),
        "expected batched reduce replacement in scheduler.ts: {patched:#?}"
    );

    let fix_out = Command::new(env!("CARGO_BIN_EXE_slopzero"))
        .current_dir(dir.path())
        .args(["--fix", "--only", "repeated-immutable-map-rebuild", "--fail-on", "none"])
        .output()
        .unwrap();
    assert_eq!(fix_out.status.code(), Some(0));

    let harness = r#"
import assert from 'node:assert/strict';
import { pruneGivenUp } from './src/scheduler.ts';

const s = {
  on: true,
  switches: { 'triage quick': '2026-01-01', triageX: '2026-01-02' },
  paces: { 'triage quick': '1h' },
  agents: { keep: 2 },
};
assert.equal(pruneGivenUp(s, ['missing']), s, 'miss must return exact === state');
const out = pruneGivenUp(s, ['triage']);
assert.notEqual(out, s);
assert.equal(out.agents, s.agents, 'untouched map preserves ===');
assert.equal('paces' in out, false, 'emptied optional map deleted');
assert.deepEqual(out.switches, { triageX: '2026-01-02' });
console.log('WITH-PICK-FUNCTIONAL-OK');
"#;
    write(dir.path(), "verify.mjs", harness);
    let node_out = Command::new("node").current_dir(dir.path()).arg("verify.mjs").output().unwrap();
    assert_eq!(node_out.status.code(), Some(0), "{}", String::from_utf8_lossy(&node_out.stderr));
    assert!(String::from_utf8_lossy(&node_out.stdout).contains("WITH-PICK-FUNCTIONAL-OK"));
}
