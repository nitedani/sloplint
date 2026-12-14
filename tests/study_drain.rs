//! End-to-end integration tests for `--study drain` (Stream Backpressure & Premature-Write Prover).

mod support;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;
use std::path::Path;
use std::process::Command;
use support::{code, commit, repo, slopzero, write};
use tempfile::TempDir;

// ---------------------------------------------------------------------------
// Fixture 1: ServerResponse ReadableStream writer (broken parent vs fixed head)
// ---------------------------------------------------------------------------

const SERVER_RESPONSE_BROKEN: &str = r#"
import type { ServerResponse } from 'node:http';

export function writeToServerResponse({
  response,
  status,
  statusText,
  headers,
  stream,
}: {
  response: ServerResponse;
  status?: number;
  statusText?: string;
  headers?: Record<string, string | number | string[]>;
  stream: ReadableStream<Uint8Array>;
}): void {
  response.writeHead(status ?? 200, statusText, headers);

  const reader = stream.getReader();
  const read = async () => {
    try {
      while (true) {
        const { done, value } = await reader.read();
        if (done) break;
        response.write(value);
      }
    } catch (error) {
      throw error;
    } finally {
      response.end();
    }
  };

  read();
}
"#;

const SERVER_RESPONSE_FIXED: &str = r#"
import type { ServerResponse } from 'node:http';

export function writeToServerResponse({
  response,
  status,
  statusText,
  headers,
  stream,
}: {
  response: ServerResponse;
  status?: number;
  statusText?: string;
  headers?: Record<string, string | number | string[]>;
  stream: ReadableStream<Uint8Array>;
}): void {
  response.writeHead(status ?? 200, statusText, headers);

  const reader = stream.getReader();
  const read = async () => {
    try {
      while (true) {
        const { done, value } = await reader.read();
        if (done) break;

        const canContinue = response.write(value);
        if (!canContinue) {
          await new Promise<void>(resolve => {
            response.once('drain', resolve);
          });
        }
      }
    } catch (error) {
      throw error;
    } finally {
      response.end();
    }
  };

  read();
}
"#;

// ---------------------------------------------------------------------------
// Fixture 2: Dual-loop Writable stream module (reader + async-iterable)
// ---------------------------------------------------------------------------

const DUAL_WRITER_BROKEN: &str = r#"
import type { Writable } from 'node:stream';

export async function writeReadableStreamToWritable(
  stream: ReadableStream<Uint8Array>,
  writable: Writable,
) {
  let reader = stream.getReader();
  let flushable = writable as { flush?: () => void };

  try {
    while (true) {
      let { done, value } = await reader.read();
      if (done) {
        writable.end();
        break;
      }

      writable.write(value);
      if (typeof flushable.flush === 'function') {
        flushable.flush();
      }
    }
  } catch (error: unknown) {
    writable.destroy(error as Error);
    throw error;
  }
}

export async function writeAsyncIterableToWritable(
  iterable: AsyncIterable<Uint8Array>,
  writable: Writable,
) {
  try {
    for await (let chunk of iterable) {
      writable.write(chunk);
    }
    writable.end();
  } catch (error: unknown) {
    writable.destroy(error as Error);
    throw error;
  }
}
"#;

const DUAL_WRITER_FIXED: &str = r#"
import type { Writable } from 'node:stream';

interface WritableErrorMonitor {
  cleanup(): void;
  race<T>(promise: Promise<T>): Promise<T>;
  throwIfClosed(): void;
}

function monitorWritableError(writable: Writable): WritableErrorMonitor {
  let settled = false;
  let writableError: Error | undefined;
  let rejectWritableError!: (error: Error) => void;
  let writableErrorPromise = new Promise<never>((_, reject) => {
    rejectWritableError = reject;
  });
  writableErrorPromise.catch(() => {});

  function cleanup() {
    writable.off('error', onError);
    writable.off('close', onClose);
  }

  function reject(error: Error) {
    if (settled) return;
    settled = true;
    writableError = error;
    cleanup();
    rejectWritableError(error);
  }

  function onError(error: Error) {
    reject(error);
  }

  function onClose() {
    reject(new Error('Writable closed before stream finished'));
  }

  writable.once('error', onError);
  writable.once('close', onClose);

  return {
    cleanup,
    race<T>(promise: Promise<T>) {
      return Promise.race([promise, writableErrorPromise]);
    },
    throwIfClosed() {
      if (writableError) throw writableError;
    },
  };
}

function waitForDrain(writable: Writable, writableError: WritableErrorMonitor): Promise<void> {
  let cleanup = () => {};
  let drainPromise = new Promise<void>(resolve => {
    function onDrain() {
      cleanup();
      resolve();
    }
    cleanup = function cleanup() {
      writable.off('drain', onDrain);
    };
    writable.once('drain', onDrain);
  });

  return writableError.race(drainPromise).finally(cleanup);
}

export async function writeReadableStreamToWritable(
  stream: ReadableStream<Uint8Array>,
  writable: Writable,
) {
  let reader = stream.getReader();
  let flushable = writable as { flush?: () => void };
  let writableError = monitorWritableError(writable);

  try {
    while (true) {
      writableError.throwIfClosed();
      let { done, value } = await writableError.race(reader.read());
      if (done) {
        writable.end();
        break;
      }

      writableError.throwIfClosed();
      let canContinueWriting = writable.write(value);
      if (typeof flushable.flush === 'function') {
        flushable.flush();
      }
      if (!canContinueWriting) {
        await waitForDrain(writable, writableError);
      }
    }
  } catch (error: unknown) {
    writable.destroy(error as Error);
    throw error;
  } finally {
    writableError.cleanup();
  }
}

export async function writeAsyncIterableToWritable(
  iterable: AsyncIterable<Uint8Array>,
  writable: Writable,
) {
  let writableError = monitorWritableError(writable);
  let iterator = iterable[Symbol.asyncIterator]();

  try {
    while (true) {
      writableError.throwIfClosed();
      let { done, value: chunk } = await writableError.race(iterator.next());
      if (done) break;

      writableError.throwIfClosed();
      let canContinueWriting = writable.write(chunk);
      if (!canContinueWriting) {
        await waitForDrain(writable, writableError);
      }
    }
    writable.end();
  } catch (error: unknown) {
    writable.destroy(error as Error);
    throw error;
  } finally {
    writableError.cleanup();
  }
}
"#;

// ---------------------------------------------------------------------------
// Fixture 3: Negative controls, broken waits, helpers, and unknown bounds
// ---------------------------------------------------------------------------

const CONTROLS_AND_ADVERSARIAL: &str = r#"
import type { Writable } from 'node:stream';
import { once } from 'node:events';

// Negative control: single non-loop write (harmless even if write() returns false).
export function singleFinalWrite(sink: Writable, payload: Uint8Array) {
  sink.write(payload);
  sink.end();
}

// Negative control: Web WritableStreamDefaultWriter (Promise-based .write()).
export async function webWriterLoop(src: ReadableStream<Uint8Array>, dest: WritableStream<Uint8Array>) {
  const reader = src.getReader();
  const writer = dest.getWriter();
  while (true) {
    const { done, value } = await reader.read();
    if (done) break;
    await writer.write(value);
  }
  await writer.close();
}

// Negative control: Buffer.write(str, offset) is not a stream sink.
export function fillBuffer(items: string[]) {
  const buf = Buffer.alloc(64);
  let offset = 0;
  for (const s of items) {
    offset += buf.write(s, offset);
  }
  return buf;
}

// Broken: registers 'drain' listener without awaiting it.
export async function unawaitedListener(src: AsyncIterable<Uint8Array>, out: Writable) {
  for await (const piece of src) {
    const ok = out.write(piece);
    if (!ok) {
      out.once('drain', () => {});
    }
  }
  out.end();
}

// Broken: awaits 'drain' on a different emitter than the sink written to.
export async function wrongEmitterWait(src: AsyncIterable<Uint8Array>, primary: Writable, secondary: Writable) {
  for await (const piece of src) {
    if (!primary.write(piece)) {
      await new Promise<void>(resolve => {
        secondary.once('drain', resolve);
      });
    }
  }
  primary.end();
}

// Broken: races 'drain' against a normally-resolving timer.
export async function timerRacedWait(src: AsyncIterable<Uint8Array>, out: Writable) {
  for await (const piece of src) {
    if (!out.write(piece)) {
      const drainP = new Promise<void>(resolve => {
        out.once('drain', resolve);
      });
      const timeoutP = new Promise<void>(resolve => {
        setTimeout(resolve, 100);
      });
      await Promise.race([drainP, timeoutP]);
    }
  }
  out.end();
}

// Clean: uses Node `events.once(sink, 'drain')`.
export async function eventsOnceDrain(src: AsyncIterable<Uint8Array>, out: Writable) {
  for await (const piece of src) {
    if (!out.write(piece)) {
      await once(out, 'drain');
    }
  }
  out.end();
}

// Clean: helper-wrapped write + drain wait.
async function writeChunkSafe(target: Writable, data: Uint8Array) {
  if (!target.write(data)) {
    await waitSink(target);
  }
}

function waitSink(target: Writable) {
  return new Promise<void>(resolve => {
    target.once('drain', resolve);
  });
}

export async function helperWrappedSafe(src: AsyncIterable<Uint8Array>, out: Writable) {
  for await (const piece of src) {
    await writeChunkSafe(out, piece);
  }
  out.end();
}

// Broken: helper-wrapped write called WITHOUT `await`!
export async function helperWrappedUnawaited(src: AsyncIterable<Uint8Array>, out: Writable) {
  for await (const piece of src) {
    writeChunkSafe(out, piece);
  }
  out.end();
}
"#;

const UNKNOWN_CASES: &str = r#"
import type { Writable } from 'node:stream';

declare function externalDrainHelper(w: Writable): Promise<void>;

// Unknown: custom callback service in .write(chunk, cb).
export async function callbackServicedWrite(src: AsyncIterable<Uint8Array>, out: Writable) {
  for await (const piece of src) {
    out.write(piece, () => {});
  }
  out.end();
}

// Unknown: unresolved external drain helper.
export async function externalWaitLoop(src: AsyncIterable<Uint8Array>, out: Writable) {
  for await (const piece of src) {
    if (!out.write(piece)) {
      await externalDrainHelper(out);
    }
  }
  out.end();
}

// Unknown: dynamic event name.
export async function dynamicEventWait(src: AsyncIterable<Uint8Array>, out: Writable, evName: string) {
  for await (const piece of src) {
    if (!out.write(piece)) {
      await new Promise<void>(resolve => {
        out.once(evName, resolve);
      });
    }
  }
  out.end();
}
"#;

const RENAMED_BROKEN: &str = r#"
import type { Writable } from 'node:stream';

export async function dispatchPayload(
  incoming: ReadableStream<Uint8Array>,
  channel: Writable,
) {
  const puller = incoming.getReader();
  while (true) {
    const step = await puller.read();
    if (step.done) break;
    channel.write(step.value);
  }
  channel.end();
}
"#;

const RENAMED_FIXED: &str = r#"
import type { Writable } from 'node:stream';

function guardFailure(ch: Writable) {
  let failFn!: (e: Error) => void;
  const failPromise = new Promise<never>((_, rej) => {
    failFn = rej;
  });
  ch.once('error', e => failFn(e));
  ch.once('close', () => failFn(new Error('closed')));
  return {
    join<T>(p: Promise<T>) {
      return Promise.race([p, failPromise]);
    },
  };
}

function pauseUntilReady(ch: Writable, guard: ReturnType<typeof guardFailure>) {
  const ready = new Promise<void>(ok => {
    const done = () => ok();
    ch.once('drain', done);
  });
  return guard.join(ready).finally(() => {});
}

export async function dispatchPayload(
  incoming: ReadableStream<Uint8Array>,
  channel: Writable,
) {
  const puller = incoming.getReader();
  const guard = guardFailure(channel);
  while (true) {
    const step = await guard.join(puller.read());
    if (step.done) break;
    const room = channel.write(step.value);
    if (!room) {
      await pauseUntilReady(channel, guard);
    }
  }
  channel.end();
}
"#;

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

fn metric<'a>(case: &'a Value, name: &str) -> Option<&'a str> {
    case["summary_metrics"].as_array()?.iter().find_map(|pair| (pair[0].as_str() == Some(name)).then(|| pair[1].as_str())?)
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

fn slopzero_with_threads(dir: &Path, threads: usize, args: &[&str]) -> std::process::Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_slopzero"));
    cmd.current_dir(dir).env("RAYON_NUM_THREADS", threads.to_string()).args(args);
    cmd.output().expect("slopzero failed to start")
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[test]
fn three_broken_loops_prove_exact_1092_of_1134_and_3996_premature_writes_peak_12() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"drain-broken","private":true,"type":"module"}"#);
    write(td.path(), "src/server-response.ts", SERVER_RESPONSE_BROKEN);
    write(td.path(), "src/dual-stream.ts", DUAL_WRITER_BROKEN);

    let out = slopzero(td.path(), &["--study", "drain", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["study"], "drain");
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 3, "expected 3 loops, got: {cases:#?}");

    let mut total_stalled = 0usize;
    let mut total_slow = 0usize;
    let mut total_premature = 0usize;
    let mut total_fast_clean = 0usize;
    let mut total_never_blocked = 0usize;
    let mut max_peak = 0usize;

    for c in cases {
        assert_eq!(c["status"], "witness", "case: {c}");
        assert!(c["interactive"].is_null(), "HTML card must render via interactive: None");
        assert_eq!(metric(c, "Slow-sink stalled runs"), Some("364/378"));
        assert_eq!(metric(c, "Premature writes"), Some("1332"));
        assert_eq!(metric(c, "Peak queued payload"), Some("12 bytes"));
        assert_eq!(metric(c, "Fast-sink controls"), Some("378/378 clean"));
        assert_eq!(metric(c, "Never-blocked controls"), Some("14/14 clean"));
        assert!(metric(c, "Product graph").unwrap().contains("unbounded-growth SCC"));
        assert!(c["input"].as_str().unwrap().contains("H = 1"));
        assert!(c["input"].as_str().unwrap().contains("[1, 1]"));

        total_stalled += 364;
        total_slow += 378;
        total_premature += 1332;
        total_fast_clean += 378;
        total_never_blocked += 14;
        max_peak = max_peak.max(12);
    }

    assert_eq!(
        (total_stalled, total_slow, total_premature, total_fast_clean, total_never_blocked, max_peak),
        (1_092, 1_134, 3_996, 1_134, 42, 12)
    );
}

#[test]
fn three_fixed_loops_prove_zero_of_1134_exhaustive_within_scope_and_peak_4() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"drain-fixed","private":true,"type":"module"}"#);
    write(td.path(), "src/server-response.ts", SERVER_RESPONSE_FIXED);
    write(td.path(), "src/dual-stream.ts", DUAL_WRITER_FIXED);

    let out = slopzero(td.path(), &["--study", "drain", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 3, "expected 3 fixed loops, got: {cases:#?}");

    for c in cases {
        assert_eq!(c["status"], "exhaustive_within_scope", "case: {c}");
        assert!(c["interactive"].is_null());
        assert_eq!(metric(c, "Slow-sink stalled runs"), Some("0/378"));
        assert_eq!(metric(c, "Premature writes"), Some("0"));
        assert_eq!(metric(c, "Peak queued payload"), Some("4 bytes"));
        assert_eq!(metric(c, "Fast-sink controls"), Some("378/378 clean"));
        assert_eq!(metric(c, "Never-blocked controls"), Some("14/14 clean"));
        assert!(metric(c, "Product graph").unwrap().contains("bounded queue"));
    }
}

#[test]
fn negative_controls_adversarial_waits_and_helper_wrapping() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"drain-controls","private":true,"type":"module"}"#);
    write(td.path(), "src/controls.ts", CONTROLS_AND_ADVERSARIAL);

    let out = slopzero(td.path(), &["--study", "drain", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = report["cases"].as_array().unwrap();

    // Negative controls (singleFinalWrite, webWriterLoop, fillBuffer) must produce NO cases!
    for forbidden in ["singleFinalWrite", "webWriterLoop", "fillBuffer"] {
        assert!(
            !cases.iter().any(|c| c["title"].as_str().unwrap().contains(forbidden)),
            "negative control `{forbidden}` should not be flagged: {cases:#?}"
        );
    }

    let find = |name: &str| -> &Value {
        cases
            .iter()
            .find(|c| c["title"].as_str().unwrap().contains(name))
            .unwrap_or_else(|| panic!("missing case for {name}; got: {cases:#?}"))
    };

    // Adversarial broken waits remain witnesses with 364/378 stalled runs.
    for broken in ["unawaitedListener", "wrongEmitterWait", "timerRacedWait", "helperWrappedUnawaited"] {
        let c = find(broken);
        assert_eq!(c["status"], "witness", "{broken} should be witness: {c}");
        assert_eq!(metric(c, "Slow-sink stalled runs"), Some("364/378"));
    }

    // Certified drains (events.once + awaited helper) prove 0/378 ExhaustiveWithinScope.
    for clean in ["eventsOnceDrain", "helperWrappedSafe"] {
        let c = find(clean);
        assert_eq!(c["status"], "exhaustive_within_scope", "{clean} should be exhaustive_within_scope: {c}");
        assert_eq!(metric(c, "Slow-sink stalled runs"), Some("0/378"));
        assert_eq!(metric(c, "Peak queued payload"), Some("4 bytes"));
    }
}

#[test]
fn unknown_callback_external_helper_and_dynamic_event_report_unknown() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"drain-unknown","private":true,"type":"module"}"#);
    write(td.path(), "src/unknown.ts", UNKNOWN_CASES);

    let out = slopzero(td.path(), &["--study", "drain", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 3, "expected 3 unknown cases, got: {cases:#?}");

    for c in cases {
        assert_eq!(c["status"], "unknown", "expected unknown: {c}");
        assert!(c["unknown_reason"].as_str().is_some_and(|r| !r.is_empty()));
    }
}

#[test]
fn renamed_identifiers_and_paths_prove_first_principles_without_hardcoding() {
    let td = repo(&[("src/alpha/omega.ts", RENAMED_BROKEN)]);
    let broken_out = slopzero(td.path(), &["--study", "drain", "--format", "json"]);
    assert_eq!(code(&broken_out), 0);
    let broken_rep: Value = serde_json::from_slice(&broken_out.stdout).unwrap();
    assert_eq!(broken_rep["cases"].as_array().unwrap().len(), 1);
    assert_eq!(broken_rep["cases"][0]["status"], "witness");
    assert_eq!(metric(&broken_rep["cases"][0], "Slow-sink stalled runs"), Some("364/378"));

    write(td.path(), "src/alpha/omega.ts", RENAMED_FIXED);
    commit(td.path(), "fix backpressure with renamed helpers");

    let diff_out = slopzero(td.path(), &["--diff", "main..HEAD", "--study", "drain", "--format", "json"]);
    assert_eq!(code(&diff_out), 0, "stderr: {}", String::from_utf8_lossy(&diff_out.stderr));
    let diff_rep: Value = serde_json::from_slice(&diff_out.stdout).unwrap();
    let c = &diff_rep["cases"][0];
    assert_eq!(c["status"], "exhaustive_within_scope", "case: {c}");
    assert_eq!(metric(c, "Slow-sink stalled runs"), Some("0/378"));
    assert_eq!(metric(c, "Peak queued payload"), Some("4 bytes"));
    let contrast = metric(c, "Diff contrast").expect("expected Diff contrast");
    assert!(
        contrast.contains("resolved: stalled runs dropped from 364/378") && contrast.contains("to 0/378"),
        "unexpected contrast: {contrast}"
    );
}

#[test]
fn diff_contrast_across_three_loops_and_formats_and_thread_determinism() {
    let td = repo(&[
        ("package.json", r#"{"name":"drain-diff","private":true,"type":"module"}"#),
        ("src/server-response.ts", SERVER_RESPONSE_BROKEN),
        ("src/dual-stream.ts", DUAL_WRITER_BROKEN),
    ]);

    write(td.path(), "src/server-response.ts", SERVER_RESPONSE_FIXED);
    write(td.path(), "src/dual-stream.ts", DUAL_WRITER_FIXED);
    commit(td.path(), "add drain backpressure waits");

    // Diff JSON
    let json_t1 = slopzero_with_threads(td.path(), 1, &["--diff", "main..HEAD", "--study", "drain", "--format", "json"]);
    let json_t4 = slopzero_with_threads(td.path(), 4, &["--diff", "main..HEAD", "--study", "drain", "--format", "json"]);
    assert_eq!(code(&json_t1), 0, "stderr: {}", String::from_utf8_lossy(&json_t1.stderr));
    assert_eq!(code(&json_t4), 0, "stderr: {}", String::from_utf8_lossy(&json_t4.stderr));
    let j1: Value = serde_json::from_slice(&json_t1.stdout).unwrap();
    let j4: Value = serde_json::from_slice(&json_t4.stdout).unwrap();
    assert_eq!(strip_timings(j1.clone()), strip_timings(j4), "1-vs-4 thread determinism failed");
    assert_eq!(j1["cases"].as_array().unwrap().len(), 3);
    for c in j1["cases"].as_array().unwrap() {
        assert_eq!(c["status"], "exhaustive_within_scope");
        assert!(metric(c, "Diff contrast").unwrap().contains("364/378 (1332 premature writes, peak 12 bytes) to 0/378"));
    }

    // Text format
    let text_out = slopzero(td.path(), &["--diff", "main..HEAD", "--study", "drain", "--format", "text"]);
    assert_eq!(code(&text_out), 0);
    let text = String::from_utf8(text_out.stdout).unwrap();
    assert!(text.contains("slopzero study (drain): 3 cases"), "text: {text}");
    assert!(text.contains("resolved: stalled runs dropped from 364/378"), "text: {text}");

    // HTML round-trip (renders cleanly via buildCard with interactive: null)
    let html_out = slopzero(td.path(), &["--diff", "main..HEAD", "--study", "drain", "--format", "html"]);
    assert_eq!(code(&html_out), 0);
    let html = String::from_utf8(html_out.stdout).unwrap();
    assert!(html.contains("buildCard"));
    let embedded = extract_script(&html, r#"<script type="application/json" id="slopzero-data">"#);
    let html_json: Value = serde_json::from_str(embedded).unwrap();
    assert_eq!(strip_timings(html_json), strip_timings(j1.clone()));

    // Compact HTML round-trip
    let compact_out = slopzero(td.path(), &["--diff", "main..HEAD", "--study", "drain", "--format", "html", "--compact"]);
    assert_eq!(code(&compact_out), 0);
    let compact = String::from_utf8(compact_out.stdout).unwrap();
    let gz = extract_script(&compact, r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#);
    assert_eq!(strip_timings(decode_gzip_base64_json(gz)), strip_timings(j1));

    // Included in `--study all`
    let all_out = slopzero(td.path(), &["--study", "all", "--format", "json"]);
    assert_eq!(code(&all_out), 0);
    let all_json: Value = serde_json::from_slice(&all_out.stdout).unwrap();
    let drain_in_all = all_json["cases"].as_array().unwrap().iter().filter(|c| c["study"] == "drain").count();
    assert_eq!(drain_in_all, 3);
}

#[test]
fn cross_file_helper_frame_cap_and_sink_cap() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"drain-caps","private":true,"type":"module"}"#);
    write(
        td.path(),
        "src/drain-util.ts",
        r#"
import type { Writable } from 'node:stream';
export function waitUntilDrained(sink: Writable): Promise<void> {
  return new Promise<void>(resolve => {
    sink.once('drain', resolve);
  });
}
"#,
    );
    write(
        td.path(),
        "src/pipe.ts",
        r#"
import type { Writable } from 'node:stream';
import { waitUntilDrained } from './drain-util';

export async function crossFileClean(src: AsyncIterable<Uint8Array>, out: Writable) {
  for await (const c of src) {
    if (!out.write(c)) {
      await waitUntilDrained(out);
    }
  }
  out.end();
}

function f1(w: Writable) { return f2(w); }
function f2(w: Writable) { return f3(w); }
function f3(w: Writable) { return f4(w); }
function f4(w: Writable) { return f5(w); }
function f5(w: Writable) { return f6(w); }
function f6(w: Writable) { return f7(w); }
function f7(w: Writable) { return f8(w); }
function f8(w: Writable) { return f9(w); }
function f9(w: Writable) { return new Promise<void>(r => w.once('drain', r)); }

export async function overFrameCap(src: AsyncIterable<Uint8Array>, out: Writable) {
  for await (const c of src) {
    if (!out.write(c)) {
      await f1(out);
    }
  }
  out.end();
}

export async function overSinkCap(
  src: AsyncIterable<Uint8Array>,
  s1: Writable,
  s2: Writable,
  s3: Writable,
  s4: Writable,
  s5: Writable,
) {
  for await (const c of src) {
    s1.write(c);
    s2.write(c);
    s3.write(c);
    s4.write(c);
    s5.write(c);
  }
}
"#,
    );

    let out = slopzero(td.path(), &["--study", "drain", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = report["cases"].as_array().unwrap();
    let find = |name: &str| -> &Value {
        cases
            .iter()
            .find(|c| c["title"].as_str().unwrap().contains(name))
            .unwrap_or_else(|| panic!("missing case for {name}; got: {cases:#?}"))
    };

    assert_eq!(find("crossFileClean")["status"], "exhaustive_within_scope");
    assert_eq!(find("overFrameCap")["status"], "unknown");
    assert_eq!(find("overSinkCap")["status"], "unknown");
}

#[test]
fn writable_need_drain_loop_guard_is_exhaustive_clean() {
    let td = tempfile::tempdir().unwrap();
    write(td.path(), "package.json", r#"{"name":"need-drain","private":true,"type":"module"}"#);
    write(
        td.path(),
        "src/watchers.ts",
        r#"
import type { ServerResponse } from 'node:http';

interface Log {
  from(next: number): { n: number; text: string } | undefined;
}
interface Viewer {
  res: ServerResponse;
  next: number;
}

export function pourCond(log: Log, viewer: Viewer): void {
  for (let line = log.from(viewer.next); line && !viewer.res.writableNeedDrain; line = log.from(viewer.next)) {
    viewer.res.write(line.text);
    viewer.next = line.n + 1;
  }
}

export function pourBodyBreak(log: Log, viewer: Viewer): void {
  while (true) {
    const line = log.from(viewer.next);
    if (!line) break;
    viewer.res.write(line.text);
    viewer.next = line.n + 1;
    if (viewer.res.writableNeedDrain) break;
  }
}
"#,
    );

    let out = slopzero(td.path(), &["--study", "drain", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 2, "expected 2 cases, got: {cases:#?}");
    for case in cases {
        assert_eq!(case["status"], "exhaustive_within_scope", "expected clean for {case:#?}");
    }
}
