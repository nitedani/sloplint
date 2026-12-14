//! End-to-end integration tests for `--study wake` (Cancellation Deadlock / Closed-Wait Prover).

mod support;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;
use support::{code, commit, repo, slopzero, write};
use tempfile::TempDir;

const REQUEST_CONTEXT_TS: &str = r#"
export function createRequestContext(request: { signal: AbortSignal }) {
  const closeCallbacks: Array<() => void> = []
  let closed = false
  const fireClose = () => {
    if (closed) return
    closed = true
    for (const cb of closeCallbacks) cb()
  }
  const closeController = new AbortController()
  closeCallbacks.push(() => closeController.abort())

  let pendingCount = 0
  const trackPending = () => {
    pendingCount++
    let released = false
    return () => {
      if (released) return
      released = true
      if (--pendingCount === 0) fireClose()
    }
  }
  const markComplete = trackPending()
  request.signal.addEventListener('abort', markComplete, { once: true })

  return {
    abortSignal: request.signal,
    signal: closeController.signal,
    onClose(cb: () => void) {
      closeCallbacks.push(cb)
    },
    markComplete,
    trackPending,
  }
}
"#;

const ASYNC_GENERATOR_PRODUCER_TS: &str = r#"
export const asyncGeneratorReplacer = {
  createProducer(value: AsyncGenerator<unknown>) {
    const chunks = (async function* () {
      try {
        while (true) {
          const { done, value: chunk } = await value.next()
          if (done) break
          yield chunk
        }
      } finally {
        await value.return(undefined)
      }
    })()
    return {
      chunks,
      cancel: () => {
        chunks.return(undefined)
        value.return(undefined)
      },
    }
  },
}
"#;

const SERIALIZE_TS: &str = r#"
export function serializeResult(requestContext: any, streamingValues: any[], buildInlineResponseBody: any) {
  const onStreamComplete = requestContext.trackPending()
  requestContext.markComplete()
  return buildInlineResponseBody({
    streamingValues,
    abortSignal: requestContext.abortSignal,
    responseAbort: requestContext.responseAbort,
    onComplete: onStreamComplete,
  })
}
"#;

const TELEFUNC_BUGGY_STREAM_BODY_TS: &str = r#"
export function buildInlineResponseBody(runContext: any) {
  const { streamingValues, abortSignal, responseAbort, onComplete, useNodeStream } = runContext
  const producers = streamingValues.map((sv: any) => ({ producer: sv.createProducer(), index: sv.index }))

  let cancelled = false
  let drainResolve: (() => void) | null = null
  const wakeDrain = () => {
    const r = drainResolve
    drainResolve = null
    r?.()
  }
  let producersStopped = false
  const cancelProducers = () => {
    if (producersStopped) return
    producersStopped = true
    for (const { producer } of producers) producer.cancel()
    wakeDrain()
  }
  const onConsumerGone = () => {
    if (cancelled) return
    cancelled = true
    cancelProducers()
  }

  const sink = useNodeStream
    ? createPushReadable(onConsumerGone, wakeDrain)
    : createPushReadableStream(onConsumerGone, wakeDrain)

  const emit = async (frame: Uint8Array): Promise<void> => {
    if (cancelled) return
    if (!sink.push(frame)) await new Promise<void>((resolve) => (drainResolve = resolve))
  }

  type RaceEntry = {
    index: number
    iter: AsyncIterator<Uint8Array>
    pending: Promise<{ entry: RaceEntry; result: IteratorResult<Uint8Array> }>
  }
  const advance = (entry: RaceEntry) => {
    entry.pending = entry.iter.next().then((result) => ({ entry, result }))
  }

  void (async () => {
    abortSignal.addEventListener('abort', onConsumerGone, { once: true })
    try {
      const active: RaceEntry[] = []
      for (const { producer, index } of producers) {
        const entry: RaceEntry = { index, iter: producer.chunks, pending: null! }
        advance(entry)
        active.push(entry)
      }
      while (active.length > 0) {
        const { entry, result } = await Promise.race([responseAbort.errorPromise, ...active.map((e) => e.pending)])
        if (cancelled) return
        if (result.done) {
          active.splice(active.indexOf(entry), 1)
        } else {
          await emit(result.value)
          advance(entry)
        }
      }
    } finally {
      abortSignal.removeEventListener('abort', onConsumerGone)
      sink.close()
      onComplete()
    }
  })()

  return sink
}

declare function createPushReadable(onCancel: () => void, onDrain: () => void): any
declare function createPushReadableStream(onCancel: () => void, onDrain: () => void): any
"#;

const TELEFUNC_FIXED_STREAM_BODY_TS: &str = r#"
export function buildInlineResponseBody(runContext: any) {
  const { streamingValues, abortSignal, responseAbort, onComplete, useNodeStream } = runContext
  const producers = streamingValues.map((sv: any) => ({ producer: sv.createProducer(), index: sv.index }))

  let cancelled = false
  let resolveCancelled!: (value: { type: 'cancelled' }) => void
  const cancelledPromise = new Promise<{ type: 'cancelled' }>((resolve) => (resolveCancelled = resolve))
  let drainResolve: (() => void) | null = null
  const wakeDrain = () => {
    const r = drainResolve
    drainResolve = null
    r?.()
  }
  let producersStopped = false
  const cancelProducers = () => {
    if (producersStopped) return
    producersStopped = true
    for (const { producer } of producers) producer.cancel()
    wakeDrain()
  }
  const onConsumerGone = () => {
    if (cancelled) return
    cancelled = true
    resolveCancelled({ type: 'cancelled' })
    cancelProducers()
  }

  const sink = useNodeStream
    ? createPushReadable(onConsumerGone, wakeDrain)
    : createPushReadableStream(onConsumerGone, wakeDrain)

  const emit = async (frame: Uint8Array): Promise<void> => {
    if (cancelled) return
    if (!sink.push(frame)) await new Promise<void>((resolve) => (drainResolve = resolve))
  }

  type RaceEntry = {
    index: number
    iter: AsyncIterator<Uint8Array>
    pending: Promise<{ type: 'chunk'; entry: RaceEntry; result: IteratorResult<Uint8Array> }>
  }
  const advance = (entry: RaceEntry) => {
    entry.pending = entry.iter.next().then((result) => ({ type: 'chunk', entry, result }))
  }

  void (async () => {
    abortSignal.addEventListener('abort', onConsumerGone, { once: true })
    try {
      const active: RaceEntry[] = []
      for (const { producer, index } of producers) {
        const entry: RaceEntry = { index, iter: producer.chunks, pending: null! }
        advance(entry)
        active.push(entry)
      }
      while (active.length > 0) {
        const winner = await Promise.race([
          cancelledPromise,
          responseAbort.errorPromise,
          ...active.map((e) => e.pending),
        ])
        if (winner.type === 'cancelled' || cancelled) return
        const { entry, result } = winner
        if (result.done) {
          active.splice(active.indexOf(entry), 1)
        } else {
          await emit(result.value)
          advance(entry)
        }
      }
    } finally {
      abortSignal.removeEventListener('abort', onConsumerGone)
      sink.close()
      onComplete()
    }
  })()

  return sink
}

declare function createPushReadable(onCancel: () => void, onDrain: () => void): any
declare function createPushReadableStream(onCancel: () => void, onDrain: () => void): any
"#;

fn run_wake_json(dir: &std::path::Path, extra: &[&str]) -> Value {
    let mut args = vec!["--study", "wake", "--format", "json"];
    args.extend_from_slice(extra);
    let out = slopzero(dir, &args);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    serde_json::from_slice(&out.stdout).expect("valid JSON study report")
}

fn strip_timings(mut value: Value) -> Value {
    value["analysis_ms"] = serde_json::json!(0);
    value["study_ms"] = serde_json::json!(0);
    value
}

fn extract_script<'a>(html: &'a str, tag_open: &str) -> &'a str {
    html.split_once(tag_open).unwrap_or_else(|| panic!("missing {tag_open}")).1.split_once("</script>").unwrap().0
}

#[test]
fn telefunc_23da6e090_proves_8_of_8_stalls_and_synthesizes_wake_repair() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"telefunc-wake","private":true,"type":"module"}"#);
    write(td.path(), "src/requestContext.ts", REQUEST_CONTEXT_TS);
    write(td.path(), "src/async-generator.ts", ASYNC_GENERATOR_PRODUCER_TS);
    write(td.path(), "src/serialize.ts", SERIALIZE_TS);
    write(td.path(), "src/StreamingResponseBody.ts", TELEFUNC_BUGGY_STREAM_BODY_TS);

    let report = run_wake_json(td.path(), &[]);
    assert_eq!(report["study"], "wake");
    let cases = report["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1, "expected 1 wake case: {report}");

    let case = &cases[0];
    assert_eq!(case["study"], "wake");
    assert_eq!(case["status"], "witness", "case: {case}");
    assert!(case["unknown_reason"].is_null());

    // Explicit quiet-input assumption surfaced prominently.
    let assumptions = case["assumptions"].as_array().unwrap();
    assert!(
        assumptions
            .iter()
            .any(|a| a.as_str() == Some("quiet-input assumption: no further producer data event arrives after client disconnect")),
        "missing quiet-input assumption: {assumptions:?}"
    );

    // 2 sinks x 2 wake modes x 2 disconnect triggers (sink cancel/destroy + abort) = 8/8 stalled -> 0/8 after repair.
    let metrics: Vec<(&str, &str)> =
        case["summary_metrics"].as_array().unwrap().iter().map(|m| (m[0].as_str().unwrap(), m[1].as_str().unwrap())).collect();
    assert!(metrics.contains(&("Stalled cancellations", "8/8")), "metrics: {metrics:?}");
    assert!(metrics.contains(&("Normal controls", "4/4")), "metrics: {metrics:?}");
    assert!(metrics.contains(&("After wake repair", "0/8")), "metrics: {metrics:?}");

    // Interactive Wake Lab payload has Disconnect (quiet input), Normal update, and With wake repair.
    let interactive = &case["interactive"];
    assert_eq!(interactive["kind"], "wake");
    let scenarios = interactive["scenarios"].as_array().unwrap();
    assert_eq!(scenarios.len(), 3);
    assert_eq!(scenarios[0]["id"], "disconnect");
    assert_eq!(scenarios[0]["reaches_closed"], false);
    assert_eq!(scenarios[1]["id"], "normal");
    assert_eq!(scenarios[1]["reaches_closed"], true);
    assert_eq!(scenarios[2]["id"], "repaired");
    assert_eq!(scenarios[2]["reaches_closed"], true);
    assert!(!interactive["cycle"].as_array().unwrap().is_empty());
    assert!(interactive["repair_code"].as_str().unwrap().contains("cancelledPromise"));

    // `--study all` includes the wake witness.
    let all_out = slopzero(td.path(), &["--study", "all", "--format", "json"]);
    assert_eq!(code(&all_out), 0, "stderr: {}", String::from_utf8_lossy(&all_out.stderr));
    let all_json: Value = serde_json::from_slice(&all_out.stdout).unwrap();
    assert!(all_json["cases"].as_array().unwrap().iter().any(|c| c["study"] == "wake" && c["status"] == "witness"));

    // `--format html` and `--format html --compact` round-trip cleanly.
    let html_out = slopzero(td.path(), &["--study", "wake", "--format", "html"]);
    assert_eq!(code(&html_out), 0, "stderr: {}", String::from_utf8_lossy(&html_out.stderr));
    let html = String::from_utf8(html_out.stdout).unwrap();
    assert!(html.contains("buildWakeLab"), "expected buildWakeLab renderer in HTML bundle");
    let embedded = extract_script(&html, r#"<script type="application/json" id="slopzero-data">"#);
    let parsed_html: Value = serde_json::from_str(embedded).unwrap();
    assert_eq!(strip_timings(parsed_html), strip_timings(report.clone()));

    let compact_out = slopzero(td.path(), &["--study", "wake", "--format", "html", "--compact"]);
    assert_eq!(code(&compact_out), 0, "stderr: {}", String::from_utf8_lossy(&compact_out.stderr));
    let compact = String::from_utf8(compact_out.stdout).unwrap();
    let gz = extract_script(&compact, r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#);
    let decoded: Value = serde_json::from_reader(GzDecoder::new(STANDARD.decode(gz).unwrap().as_slice())).unwrap();
    assert_eq!(strip_timings(decoded), strip_timings(report));
}

#[test]
fn telefunc_c088d24fb_fix_proves_zero_stalls_exhaustive_within_scope() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"telefunc-fixed","private":true,"type":"module"}"#);
    write(td.path(), "src/requestContext.ts", REQUEST_CONTEXT_TS);
    write(td.path(), "src/async-generator.ts", ASYNC_GENERATOR_PRODUCER_TS);
    write(td.path(), "src/serialize.ts", SERIALIZE_TS);
    write(td.path(), "src/StreamingResponseBody.ts", TELEFUNC_FIXED_STREAM_BODY_TS);

    let report = run_wake_json(td.path(), &[]);
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected 1 case: {report}");
    let case = &cases[0];
    assert_eq!(case["status"], "exhaustive_within_scope", "case: {case}");
    assert_eq!(case["interactive"]["scenarios"][0]["reaches_closed"], true);
    assert_eq!(case["interactive"]["scenarios"][1]["reaches_closed"], true);
    let metrics: Vec<(&str, &str)> =
        case["summary_metrics"].as_array().unwrap().iter().map(|m| (m[0].as_str().unwrap(), m[1].as_str().unwrap())).collect();
    assert!(metrics.contains(&("Stalled cancellations", "0/8")), "metrics: {metrics:?}");
    assert!(metrics.contains(&("Normal controls", "4/4")), "metrics: {metrics:?}");
}

#[test]
fn diff_mode_contrasts_base_vs_head_cancellation_reachability() {
    let td = repo(&[
        ("src/requestContext.ts", REQUEST_CONTEXT_TS),
        ("src/async-generator.ts", ASYNC_GENERATOR_PRODUCER_TS),
        ("src/serialize.ts", SERIALIZE_TS),
        ("src/StreamingResponseBody.ts", TELEFUNC_BUGGY_STREAM_BODY_TS),
    ]);
    write(td.path(), "src/StreamingResponseBody.ts", TELEFUNC_FIXED_STREAM_BODY_TS);
    commit(td.path(), "race cancellation promise on disconnect");

    let report = run_wake_json(td.path(), &["--diff", "main..HEAD"]);
    assert!(report["base"].is_string());
    assert!(report["head"].is_string());
    let case = &report["cases"][0];
    assert_eq!(case["status"], "exhaustive_within_scope", "case: {case}");
    let metrics: Vec<(&str, &str)> =
        case["summary_metrics"].as_array().unwrap().iter().map(|m| (m[0].as_str().unwrap(), m[1].as_str().unwrap())).collect();
    assert!(metrics.iter().any(|(k, v)| *k == "Diff" && v.starts_with("fixed (")), "metrics: {metrics:?}");
}

#[test]
fn negative_controls_abort_timeout_reject_prepull_holds_and_interruptible_reader() {
    // 1. Race already includes an abort contestant (independent rejecting winner wired to abort).
    {
        let td = TempDir::new().unwrap();
        write(
            td.path(),
            "src/abort-race.ts",
            r#"
export async function pumpWithAbortReject(
  iter: AsyncGenerator<string>,
  abortSignal: AbortSignal,
  onComplete: () => void,
) {
  const onAbort = new Promise<never>((_, reject) => {
    abortSignal.addEventListener('abort', () => reject(new Error('aborted')), { once: true })
  })
  try {
    while (true) {
      const res = await Promise.race([onAbort, iter.next()])
      if (res.done) break
    }
  } finally {
    onComplete()
  }
}
"#,
        );
        let report = run_wake_json(td.path(), &[]);
        assert_eq!(report["cases"][0]["status"], "exhaustive_within_scope", "abort-race: {report}");
    }

    // 2. Race includes an unmanaged external timeout -> Unknown with explicit unknown_reason.
    {
        let td = TempDir::new().unwrap();
        write(
            td.path(),
            "src/timeout-race.ts",
            r#"
export async function pumpWithTimeout(
  iter: AsyncGenerator<string>,
  abortSignal: AbortSignal,
  onComplete: () => void,
) {
  abortSignal.addEventListener('abort', () => {
    void iter.return(undefined)
  }, { once: true })
  try {
    while (true) {
      const timer = new Promise<'timeout'>((resolve) => setTimeout(() => resolve('timeout'), 5000))
      const res = await Promise.race([timer, iter.next()])
      if (res === 'timeout' || res.done) break
    }
  } finally {
    onComplete()
  }
}
"#,
        );
        let report = run_wake_json(td.path(), &[]);
        assert_eq!(report["cases"][0]["status"], "unknown", "timeout-race: {report}");
        assert!(report["cases"][0]["unknown_reason"].as_str().unwrap().contains("timer"), "timeout unknown_reason: {report}");
    }

    // 3. Cancellation before first pull with pre-pull guard + abort race -> ExhaustiveWithinScope.
    {
        let td = TempDir::new().unwrap();
        write(
            td.path(),
            "src/pre-pull.ts",
            r#"
export async function pumpWithPrecheck(
  iter: AsyncGenerator<string>,
  abortSignal: AbortSignal,
  onComplete: () => void,
) {
  const abortPromise = new Promise<'aborted'>((resolve) => {
    abortSignal.addEventListener('abort', () => resolve('aborted'), { once: true })
  })
  try {
    if (abortSignal.aborted) return
    while (true) {
      const res = await Promise.race([abortPromise, iter.next()])
      if (res === 'aborted' || res.done) break
    }
  } finally {
    onComplete()
  }
}
"#,
        );
        let report = run_wake_json(td.path(), &[]);
        let case = &report["cases"][0];
        assert_eq!(case["status"], "exhaustive_within_scope", "pre-pull: {report}");
        assert!(
            case["observations"].as_array().unwrap().iter().any(|o| o.as_str().unwrap().contains("Pre-pull")),
            "expected pre-pull observation: {case}"
        );
    }

    // 4. Two pending holds where second hold is managed outside this pump's finally -> Unknown.
    {
        let td = TempDir::new().unwrap();
        write(td.path(), "src/requestContext.ts", REQUEST_CONTEXT_TS);
        write(
            td.path(),
            "src/two-holds.ts",
            r#"
export function runWithTwoHolds(requestContext: any, iter: AsyncGenerator<string>) {
  const releaseMain = requestContext.trackPending()
  const releaseSideChannel = requestContext.trackPending()
  requestContext.markComplete()
  return { side: releaseSideChannel, run: pumpMain(iter, requestContext.abortSignal, releaseMain) }
}

export async function pumpMain(
  iter: AsyncGenerator<string>,
  abortSignal: AbortSignal,
  onComplete: () => void,
) {
  let resolveCancelled!: () => void
  const cancelledPromise = new Promise<void>((resolve) => (resolveCancelled = resolve))
  const onAbort = () => {
    resolveCancelled()
    void iter.return(undefined)
  }
  abortSignal.addEventListener('abort', onAbort, { once: true })
  try {
    while (true) {
      const winner = await Promise.race([cancelledPromise, iter.next()])
      if (!winner || winner.done) break
    }
  } finally {
    onComplete()
  }
}
"#,
        );
        let report = run_wake_json(td.path(), &[]);
        let case = &report["cases"][0];
        assert_eq!(case["status"], "unknown", "two-holds: {report}");
        assert!(case["unknown_reason"].as_str().unwrap().contains("releaseSideChannel"), "expected extra hold in unknown_reason: {case}");
    }

    // 5. Interruptible non-generator source (`ReadableStreamDefaultReader` + `reader.cancel()`).
    {
        let td = TempDir::new().unwrap();
        write(
            td.path(),
            "src/interruptible.ts",
            r#"
export async function pumpReadableStream(
  stream: ReadableStream<Uint8Array>,
  abortSignal: AbortSignal,
  onComplete: () => void,
) {
  const reader = stream.getReader()
  abortSignal.addEventListener('abort', () => {
    void reader.cancel()
  }, { once: true })
  try {
    while (true) {
      const { done } = await reader.read()
      if (done) break
    }
  } finally {
    onComplete()
  }
}
"#,
        );
        let report = run_wake_json(td.path(), &[]);
        assert_eq!(report["cases"][0]["status"], "exhaustive_within_scope", "interruptible: {report}");
    }

    // 6. Opaque external iterator (not AsyncGenerator and not interruptible reader) -> Unknown.
    {
        let td = TempDir::new().unwrap();
        write(
            td.path(),
            "src/opaque.ts",
            r#"
declare function createOpaqueSource(): { next(): Promise<{ done: boolean }>; cancel(): void }

export async function pumpOpaque(abortSignal: AbortSignal, onComplete: () => void) {
  const source = createOpaqueSource()
  abortSignal.addEventListener('abort', () => {
    source.cancel()
  }, { once: true })
  try {
    while (true) {
      const res = await source.next()
      if (res.done) break
    }
  } finally {
    onComplete()
  }
}
"#,
        );
        let report = run_wake_json(td.path(), &[]);
        assert_eq!(report["cases"][0]["status"], "unknown", "opaque: {report}");
        assert!(report["cases"][0]["unknown_reason"].as_str().unwrap().contains("opaque"), "opaque unknown_reason: {report}");
    }
}
