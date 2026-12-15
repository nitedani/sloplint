//! End-to-end integration tests for `orphaned-response-completion`
//! (Default-ON Bounded Event-Product BFS Orphaned Response-Completion Prover).

mod support;

use serde_json::Value;
use std::process::Command;
use support::{assert_default_cli_proof_rule_roundtrip, commit, default_cli_proof_findings, json, repo, run_proof_study, write};
use tempfile::TempDir;

const RUN_TS: &str = r#"export const run = <TValue>(fn: () => TValue): TValue => fn();
"#;

const ABORT_ERROR_TS: &str = r#"export function isAbortError(err: unknown): boolean {
  return typeof err === 'object' && err !== null && (err as Record<string, unknown>)['name'] === 'AbortError';
}
"#;

const INCOMING_TO_REQUEST_TS: &str = r#"export interface IncomingReq {
  url?: string;
  method?: string;
  once(event: string, listener: (...args: unknown[]) => void): void;
  off(event: string, listener: (...args: unknown[]) => void): void;
}

export interface ServerRes {
  writableEnded: boolean;
  write(chunk: Uint8Array): boolean;
  end(): void;
  once(event: string, listener: (...args: unknown[]) => void): void;
  off(event: string, listener: (...args: unknown[]) => void): void;
}

export function incomingMessageToRequest(
  req: IncomingReq,
  res: ServerRes,
  _opts: { maxBodySize: number | null },
): Request {
  const ac = new AbortController();
  const onAbort = () => {
    res.off('close', onClose);
    req.off('aborted', onAbort);
    ac.abort();
  };
  const onClose = () => {
    if (res.writableEnded) {
      req.off('aborted', onAbort);
      return;
    }
    onAbort();
  };
  res.once('close', onClose);
  req.once('aborted', onAbort);
  return new Request('http://localhost/', { method: req.method ?? 'GET', signal: ac.signal });
}
"#;

const WRITE_RESPONSE_TS: &str = r#"import { isAbortError } from './abortError';
import type { ServerRes } from './incomingMessageToRequest';

async function writeResponseBody(opts: {
  res: ServerRes;
  signal: AbortSignal;
  body: ReadableStream<Uint8Array>;
}): Promise<void> {
  const writable = new WritableStream<Uint8Array>({
    write(chunk) {
      if (opts.res.write(chunk)) {
        return;
      }
      return new Promise<void>((resolve, reject) => {
        const cleanup = () => {
          opts.res.off('error', onError);
          opts.res.off('drain', onDrain);
          opts.res.off('close', onDrain);
        };
        const onError = (err: unknown) => {
          reject(err);
          cleanup();
        };
        const onDrain = () => {
          resolve();
          cleanup();
        };
        opts.res.once('error', onError);
        opts.res.once('drain', onDrain);
        opts.res.once('close', onDrain);
      });
    },
  });

  try {
    await opts.body.pipeTo(writable, { signal: opts.signal });
  } catch (err) {
    if (isAbortError(err)) {
      return;
    }
    throw err;
  }
}

export async function writeResponse(opts: {
  request: Request;
  response: Response;
  rawResponse: ServerRes;
}): Promise<void> {
  const { request, response, rawResponse } = opts;
  try {
    if (response.body) {
      await writeResponseBody({
        res: rawResponse,
        signal: request.signal,
        body: response.body,
      });
    }
  } finally {
    rawResponse.end();
  }
}
"#;

fn handler_ts(chain_tail: &str) -> String {
    format!(
        r#"import {{ incomingMessageToRequest, type IncomingReq, type ServerRes }} from './incomingMessageToRequest';
import {{ run }} from './run';
import {{ writeResponse }} from './writeResponse';

declare function resolveResponse(opts: {{ req: Request }}): Promise<Response>;
declare function internal_exceptionHandler(opts: HandlerOpts): (cause: unknown) => void;

export interface HandlerOpts {{
  req: IncomingReq;
  res: ServerRes;
  maxBodySize: number | null;
  middleware?: (req: IncomingReq, res: ServerRes, next: (err?: unknown) => void) => void;
}}

export function nodeHTTPRequestHandler(opts: HandlerOpts): Promise<void> {{
  return new Promise<void>((resolve) => {{
    const handleViaMiddleware = opts.middleware ?? ((_req, _res, next) => next());
    opts.res.once('finish', () => {{
      resolve();
    }});
    return handleViaMiddleware(opts.req, opts.res, (_err: unknown) => {{
      run(async () => {{
        const request = incomingMessageToRequest(opts.req, opts.res, {{ maxBodySize: opts.maxBodySize }});
        const response = await resolveResponse({{ req: request }});
        await writeResponse({{
          request,
          response,
          rawResponse: opts.res,
        }});
      }}).catch(internal_exceptionHandler(opts)){chain_tail};
    }});
  }});
}}
"#
    )
}

fn write_trpc_fixture(root: &std::path::Path, chain_tail: &str) {
    write(root, "package.json", r#"{"name":"trpc-http-demo","private":true,"type":"module"}"#);
    write(root, "src/run.ts", RUN_TS);
    write(root, "src/abortError.ts", ABORT_ERROR_TS);
    write(root, "src/incomingMessageToRequest.ts", INCOMING_TO_REQUEST_TS);
    write(root, "src/writeResponse.ts", WRITE_RESPONSE_TS);
    write(root, "src/nodeHTTPRequestHandler.ts", &handler_ts(chain_tail));
}

fn metric<'a>(case: &'a Value, name: &str) -> &'a str {
    case["summary_metrics"]
        .as_array()
        .expect("summary_metrics array")
        .iter()
        .find(|pair| pair[0].as_str() == Some(name))
        .and_then(|pair| pair[1].as_str())
        .unwrap_or_else(|| panic!("missing metric `{name}` in {case}"))
}

#[test]
fn trpc_parent_proves_94_of_157_and_fix_proves_zero() {
    let td_parent = TempDir::new().unwrap();
    write_trpc_fixture(td_parent.path(), "");

    let study = run_proof_study(td_parent.path(), "response-completion", None);
    let cases = study["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1, "expected 1 case: {study}");
    let case = &cases[0];
    assert_eq!(case["status"], "witness", "expected witness: {case}");
    assert_eq!(metric(case, "Orphaned histories"), "94/157");
    assert_eq!(metric(case, "Finish histories"), "63/63 settled");
    assert_eq!(metric(case, "Disconnect histories"), "94/94 pending");
    assert_eq!(metric(case, "Disconnect (idle)"), "63/63 pending");
    assert_eq!(metric(case, "Disconnect (blocked drain)"), "31/31 pending");
    let witness_input = case["input"].as_str().unwrap();
    assert!(witness_input.contains("disconnects before first write"), "expected shortest witness before first write, got: {witness_input}");

    // Default CLI with ZERO extra flags emits `orphaned-response-completion` across all formats & 1v4 threads.
    assert_default_cli_proof_rule_roundtrip(td_parent.path(), "orphaned-response-completion", None);

    // Fix 1: `.finally(resolve)` -> 0/157, ExhaustiveWithinScope, 0 CLI findings.
    let td_fix = TempDir::new().unwrap();
    write_trpc_fixture(td_fix.path(), ".finally(resolve)");
    let fix_study = run_proof_study(td_fix.path(), "response-completion", None);
    let fix_case = &fix_study["cases"][0];
    assert_eq!(fix_case["status"], "exhaustive_within_scope", "{fix_case}");
    assert_eq!(metric(fix_case, "Orphaned histories"), "0/157");
    assert_eq!(metric(fix_case, "Finish histories"), "63/63 settled");
    assert_eq!(metric(fix_case, "Disconnect histories"), "0/94 pending");

    let (_, fix_findings) = default_cli_proof_findings(td_fix.path(), "orphaned-response-completion", None);
    assert!(fix_findings.is_empty(), "expected 0 CLI findings on `.finally(resolve)` fix: {fix_findings:?}");

    // Safe control: `.finally(() => resolve())` -> 0/157, ExhaustiveWithinScope, 0 CLI findings.
    let td_closure = TempDir::new().unwrap();
    write_trpc_fixture(td_closure.path(), ".finally(() => resolve())");
    let closure_study = run_proof_study(td_closure.path(), "response-completion", None);
    assert_eq!(closure_study["cases"][0]["status"], "exhaustive_within_scope");
    assert_eq!(metric(&closure_study["cases"][0], "Orphaned histories"), "0/157");
    let (_, closure_findings) = default_cli_proof_findings(td_closure.path(), "orphaned-response-completion", None);
    assert!(closure_findings.is_empty(), "expected 0 CLI findings on `.finally(() => resolve())`: {closure_findings:?}");
}

#[test]
fn broken_mutations_uninvoked_finally_and_catch_resolve_leave_all_94_pending() {
    // Broken mutation 1: `.finally(() => resolve)` returns the resolver without calling it!
    let td_uninvoked = TempDir::new().unwrap();
    write_trpc_fixture(td_uninvoked.path(), ".finally(() => resolve)");
    let s1 = run_proof_study(td_uninvoked.path(), "response-completion", None);
    let c1 = &s1["cases"][0];
    assert_eq!(c1["status"], "witness", "{c1}");
    assert_eq!(metric(c1, "Orphaned histories"), "94/157");
    assert_eq!(metric(c1, "Finish histories"), "63/63 settled");
    assert_eq!(metric(c1, "Disconnect histories"), "94/94 pending");
    let (_, f1) = default_cli_proof_findings(td_uninvoked.path(), "orphaned-response-completion", None);
    assert_eq!(f1.len(), 1, "expected 1 finding for `.finally(() => resolve)`: {f1:?}");

    // Broken mutation 2: `.catch(resolve)` never runs because AbortError is swallowed & handled!
    let td_catch = TempDir::new().unwrap();
    write_trpc_fixture(td_catch.path(), ".catch(resolve)");
    let s2 = run_proof_study(td_catch.path(), "response-completion", None);
    let c2 = &s2["cases"][0];
    assert_eq!(c2["status"], "witness", "{c2}");
    assert_eq!(metric(c2, "Orphaned histories"), "94/157");
    assert_eq!(metric(c2, "Finish histories"), "63/63 settled");
    assert_eq!(metric(c2, "Disconnect histories"), "94/94 pending");
    let (_, f2) = default_cli_proof_findings(td_catch.path(), "orphaned-response-completion", None);
    assert_eq!(f2.len(), 1, "expected 1 finding for `.catch(resolve)`: {f2:?}");
}

#[test]
fn renamed_files_and_identifiers_preserve_exact_counts() {
    let rename = |s: &str| {
        s.replace("./incomingMessageToRequest", "./inbound")
            .replace("./writeResponse", "./outbound")
            .replace("./abortError", "./faults")
            .replace("./run", "./exec")
            .replace("{ run }", "{ exec }")
            .replace("nodeHTTPRequestHandler", "serveHttpStream")
            .replace("handleViaMiddleware", "invokePipeline")
            .replace("incomingMessageToRequest", "adaptInboundStream")
            .replace("writeResponseBody", "pumpPayload")
            .replace("writeResponse", "flushOutbound")
            .replace("internal_exceptionHandler", "makeFaultSink")
            .replace("isAbortError", "isCancelFault")
            .replace("rawResponse", "socketOut")
            .replace("resolve", "finishOuter")
            .replace("onDrain", "resumeWrite")
            .replace("onClose", "handleDrop")
            .replace("onAbort", "triggerCancel")
            .replace("run(", "exec(")
            .replace("const run =", "const exec =")
    };

    let td_bug = TempDir::new().unwrap();
    write(td_bug.path(), "package.json", r#"{"name":"renamed-demo","private":true,"type":"module"}"#);
    write(td_bug.path(), "src/exec.ts", &rename(RUN_TS));
    write(td_bug.path(), "src/faults.ts", &rename(ABORT_ERROR_TS));
    write(td_bug.path(), "src/inbound.ts", &rename(INCOMING_TO_REQUEST_TS));
    write(td_bug.path(), "src/outbound.ts", &rename(WRITE_RESPONSE_TS));
    write(td_bug.path(), "src/gateway.ts", &rename(&handler_ts("")));

    let s_bug = run_proof_study(td_bug.path(), "response-completion", None);
    assert_eq!(s_bug["cases"].as_array().unwrap().len(), 1);
    assert_eq!(s_bug["cases"][0]["status"], "witness");
    assert_eq!(metric(&s_bug["cases"][0], "Orphaned histories"), "94/157");
    let (_, f_bug) = default_cli_proof_findings(td_bug.path(), "orphaned-response-completion", None);
    assert_eq!(f_bug.len(), 1, "expected 1 finding after full rename: {f_bug:?}");

    let td_fix = TempDir::new().unwrap();
    write(td_fix.path(), "package.json", r#"{"name":"renamed-demo","private":true,"type":"module"}"#);
    write(td_fix.path(), "src/exec.ts", &rename(RUN_TS));
    write(td_fix.path(), "src/faults.ts", &rename(ABORT_ERROR_TS));
    write(td_fix.path(), "src/inbound.ts", &rename(INCOMING_TO_REQUEST_TS));
    write(td_fix.path(), "src/outbound.ts", &rename(WRITE_RESPONSE_TS));
    write(td_fix.path(), "src/gateway.ts", &rename(&handler_ts(".finally(resolve)")));

    let s_fix = run_proof_study(td_fix.path(), "response-completion", None);
    assert_eq!(s_fix["cases"][0]["status"], "exhaustive_within_scope");
    assert_eq!(metric(&s_fix["cases"][0], "Orphaned histories"), "0/157");
    let (_, f_fix) = default_cli_proof_findings(td_fix.path(), "orphaned-response-completion", None);
    assert!(f_fix.is_empty());
}

#[test]
fn diff_contrast_reports_resolution_and_regression() {
    let parent_handler = handler_ts("");
    let fixed_handler = handler_ts(".finally(resolve)");

    let td = repo(&[
        ("package.json", r#"{"name":"diff-demo","private":true,"type":"module"}"#),
        ("src/run.ts", RUN_TS),
        ("src/abortError.ts", ABORT_ERROR_TS),
        ("src/incomingMessageToRequest.ts", INCOMING_TO_REQUEST_TS),
        ("src/writeResponse.ts", WRITE_RESPONSE_TS),
        ("src/nodeHTTPRequestHandler.ts", &parent_handler),
    ]);
    write(td.path(), "src/nodeHTTPRequestHandler.ts", &fixed_handler);
    commit(td.path(), "fix orphaned completion");

    let diff_study = run_proof_study(td.path(), "response-completion", Some("main..HEAD"));
    let case = &diff_study["cases"][0];
    assert_eq!(case["status"], "exhaustive_within_scope");
    let diff_metric = metric(case, "Diff");
    assert!(diff_metric.contains("resolved: 94/157 -> 0/157"), "unexpected diff metric: {diff_metric}");
}

#[test]
fn unknown_blockers_emit_unknown_and_zero_cli_findings() {
    // 1. Intentional wait-for-successful-transmission-only contract (auxiliary field).
    let td_aux = TempDir::new().unwrap();
    write_trpc_fixture(td_aux.path(), "");
    let aux_src = handler_ts("")
        .replace("return new Promise<void>((resolve) => {", "const finished = new Promise<void>((resolve) => {")
        .replace("  });\n}", "  });\n  return { finished } as unknown as Promise<void>;\n}");
    write(td_aux.path(), "src/nodeHTTPRequestHandler.ts", &aux_src);
    let s_aux = run_proof_study(td_aux.path(), "response-completion", None);
    assert_eq!(s_aux["cases"][0]["status"], "unknown", "{s_aux}");
    let (_, f_aux) = default_cli_proof_findings(td_aux.path(), "orphaned-response-completion", None);
    assert!(f_aux.is_empty(), "Unknown auxiliary contract must emit 0 CLI findings: {f_aux:?}");

    // 2. Hidden / escaped resolver holder.
    let td_escape = TempDir::new().unwrap();
    write_trpc_fixture(td_escape.path(), "");
    let escaped_src = handler_ts("")
        .replace("opts.res.once('finish', () => {", "registerExternalResolver(resolve);\n    opts.res.once('finish', () => {");
    write(
        td_escape.path(),
        "src/nodeHTTPRequestHandler.ts",
        &format!("declare function registerExternalResolver(fn: () => void): void;\n{escaped_src}"),
    );
    let s_esc = run_proof_study(td_escape.path(), "response-completion", None);
    assert_eq!(s_esc["cases"][0]["status"], "unknown", "{s_esc}");
    let (_, f_esc) = default_cli_proof_findings(td_escape.path(), "orphaned-response-completion", None);
    assert!(f_esc.is_empty());

    // 3. Detached background work (`setTimeout`).
    let td_detached = TempDir::new().unwrap();
    write_trpc_fixture(td_detached.path(), "");
    let detached_src = handler_ts("").replace("return handleViaMiddleware(opts.req, opts.res, (_err: unknown) => {", "setTimeout(() => {");
    write(td_detached.path(), "src/nodeHTTPRequestHandler.ts", &detached_src);
    let s_det = run_proof_study(td_detached.path(), "response-completion", None);
    assert_eq!(s_det["cases"][0]["status"], "unknown", "{s_det}");
    let (_, f_det) = default_cli_proof_findings(td_detached.path(), "orphaned-response-completion", None);
    assert!(f_det.is_empty());

    // 4. Custom response semantics (patching `opts.res.end`).
    let td_custom = TempDir::new().unwrap();
    write_trpc_fixture(td_custom.path(), "");
    let custom_src =
        handler_ts("").replace("opts.res.once('finish', () => {", "opts.res.end = () => {};\n    opts.res.once('finish', () => {");
    write(td_custom.path(), "src/nodeHTTPRequestHandler.ts", &custom_src);
    let s_cus = run_proof_study(td_custom.path(), "response-completion", None);
    assert_eq!(s_cus["cases"][0]["status"], "unknown", "{s_cus}");
    let (_, f_cus) = default_cli_proof_findings(td_custom.path(), "orphaned-response-completion", None);
    assert!(f_cus.is_empty());

    // 5. Uncertain abort cleanup (unresolved predicate in catch).
    let td_uncertain = TempDir::new().unwrap();
    write_trpc_fixture(td_uncertain.path(), "");
    let uncertain_writer = WRITE_RESPONSE_TS.replace("if (isAbortError(err)) {", "if (shouldSuppressUnknownFault(err)) {");
    write(
        td_uncertain.path(),
        "src/writeResponse.ts",
        &format!("declare function shouldSuppressUnknownFault(e: unknown): boolean;\n{uncertain_writer}"),
    );
    let s_unc = run_proof_study(td_uncertain.path(), "response-completion", None);
    assert_eq!(s_unc["cases"][0]["status"], "unknown", "{s_unc}");
    let (_, f_unc) = default_cli_proof_findings(td_uncertain.path(), "orphaned-response-completion", None);
    assert!(f_unc.is_empty());

    // 6. Inner job that may never exit (drain waiter never wakes on `close` or `abort`).
    let td_hang = TempDir::new().unwrap();
    write_trpc_fixture(td_hang.path(), "");
    let hanging_writer = WRITE_RESPONSE_TS.replace("opts.res.once('close', onDrain);", "");
    write(td_hang.path(), "src/writeResponse.ts", &hanging_writer);
    let s_hang = run_proof_study(td_hang.path(), "response-completion", None);
    assert_eq!(s_hang["cases"][0]["status"], "unknown", "{s_hang}");
    let (_, f_hang) = default_cli_proof_findings(td_hang.path(), "orphaned-response-completion", None);
    assert!(f_hang.is_empty());

    // 7. Unproven middleware path (no default passthrough `?? ((_req, _res, next) => next())`).
    let td_mw = TempDir::new().unwrap();
    write_trpc_fixture(td_mw.path(), "");
    let no_default_mw = handler_ts("").replace(
        "const handleViaMiddleware = opts.middleware ?? ((_req, _res, next) => next());",
        "const handleViaMiddleware = opts.middleware!;",
    );
    write(td_mw.path(), "src/nodeHTTPRequestHandler.ts", &no_default_mw);
    let s_mw = run_proof_study(td_mw.path(), "response-completion", None);
    assert_eq!(s_mw["cases"][0]["status"], "unknown", "{s_mw}");
    let (_, f_mw) = default_cli_proof_findings(td_mw.path(), "orphaned-response-completion", None);
    assert!(f_mw.is_empty());
}

#[test]
fn thread_count_1_vs_4_produces_identical_findings() {
    let td = TempDir::new().unwrap();
    write_trpc_fixture(td.path(), "");

    let run_threads = |threads: &str| {
        let out = Command::new(env!("CARGO_BIN_EXE_slopzero"))
            .current_dir(td.path())
            .env("RAYON_NUM_THREADS", threads)
            .args(["--format", "json", "--fail-on", "none"])
            .output()
            .unwrap();
        assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
        let val: Value = serde_json::from_slice(&out.stdout).unwrap();
        let findings: Vec<Value> = val["findings"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|f| f["rule"].as_str() == Some("orphaned-response-completion"))
            .cloned()
            .collect();
        findings
    };

    let f1 = run_threads("1");
    let f4 = run_threads("4");
    assert_eq!(f1.len(), 1);
    assert_eq!(f1, f4, "1-thread vs 4-thread output must be byte-identical");

    // Also verify `--only orphaned-response-completion` works with zero extra flags.
    let (code_only, report_only) = json(td.path(), &["--only", "orphaned-response-completion", "--fail-on", "none"]);
    assert_eq!(code_only, 0);
    assert_eq!(report_only["findings"].as_array().unwrap().len(), 1);
}
