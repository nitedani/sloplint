//! End-to-end integration tests for `--study bodies` (Response-Body Ownership & Cancellation Prover).

mod support;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;
use support::{code, commit, repo, slopzero, write};
use tempfile::TempDir;

const BROKEN_REDIRECTS_TS: &str = r#"
const MAX_REDIRECTS = 10

export async function fetchWithValidatedRedirects({
  url,
  maxRedirects = MAX_REDIRECTS,
}: {
  url: string
  maxRedirects?: number
}): Promise<Response> {
  let currentUrl = url
  for (let redirectCount = 0; redirectCount <= maxRedirects; redirectCount++) {
    const response = await fetch(currentUrl, { redirect: 'manual' })
    const location = response.headers.get('location')
    if (response.status >= 300 && response.status < 400 && location) {
      currentUrl = new URL(location, currentUrl).toString()
      continue
    }
    return response
  }
  throw new Error('Too many redirects')
}
"#;

const BROKEN_DOWNLOAD_BLOB_TS: &str = r#"
import { fetchWithValidatedRedirects } from './fetch-with-validated-redirects'
import { readResponseWithSizeLimit } from './read-response-with-size-limit'

export async function downloadBlob(url: string, maxBytes = 1024): Promise<Blob> {
  try {
    const response = await fetchWithValidatedRedirects({ url })
    if (!response.ok) {
      throw new Error(`HTTP ${response.status}`)
    }
    const data = await readResponseWithSizeLimit({ response, url, maxBytes })
    const contentType = response.headers.get('content-type') ?? undefined
    return new Blob([data], contentType ? { type: contentType } : undefined)
  } catch (error) {
    throw error
  }
}
"#;

const BROKEN_READ_SIZE_LIMIT_TS: &str = r#"
export async function readResponseWithSizeLimit({
  response,
  maxBytes,
}: {
  response: Response
  url: string
  maxBytes: number
}): Promise<Uint8Array> {
  const contentLength = response.headers.get('content-length')
  if (contentLength != null) {
    const length = parseInt(contentLength, 10)
    if (!isNaN(length) && length > maxBytes) {
      throw new Error('Content-Length exceeded limit')
    }
  }
  const body = response.body
  if (body == null) {
    return new Uint8Array(0)
  }
  const reader = body.getReader()
  const chunks: Uint8Array[] = []
  let totalBytes = 0
  try {
    while (true) {
      const { done, value } = await reader.read()
      if (done) {
        break
      }
      totalBytes += value.length
      if (totalBytes > maxBytes) {
        throw new Error('Stream exceeded limit')
      }
      chunks.push(value)
    }
  } finally {
    try {
      await reader.cancel()
    } finally {
      reader.releaseLock()
    }
  }
  const result = new Uint8Array(totalBytes)
  let offset = 0
  for (const chunk of chunks) {
    result.set(chunk, offset)
    offset += chunk.length
  }
  return result
}
"#;

const CANCEL_HELPER_TS: &str = r#"
export async function cancelResponseBody(response: Response): Promise<void> {
  try {
    await response.body?.cancel()
  } catch {
    // Ignore cancel errors so the primary rejection survives.
  }
}
"#;

const FIXED_REDIRECTS_TS: &str = r#"
import { cancelResponseBody } from './cancel-response-body'

const MAX_REDIRECTS = 10

export async function fetchWithValidatedRedirects({
  url,
  maxRedirects = MAX_REDIRECTS,
}: {
  url: string
  maxRedirects?: number
}): Promise<Response> {
  let currentUrl = url
  for (let redirectCount = 0; redirectCount <= maxRedirects; redirectCount++) {
    const response = await fetch(currentUrl, { redirect: 'manual' })
    const location = response.headers.get('location')
    if (response.status >= 300 && response.status < 400 && location) {
      await cancelResponseBody(response)
      currentUrl = new URL(location, currentUrl).toString()
      continue
    }
    return response
  }
  throw new Error('Too many redirects')
}
"#;

const FIXED_DOWNLOAD_BLOB_TS: &str = r#"
import { cancelResponseBody } from './cancel-response-body'
import { fetchWithValidatedRedirects } from './fetch-with-validated-redirects'
import { readResponseWithSizeLimit } from './read-response-with-size-limit'

export async function downloadBlob(url: string, maxBytes = 1024): Promise<Blob> {
  try {
    const response = await fetchWithValidatedRedirects({ url })
    if (!response.ok) {
      await cancelResponseBody(response)
      throw new Error(`HTTP ${response.status}`)
    }
    const data = await readResponseWithSizeLimit({ response, url, maxBytes })
    const contentType = response.headers.get('content-type') ?? undefined
    return new Blob([data], contentType ? { type: contentType } : undefined)
  } catch (error) {
    throw error
  }
}
"#;

const FIXED_READ_SIZE_LIMIT_TS: &str = r#"
import { cancelResponseBody } from './cancel-response-body'

export async function readResponseWithSizeLimit({
  response,
  maxBytes,
}: {
  response: Response
  url: string
  maxBytes: number
}): Promise<Uint8Array> {
  const contentLength = response.headers.get('content-length')
  if (contentLength != null) {
    const length = parseInt(contentLength, 10)
    if (!isNaN(length) && length > maxBytes) {
      await cancelResponseBody(response)
      throw new Error('Content-Length exceeded limit')
    }
  }
  const body = response.body
  if (body == null) {
    return new Uint8Array(0)
  }
  const reader = body.getReader()
  const chunks: Uint8Array[] = []
  let totalBytes = 0
  try {
    while (true) {
      const { done, value } = await reader.read()
      if (done) {
        break
      }
      totalBytes += value.length
      if (totalBytes > maxBytes) {
        throw new Error('Stream exceeded limit')
      }
      chunks.push(value)
    }
  } finally {
    try {
      await reader.cancel()
    } finally {
      reader.releaseLock()
    }
  }
  return new Uint8Array(totalBytes)
}
"#;

const INLINE_CATCH_FIXED_TS: &str = r#"
export async function pullResource(url: string, limit: number): Promise<Uint8Array> {
  let target = url
  let finalResp: Response | null = null
  for (let hop = 0; hop < 5; hop++) {
    const r = await fetch(target, { redirect: 'manual' })
    const next = r.headers.get('location')
    if (r.status >= 300 && r.status < 400 && next) {
      await r.body?.cancel().catch(() => {})
      target = new URL(next, target).toString()
      continue
    }
    finalResp = r
    break
  }
  if (!finalResp) throw new Error('hops exhausted')
  if (!finalResp.ok) {
    await finalResp.body?.cancel().catch(() => {})
    throw new Error('status error')
  }
  const cl = finalResp.headers.get('content-length')
  if (cl != null && parseInt(cl, 10) > limit) {
    await finalResp.body?.cancel().catch(() => {})
    throw new Error('header limit')
  }
  if (finalResp.body == null) {
    return new Uint8Array(0)
  }
  const rd = finalResp.body.getReader()
  let total = 0
  try {
    while (true) {
      const { done, value } = await rd.read()
      if (done) break
      total += value.length
      if (total > limit) throw new Error('chunk limit')
    }
  } finally {
    try {
      await rd.cancel()
    } finally {
      rd.releaseLock()
    }
  }
  return new Uint8Array(total)
}
"#;

fn extract_script<'a>(html: &'a str, tag_open: &str) -> &'a str {
    html.split_once(tag_open).unwrap_or_else(|| panic!("missing {tag_open}")).1.split_once("</script>").unwrap().0
}

fn decode_gzip_base64_json(encoded: &str) -> Value {
    let gz = STANDARD.decode(encoded).expect("valid base64");
    serde_json::from_reader(GzDecoder::new(gz.as_slice())).expect("valid gzipped JSON")
}

fn strip_timings(mut value: Value) -> Value {
    value["analysis_ms"] = serde_json::json!(0);
    value["study_ms"] = serde_json::json!(0);
    value
}

#[test]
fn proves_exact_76_of_76_and_34_of_40_on_multifile_redirect_status_size_pipeline() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"bodies-fixture","private":true,"type":"module"}"#);
    write(td.path(), "src/fetch-with-validated-redirects.ts", BROKEN_REDIRECTS_TS);
    write(td.path(), "src/download-blob.ts", BROKEN_DOWNLOAD_BLOB_TS);
    write(td.path(), "src/read-response-with-size-limit.ts", BROKEN_READ_SIZE_LIMIT_TS);

    let out = slopzero(td.path(), &["--study", "bodies", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["study"], "bodies");

    let cases = report["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1, "expected 1 composed pipeline case: {report}");
    let case = &cases[0];
    assert_eq!(case["study"], "bodies");
    assert_eq!(case["status"], "witness");

    let lab = &case["interactive"];
    assert_eq!(lab["kind"], "bodies");
    assert_eq!(lab["traces_total"], 40);
    assert_eq!(lab["traces_affected"], 34);
    assert_eq!(lab["direct_controls_total"], 6);
    assert_eq!(lab["direct_controls_clean"], 6);
    assert_eq!(lab["obligations_required"], 76);
    assert_eq!(lab["obligations_unattempted"], 76);
    assert_eq!(lab["primary_errors_masked"], 0);
    assert_eq!(lab["obligations"]["redirect_discarded"]["required"], 60);
    assert_eq!(lab["obligations"]["redirect_discarded"]["unattempted"], 60);
    assert_eq!(lab["obligations"]["status_rejected"]["required"], 8);
    assert_eq!(lab["obligations"]["status_rejected"]["unattempted"], 8);
    assert_eq!(lab["obligations"]["header_limit_rejected"]["required"], 8);
    assert_eq!(lab["obligations"]["header_limit_rejected"]["unattempted"], 8);

    // Also included under `--study all`.
    let all_out = slopzero(td.path(), &["--study", "all", "--format", "json"]);
    assert_eq!(code(&all_out), 0);
    let all_report: Value = serde_json::from_slice(&all_out.stdout).unwrap();
    assert!(all_report["cases"].as_array().unwrap().iter().any(|c| c["study"] == "bodies"), "expected bodies case in --study all");
}

#[test]
fn renamed_files_and_identifiers_produce_identical_76_of_76_proof() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"renamed-bodies","private":true,"type":"module"}"#);
    write(
        td.path(),
        "src/a.ts",
        r#"
export async function x1(u: string): Promise<Response> {
  let cur = u
  for (let i = 0; i < 6; i++) {
    const r = await fetch(cur, { redirect: 'manual' })
    const loc = r.headers.get('location')
    if (r.status >= 300 && r.status < 400 && loc) {
      cur = loc
      continue
    }
    return r
  }
  throw new Error('limit')
}
"#,
    );
    write(
        td.path(),
        "src/b.ts",
        r#"
export async function x3({ payload, cap }: { payload: Response; cap: number }): Promise<Uint8Array> {
  const h = payload.headers.get('content-length')
  if (h != null) {
    const n = Number(h)
    if (!Number.isNaN(n) && n > cap) {
      throw new Error('too big')
    }
  }
  const s = payload.body
  if (!s) return new Uint8Array(0)
  const rd = s.getReader()
  let acc = 0
  try {
    while (true) {
      const { done, value } = await rd.read()
      if (done) break
      acc += value.length
      if (acc > cap) throw new Error('chunk')
    }
  } finally {
    try {
      await rd.cancel()
    } finally {
      rd.releaseLock()
    }
  }
  return new Uint8Array(acc)
}
"#,
    );
    write(
        td.path(),
        "src/c.ts",
        r#"
import { x1 } from './a'
import { x3 } from './b'

export async function x2(u: string, cap: number): Promise<Uint8Array> {
  const res = await x1(u)
  if (!res.ok) throw new Error('bad')
  return await x3({ payload: res, cap })
}
"#,
    );

    let out = slopzero(td.path(), &["--study", "bodies", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1);
    assert_eq!(cases[0]["status"], "witness");
    let lab = &cases[0]["interactive"];
    assert_eq!(lab["traces_total"], 40);
    assert_eq!(lab["traces_affected"], 34);
    assert_eq!(lab["obligations_required"], 76);
    assert_eq!(lab["obligations_unattempted"], 76);
    assert_eq!(lab["direct_controls_clean"], 6);
}

#[test]
fn fixed_multifile_and_inline_catch_pipelines_prove_exhaustive_within_scope() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"fixed-bodies","private":true,"type":"module"}"#);
    write(td.path(), "src/cancel-response-body.ts", CANCEL_HELPER_TS);
    write(td.path(), "src/fetch-with-validated-redirects.ts", FIXED_REDIRECTS_TS);
    write(td.path(), "src/download-blob.ts", FIXED_DOWNLOAD_BLOB_TS);
    write(td.path(), "src/read-response-with-size-limit.ts", FIXED_READ_SIZE_LIMIT_TS);
    write(td.path(), "src/inline.ts", INLINE_CATCH_FIXED_TS);

    let out = slopzero(td.path(), &["--study", "bodies", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 2, "expected 2 clean cases: {report}");

    for case in cases {
        assert_eq!(case["status"], "exhaustive_within_scope", "expected clean case: {case}");
        let lab = &case["interactive"];
        assert_eq!(lab["traces_total"], 40);
        assert_eq!(lab["traces_affected"], 0);
        assert_eq!(lab["obligations_required"], 76);
        assert_eq!(lab["obligations_unattempted"], 0);
        assert_eq!(lab["primary_errors_masked"], 0);
        assert_eq!(lab["direct_controls_clean"], 6);
    }
}

#[test]
fn clean_negative_controls_and_release_lock_only_leak() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"controls-bodies","private":true,"type":"module"}"#);
    write(
        td.path(),
        "src/controls.ts",
        r#"
export async function directJson(url: string) {
  const response = await fetch(url)
  return await response.json()
}

export async function nullBodyEarlyExit(url: string): Promise<string> {
  const response = await fetch(url)
  if (response.body == null) return ''
  return await response.text()
}

export async function finallyCancelAllThrows(url: string): Promise<string> {
  const response = await fetch(url)
  let consumed = false
  try {
    if (!response.ok) throw new Error('status')
    const text = await response.text()
    consumed = true
    return text
  } finally {
    if (!consumed) {
      await response.body?.cancel().catch(() => {})
    }
  }
}

export async function releaseLockOnlyLeaks(url: string, maxBytes: number): Promise<number> {
  const response = await fetch(url)
  if (!response.body) return 0
  const reader = response.body.getReader()
  let total = 0
  try {
    while (true) {
      const { done, value } = await reader.read()
      if (done) break
      total += value.length
      if (total > maxBytes) throw new Error('too big')
    }
  } finally {
    reader.releaseLock()
  }
  return total
}

export async function uncaughtCancelMasksPrimaryError(url: string): Promise<string> {
  const response = await fetch(url)
  if (!response.ok) {
    await response.body?.cancel()
    throw new Error('http failure')
  }
  return await response.text()
}
"#,
    );

    let out = slopzero(td.path(), &["--study", "bodies", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = report["cases"].as_array().unwrap();
    let find = |name: &str| {
        cases.iter().find(|c| c["interactive"]["entry_name"] == name).unwrap_or_else(|| panic!("missing case {name} in {report}"))
    };

    assert_eq!(find("directJson")["status"], "exhaustive_within_scope");
    assert_eq!(find("nullBodyEarlyExit")["status"], "exhaustive_within_scope");
    assert_eq!(find("finallyCancelAllThrows")["status"], "exhaustive_within_scope");

    let release_only = find("releaseLockOnlyLeaks");
    assert_eq!(release_only["status"], "witness", "releaseLock()-only must leak: {release_only}");
    assert!(
        release_only["interactive"]["obligations_unattempted"].as_u64().unwrap() > 0,
        "expected unattempted cancellation for releaseLock()-only: {release_only}"
    );

    let masked = find("uncaughtCancelMasksPrimaryError");
    assert_eq!(masked["status"], "witness", "uncaught cancel rejection must be witness: {masked}");
    assert_eq!(masked["interactive"]["obligations_unattempted"], 0);
    assert!(masked["interactive"]["primary_errors_masked"].as_u64().unwrap() > 0, "expected masked primary error count > 0: {masked}");
}

#[test]
fn reports_unknown_on_tee_and_opaque_external_adapter() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"opaque-bodies","private":true,"type":"module"}"#);
    write(
        td.path(),
        "src/opaque.ts",
        r#"
import { externalSink } from 'some-external-pkg'

export async function splitWithTee(url: string) {
  const response = await fetch(url)
  if (!response.body) return null
  const [a, b] = response.body.tee()
  return { a, b }
}

export async function delegateExternal(url: string) {
  const response = await fetch(url)
  return await externalSink(response)
}
"#,
    );

    let out = slopzero(td.path(), &["--study", "bodies", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 2, "expected 2 unknown cases: {report}");
    for c in cases {
        assert_eq!(c["status"], "unknown", "expected unknown status: {c}");
        assert!(c["unknown_reason"].is_string(), "expected unknown_reason: {c}");
    }
}

#[test]
fn diff_mode_contrasts_broken_base_to_fixed_head_and_roundtrips_html_compact() {
    let td = repo(&[
        ("package.json", r#"{"name":"diff-bodies","private":true,"type":"module"}"#),
        ("src/fetch-with-validated-redirects.ts", BROKEN_REDIRECTS_TS),
        ("src/download-blob.ts", BROKEN_DOWNLOAD_BLOB_TS),
        ("src/read-response-with-size-limit.ts", BROKEN_READ_SIZE_LIMIT_TS),
    ]);

    write(td.path(), "src/cancel-response-body.ts", CANCEL_HELPER_TS);
    write(td.path(), "src/fetch-with-validated-redirects.ts", FIXED_REDIRECTS_TS);
    write(td.path(), "src/download-blob.ts", FIXED_DOWNLOAD_BLOB_TS);
    write(td.path(), "src/read-response-with-size-limit.ts", FIXED_READ_SIZE_LIMIT_TS);
    commit(td.path(), "cancel unread response bodies");

    let json_out = slopzero(td.path(), &["--diff", "main..HEAD", "--study", "bodies", "--format", "json"]);
    assert_eq!(code(&json_out), 0, "stderr: {}", String::from_utf8_lossy(&json_out.stderr));
    let report: Value = serde_json::from_slice(&json_out.stdout).unwrap();
    assert!(report["base"].is_string());
    assert!(report["head"].is_string());
    let case = &report["cases"][0];
    assert_eq!(case["status"], "exhaustive_within_scope");
    let metrics = case["summary_metrics"].as_array().unwrap();
    let diff_metric = metrics.iter().find(|m| m[0] == "Diff vs base").and_then(|m| m[1].as_str()).expect("Diff vs base metric");
    assert!(diff_metric.starts_with("resolved:"), "expected resolved diff contrast, got: {diff_metric}");
    assert!(diff_metric.contains("76/76"), "expected base 76/76 in diff contrast: {diff_metric}");

    // HTML & compact HTML round-trip match JSON payload identically.
    let html_out = slopzero(td.path(), &["--diff", "main..HEAD", "--study", "bodies", "--format", "html"]);
    assert_eq!(code(&html_out), 0);
    let html = String::from_utf8(html_out.stdout).unwrap();
    let embedded = extract_script(&html, r#"<script type="application/json" id="slopzero-data">"#);
    assert_eq!(strip_timings(serde_json::from_str(embedded).unwrap()), strip_timings(report.clone()));

    let compact_out = slopzero(td.path(), &["--diff", "main..HEAD", "--study", "bodies", "--format", "html", "--compact"]);
    assert_eq!(code(&compact_out), 0);
    let compact = String::from_utf8(compact_out.stdout).unwrap();
    let gz = extract_script(&compact, r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#);
    assert_eq!(strip_timings(decode_gzip_base64_json(gz)), strip_timings(report));
}

#[test]
fn nested_consumption_expressions_and_ternary_return_are_tracked_accurately() {
    let td = repo(&[
        ("package.json", r#"{"name":"nested-bodies","private":true,"type":"module"}"#),
        (
            "src/clients.ts",
            r#"
export async function chainedMemberJson(url: string) {
  const resp = await fetch(url);
  const items = (await resp.json()).results;
  return items;
}

export async function wrappedCallText(url: string) {
  const resp = await fetch(url);
  return JSON.parse((await resp.text()).trim());
}

export async function ternaryOkOnlyConsumesOkBranch(url: string) {
  const resp = await fetch(url);
  return resp.ok ? (await resp.text()) === 'OK' : null;
}
"#,
        ),
    ]);

    let out = slopzero(td.path(), &["--study", "bodies", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = report["cases"].as_array().unwrap();
    let by_name = |needle: &str| cases.iter().find(|c| c["id"].as_str().unwrap_or("").contains(needle)).unwrap();

    // Unconditional chained member & wrapped call consumption -> zero leaks!
    assert_eq!(by_name("chainedMemberJson")["status"], "exhaustive_within_scope", "chainedMemberJson: {report}");
    assert_eq!(by_name("wrappedCallText")["status"], "exhaustive_within_scope", "wrappedCallText: {report}");

    // Ternary `resp.ok ? (await resp.text()) === 'OK' : null` leaks ONLY on the `!resp.ok` branch!
    let ternary = by_name("ternaryOkOnlyConsumesOkBranch");
    assert_eq!(ternary["status"], "witness", "ternary: {report}");
    assert!(
        ternary["headline"].as_str().unwrap().contains("1/2") || ternary["headline"].as_str().unwrap().contains("2/4"),
        "expected only the !resp.ok half of traces to leak, got: {}",
        ternary["headline"]
    );
}
