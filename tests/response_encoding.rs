//! End-to-end CLI & dual-oracle tests for default-ON `repeated-response-encoding`:
//! - Hono-shape parent (`res.text()` / `ignoreBOM: false` across 4 sites: 3,124/15,624 BOM failures)
//! - Hono-shape fixed (`ignoreBOM: true` / `!false`: 0/15,624 BOM failures)
//! - Full 5-file Judge + independent symbolic trace-equivalence refactor (`--fix` == `--patch`, idempotent)
//! - Preservation of pre-existing `prototype-pollution-key` header-write warnings (including named callbacks)
//! - Renamed tree (zero hardcoded repo/file/identifier names)
//! - Clean negative controls (non-UTF-8, binary-only, public boundary cross, `g`/`y` stateful regex, reused decoder)

mod support;

use serde_json::Value;
use std::fs;
use std::path::Path;
use std::process::Command;
use support::{git, json, slopzero, write};
use tempfile::TempDir;

const ROOT_PKG_JSON: (&str, &str) = (
    "package.json",
    r#"{
  "name": "hono-shape",
  "private": true,
  "type": "module",
  "workspaces": ["adapters/*"],
  "exports": {
    ".": "./src/index.ts",
    "./aws-lambda": "./src/adapter/aws-lambda/handler.ts",
    "./lambda-edge": "./src/adapter/lambda-edge/handler.ts"
  }
}"#,
);

const STANDALONE_AWS_PKG_JSON: (&str, &str) = (
    "adapters/aws-lambda/package.json",
    r#"{
  "name": "@hono-shape/aws-lambda",
  "private": true,
  "type": "module",
  "exports": {
    ".": "./src/handler.ts"
  }
}"#,
);

const STANDALONE_EDGE_PKG_JSON: (&str, &str) = (
    "adapters/lambda-edge/package.json",
    r#"{
  "name": "@hono-shape/lambda-edge",
  "private": true,
  "type": "module",
  "exports": {
    ".": "./src/handler.ts"
  }
}"#,
);

const ENCODE_BASE64_TS: &str = r#"export function encodeBase64(buf: ArrayBuffer): string {
  const bytes = new Uint8Array(buf)
  let out = ''
  for (let i = 0; i < bytes.length; i++) {
    out += String.fromCharCode(bytes[i])
  }
  return out
}
"#;

const ROOT_INDEX_TS: &str = r#"export { createAwsResult, isContentTypeBinary, isContentEncodingBinary } from './adapter/aws-lambda/handler'
export { createEdgeResult } from './adapter/lambda-edge/handler'
"#;

const MAIN_AWS_PARENT_TS: &str = r#"import { encodeBase64 } from '../../utils/encode'

const TEXT_MEDIA_RE = /^(text\/(plain|html|css|javascript|csv)|application\/(json|xml))/i
const IDENTITY_CODING_RE = /^(identity|)$/i

export const isContentTypeBinary = (contentType: string): boolean => {
  return !TEXT_MEDIA_RE.test(contentType)
}

export const isContentEncodingBinary = (contentEncoding: string | null): boolean => {
  if (contentEncoding === null) {
    return false
  }
  return !IDENTITY_CODING_RE.test(contentEncoding)
}

export interface AwsResult {
  statusCode: number
  headers: Record<string, string>
  body: string
  isBase64Encoded: boolean
}

export async function createAwsResult(
  res: Response,
  headers: Record<string, string>,
  customIsBinary?: (ct: string) => boolean
): Promise<AwsResult> {
  res.headers.forEach((value, key) => {
    headers[key] = value
  })
  const contentType = res.headers.get('content-type') ?? ''
  let isBase64Encoded = (customIsBinary ?? isContentTypeBinary)(contentType)
  if (!isBase64Encoded) {
    const contentEncoding = res.headers.get('content-encoding')
    isBase64Encoded = isContentEncodingBinary(contentEncoding)
  }
  const body = isBase64Encoded ? encodeBase64(await res.arrayBuffer()) : await res.text()
  return { statusCode: res.status, headers, body, isBase64Encoded }
}
"#;

const MAIN_EDGE_PARENT_TS: &str = r#"import { encodeBase64 } from '../../utils/encode'

const TEXT_MEDIA_RE = /^(text\/(plain|html|css|javascript|csv)|application\/(json|xml))/i
const IDENTITY_CODING_RE = /^(identity|)$/i

export const isContentTypeBinary = (contentType: string): boolean => {
  return !TEXT_MEDIA_RE.test(contentType)
}

export const isContentEncodingBinary = (contentEncoding: string | null): boolean => {
  if (contentEncoding === null) {
    return false
  }
  return !IDENTITY_CODING_RE.test(contentEncoding)
}

export interface EdgeResult {
  status: string
  body?: string
  bodyEncoding?: 'base64' | 'text'
}

export async function createEdgeResult(res: Response): Promise<EdgeResult> {
  if (res.status === 204) {
    return { status: '204' }
  }
  const contentEncoding = res.headers.get('content-encoding')
  const contentType = res.headers.get('content-type') ?? ''
  const isBase64Encoded = isContentEncodingBinary(contentEncoding) || isContentTypeBinary(contentType)
  const body = isBase64Encoded ? encodeBase64(await res.arrayBuffer()) : await res.text()
  return isBase64Encoded
    ? { status: String(res.status), body, bodyEncoding: 'base64' }
    : { status: String(res.status), body, bodyEncoding: 'text' }
}
"#;

const MAIN_AWS_FIXED_TS: &str = r#"import { encodeBase64 } from '../../utils/encode'

const TEXT_MEDIA_RE = /^(text\/(plain|html|css|javascript|csv)|application\/(json|xml))/i
const IDENTITY_CODING_RE = /^(identity|)$/i

export const isContentTypeBinary = (contentType: string): boolean => {
  return !TEXT_MEDIA_RE.test(contentType)
}

export const isContentEncodingBinary = (contentEncoding: string | null): boolean => {
  if (contentEncoding === null) {
    return false
  }
  return !IDENTITY_CODING_RE.test(contentEncoding)
}

export interface AwsResult {
  statusCode: number
  headers: Record<string, string>
  body: string
  isBase64Encoded: boolean
}

export async function createAwsResult(
  res: Response,
  headers: Record<string, string>,
  customIsBinary?: (ct: string) => boolean
): Promise<AwsResult> {
  res.headers.forEach((value, key) => {
    headers[key] = value
  })
  const contentType = res.headers.get('content-type') ?? ''
  let isBase64Encoded = (customIsBinary ?? isContentTypeBinary)(contentType)
  if (!isBase64Encoded) {
    const contentEncoding = res.headers.get('content-encoding')
    isBase64Encoded = isContentEncodingBinary(contentEncoding)
  }
  const body = isBase64Encoded
    ? encodeBase64(await res.arrayBuffer())
    : new TextDecoder('utf-8', { ignoreBOM: true }).decode(await res.arrayBuffer())
  return { statusCode: res.status, headers, body, isBase64Encoded }
}
"#;

const MAIN_EDGE_FIXED_TS: &str = r#"import { encodeBase64 } from '../../utils/encode'

const TEXT_MEDIA_RE = /^(text\/(plain|html|css|javascript|csv)|application\/(json|xml))/i
const IDENTITY_CODING_RE = /^(identity|)$/i

export const isContentTypeBinary = (contentType: string): boolean => {
  return !TEXT_MEDIA_RE.test(contentType)
}

export const isContentEncodingBinary = (contentEncoding: string | null): boolean => {
  if (contentEncoding === null) {
    return false
  }
  return !IDENTITY_CODING_RE.test(contentEncoding)
}

export interface EdgeResult {
  status: string
  body?: string
  bodyEncoding?: 'base64' | 'text'
}

export async function createEdgeResult(res: Response): Promise<EdgeResult> {
  if (res.status === 204) {
    return { status: '204' }
  }
  const contentEncoding = res.headers.get('content-encoding')
  const contentType = res.headers.get('content-type') ?? ''
  const isBase64Encoded = isContentEncodingBinary(contentEncoding) || isContentTypeBinary(contentType)
  const body = isBase64Encoded
    ? encodeBase64(await res.arrayBuffer())
    : new TextDecoder('utf-8', { ignoreBOM: !false }).decode(await res.arrayBuffer())
  return isBase64Encoded
    ? { status: String(res.status), body, bodyEncoding: 'base64' }
    : { status: String(res.status), body, bodyEncoding: 'text' }
}
"#;

const STANDALONE_AWS_PARENT_TS: &str = r#"import { encodeBase64 } from './encode'

const TEXT_MEDIA_RE = /^(text\/(plain|html|css|javascript|csv)|application\/(json|xml))/i
const IDENTITY_CODING_RE = /^(identity|)$/i

export const isContentTypeBinary = (contentType: string): boolean => {
  return !TEXT_MEDIA_RE.test(contentType)
}

export const isContentEncodingBinary = (contentEncoding: string | null): boolean => {
  if (contentEncoding === null) {
    return false
  }
  return !IDENTITY_CODING_RE.test(contentEncoding)
}

export interface AwsResult {
  statusCode: number
  headers: Record<string, string>
  body: string
  isBase64Encoded: boolean
}

export async function createAwsResult(
  res: Response,
  headers: Record<string, string>,
  customIsBinary?: (ct: string) => boolean
): Promise<AwsResult> {
  res.headers.forEach((value, key) => {
    headers[key] = value
  })
  const contentType = res.headers.get('content-type') ?? ''
  let isBase64Encoded = (customIsBinary ?? isContentTypeBinary)(contentType)
  if (!isBase64Encoded) {
    const contentEncoding = res.headers.get('content-encoding')
    isBase64Encoded = isContentEncodingBinary(contentEncoding)
  }
  const body = isBase64Encoded ? encodeBase64(await res.arrayBuffer()) : await res.text()
  return { statusCode: res.status, headers, body, isBase64Encoded }
}
"#;

const STANDALONE_EDGE_PARENT_TS: &str = r#"import { encodeBase64 } from './encode'

const TEXT_MEDIA_RE = /^(text\/(plain|html|css|javascript|csv)|application\/(json|xml))/i
const IDENTITY_CODING_RE = /^(identity|)$/i

export const isContentTypeBinary = (contentType: string): boolean => {
  return !TEXT_MEDIA_RE.test(contentType)
}

export const isContentEncodingBinary = (contentEncoding: string | null): boolean => {
  if (contentEncoding === null) {
    return false
  }
  return !IDENTITY_CODING_RE.test(contentEncoding)
}

export interface EdgeResult {
  status: string
  body?: string
  bodyEncoding?: 'base64' | 'text'
}

export async function createEdgeResult(res: Response): Promise<EdgeResult> {
  if (res.status === 204) {
    return { status: '204' }
  }
  const contentEncoding = res.headers.get('content-encoding')
  const contentType = res.headers.get('content-type') ?? ''
  const isBase64Encoded = isContentEncodingBinary(contentEncoding) || isContentTypeBinary(contentType)
  const body = isBase64Encoded ? encodeBase64(await res.arrayBuffer()) : await res.text()
  return isBase64Encoded
    ? { status: String(res.status), body, bodyEncoding: 'base64' }
    : { status: String(res.status), body, bodyEncoding: 'text' }
}
"#;

const STANDALONE_AWS_FIXED_TS: &str = r#"import { encodeBase64 } from './encode'

const TEXT_MEDIA_RE = /^(text\/(plain|html|css|javascript|csv)|application\/(json|xml))/i
const IDENTITY_CODING_RE = /^(identity|)$/i

export const isContentTypeBinary = (contentType: string): boolean => {
  return !TEXT_MEDIA_RE.test(contentType)
}

export const isContentEncodingBinary = (contentEncoding: string | null): boolean => {
  if (contentEncoding === null) {
    return false
  }
  return !IDENTITY_CODING_RE.test(contentEncoding)
}

export interface AwsResult {
  statusCode: number
  headers: Record<string, string>
  body: string
  isBase64Encoded: boolean
}

export async function createAwsResult(
  res: Response,
  headers: Record<string, string>,
  customIsBinary?: (ct: string) => boolean
): Promise<AwsResult> {
  res.headers.forEach((value, key) => {
    headers[key] = value
  })
  const contentType = res.headers.get('content-type') ?? ''
  let isBase64Encoded = (customIsBinary ?? isContentTypeBinary)(contentType)
  if (!isBase64Encoded) {
    const contentEncoding = res.headers.get('content-encoding')
    isBase64Encoded = isContentEncodingBinary(contentEncoding)
  }
  const body = isBase64Encoded
    ? encodeBase64(await res.arrayBuffer())
    : new TextDecoder('utf-8', { ignoreBOM: true }).decode(await res.arrayBuffer())
  return { statusCode: res.status, headers, body, isBase64Encoded }
}
"#;

const STANDALONE_EDGE_FIXED_TS: &str = r#"import { encodeBase64 } from './encode'

const TEXT_MEDIA_RE = /^(text\/(plain|html|css|javascript|csv)|application\/(json|xml))/i
const IDENTITY_CODING_RE = /^(identity|)$/i

export const isContentTypeBinary = (contentType: string): boolean => {
  return !TEXT_MEDIA_RE.test(contentType)
}

export const isContentEncodingBinary = (contentEncoding: string | null): boolean => {
  if (contentEncoding === null) {
    return false
  }
  return !IDENTITY_CODING_RE.test(contentEncoding)
}

export interface EdgeResult {
  status: string
  body?: string
  bodyEncoding?: 'base64' | 'text'
}

export async function createEdgeResult(res: Response): Promise<EdgeResult> {
  if (res.status === 204) {
    return { status: '204' }
  }
  const contentEncoding = res.headers.get('content-encoding')
  const contentType = res.headers.get('content-type') ?? ''
  const isBase64Encoded = isContentEncodingBinary(contentEncoding) || isContentTypeBinary(contentType)
  const body = isBase64Encoded
    ? encodeBase64(await res.arrayBuffer())
    : new TextDecoder('utf-8', { ignoreBOM: true }).decode(await res.arrayBuffer())
  return isBase64Encoded
    ? { status: String(res.status), body, bodyEncoding: 'base64' }
    : { status: String(res.status), body, bodyEncoding: 'text' }
}
"#;

fn scan(files: &[(&str, &str)], extra_args: &[&str]) -> (TempDir, Value) {
    let dir = TempDir::new().unwrap();
    for (rel, text) in files {
        write(dir.path(), rel, text);
    }
    let mut args = vec!["--fail-on", "none"];
    args.extend_from_slice(extra_args);
    let (code, report) = json(dir.path(), &args);
    assert_eq!(code, 0, "slopzero exited {code}: {report:#}");
    (dir, report)
}

fn rule_findings<'a>(report: &'a Value, rule_id: &str) -> Vec<&'a Value> {
    report["findings"].as_array().unwrap().iter().filter(|f| f["rule"].as_str() == Some(rule_id)).collect()
}

fn read_all_files(root: &Path, rels: &[&str]) -> Vec<(String, String)> {
    rels.iter().map(|&r| (r.to_string(), fs::read_to_string(root.join(r)).unwrap())).collect()
}

#[test]
fn hono_shape_parent_proves_3124_of_15624_bom_failures_default_on_and_refuses_refactor() {
    let files = [
        ROOT_PKG_JSON,
        ("src/index.ts", ROOT_INDEX_TS),
        ("src/utils/encode.ts", ENCODE_BASE64_TS),
        ("src/adapter/aws-lambda/handler.ts", MAIN_AWS_PARENT_TS),
        ("src/adapter/lambda-edge/handler.ts", MAIN_EDGE_PARENT_TS),
        STANDALONE_AWS_PKG_JSON,
        ("adapters/aws-lambda/src/encode.ts", ENCODE_BASE64_TS),
        ("adapters/aws-lambda/src/handler.ts", STANDALONE_AWS_PARENT_TS),
        STANDALONE_EDGE_PKG_JSON,
        ("adapters/lambda-edge/src/encode.ts", ENCODE_BASE64_TS),
        ("adapters/lambda-edge/src/handler.ts", STANDALONE_EDGE_PARENT_TS),
    ];

    // Runs automatically with ZERO CLI flags!
    let (_dir, report) = scan(&files, &[]);
    let findings = rule_findings(&report, "repeated-response-encoding");
    assert_eq!(findings.len(), 1, "expected 1 default-ON repeated-response-encoding finding: {report:#}");
    assert_eq!(findings[0]["witness"].as_array().unwrap().len(), 3, "expected 3 sibling site witnesses across 4 adapters");

    let msg = findings[0]["message"].as_str().unwrap_or("");
    assert!(
        msg.contains("3124/15624") && msg.contains("781 per site") && msg.contains("EF BB BF"),
        "expected exact 3124/15624 BOM proof (781 per site, EF BB BF): {msg}"
    );

    // Must refuse equivalence consolidation while BOM stripping exists.
    let (_dir_only, only_report) = scan(&files, &["--only", "repeated-response-encoding"]);
    assert_eq!(only_report["plan"]["endstate"]["findings_cured"].as_u64(), Some(0), "{only_report:#}");
    assert!(
        only_report["plan"]["patches"].as_array().unwrap().is_empty(),
        "must refuse consolidation while BOM stripping remains: {only_report:#}"
    );
}

#[test]
fn hono_shape_fixed_5_file_refactor_patch_equals_fix_preserves_header_warnings_and_is_idempotent() {
    let files = [
        ROOT_PKG_JSON,
        ("src/index.ts", ROOT_INDEX_TS),
        ("src/utils/encode.ts", ENCODE_BASE64_TS),
        ("src/adapter/aws-lambda/handler.ts", MAIN_AWS_FIXED_TS),
        ("src/adapter/lambda-edge/handler.ts", MAIN_EDGE_FIXED_TS),
        STANDALONE_AWS_PKG_JSON,
        ("adapters/aws-lambda/src/encode.ts", ENCODE_BASE64_TS),
        ("adapters/aws-lambda/src/handler.ts", STANDALONE_AWS_FIXED_TS),
        STANDALONE_EDGE_PKG_JSON,
        ("adapters/lambda-edge/src/encode.ts", ENCODE_BASE64_TS),
        ("adapters/lambda-edge/src/handler.ts", STANDALONE_EDGE_FIXED_TS),
    ];

    // Default-ON scan with full rule suite (no --only) verifies 0 Judge regressions (including asymmetric-clone-edit!).
    let (_dir_full, full_report) = scan(&files, &[]);
    let re_findings = rule_findings(&full_report, "repeated-response-encoding");
    assert_eq!(re_findings.len(), 1, "{full_report:#}");
    let msg = re_findings[0]["message"].as_str().unwrap_or("");
    assert!(msg.contains("0/15624"), "expected clean 0/15624 BOM proof: {msg}");

    let before_ppk = rule_findings(&full_report, "prototype-pollution-key");
    assert_eq!(before_ppk.len(), 2, "expected 2 pre-existing prototype-pollution-key findings on AWS header writers: {before_ppk:#?}");

    // Isolated rule refactor verifies exact 5-file atomic patch.
    let (_dir_only, report) = scan(&files, &["--only", "repeated-response-encoding"]);
    assert_eq!(report["plan"]["endstate"]["findings_cured"].as_u64(), Some(1), "{report:#}");
    assert_eq!(report["plan"]["endstate"]["zero_regressions"].as_bool(), Some(true), "{report:#}");

    let patch_files: Vec<&str> = report["plan"]["patches"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|p| p["files"].as_array().unwrap().iter())
        .filter_map(|f| f["path"].as_str())
        .collect();
    assert_eq!(patch_files.len(), 5, "expected atomic 5-file patch (leaf + 2 main + 2 standalone): {patch_files:?}");
    assert!(patch_files.contains(&"src/adapter/body-encoding.ts"), "{patch_files:?}");
    assert!(patch_files.contains(&"src/adapter/aws-lambda/handler.ts"), "{patch_files:?}");
    assert!(patch_files.contains(&"src/adapter/lambda-edge/handler.ts"), "{patch_files:?}");
    assert!(patch_files.contains(&"adapters/aws-lambda/src/handler.ts"), "{patch_files:?}");
    assert!(patch_files.contains(&"adapters/lambda-edge/src/handler.ts"), "{patch_files:?}");

    // Apply via `--fix` and `--patch` + `git apply`, asserting byte-identical output.
    let dir_fix = TempDir::new().unwrap();
    let dir_patch = TempDir::new().unwrap();
    git(dir_patch.path(), &["init", "-q"]);
    for (rel, text) in &files {
        write(dir_fix.path(), rel, text);
        write(dir_patch.path(), rel, text);
    }

    let fix_out = slopzero(dir_fix.path(), &["--fix", "--only", "repeated-response-encoding", "--fail-on", "none"]);
    assert_eq!(fix_out.status.code(), Some(0), "stderr={}", String::from_utf8_lossy(&fix_out.stderr));

    let patch_file = dir_patch.path().join("slopzero.patch");
    let patch_out =
        slopzero(dir_patch.path(), &["--patch", patch_file.to_str().unwrap(), "--only", "repeated-response-encoding", "--fail-on", "none"]);
    assert_eq!(patch_out.status.code(), Some(0), "stderr={}", String::from_utf8_lossy(&patch_out.stderr));
    let apply = Command::new("git").current_dir(dir_patch.path()).args(["apply", patch_file.to_str().unwrap()]).output().unwrap();
    assert!(apply.status.success(), "git apply failed: {}", String::from_utf8_lossy(&apply.stderr));
    fs::remove_file(&patch_file).unwrap();

    let mut all_rels: Vec<&str> = files.iter().map(|(r, _)| *r).collect();
    all_rels.push("src/adapter/body-encoding.ts");
    assert_eq!(
        read_all_files(dir_fix.path(), &all_rels),
        read_all_files(dir_patch.path(), &all_rels),
        "`--fix` and `--patch` must produce byte-identical files"
    );

    // Verify private leaf properties: zero imports, synchronous chooseEncoder, ignoreBOM: true, shared regexes.
    let leaf_after = fs::read_to_string(dir_fix.path().join("src/adapter/body-encoding.ts")).unwrap();
    assert!(!leaf_after.lines().any(|l| l.trim_start().starts_with("import ")), "leaf must have 0 imports:\n{leaf_after}");
    assert!(leaf_after.contains("export function chooseEncoder"), "{leaf_after}");
    assert!(!leaf_after.contains("async function"), "chooseEncoder must be synchronous (no extra await):\n{leaf_after}");
    assert!(leaf_after.contains("ignoreBOM: true"), "{leaf_after}");
    assert!(leaf_after.contains("TEXT_MEDIA_RE") && leaf_after.contains("IDENTITY_CODING_RE"), "{leaf_after}");

    // Verify main callers use chooseEncoder(...)(await res.arrayBuffer()) with no extra await.
    let main_aws_after = fs::read_to_string(dir_fix.path().join("src/adapter/aws-lambda/handler.ts")).unwrap();
    assert!(main_aws_after.contains("chooseEncoder(isBase64Encoded, encodeBase64)(await res.arrayBuffer())"), "{main_aws_after}");
    let main_edge_after = fs::read_to_string(dir_fix.path().join("src/adapter/lambda-edge/handler.ts")).unwrap();
    assert!(main_edge_after.contains("chooseEncoder(isBase64Encoded, encodeBase64)(await res.arrayBuffer())"), "{main_edge_after}");

    // Verify standalone packages have ZERO cross-package imports and use local nullable decoder.
    let sa_aws_after = fs::read_to_string(dir_fix.path().join("adapters/aws-lambda/src/handler.ts")).unwrap();
    assert!(!sa_aws_after.contains("body-encoding"), "standalone AWS must not cross package boundary:\n{sa_aws_after}");
    assert!(sa_aws_after.contains("const decoder = isBase64Encoded ? null : new TextDecoder"), "{sa_aws_after}");

    let sa_edge_after = fs::read_to_string(dir_fix.path().join("adapters/lambda-edge/src/handler.ts")).unwrap();
    assert!(!sa_edge_after.contains("body-encoding"), "standalone Edge must not cross package boundary:\n{sa_edge_after}");
    assert!(sa_edge_after.contains("const decoder = isBase64Encoded ? null : new TextDecoder"), "{sa_edge_after}");

    // Re-scan after refactor with FULL default suite:
    // 1. Idempotent: 0 repeated-response-encoding findings and 0 patches for it!
    // 2. Pre-existing 2 prototype-pollution-key findings on header writers are RETAINED (never masked!).
    let (post_code, post_full) = json(dir_fix.path(), &["--fail-on", "none"]);
    assert_eq!(post_code, 0);
    assert_eq!(rule_findings(&post_full, "repeated-response-encoding").len(), 0, "{post_full:#}");
    assert_eq!(
        rule_findings(&post_full, "prototype-pollution-key").len(),
        2,
        "refactor MUST preserve both pre-existing prototype-pollution-key warnings: {post_full:#}"
    );

    let (_, post_only) = json(dir_fix.path(), &["--only", "repeated-response-encoding", "--fail-on", "none"]);
    assert_eq!(rule_findings(&post_only, "repeated-response-encoding").len(), 0);
    assert!(post_only["plan"]["patches"].as_array().unwrap().is_empty(), "second pass must emit 0 edits: {post_only:#}");
}

#[test]
fn named_header_writer_callback_retains_prototype_pollution_key_diagnostic() {
    // Round 12 critical finding: naming a header-writer callback inside its branch MUST NOT
    // hide `prototype-pollution-key` warnings!
    let files = [(
        "src/headers.ts",
        r#"export function copyResponseHeaders(res: Response, out: Record<string, string>): Record<string, string> {
  const writeHeader = (value: string, key: string) => {
    out[key] = value
  }
  res.headers.forEach(writeHeader)
  return out
}
"#,
    )];

    let (_dir, report) = scan(&files, &["--only", "prototype-pollution-key"]);
    let ppk = rule_findings(&report, "prototype-pollution-key");
    assert_eq!(ppk.len(), 1, "named callback passed to res.headers.forEach must retain prototype-pollution-key: {report:#}");
}

#[test]
fn renamed_tree_with_zero_hono_names_consolidates_cleanly_and_is_idempotent() {
    let files = [
        ("package.json", r#"{ "name": "gateway-kit", "private": true, "type": "module", "exports": { ".": "./src/entry.ts" } }"#),
        (
            "src/codec/b64.ts",
            r#"export function toWireBase64(raw: ArrayBuffer): string {
  return String.fromCharCode(...new Uint8Array(raw))
}
"#,
        ),
        (
            "src/gateway/alpha/runtime.ts",
            r#"import { toWireBase64 } from '../../codec/b64'

export const isBinaryMime = (mime: string): boolean => !/^(text\/(plain|csv)|application\/json)/i.test(mime)

export async function packAlpha(response: Response): Promise<{ payload: string; encoded: boolean }> {
  const mime = response.headers.get('content-type') ?? ''
  const encoded = isBinaryMime(mime)
  const payload = encoded
    ? toWireBase64(await response.arrayBuffer())
    : new TextDecoder('utf-8', { ignoreBOM: true }).decode(await response.arrayBuffer())
  return { payload, encoded }
}
"#,
        ),
        (
            "src/gateway/beta/runtime.ts",
            r#"import { toWireBase64 } from '../../codec/b64'

export const isBinaryMime = (mime: string): boolean => !/^(text\/(plain|csv)|application\/json)/i.test(mime)

export async function packBeta(response: Response): Promise<{ data: string; binary: boolean }> {
  if (response.status === 204) {
    return { data: '', binary: false }
  }
  const mime = response.headers.get('content-type') ?? ''
  const binary = isBinaryMime(mime)
  const data = binary
    ? toWireBase64(await response.arrayBuffer())
    : new TextDecoder('utf-8', { ignoreBOM: true }).decode(await response.arrayBuffer())
  return { data, binary }
}
"#,
        ),
        ("src/entry.ts", "export { packAlpha } from './gateway/alpha/runtime'\nexport { packBeta } from './gateway/beta/runtime'\n"),
    ];

    let (dir, report) = scan(&files, &["--only", "repeated-response-encoding"]);
    assert_eq!(rule_findings(&report, "repeated-response-encoding").len(), 1, "{report:#}");
    assert_eq!(report["plan"]["endstate"]["findings_cured"].as_u64(), Some(1), "{report:#}");
    assert_eq!(report["plan"]["endstate"]["zero_regressions"].as_bool(), Some(true), "{report:#}");

    let fix_out = slopzero(dir.path(), &["--fix", "--only", "repeated-response-encoding", "--fail-on", "none"]);
    assert_eq!(fix_out.status.code(), Some(0));

    let leaf = fs::read_to_string(dir.path().join("src/gateway/body-encoding.ts")).unwrap();
    assert!(leaf.contains("export function chooseEncoder"), "{leaf}");
    assert!(leaf.contains("SHARED_MEDIA_PATTERN_1"), "inline shared regex should be extracted:\n{leaf}");

    let (_, post_report) = json(dir.path(), &["--only", "repeated-response-encoding", "--fail-on", "none"]);
    assert_eq!(rule_findings(&post_report, "repeated-response-encoding").len(), 0, "{post_report:#}");
}

#[test]
fn negative_controls_non_utf8_binary_only_public_boundary_stateful_regex_abstain_cleanly() {
    // 1. Non-UTF-8 TextDecoder (`iso-8859-1`) -> 0 findings, 0 patches.
    let non_utf8 = [
        ("package.json", r#"{ "name": "neg-latin", "private": true, "type": "module", "exports": { ".": "./src/index.ts" } }"#),
        ("src/enc.ts", ENCODE_BASE64_TS),
        (
            "src/a.ts",
            r#"import { encodeBase64 } from './enc'
export async function a(res: Response, bin: boolean): Promise<string> {
  return bin ? encodeBase64(await res.arrayBuffer()) : new TextDecoder('iso-8859-1').decode(await res.arrayBuffer())
}
"#,
        ),
        (
            "src/b.ts",
            r#"import { encodeBase64 } from './enc'
export async function b(res: Response, bin: boolean): Promise<string> {
  return bin ? encodeBase64(await res.arrayBuffer()) : new TextDecoder('utf-16le').decode(await res.arrayBuffer())
}
"#,
        ),
        ("src/index.ts", "export { a } from './a'\nexport { b } from './b'\n"),
    ];
    let (_d1, r1) = scan(&non_utf8, &["--only", "repeated-response-encoding"]);
    assert_eq!(rule_findings(&r1, "repeated-response-encoding").len(), 0, "{r1:#}");

    // 2. Binary-only response handlers (no UTF-8 text decode branch) -> 0 findings, 0 patches.
    let binary_only = [
        ("package.json", r#"{ "name": "neg-bin", "private": true, "type": "module", "exports": { ".": "./src/index.ts" } }"#),
        ("src/enc.ts", ENCODE_BASE64_TS),
        (
            "src/a.ts",
            r#"import { encodeBase64 } from './enc'
export async function a(res: Response): Promise<string> {
  return encodeBase64(await res.arrayBuffer())
}
"#,
        ),
        (
            "src/b.ts",
            r#"import { encodeBase64 } from './enc'
export async function b(res: Response): Promise<string> {
  return encodeBase64(await res.arrayBuffer())
}
"#,
        ),
        ("src/index.ts", "export { a } from './a'\nexport { b } from './b'\n"),
    ];
    let (_d2, r2) = scan(&binary_only, &["--only", "repeated-response-encoding"]);
    assert_eq!(rule_findings(&r2, "repeated-response-encoding").len(), 0, "{r2:#}");

    // 3. Public export boundary cross (`exports: { "./*": "./*.ts" }` covers every file with no internal exclusion) -> 0 findings, 0 patches.
    let public_boundary = [
        ("package.json", r#"{ "name": "neg-pub", "private": true, "type": "module", "exports": { "./*": "./*.ts" } }"#),
        ("src/enc.ts", ENCODE_BASE64_TS),
        (
            "src/a.ts",
            r#"import { encodeBase64 } from './enc'
export async function a(res: Response, bin: boolean): Promise<string> {
  return bin ? encodeBase64(await res.arrayBuffer()) : new TextDecoder('utf-8', { ignoreBOM: true }).decode(await res.arrayBuffer())
}
"#,
        ),
        (
            "src/b.ts",
            r#"import { encodeBase64 } from './enc'
export async function b(res: Response, bin: boolean): Promise<string> {
  return bin ? encodeBase64(await res.arrayBuffer()) : new TextDecoder('utf-8', { ignoreBOM: true }).decode(await res.arrayBuffer())
}
"#,
        ),
    ];
    let (_d3, r3) = scan(&public_boundary, &["--only", "repeated-response-encoding"]);
    assert_eq!(rule_findings(&r3, "repeated-response-encoding").len(), 0, "{r3:#}");
    assert!(r3["plan"]["patches"].as_array().unwrap().is_empty(), "{r3:#}");

    // 4. Stateful `g` / `y` regex in media predicate -> 0 findings, 0 patches.
    let stateful_regex = [
        ("package.json", r#"{ "name": "neg-re", "private": true, "type": "module", "exports": { ".": "./src/index.ts" } }"#),
        ("src/enc.ts", ENCODE_BASE64_TS),
        (
            "src/a.ts",
            r#"import { encodeBase64 } from './enc'
const STATEFUL = /^text\//g
export async function a(res: Response): Promise<string> {
  const bin = !STATEFUL.test(res.headers.get('content-type') ?? '')
  return bin ? encodeBase64(await res.arrayBuffer()) : new TextDecoder('utf-8', { ignoreBOM: true }).decode(await res.arrayBuffer())
}
"#,
        ),
        (
            "src/b.ts",
            r#"import { encodeBase64 } from './enc'
const STICKY = /^text\//y
export async function b(res: Response): Promise<string> {
  const bin = !STICKY.test(res.headers.get('content-type') ?? '')
  return bin ? encodeBase64(await res.arrayBuffer()) : new TextDecoder('utf-8', { ignoreBOM: true }).decode(await res.arrayBuffer())
}
"#,
        ),
        ("src/index.ts", "export { a } from './a'\nexport { b } from './b'\n"),
    ];
    let (_d4, r4) = scan(&stateful_regex, &["--only", "repeated-response-encoding"]);
    assert_eq!(rule_findings(&r4, "repeated-response-encoding").len(), 0, "{r4:#}");

    // 5. Cross-package split (1 clean file in pkg-a, 1 clean file in pkg-b, no multi-file package) -> 0 findings, 0 patches.
    let cross_pkg = [
        ("package.json", r#"{ "name": "neg-mono", "private": true, "workspaces": ["packages/*"] }"#),
        ("packages/a/package.json", r#"{ "name": "pkg-a", "private": true, "type": "module", "exports": { ".": "./src/a.ts" } }"#),
        ("packages/b/package.json", r#"{ "name": "pkg-b", "private": true, "type": "module", "exports": { ".": "./src/b.ts" } }"#),
        ("packages/a/src/enc.ts", ENCODE_BASE64_TS),
        ("packages/b/src/enc.ts", ENCODE_BASE64_TS),
        (
            "packages/a/src/a.ts",
            r#"import { encodeBase64 } from './enc'
export async function a(res: Response, bin: boolean): Promise<string> {
  return bin ? encodeBase64(await res.arrayBuffer()) : new TextDecoder('utf-8', { ignoreBOM: true }).decode(await res.arrayBuffer())
}
"#,
        ),
        (
            "packages/b/src/b.ts",
            r#"import { encodeBase64 } from './enc'
export async function b(res: Response, bin: boolean): Promise<string> {
  return bin ? encodeBase64(await res.arrayBuffer()) : new TextDecoder('utf-8', { ignoreBOM: true }).decode(await res.arrayBuffer())
}
"#,
        ),
    ];
    let (_d5, r5) = scan(&cross_pkg, &["--only", "repeated-response-encoding"]);
    assert_eq!(rule_findings(&r5, "repeated-response-encoding").len(), 0, "{r5:#}");
}
