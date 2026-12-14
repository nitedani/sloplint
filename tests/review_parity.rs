//! End-to-end integration tests for `--study parity` (Fast-Path vs Fallback Transcript Equivalence Prover).

mod support;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;
use support::{code, commit, repo, slopzero, write};
use tempfile::TempDir;

/// Exact OpenAgent `fd3f1ef56` `provided-command.ts` pattern:
/// child fallback (`execFile`) picks first line on exit 2 and last line otherwise;
/// fast path (`callPackageCommand`) overwrites `said = line` and always picks last line.
const OPENAGENT_FD3F1EF56_TS: &str = r#"
import { execFile } from 'node:child_process'

export type PackageCommandResult = { ok: true; output: unknown } | { ok: false; error: string }
type ProvidedCommand = { name: string; package: string; dir: string; bin: string }
type PackageCli = (argv: string[], io: { cwd: string; stdout(line: string): void; stderr(line: string): void }) => Promise<number>

declare function packageCli(command: ProvidedCommand): Promise<PackageCli | undefined>

export async function runPackageCommand(
  root: string,
  command: { name: string; bin: string },
  args: readonly string[],
  more?: Record<string, string>,
  input?: string,
): Promise<PackageCommandResult> {
  const { name, bin } = command
  const run = await new Promise<{ failed?: string; stdout: string }>(resolvePromise => {
    const child = execFile(
      process.execPath,
      [bin, ...args],
      { cwd: root, encoding: 'utf8', ...(more ? { env: { ...process.env, ...more } } : {}) },
      (error, stdout, stderr) => {
        if (!error) return resolvePromise({ stdout })
        const lines = stderr.trim().split('\n')
        const said = ((error as { code?: unknown }).code === 2 ? lines[0] : lines.at(-1))?.trim()
        const failed =
          (error as NodeJS.ErrnoException).code === 'ERR_CHILD_PROCESS_STDIO_MAXBUFFER'
            ? `${name} printed too much`
            : error.killed
              ? `${name} took too long`
              : said || `${name} failed: ${error.message}`
        resolvePromise({ failed, stdout })
      },
    )
    child.stdin?.on('error', () => {})
    child.stdin?.end(input ?? '')
  })
  if (run.failed !== undefined) return { ok: false, error: run.failed }
  try {
    return { ok: true, output: JSON.parse(run.stdout) as unknown }
  } catch {
    return { ok: false, error: `${name} printed no JSON` }
  }
}

export async function callPackageCommand(
  root: string,
  command: ProvidedCommand,
  args: readonly string[],
): Promise<PackageCommandResult> {
  const cli = await packageCli(command)
  if (!cli) return runPackageCommand(root, command, args)
  let stdout = ''
  let said = ''
  const code = await cli([...args], {
    cwd: root,
    stdout: line => {
      stdout += `${line}\n`
    },
    stderr: line => {
      said = line
    },
  }).catch((err: unknown) => {
    said = err instanceof Error ? err.message : String(err)
    return 1
  })
  if (code !== 0) return { ok: false, error: said.trim().split('\n').at(-1)?.trim() || `${command.name} failed` }
  try {
    return { ok: true, output: JSON.parse(stdout) as unknown }
  } catch {
    return { ok: false, error: `${command.name} printed no JSON` }
  }
}
"#;

/// Exact OpenAgent `200752b77` fix: shared `failureLine(stderr, code)` + accumulated `stderr += `${line}\n``.
const OPENAGENT_200752B77_TS: &str = r#"
import { execFile } from 'node:child_process'

export type PackageCommandResult = { ok: true; output: unknown } | { ok: false; error: string }
type ProvidedCommand = { name: string; package: string; dir: string; bin: string }
type PackageCli = (argv: string[], io: { cwd: string; stdout(line: string): void; stderr(line: string): void }) => Promise<number>

declare function packageCli(command: ProvidedCommand): Promise<PackageCli | undefined>

function failureLine(stderr: string, code: unknown): string | undefined {
  const lines = stderr.trim().split('\n')
  return (code === 2 ? lines[0] : lines.at(-1))?.trim()
}

export async function runPackageCommand(
  root: string,
  command: { name: string; bin: string },
  args: readonly string[],
  more?: Record<string, string>,
  input?: string,
): Promise<PackageCommandResult> {
  const { name, bin } = command
  const run = await new Promise<{ failed?: string; stdout: string }>(resolvePromise => {
    const child = execFile(
      process.execPath,
      [bin, ...args],
      { cwd: root, encoding: 'utf8', ...(more ? { env: { ...process.env, ...more } } : {}) },
      (error, stdout, stderr) => {
        if (!error) return resolvePromise({ stdout })
        const said = failureLine(stderr, (error as { code?: unknown }).code)
        const failed =
          (error as NodeJS.ErrnoException).code === 'ERR_CHILD_PROCESS_STDIO_MAXBUFFER'
            ? `${name} printed too much`
            : error.killed
              ? `${name} took too long`
              : said || `${name} failed: ${error.message}`
        resolvePromise({ failed, stdout })
      },
    )
    child.stdin?.on('error', () => {})
    child.stdin?.end(input ?? '')
  })
  if (run.failed !== undefined) return { ok: false, error: run.failed }
  try {
    return { ok: true, output: JSON.parse(run.stdout) as unknown }
  } catch {
    return { ok: false, error: `${name} printed no JSON` }
  }
}

export async function callPackageCommand(
  root: string,
  command: ProvidedCommand,
  args: readonly string[],
): Promise<PackageCommandResult> {
  const cli = await packageCli(command)
  if (!cli) return runPackageCommand(root, command, args)
  let stdout = ''
  let stderr = ''
  const code = await cli([...args], {
    cwd: root,
    stdout: line => {
      stdout += `${line}\n`
    },
    stderr: line => {
      stderr += `${line}\n`
    },
  }).catch((err: unknown) => {
    stderr += err instanceof Error ? err.message : String(err)
    return 1
  })
  if (code !== 0) return { ok: false, error: failureLine(stderr, code) || `${command.name} failed` }
  try {
    return { ok: true, output: JSON.parse(stdout) as unknown }
  } catch {
    return { ok: false, error: `${command.name} printed no JSON` }
  }
}
"#;

fn run_parity_json(dir: &std::path::Path, extra: &[&str]) -> Value {
    let mut args = vec!["--study", "parity", "--format", "json"];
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

fn decode_gzip_base64_json(encoded: &str) -> Value {
    let gz = STANDARD.decode(encoded).expect("valid base64");
    serde_json::from_reader(GzDecoder::new(gz.as_slice())).expect("valid gzipped JSON")
}

#[test]
fn openagent_fd3f1ef56_finds_exact_24_of_84_mismatches_and_shortest_exit2_witness() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"openagent-fixture","private":true,"type":"module"}"#);
    write(td.path(), "packages/agent-data/src/provided-command.ts", OPENAGENT_FD3F1EF56_TS);

    let report = run_parity_json(td.path(), &[]);
    assert_eq!(report["study"], "parity");
    let cases = report["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1, "expected 1 parity case: {report}");

    let case = &cases[0];
    assert_eq!(case["study"], "parity");
    assert_eq!(case["status"], "witness", "case: {case}");
    assert!(case["unknown_reason"].is_null());

    let metrics: Vec<(&str, &str)> =
        case["summary_metrics"].as_array().unwrap().iter().map(|m| (m[0].as_str().unwrap(), m[1].as_str().unwrap())).collect();
    assert!(metrics.contains(&("Transcript mismatches", "24 / 84")), "metrics: {metrics:?}");
    assert!(metrics.contains(&("Exit 2 mismatches", "24 / 42")), "metrics: {metrics:?}");
    assert!(metrics.contains(&("Exit 1 mismatches", "0 / 42")), "metrics: {metrics:?}");
    assert!(metrics.contains(&("Synthesized selector", "0 / 84 (verified)")), "metrics: {metrics:?}");

    let interactive = &case["interactive"];
    assert_eq!(interactive["kind"], "parity");
    assert_eq!(interactive["mismatches"], 24);
    assert_eq!(interactive["total"], 84);
    assert_eq!(interactive["synthesized_mismatches"], 0);
    assert_eq!(interactive["default_exit_code"], 2);
    assert!(interactive["empty_stderr_diff"].is_object(), "expected separate empty-stderr note: {interactive}");

    // Check shortest witness and the exact OpenAgent usage transcript.
    let transcripts = interactive["transcripts"].as_array().unwrap();
    assert_eq!(transcripts[0]["writes"], serde_json::json!(["a\nb"]));
    assert_eq!(transcripts[0]["results"]["2"]["fallback"], "\"a\"");
    assert_eq!(transcripts[0]["results"]["2"]["fast"], "\"b\"");
    assert_eq!(transcripts[0]["results"]["2"]["agrees"], false);
    assert_eq!(transcripts[0]["results"]["1"]["agrees"], true);

    let usage = transcripts.iter().find(|t| t["label"] == "Usage error").expect("usage error transcript");
    assert_eq!(usage["results"]["2"]["fallback"], "\"no such option\"");
    assert_eq!(usage["results"]["2"]["fast"], "\"the usage ends here\"");
    assert_eq!(usage["results"]["2"]["agrees"], false);

    // Check synthesized selector alternative is verified safe.
    let alts = case["alternatives"].as_array().unwrap();
    let unified = alts.iter().find(|a| a["id"] == "unified-selector").expect("unified selector alternative");
    assert_eq!(unified["breaks"], false);
    assert!(unified["code"].as_str().unwrap().contains("selectErrorLine"));

    // Verify `--study all` includes parity.
    let all_out = slopzero(td.path(), &["--study", "all", "--format", "json"]);
    assert_eq!(code(&all_out), 0, "stderr: {}", String::from_utf8_lossy(&all_out.stderr));
    let all_json: Value = serde_json::from_slice(&all_out.stdout).unwrap();
    assert!(all_json["cases"].as_array().unwrap().iter().any(|c| c["study"] == "parity" && c["status"] == "witness"));

    // Verify `--format html` and `--format html --compact` round-trip cleanly.
    let html_out = slopzero(td.path(), &["--study", "parity", "--format", "html"]);
    assert_eq!(code(&html_out), 0, "stderr: {}", String::from_utf8_lossy(&html_out.stderr));
    let html = String::from_utf8(html_out.stdout).unwrap();
    assert!(html.contains("buildParityLab"), "expected buildParityLab renderer in HTML bundle");
    let embedded = extract_script(&html, r#"<script type="application/json" id="slopzero-data">"#);
    let parsed_html: Value = serde_json::from_str(embedded).unwrap();
    assert_eq!(strip_timings(parsed_html), strip_timings(report.clone()));

    let compact_out = slopzero(td.path(), &["--study", "parity", "--format", "html", "--compact"]);
    assert_eq!(code(&compact_out), 0, "stderr: {}", String::from_utf8_lossy(&compact_out.stderr));
    let compact = String::from_utf8(compact_out.stdout).unwrap();
    let gz = extract_script(&compact, r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#);
    assert_eq!(strip_timings(decode_gzip_base64_json(gz)), strip_timings(report));
}

#[test]
fn openagent_200752b77_proves_exhaustive_0_of_84_within_scope() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"openagent-fixed","private":true,"type":"module"}"#);
    write(td.path(), "packages/agent-data/src/provided-command.ts", OPENAGENT_200752B77_TS);

    let report = run_parity_json(td.path(), &[]);
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "report: {report}");

    let case = &cases[0];
    assert_eq!(case["status"], "exhaustive_within_scope", "case: {case}");
    assert!(case["unknown_reason"].is_null());

    let metrics: Vec<(&str, &str)> =
        case["summary_metrics"].as_array().unwrap().iter().map(|m| (m[0].as_str().unwrap(), m[1].as_str().unwrap())).collect();
    assert!(metrics.contains(&("Transcript mismatches", "0 / 84")), "metrics: {metrics:?}");
    assert!(metrics.contains(&("Exit 2 mismatches", "0 / 42")), "metrics: {metrics:?}");
    assert!(metrics.contains(&("Exit 1 mismatches", "0 / 42")), "metrics: {metrics:?}");

    // Empty-stderr difference is noted separately without inflating nonempty mismatch count.
    let obs = case["observations"].as_array().unwrap();
    assert!(
        obs.iter().any(|o| o.as_str().unwrap().contains("Separate empty-stderr obligation")),
        "expected separate empty-stderr note in observations: {obs:?}"
    );
}

#[test]
fn diff_highlights_regression_when_base_agreed_and_head_diverges() {
    let td = repo(&[
        ("package.json", r#"{"name":"openagent-diff","private":true,"type":"module"}"#),
        ("packages/agent-data/src/provided-command.ts", OPENAGENT_200752B77_TS),
    ]);
    write(td.path(), "packages/agent-data/src/provided-command.ts", OPENAGENT_FD3F1EF56_TS);
    commit(td.path(), "introduce overwrite fast path");

    let report = run_parity_json(td.path(), &["--diff", "main..HEAD"]);
    assert!(report["base"].is_string());
    assert!(report["head"].is_string());
    let case = &report["cases"][0];
    assert_eq!(case["status"], "witness");
    assert!(case["headline"].as_str().unwrap().contains("Regression from base"), "headline: {}", case["headline"]);
    assert_eq!(case["interactive"]["regression_from_base"], true);
}

#[test]
fn trailing_blank_write_and_crlf_handling_are_detected_accurately() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"edge-cases","private":true,"type":"module"}"#);

    // 1. Both paths use last line on every exit code, so 0/84 nonempty-write transcripts disagree,
    //    but fast path overwrites `said = line` -> trailing blank write `["a", "   "]` breaks!
    write(
        td.path(),
        "src/trailing_blank.ts",
        r#"
import { execFile } from 'node:child_process'
type Res = { ok: true; output: string } | { ok: false; error: string }
declare function loadCli(cmd: string): Promise<((argv: string[], io: { stderr(l: string): void }) => Promise<number>) | undefined>

export async function runFallback(cmd: string, args: string[]): Promise<Res> {
  const run = await new Promise<{ failed?: string; out: string }>(resolve => {
    execFile(cmd, [...args], { encoding: 'utf8' }, (err, out, stderr) => {
      if (!err) return resolve({ out })
      const line = stderr.trim().split('\n').at(-1)?.trim()
      resolve({ failed: line || 'failed', out })
    })
  })
  if (run.failed !== undefined) return { ok: false, error: run.failed }
  return { ok: true, output: run.out }
}

export async function runFast(cmd: string, args: string[]): Promise<Res> {
  const cli = await loadCli(cmd)
  if (!cli) return runFallback(cmd, args)
  let said = ''
  const code = await cli([...args], { stderr: line => { said = line } })
  if (code !== 0) return { ok: false, error: said.trim().split('\n').at(-1)?.trim() || 'failed' }
  return { ok: true, output: '' }
}
"#,
    );

    // 2. Fallback splits on `/\r?\n/` while fast path splits on `'\n'` WITHOUT trimming selected line -> CRLF `["a\r\nb"]` breaks!
    write(
        td.path(),
        "src/crlf_mismatch.ts",
        r#"
import { execFile } from 'node:child_process'
type Res = { ok: true; output: string } | { ok: false; error: string }
declare function loadCli(cmd: string): Promise<((argv: string[], io: { stderr(l: string): void }) => Promise<number>) | undefined>

export async function runCrlfFallback(cmd: string, args: string[]): Promise<Res> {
  const run = await new Promise<{ failed?: string; out: string }>(resolve => {
    execFile(cmd, [...args], { encoding: 'utf8' }, (err, out, stderr) => {
      if (!err) return resolve({ out })
      const lines = stderr.trim().split(/\r?\n/)
      const said = (err as { code?: unknown }).code === 2 ? lines[0] : lines.at(-1)
      resolve({ failed: said || 'failed', out })
    })
  })
  if (run.failed !== undefined) return { ok: false, error: run.failed }
  return { ok: true, output: run.out }
}

export async function runCrlfFast(cmd: string, args: string[]): Promise<Res> {
  const cli = await loadCli(cmd)
  if (!cli) return runCrlfFallback(cmd, args)
  let stderr = ''
  const code = await cli([...args], { stderr: line => { stderr += `${line}\n` } })
  if (code !== 0) {
    const lines = stderr.trim().split('\n')
    const said = code === 2 ? lines[0] : lines.at(-1)
    return { ok: false, error: said || 'failed' }
  }
  return { ok: true, output: '' }
}
"#,
    );

    let report = run_parity_json(td.path(), &[]);
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 2, "expected 2 cases: {report}");

    let trailing = cases.iter().find(|c| c["id"].as_str().unwrap().contains("trailing_blank.ts")).expect("trailing blank case");
    assert_eq!(trailing["status"], "witness", "trailing: {trailing}");
    assert_eq!(trailing["interactive"]["mismatches"], 0);
    assert_eq!(trailing["interactive"]["transcripts"][0]["writes"], serde_json::json!(["a", "   "]));

    let crlf = cases.iter().find(|c| c["id"].as_str().unwrap().contains("crlf_mismatch.ts")).expect("crlf case");
    assert_eq!(crlf["status"], "witness", "crlf: {crlf}");
    assert_eq!(crlf["interactive"]["transcripts"][0]["writes"], serde_json::json!(["a\r\nb"]));
    assert_eq!(crlf["interactive"]["transcripts"][0]["results"]["2"]["fallback"], "\"a\"");
    assert_eq!(crlf["interactive"]["transcripts"][0]["results"]["2"]["fast"], "\"a\\r\"");
}

#[test]
fn negative_and_unknown_controls_never_fabricate_witnesses() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"controls","private":true,"type":"module"}"#);

    // 1. Inequivalent forwarded argument lists (`['--extra', ...args]`).
    write(
        td.path(),
        "src/bad_args.ts",
        r#"
import { execFile } from 'node:child_process'
type Res = { ok: true; output: string } | { ok: false; error: string }
declare function loadCli(cmd: string): Promise<((argv: string[], io: { stderr(l: string): void }) => Promise<number>) | undefined>

export async function runArgsFallback(cmd: string, args: string[]): Promise<Res> {
  const run = await new Promise<{ failed?: string; out: string }>(resolve => {
    execFile(cmd, [...args], { encoding: 'utf8' }, (err, out, stderr) => {
      if (!err) return resolve({ out })
      resolve({ failed: stderr.trim().split('\n')[0]?.trim() || 'failed', out })
    })
  })
  if (run.failed !== undefined) return { ok: false, error: run.failed }
  return { ok: true, output: run.out }
}

export async function runArgsFast(cmd: string, args: string[]): Promise<Res> {
  const cli = await loadCli(cmd)
  if (!cli) return runArgsFallback(cmd, ['--extra', ...args])
  let said = ''
  const code = await cli([...args], { stderr: line => { said = line } })
  if (code !== 0) return { ok: false, error: said.trim().split('\n').at(-1)?.trim() || 'failed' }
  return { ok: true, output: '' }
}
"#,
    );

    // 2. Opaque / unsupported string transform (`customParseStderr(stderr)`).
    write(
        td.path(),
        "src/opaque_transform.ts",
        r#"
import { execFile } from 'node:child_process'
type Res = { ok: true; output: string } | { ok: false; error: string }
declare function loadCli(cmd: string): Promise<((argv: string[], io: { stderr(l: string): void }) => Promise<number>) | undefined>
declare function customParseStderr(stderr: string, code: unknown): string

export async function runOpaqueFallback(cmd: string, args: string[]): Promise<Res> {
  const run = await new Promise<{ failed?: string; out: string }>(resolve => {
    execFile(cmd, [...args], { encoding: 'utf8' }, (err, out, stderr) => {
      if (!err) return resolve({ out })
      resolve({ failed: customParseStderr(stderr, err.code) || 'failed', out })
    })
  })
  if (run.failed !== undefined) return { ok: false, error: run.failed }
  return { ok: true, output: run.out }
}

export async function runOpaqueFast(cmd: string, args: string[]): Promise<Res> {
  const cli = await loadCli(cmd)
  if (!cli) return runOpaqueFallback(cmd, args)
  let said = ''
  const code = await cli([...args], { stderr: line => { said = line } })
  if (code !== 0) return { ok: false, error: said.trim().split('\n').at(-1)?.trim() || 'failed' }
  return { ok: true, output: '' }
}
"#,
    );

    // 3. Unrelated functions with no guarded fallback edge -> skipped entirely.
    write(
        td.path(),
        "src/unrelated.ts",
        r#"
export function firstLine(stderr: string): string {
  return stderr.trim().split('\n')[0] ?? ''
}

export function lastLine(stderr: string): string {
  return stderr.trim().split('\n').at(-1) ?? ''
}
"#,
    );

    let report = run_parity_json(td.path(), &[]);
    let cases = report["cases"].as_array().unwrap();

    // Unrelated functions must not appear at all.
    assert!(!cases.iter().any(|c| c["id"].as_str().unwrap().contains("unrelated.ts")), "unexpected unrelated case: {cases:?}");

    // Bad forwarded args -> Unknown (never Witness).
    let bad_args = cases.iter().find(|c| c["id"].as_str().unwrap().contains("bad_args.ts")).expect("bad_args unknown case");
    assert_eq!(bad_args["status"], "unknown", "bad_args: {bad_args}");
    assert!(
        bad_args["unknown_reason"].as_str().unwrap().contains("inequivalent forwarded arguments"),
        "bad_args reason: {}",
        bad_args["unknown_reason"]
    );

    // Opaque transform -> Unknown (never Witness).
    let opaque = cases.iter().find(|c| c["id"].as_str().unwrap().contains("opaque_transform.ts")).expect("opaque unknown case");
    assert_eq!(opaque["status"], "unknown", "opaque: {opaque}");
    assert!(
        opaque["unknown_reason"].as_str().unwrap().contains("unsupported transform")
            || opaque["unknown_reason"].as_str().unwrap().contains("opaque"),
        "opaque reason: {}",
        opaque["unknown_reason"]
    );
}

#[test]
fn direct_module_import_pairs_fast_path_with_imported_fallback() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"cross-file","private":true,"type":"module"}"#);
    write(
        td.path(),
        "src/fallback.ts",
        r#"
import { execFile } from 'node:child_process'
export type CmdResult = { ok: true; output: string } | { ok: false; error: string }

export async function runChild(cmd: string, args: string[]): Promise<CmdResult> {
  const run = await new Promise<{ failed?: string; out: string }>(resolve => {
    execFile(cmd, [...args], { encoding: 'utf8' }, (err, out, stderr) => {
      if (!err) return resolve({ out })
      const lines = stderr.trim().split('\n')
      const said = ((err as { code?: unknown }).code === 2 ? lines[0] : lines.at(-1))?.trim()
      resolve({ failed: said || 'failed', out })
    })
  })
  if (run.failed !== undefined) return { ok: false, error: run.failed }
  return { ok: true, output: run.out }
}
"#,
    );
    write(
        td.path(),
        "src/fast.ts",
        r#"
import { runChild, type CmdResult } from './fallback'
declare function loadCli(cmd: string): Promise<((argv: string[], io: { stderr(l: string): void }) => Promise<number>) | undefined>

export async function callLocal(cmd: string, args: string[]): Promise<CmdResult> {
  const cli = await loadCli(cmd)
  if (!cli) return runChild(cmd, args)
  let said = ''
  const code = await cli([...args], { stderr: line => { said = line } })
  if (code !== 0) return { ok: false, error: said.trim().split('\n').at(-1)?.trim() || 'failed' }
  return { ok: true, output: '' }
}
"#,
    );

    let report = run_parity_json(td.path(), &[]);
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "report: {report}");
    assert_eq!(cases[0]["status"], "witness");
    assert_eq!(cases[0]["interactive"]["mismatches"], 24);
    assert_eq!(cases[0]["interactive"]["total"], 84);
}
