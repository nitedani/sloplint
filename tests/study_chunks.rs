//! End-to-end tests for `--study chunks` (Every Byte Split exhaustive UTF-8 chunk-boundary solver).

mod support;

use serde_json::{Value, json};
use support::{code, json as run_json, slopzero, write};
use tempfile::TempDir;

const OPENAGENT_JSONL_TAILER: &str = r#"import type { FileHandle } from 'node:fs/promises'

export class JsonlTailer {
  private offset = 0
  private partial = ''
  private onLine: (value: unknown) => void

  constructor(onLine: (value: unknown) => void) {
    this.onLine = onLine
  }

  async pull(handle: FileHandle, size: number) {
    const buf = Buffer.alloc(size)
    const { bytesRead } = await handle.read(buf, 0, size, this.offset)
    if (bytesRead === 0) return
    this.offset += bytesRead
    this.partial += buf.subarray(0, bytesRead).toString('utf8')
    const lines = this.partial.split('\n')
    this.partial = lines.pop() ?? ''
    for (const line of lines) {
      if (!line.trim()) continue
      this.onLine(JSON.parse(line))
    }
  }
}
"#;

const VIKE_DUAL_WRITER: &str = r#"import { Writable } from 'node:stream'

export function createDualWriters() {
  let nodeOut = ''
  const nodeWritable = new Writable({
    write(chunk: Buffer | string, _encoding, callback) {
      const str = typeof chunk === 'string' ? chunk : chunk.toString('utf-8')
      nodeOut += str
      callback()
    },
  })

  let webOut = ''
  const decoder = new TextDecoder('utf-8')
  const webWritable = new WritableStream<Uint8Array>({
    write(chunk) {
      webOut += decoder.decode(chunk, { stream: true })
    },
    close() {
      webOut += decoder.decode()
    },
  })

  return { nodeWritable, webWritable, getNode: () => nodeOut, getWeb: () => webOut }
}
"#;

const FRESH_AND_STATELESS_TEXT_DECODER: &str = r#"export async function readFresh(stream: AsyncIterable<Uint8Array>) {
  let out = ''
  for await (const chunk of stream) {
    out += new TextDecoder('utf-8').decode(chunk)
  }
  return out
}

export async function readStatelessJson(stream: AsyncIterable<Uint8Array>) {
  const decoder = new TextDecoder()
  let partial = ''
  const rows: unknown[] = []
  for await (const chunk of stream) {
    partial += decoder.decode(chunk)
    const lines = partial.split('\n')
    partial = lines.pop() ?? ''
    for (const line of lines) {
      if (line) rows.push(JSON.parse(line))
    }
  }
  return rows
}
"#;

const SAFE_CONTROLS: &str = r#"import * as fs from 'node:fs'
import * as fsp from 'node:fs/promises'
import { StringDecoder } from 'node:string_decoder'

export function safeStringDecoder(stream: NodeJS.ReadableStream) {
  const decoder = new StringDecoder('utf8')
  let out = ''
  stream.on('data', (chunk: Buffer) => {
    out += decoder.write(chunk)
  })
  stream.on('end', () => {
    out += decoder.end()
  })
  return () => out
}

export async function safeConcatAfterLoop(stream: AsyncIterable<Buffer>) {
  const chunks: Buffer[] = []
  for await (const chunk of stream) {
    chunks.push(chunk)
  }
  return Buffer.concat(chunks).toString('utf8')
}

export async function safeWholeFileReads(path: string) {
  const a = fs.readFileSync(path, 'utf8')
  const b = fs.readFileSync(path).toString('utf8')
  const c = (await fsp.readFile(path)).toString('utf-8')
  return [a, b, c]
}

export async function safePersistentTextDecoderLoop(stream: AsyncIterable<Uint8Array>) {
  const decoder = new TextDecoder('utf-8')
  let out = ''
  for await (const chunk of stream) {
    out += decoder.decode(chunk, { stream: true })
  }
  out += decoder.decode()
  return out
}
"#;

fn fixture_project(files: &[(&str, &str)]) -> TempDir {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"chunks-fixture","private":true,"type":"module"}"#);
    for (path, content) in files {
        write(td.path(), path, content);
    }
    td
}

fn extract_embedded_json(html: &str) -> Value {
    let body = html
        .split_once(r#"<script type="application/json" id="slopzero-data">"#)
        .expect("missing embedded StudyReport script")
        .1
        .split_once("</script>")
        .expect("unclosed script")
        .0;
    serde_json::from_str(body).expect("valid embedded StudyReport JSON")
}

#[test]
fn openagent_jsonl_tailer_proves_240_of_256_silent_json_corruptions() {
    let td = fixture_project(&[("src/jsonl-tail.ts", OPENAGENT_JSONL_TAILER)]);
    let (status, report) = run_json(td.path(), &["--study", "chunks"]);
    assert_eq!(status, 0);
    assert_eq!(report["study"], "chunks");

    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected 1 case, got: {report}");

    let case = &cases[0];
    assert_eq!(case["study"], "chunks");
    assert_eq!(case["status"], "exhaustive_within_scope");
    assert_eq!(case["headline"], "Your JSON parsed cleanly 256 times and silently changed the string in 240 of them");
    assert_eq!(
        case["summary_metrics"],
        json!([["Partitions", "256"], ["Parsed valid JSON", "256"], ["Identical", "16"], ["Silently changed", "240"],])
    );

    let site = &case["sites"][0];
    assert_eq!(site["path"], "src/jsonl-tail.ts");
    assert_eq!(site["line"], 17);

    let interactive = &case["interactive"];
    assert_eq!(interactive["kind"], "chunks");
    assert_eq!(interactive["bytes"], json!([34, 195, 169, 240, 159, 146, 161, 34, 10]));
    assert_eq!(interactive["bad_cuts"], json!([2, 4, 5, 6]));
    assert_eq!(interactive["default_cuts"], json!([2]));
    assert_eq!(interactive["single_read"], "\"é💡\"\n");
    assert_eq!(interactive["expect_json"], true);
    assert_eq!(
        interactive["splits"]["2"],
        json!({
            "decoded": "\"\u{fffd}\u{fffd}💡\"\n",
            "json_valid": true,
            "changed": true,
        })
    );
    assert_eq!(interactive["splits"]["1"]["changed"], false);
    assert_eq!(interactive["splits"]["1"]["json_valid"], true);

    let alts = case["alternatives"].as_array().unwrap();
    assert_eq!(alts.len(), 3);
    assert_eq!(alts[0]["label"], "One read");
    assert_eq!(alts[0]["breaks"], false);
    assert_eq!(alts[1]["label"], "Split after byte 2");
    assert_eq!(alts[1]["breaks"], true);
    assert_eq!(alts[2]["label"], "Persistent StringDecoder / TextDecoder({ stream: true })");
    assert_eq!(alts[2]["breaks"], false);
}

#[test]
fn vike_dual_writer_flags_node_writer_and_skips_web_stream_true_writer() {
    let td = fixture_project(&[("src/stream.ts", VIKE_DUAL_WRITER)]);
    let (status, report) = run_json(td.path(), &["--study", "chunks"]);
    assert_eq!(status, 0);

    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected only Node writer to fire, got: {report}");

    let case = &cases[0];
    assert_eq!(case["status"], "exhaustive_within_scope");
    assert_eq!(case["headline"], "28 of 32 chunk splits of \"A💡Z\" silently replace characters with U+FFFD");
    assert_eq!(case["sites"][0]["path"], "src/stream.ts");
    assert_eq!(case["sites"][0]["line"], 7);

    let interactive = &case["interactive"];
    assert_eq!(interactive["kind"], "chunks");
    assert_eq!(interactive["bytes"], json!([65, 240, 159, 146, 161, 90]));
    assert_eq!(interactive["bad_cuts"], json!([2, 3, 4]));
    assert_eq!(interactive["default_cuts"], json!([2]));
    assert_eq!(interactive["single_read"], "A💡Z");
    assert_eq!(interactive["expect_json"], false);
    assert_eq!(interactive["splits"]["2"]["decoded"], "A\u{fffd}\u{fffd}\u{fffd}\u{fffd}Z");
    assert_eq!(interactive["splits"]["2"]["changed"], true);
}

#[test]
fn fresh_and_stateless_text_decoder_loops_are_detected() {
    let td = fixture_project(&[("src/decoders.ts", FRESH_AND_STATELESS_TEXT_DECODER)]);
    let (status, report) = run_json(td.path(), &["--study", "chunks"]);
    assert_eq!(status, 0);

    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 2, "expected 2 TextDecoder cases, got: {report}");
    assert_eq!(cases[0]["interactive"]["expect_json"], false);
    assert_eq!(cases[0]["interactive"]["bad_cuts"], json!([2, 3, 4]));
    assert_eq!(cases[1]["interactive"]["expect_json"], true);
    assert_eq!(cases[1]["interactive"]["bad_cuts"], json!([2, 4, 5, 6]));
}

#[test]
fn negative_controls_and_test_files_produce_zero_cases() {
    let td = fixture_project(&[
        ("src/safe.ts", SAFE_CONTROLS),
        ("src/jsonl-tail.test.ts", OPENAGENT_JSONL_TAILER),
        ("src/stream.spec.ts", VIKE_DUAL_WRITER),
    ]);
    let (status, report) = run_json(td.path(), &["--study", "chunks"]);
    assert_eq!(status, 0);
    assert_eq!(report["cases"], json!([]), "expected 0 cases on safe controls + test files: {report}");
}

#[test]
fn html_and_text_outputs_embed_chunks_study_report() {
    let td = fixture_project(&[("src/jsonl-tail.ts", OPENAGENT_JSONL_TAILER)]);

    let text_out = slopzero(td.path(), &["--study", "chunks"]);
    assert_eq!(code(&text_out), 0, "stderr: {}", String::from_utf8_lossy(&text_out.stderr));
    let text = String::from_utf8(text_out.stdout).unwrap();
    assert!(text.contains("Your JSON parsed cleanly 256 times and silently changed the string in 240 of them"), "{text}");
    assert!(text.contains("src/jsonl-tail.ts:17:"), "{text}");

    let html_out = slopzero(td.path(), &["--study", "chunks", "--format", "html"]);
    assert_eq!(code(&html_out), 0, "stderr: {}", String::from_utf8_lossy(&html_out.stderr));
    let html = String::from_utf8(html_out.stdout).unwrap();
    let embedded = extract_embedded_json(&html);
    assert_eq!(embedded["study"], "chunks");
    assert_eq!(embedded["cases"].as_array().unwrap().len(), 1);
    assert_eq!(embedded["cases"][0]["interactive"]["kind"], "chunks");
    assert_eq!(embedded["cases"][0]["interactive"]["bad_cuts"], json!([2, 4, 5, 6]));
}
