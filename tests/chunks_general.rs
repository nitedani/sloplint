//! Chunk boundaries survive helper extraction, module linking and worker scheduling.

mod support;

use serde_json::Value;
use std::process::Command;
use support::write;
use tempfile::TempDir;

const INLINE: &str = "new TextDecoder('utf-8').decode(chunk)";
const HELPER: &str = "export function piece(bytes: Uint8Array) { return new TextDecoder('utf-8').decode(bytes) }";
const PERSISTENT: &str = "const decoder = new TextDecoder('utf-8')";

fn collector(before: &str, expression: &str, after: &str) -> String {
    format!(
        "export async function collect(input: AsyncIterable<Uint8Array>) {{
  {before}
  let out = ''
  for await (const chunk of input) {{
    out += {expression}
  }}
  {after}
  return out
}}"
    )
}

fn check(files: &[(&str, &str)], expected: usize) -> Vec<Value> {
    let dir = TempDir::new().unwrap();
    for &(path, text) in files {
        write(dir.path(), path, text);
    }
    let scan = |workers: &str| {
        let out = Command::new(env!("CARGO_BIN_EXE_slopzero"))
            .env("RAYON_NUM_THREADS", workers)
            .args(["--format", "json"])
            .arg(dir.path())
            .output()
            .unwrap();
        assert!(matches!(out.status.code(), Some(0 | 1)), "{}", String::from_utf8_lossy(&out.stderr));
        let report: Value = serde_json::from_slice(&out.stdout).unwrap();
        report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == "utf8-chunk-boundary-corruption").cloned().collect::<Vec<_>>()
    };
    let findings = scan("1");
    assert_eq!(findings, scan("4"));
    assert_eq!(findings.len(), expected, "{findings:?}");
    findings
}

#[test]
fn inline() {
    check(&[("read.ts", &collector("", INLINE, ""))], 1);
}

#[test]
fn local_helper() {
    let read = collector("", "piece(chunk)", "");
    check(&[("read.ts", &format!("{HELPER}\n{read}"))], 1);
}

#[test]
fn imported_helper() {
    let read = collector("", "piece(chunk)", "");
    check(&[("read.ts", &format!("import {{ piece }} from './piece'\n{read}")), ("piece.ts", HELPER)], 1);
}

#[test]
fn reexported_helper() {
    let read = collector("", "part(chunk)", "");
    check(
        &[
            ("read.ts", &format!("import {{ decode as part }} from './barrel'\n{read}")),
            ("barrel.ts", "export { piece as decode } from './piece'"),
            ("piece.ts", HELPER),
        ],
        1,
    );
}

#[test]
fn streaming_with_eof_flush() {
    check(&[("read.ts", &collector(PERSISTENT, "decoder.decode(chunk, { stream: true })", "out += decoder.decode()"))], 0);
}

#[test]
fn persistent_decoder_flushing_each_call() {
    check(&[("read.ts", &collector(PERSISTENT, "decoder.decode(chunk)", ""))], 1);
}

#[test]
fn shadowed_constructor() {
    let shadow = "class TextDecoder { decode(bytes: Uint8Array) { return String(bytes.byteLength) } }";
    check(&[("read.ts", &format!("{shadow}\n{}", collector("", "new TextDecoder().decode(chunk)", "")))], 0);
}

#[test]
fn unrelated_decoder() {
    let read = collector("const other = new StringDecoder('utf8')", INLINE, "");
    check(&[("read.ts", &format!("import {{ StringDecoder }} from 'node:string_decoder'\n{read}"))], 1);
}

#[test]
fn every_file_has_its_own_witness() {
    let names: Vec<_> = (0..35).map(|i| format!("read{i}.ts")).collect();
    let read = collector("", INLINE, "");
    let findings = check(&names.iter().map(|name| (name.as_str(), read.as_str())).collect::<Vec<_>>(), 35);
    for name in names {
        assert!(findings.iter().any(|f| f["path"] == name), "{name}");
    }
}

#[test]
fn streaming_depends_on_the_actual_decoder_and_where_it_flushes() {
    let source = r#"import { TextDecoder as Decoder } from 'node:util'
function part(bytes, decoder) { return decoder.decode(bytes, {stream: true}) }
export function collect(input) {
  const continuous = new Decoder()
  const interrupted = new Decoder()
  let out = ''
  for (const data of input) {
    out += part(data, continuous)
    out += part(data, new Decoder())
    out += part(data, interrupted)
    out += interrupted.decode()
  }
  return out + continuous.decode()
}"#;
    let findings = check(&[("read.ts", source)], 2);
    assert_eq!(findings[0]["span"]["line"], 9);
    assert_eq!(findings[1]["span"]["line"], 10);
}

#[test]
fn callbacks_and_reader_results_supply_bytes_but_whole_inputs_do_not() {
    let source = r#"import { Transform } from 'node:stream'
import { StringDecoder as Strings } from 'string_decoder'
export async function collect(input, reader) {
  let out = ''
  input.on('data', data => out += new Strings().write(data))
  input.addEventListener('data', e => out += new TextDecoder().decode(e.data))
  new Transform({ transform(data) { this.push(data.toString('utf8')) } })
  while (true) {
    const {value, done} = await reader.read()
    if (done) break
    out += Buffer.prototype.toString.call(value, 'utf8')
    out += new TextDecoder().decode(await input.arrayBuffer())
    out += new TextDecoder('utf-16').decode(value)
  }
  return out
}"#;
    let findings = check(&[("read.ts", source)], 4);
    let lines: Vec<_> = findings.iter().map(|f| f["span"]["line"].as_u64().unwrap()).collect();
    assert_eq!(lines, [5, 6, 7, 11]);
}
