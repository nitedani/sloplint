//! Engine 2, taint with shape and context, read through the binary's JSON: a hole is judged by the
//! text around it, a source is a platform value or a request handler's parameter by its position,
//! never by its name, and only the host of a URL is the request's to forge.

mod support;

use support::{json, write};
use tempfile::TempDir;

/// The report on a program of `files`.
fn report(files: &[(&str, &str)]) -> serde_json::Value {
    let td = TempDir::new().unwrap();
    for (path, text) in files {
        write(td.path(), path, text);
    }
    let (code, report) = json(td.path(), &["--fail-on", "none"]);
    assert_eq!(code, 0, "{report}");
    report
}

/// The `(path, line)` of each finding of `rule`, in output order.
fn lines(report: &serde_json::Value, rule: &str) -> Vec<(String, u64)> {
    let findings = report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == rule);
    let mut lines: Vec<(String, u64)> =
        findings.map(|f| (f["path"].as_str().unwrap().to_string(), f["span"]["line"].as_u64().unwrap())).collect();
    lines.sort();
    lines
}

fn at(path: &str, lines: &[u64]) -> Vec<(String, u64)> {
    lines.iter().map(|l| (path.to_string(), *l)).collect()
}

#[test]
fn a_script_slot_needs_lt_removed() {
    let text = "export function title(t: string): string {
  return `<script>document.title = ${JSON.stringify(t)}</script>`
}

export function escaped(t: string): string {
  return `<script>document.title = ${JSON.stringify(t).replace(/</g, '\\\\u003c')}</script>`
}

export function data(t: string): string {
  return `<script type=\"application/json\">${JSON.stringify(t)}</script>`
}

export function paragraph(t: string): string {
  return `<p title=\"x\">${JSON.stringify(t)}</p>`
}
";
    let report = report(&[("src/html.ts", text)]);
    assert_eq!(lines(&report, "unescaped-template-context"), at("src/html.ts", &[2, 10]));
    let finding = report["findings"].as_array().unwrap().iter().find(|f| f["rule"] == "unescaped-template-context").unwrap();
    assert_eq!(finding["trace"].as_array().map(Vec::len), Some(2), "the stringify call, then the script slot: {finding}");
}

#[test]
fn an_attribute_fragment_follows_every_use_of_the_report() {
    let source = "import { emit } from './output'
export function report(name: string, value: string) {
  const pair = name + '=' + JSON.stringify(value)
  emit(pair)
}
";
    for (destination, expected) in [
        ("navigator.clipboard.writeText(text)", false),
        ("console.info(text)", false),
        ("document.body.innerHTML = '<div ' + text + '>'", true),
        ("console.info(text); document.body.innerHTML = '<div ' + text + '>'", true),
        ("unknown(text)", true),
        ("const navigator = { clipboard: { writeText: unknown } }; navigator.clipboard.writeText(text)", true),
        ("console.log('ready'); unknown(text)", true),
        ("const console = { info: unknown }; console.info(text)", true),
    ] {
        let output = format!("export function emit(text: string) {{ {destination} }}");
        let result = report(&[("src/report.ts", source), ("src/output.ts", &output)]);
        let want = if expected { at("src/report.ts", &[3]) } else { vec![] };
        assert_eq!(lines(&result, "unescaped-template-context"), want, "{destination}");
    }
}

#[test]
fn a_mapped_fragment_keeps_its_context_through_join_and_return() {
    for (destination, expected) in [
        ("navigator.clipboard.writeText(line)", false),
        ("document.body.innerHTML = '<p ' + line + '>'", true),
        ("console.log(line); document.body.innerHTML = line", true),
    ] {
        let source = format!(
            "function format(data: Record<string, string>) {{
  return Object.entries(data).map(([k, v]) => k + '=' + JSON.stringify(v)).join(' ')
}}
export function show(data: Record<string, string>) {{
  const line = format(data)
  {destination}
}}
"
        );
        let result = report(&[("src/report.ts", &source)]);
        let want = if expected { at("src/report.ts", &[2]) } else { vec![] };
        assert_eq!(lines(&result, "unescaped-template-context"), want, "{destination}");
    }
}

#[test]
fn a_name_is_no_source() {
    // The same body twice: with parameters named like a request, and as a route handler.
    let body = "  await fetch(`https://${req.query.host}/status`)
  readFileSync('/srv/' + req.query.file)
  new RegExp(String(req.query.q))
  await fetch(String(request.url))
  new RegExp(userInput)";
    let named = format!(
        "import {{ readFileSync }} from 'node:fs'

export async function handle(req: any, request: any, userInput: string): Promise<void> {{
{body}
}}
"
    );
    let routed = format!(
        "import {{ readFileSync }} from 'node:fs'
import express from 'express'

const app = express()

app.get('/x', async (req: any, request: any, userInput: string) => {{
{body}
}})

export default app
"
    );
    let named = report(&[("src/named.ts", &named)]);
    for rule in ["request-forgery", "path-traversal-fs-sink", "unsafe-dynamic-regexp"] {
        assert_eq!(lines(&named, rule), Vec::new(), "{rule} took a parameter's name for a source");
    }
    let routed = report(&[("src/routed.ts", &routed)]);
    assert_eq!(lines(&routed, "request-forgery"), at("src/routed.ts", &[7]));
    assert_eq!(lines(&routed, "path-traversal-fs-sink"), at("src/routed.ts", &[8]));
    assert_eq!(lines(&routed, "unsafe-dynamic-regexp"), at("src/routed.ts", &[9]));
}

#[test]
fn only_the_authority_is_forgery() {
    let text = "import express from 'express'

const app = express()

app.get('/x', async (req, res) => {
  const searched = await fetch(`https://api.example.com/search?q=${String(req.query.q)}`)
  const user = await fetch(`https://api.example.com/users/${String(req.params.id)}`)
  const anchored = await fetch(`https://api.example.com/page#${String(req.query.section)}`)
  const status = await fetch(`https://${String(req.query.host)}/status`)
  const whole = await fetch(String(req.query.url))
  res.json([searched.status, user.status, anchored.status, status.status, whole.status])
})

export default app
";
    let report = report(&[("src/proxy.ts", text)]);
    assert_eq!(lines(&report, "request-forgery"), at("src/proxy.ts", &[9, 10]));
}

#[test]
fn a_request_field_handed_to_a_helper_is_reported_where_it_is_passed() {
    let helper = "export async function upstream(url: string): Promise<number> {
  const response = await fetch(url)
  return response.status
}
";
    let server = "import express from 'express'
import { upstream } from './upstream'

const app = express()

app.get('/proxy', async (req, res) => {
  res.json(await upstream(String(req.query.url)))
})

export default app
";
    let report = report(&[("src/upstream.ts", helper), ("src/server.ts", server)]);
    assert_eq!(lines(&report, "request-forgery"), at("src/server.ts", &[7]));
    let finding = report["findings"].as_array().unwrap().iter().find(|f| f["rule"] == "request-forgery").unwrap();
    let paths: Vec<&str> = finding["trace"].as_array().unwrap().iter().map(|s| s["path"].as_str().unwrap()).collect();
    assert_eq!(paths, ["src/server.ts", "src/server.ts", "src/upstream.ts"], "source, call, sink: {finding}");
}

#[test]
fn a_fetched_body_needs_a_status_check_when_the_path_takes_a_parameter() {
    let text = "export async function movie(pageContext: { routeParams: { id: string } }) {
  const response = await fetch(`https://example.com/api/films/${pageContext.routeParams.id}.json`)
  return response.json()
}

export async function movies() {
  const response = await fetch('https://example.com/api/films.json')
  return response.json()
}

export async function checked(id: string) {
  const response = await fetch(`https://example.com/api/films/${id}.json`)
  if (!response.ok) throw new Error(`no film ${id}`)
  return response.json()
}

export async function checkedAfter(id: string) {
  const response = await fetch(`https://example.com/api/films/${id}.json`)
  const body = await response.json()
  if (response.status !== 200) throw new Error(`no film ${id}`)
  return body
}

export async function local(port: number) {
  const response = await fetch(`http://127.0.0.1:${port}/status`)
  return response.json()
}
";
    let report = report(&[("src/data.ts", text)]);
    assert_eq!(lines(&report, "unchecked-fetch-status"), at("src/data.ts", &[2]));
}

#[test]
fn a_parser_that_throws_needs_a_try_or_a_check_on_external_text() {
    let text = "import express from 'express'

const app = express()

export function hash(): string {
  return decodeURIComponent(location.hash.slice(1))
}

export function guardedHash(): string {
  try {
    return decodeURIComponent(location.hash.slice(1))
  } catch {
    return ''
  }
}

app.get('/go', (req, res) => {
  const fixed = new URL('https://example.com/start')
  const own = new URL(req.url, 'http://localhost')
  const next = new URL(String(req.query.next))
  const checked = String(req.query.back)
  if (URL.canParse(checked)) res.redirect(new URL(checked).href)
  res.json([fixed.href, own.href, next.href])
})

export default app
";
    let report = report(&[("src/parse.ts", text)]);
    assert_eq!(lines(&report, "partial-function-on-external-text"), at("src/parse.ts", &[6, 20]));
}
