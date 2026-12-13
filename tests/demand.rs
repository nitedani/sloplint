mod support;

use serde_json::Value;
use support::{json, write};
use tempfile::{TempDir, tempdir};

const APP: &str = r#"{ "name": "app", "private": true }"#;

fn findings(path: &std::path::Path, rules: &str) -> Vec<Value> {
    let (code, report) = json(path, &["--only", rules, "--fail-on", "none"]);
    assert_eq!(code, 0);
    report["findings"].as_array().unwrap().clone()
}

/// A private app whose `src/index.ts` runs `files`' code.
fn app(files: &[(&str, &str)]) -> TempDir {
    let dir = tempdir().unwrap();
    write(dir.path(), "package.json", APP);
    for (path, text) in files {
        write(dir.path(), path, text);
    }
    dir
}

fn lines(finding: &Value) -> Vec<(String, u64)> {
    let witness = finding["witness"].as_array().unwrap();
    witness.iter().map(|w| (w["path"].as_str().unwrap().to_string(), w["span"]["line"].as_u64().unwrap())).collect()
}

const CARD: &str = "export function Card({ title, note }: { title: string; note?: string }) {
  return <section>{title}{note}</section>
}
";

#[test]
fn unpassed_prop_names_every_site_tests_included() {
    let page = "import { Card } from './Card'
export function Page() {
  return (
    <main>
      <Card title=\"a\" />
      <Card title=\"b\" />
    </main>
  )
}
";
    let test = "import { render } from '@testing-library/react'
import { Card } from './Card'
test('card', () => {
  expect(render(<Card title=\"c\" />).container.textContent).toBe('c')
})
";
    let index = "import { Page } from './Page'\nPage()\n";
    let dir = app(&[("src/Card.tsx", CARD), ("src/Page.tsx", page), ("src/Card.test.tsx", test), ("src/index.tsx", index)]);
    let list = findings(dir.path(), "unpassed-prop");
    assert_eq!(list.len(), 1);
    assert_eq!(list[0]["path"], "src/Card.tsx");
    assert_eq!(list[0]["message"], "0 of 3 `<Card>` sites pass `note`");
    assert_eq!(list[0]["measure"], 3);
    let sites = [("src/Card.test.tsx", 4), ("src/Page.tsx", 5), ("src/Page.tsx", 6)];
    assert_eq!(lines(&list[0]), sites.map(|(p, l)| (p.to_string(), l)));

    write(dir.path(), "src/Card.test.tsx", &test.replace("title=\"c\"", "title=\"c\" note=\"n\""));
    assert!(findings(dir.path(), "unpassed-prop").is_empty(), "a test that passes the prop is a caller");
}

#[test]
fn a_component_rendered_under_another_name_is_closed() {
    let page = "import { Card as Tile } from './Card'
export function Page() {
  return [<Tile title=\"a\" />, <Tile title=\"b\" />]
}
";
    let dir = app(&[("src/Card.tsx", CARD), ("src/Page.tsx", page), ("src/index.tsx", "import { Page } from './Page'\nPage()\n")]);
    let list = findings(dir.path(), "unpassed-prop");
    assert_eq!(list.len(), 1, "{list:?}");
    assert_eq!(list[0]["message"], "0 of 2 `<Card>` sites pass `note`");
}

#[test]
fn a_package_that_publishes_the_component_keeps_it_open() {
    let page = "import { Card } from './Card'
export function Page() {
  return [<Card title=\"a\" />, <Card title=\"b\" />]
}
";
    let dir = app(&[("src/Card.tsx", CARD), ("src/Page.tsx", page), ("src/index.tsx", "import { Page } from './Page'\nPage()\n")]);
    assert_eq!(findings(dir.path(), "unpassed-prop").len(), 1);
    write(dir.path(), "package.json", r#"{ "name": "ui", "version": "1.0.0", "exports": "./src/index.tsx" }"#);
    write(dir.path(), "src/index.tsx", "export { Card } from './Card'\nexport { Page } from './Page'\n");
    assert!(findings(dir.path(), "unpassed-prop").is_empty(), "the package's users may pass `note`");
}

const PRUNE: &str = "export function prune(rows: string[], name: string): string[] {
  const left = rows.filter(row => row !== name)
  rows.length = 0
  rows.push(...left)
  return left
}
";

fn prune_app(caller: &str) -> TempDir {
    let index = "import { run } from './run'\nrun([])\n";
    app(&[("src/prune.ts", PRUNE), ("src/run.ts", caller), ("src/index.ts", index)])
}

#[test]
fn unused_result_counts_awaited_and_voided_statements() {
    let run = "import { prune } from './prune'
export async function run(rows: string[]) {
  prune(rows, 'a')
  await prune(rows, 'b')
  void prune(rows, 'c')
}
";
    let dir = prune_app(run);
    let list = findings(dir.path(), "unused-result");
    assert_eq!(list.len(), 1);
    assert_eq!(list[0]["message"], "3 calls, none uses what it returns");
    assert_eq!(list[0]["span"]["line"], 1);
    assert_eq!(lines(&list[0]), [3, 4, 5].map(|l| ("src/run.ts".to_string(), l)));
}

#[test]
fn a_function_that_escapes_its_call_sites_is_open() {
    let calls = "  prune(rows, 'a')\n  prune(rows, 'b')\n  prune(rows, 'c')\n";
    let escapes = [
        "export const kept = (rows: string[]) => [rows].map(r => r).forEach(r => prune.call(null, r, 'd'))\n",
        "export const table = { prune }\n",
        "export const later = () => setTimeout(prune, 1)\n",
    ];
    for escape in escapes {
        let run = format!("import {{ prune }} from './prune'\nexport function run(rows: string[]) {{\n{calls}}}\n{escape}");
        assert!(findings(prune_app(&run).path(), "unused-result").is_empty(), "{escape}");
    }
    let run = format!("import {{ prune }} from './prune'\nexport function run(rows: string[]) {{\n{calls}}}\n");
    assert_eq!(findings(prune_app(&run).path(), "unused-result").len(), 1);
}

#[test]
fn a_module_object_that_escapes_or_a_dynamic_import_opens_its_functions() {
    let run = "import { prune } from './prune'
export function run(rows: string[]) {
  prune(rows, 'a')
  prune(rows, 'b')
  prune(rows, 'c')
}
";
    let dir = prune_app(run);
    assert_eq!(findings(dir.path(), "unused-result").len(), 1);
    write(dir.path(), "src/registry.ts", "import * as all from './prune'\nexport const modules = [all]\n");
    write(dir.path(), "src/index.ts", "import { run } from './run'\nimport { modules } from './registry'\nrun(modules.map(String))\n");
    assert!(findings(dir.path(), "unused-result").is_empty(), "the namespace object escapes");
    write(dir.path(), "src/registry.ts", "export const load = async () => (await import('./prune')).prune\n");
    write(dir.path(), "src/index.ts", "import { run } from './run'\nimport { load } from './registry'\nrun([])\nvoid load()\n");
    assert!(findings(dir.path(), "unused-result").is_empty(), "a dynamic import reads it");
}

#[test]
fn dead_default_needs_a_known_value_at_every_call() {
    let connect = "export function connect(url: string, retries = 3, opts: { tls?: boolean } = {}, port?: number): string {
  return `${url}:${port ?? 80}?${retries}${opts.tls ?? ''}`
}
";
    let open = "import { connect } from './connect'
export function open() {
  return [connect('a', 5, { tls: true }, 1), connect('b', 0, {}, 2)]
}
";
    let index = "import { open } from './open'\nopen()\n";
    let dir = app(&[("src/connect.ts", connect), ("src/open.ts", open), ("src/index.ts", index)]);
    let list = findings(dir.path(), "dead-default");
    let mut messages: Vec<&str> = list.iter().map(|f| f["message"].as_str().unwrap()).collect();
    messages.sort();
    let expected = ["all 2 calls pass `opts`, so its default never applies", "all 2 calls pass `retries`, so its default never applies"];
    assert_eq!(messages, expected);
    assert_eq!(lines(&list[0]), [("src/open.ts".to_string(), 3), ("src/open.ts".to_string(), 3)]);

    write(
        dir.path(),
        "src/open.ts",
        &open
            .replace("connect('b', 0, {}, 2)", "connect('b', Number(url()), undefined, 2)")
            .replace("export function", "const url = () => '1'\nexport function"),
    );
    assert!(findings(dir.path(), "dead-default").is_empty(), "a call passes a value that may be undefined");
}

#[test]
fn demand_rules_stay_quiet_on_a_published_library_api() {
    let dir = tempdir().unwrap();
    write(dir.path(), "package.json", r#"{ "name": "lib", "version": "2.0.0", "exports": { ".": "./src/index.ts" } }"#);
    write(
        dir.path(),
        "src/index.ts",
        "export { prune } from './prune'\nexport { connect } from './connect'\nexport { Card } from './Card'\n",
    );
    write(dir.path(), "src/prune.ts", PRUNE);
    write(dir.path(), "src/connect.ts", "export function connect(url: string, retries = 3): string {\n  return url + retries\n}\n");
    write(dir.path(), "src/Card.tsx", CARD);
    let uses = "import { prune } from './prune'
import { connect } from './connect'
import { Card } from './Card'
export function uses(rows: string[]) {
  prune(rows, 'a')
  prune(rows, 'b')
  prune(rows, 'c')
  return [connect('a', 1), connect('b', 2), <Card title=\"a\" />, <Card title=\"b\" />]
}
";
    write(dir.path(), "src/uses.test.tsx", &format!("{uses}test('uses', () => expect(uses([])).toHaveLength(4))\n"));
    assert!(findings(dir.path(), "unpassed-prop,unused-result,dead-default").is_empty());
}

#[test]
fn caller_witnesses_include_the_last_site() {
    let calls = "  connect('loopback', 5)\n".repeat(37);
    let main = format!("import {{ connect }} from './connect'\nfunction run() {{\n{calls}}}\nrun()\n");
    let connect = "export function connect(url: string, retries = 3): string { return url + retries }\n";
    let dir = app(&[("src/index.ts", &main), ("src/connect.ts", connect)]);
    let list = findings(dir.path(), "constant-parameter,dead-default,unused-result");
    assert_eq!(list.len(), 4);
    let expected: Vec<_> = (3..=39).map(|line| ("src/index.ts".to_string(), line)).collect();
    for finding in list {
        assert_eq!(lines(&finding), expected, "{finding}");
    }
}
