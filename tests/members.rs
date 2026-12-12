//! `phantom-option-member` and `write-only-field` through the binary: the member names each file
//! reads, writes and quotes, joined over the closed part of the program. The cases that expect a
//! finding need W8's Frontier and Demand; until they land, every type and function is open and
//! these rules report nothing.

mod support;

use support::{json, write};
use tempfile::TempDir;

/// `rule`'s findings, as `path:line message`, then each witness as `  path:line note`.
fn findings(dir: &std::path::Path, rule: &str) -> Vec<String> {
    let (code, report) = json(dir, &["--only", rule, "--fail-on", "none"]);
    assert_eq!(code, 0);
    let mut out = Vec::new();
    for f in report["findings"].as_array().unwrap() {
        out.push(format!("{}:{} {}", f["path"].as_str().unwrap(), f["span"]["line"], f["message"].as_str().unwrap()));
        for w in f["witness"].as_array().into_iter().flatten() {
            out.push(format!("  {}:{} {}", w["path"].as_str().unwrap(), w["span"]["line"], w["note"].as_str().unwrap()));
        }
    }
    out
}

/// An application: `src/main.ts` runs, and exports nothing.
fn app(files: &[(&str, &str)]) -> TempDir {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", "{ \"name\": \"app\", \"private\": true, \"type\": \"module\", \"main\": \"src/main.ts\" }\n");
    for (path, text) in files {
        write(td.path(), path, text);
    }
    td
}

const LOG: &str = "export interface LogOptions {\n  level?: string\n  color?: boolean\n}\n\n\
    export function log(text: string, { level = 'info', color = false }: LogOptions = {}) {\n  return color ? `[${level}] ${text}` : text\n}\n";
const LOG_MAIN: &str =
    "import { log } from './log'\n\nfunction start() {\n  log('a', { level: 'warn' })\n  log('b', {})\n  log('c')\n}\n\nstart()\n";

#[test]
#[ignore = "needs W8's Frontier and Demand: enable when they land"]
fn phantom_option_member_reports_an_option_no_call_passes() {
    let td = app(&[("src/log.ts", LOG), ("src/main.ts", LOG_MAIN)]);
    let expected = [
        "src/log.ts:6 no call of `log` passes `color` (3 calls)",
        "  src/main.ts:4 passes `{ level }`",
        "  src/main.ts:5 passes `{}`",
        "  src/main.ts:6 passes nothing there",
    ];
    assert_eq!(findings(td.path(), "phantom-option-member"), expected);
}

const RUN: &str = "export interface RunOptions {\n  dir: string\n  dryRun?: boolean\n}\n\n\
    export function run(options: RunOptions) {\n  if (options.dryRun) return 'dry'\n  return options.dir\n}\n";
const RUN_MAIN: &str = "import { run } from './run'\n\nconsole.log(run({ dir: '.' }))\n";

#[test]
#[ignore = "needs W8's Frontier and Demand: enable when they land"]
fn phantom_option_member_reports_an_optional_member_read_and_never_set() {
    let td = app(&[("src/run.ts", RUN), ("src/main.ts", RUN_MAIN)]);
    let expected = ["src/run.ts:3 `RunOptions.dryRun` is optional and read, but nothing sets it", "  src/run.ts:7 read here"];
    assert_eq!(findings(td.path(), "phantom-option-member"), expected);
}

#[test]
fn phantom_option_member_keeps_a_member_something_sets() {
    for (path, text) in [
        ("src/cli.ts", "import { run } from './run'\nexport const dry = () => run({ dir: '.', dryRun: true })\n"),
        ("src/cli.ts", "export const flags = ['dryRun']\n"),
        ("src/load.ts", "import type { RunOptions } from './run'\nexport const load = (text: string) => JSON.parse(text) as RunOptions\n"),
    ] {
        let td = app(&[("src/run.ts", RUN), ("src/main.ts", RUN_MAIN), (path, text)]);
        assert_eq!(findings(td.path(), "phantom-option-member"), Vec::<String>::new(), "{text}");
    }
}

#[test]
fn phantom_option_member_skips_public_options_of_a_library() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", "{ \"name\": \"runner\", \"version\": \"1.0.0\", \"exports\": { \".\": \"./src/run.ts\" } }\n");
    write(td.path(), "src/run.ts", RUN);
    write(td.path(), "src/self.ts", "import { run } from './run'\nexport const here = () => run({ dir: '.' })\n");
    assert_eq!(findings(td.path(), "phantom-option-member"), Vec::<String>::new());
}

const ROWS: &str = "export interface Row {\n  id: string\n  asOf?: number\n}\n\n\
    export function rows(at: number): Row[] {\n  return [{ id: 'a', ...(at ? { asOf: at } : {}) }]\n}\n";
const ROWS_MAIN: &str = "import { rows } from './rows'\n\nconsole.log(rows(Date.now()).map(row => row.id))\n";

#[test]
#[ignore = "needs W8's Frontier and Demand: enable when they land"]
fn write_only_field_reports_a_member_written_and_never_read() {
    let td = app(&[("src/rows.ts", ROWS), ("src/main.ts", ROWS_MAIN)]);
    let expected = ["src/rows.ts:3 `Row.asOf` is written and never read", "  src/rows.ts:7 written here"];
    assert_eq!(findings(td.path(), "write-only-field"), expected);
}

#[test]
fn write_only_field_keeps_a_member_read_quoted_indexed_or_serialized() {
    let read = ROWS_MAIN.replace("row.id", "[row.id, row.asOf]");
    let indexed = ROWS.replace("  id: string\n", "  [key: string]: unknown\n  id: string\n");
    let serialized = ROWS.replace("return [", "return JSON.stringify([").replace("}) }]", "}) }])").replace("Row[]", "string");
    let quoted = ROWS.replace("asOf?: number", "'asOf'?: number");
    for (rows, main) in [(ROWS, read.as_str()), (&indexed, ROWS_MAIN), (&serialized, ROWS_MAIN), (&quoted, ROWS_MAIN)] {
        let td = app(&[("src/rows.ts", rows), ("src/main.ts", main)]);
        assert_eq!(findings(td.path(), "write-only-field"), Vec::<String>::new(), "{rows}\n{main}");
    }
}

#[test]
fn write_only_field_skips_a_type_a_test_declares() {
    let test = format!("import {{ test }} from 'vitest'\n\n{ROWS}\ntest('rows', () => rows(1).map(row => row.id))\n");
    let td = app(&[("src/rows.test.ts", &test), ("src/main.ts", "console.log(1)\n")]);
    assert_eq!(findings(td.path(), "write-only-field"), Vec::<String>::new());
}
