//! The dispatch rules: string-literal unions tested member by member in many files, and declared
//! again in another file.

mod support;

use support::{json, write};
use tempfile::TempDir;

/// The findings of one rule, as `path:line`, the message, the measure and `path:line note` per witness.
fn findings(dir: &std::path::Path, rule: &str) -> Vec<(String, String, u64, Vec<String>)> {
    let (_, report) = json(dir, &["--only", rule, "--fail-on", "none"]);
    let list = report["findings"].as_array().unwrap();
    list.iter()
        .map(|f| {
            let witness = f["witness"].as_array().unwrap();
            let notes =
                witness.iter().map(|w| format!("{}:{} {}", w["path"].as_str().unwrap(), w["span"]["line"], w["note"].as_str().unwrap()));
            let at = format!("{}:{}", f["path"].as_str().unwrap(), f["span"]["line"]);
            (at, f["message"].as_str().unwrap().to_string(), f["measure"].as_u64().unwrap(), notes.collect())
        })
        .collect()
}

const STATUS: &str = "export type Status = 'queued' | 'running' | 'done' | 'failed'\n\nexport interface Run {\n  status?: Status\n}\n";

#[test]
fn repeated_dispatch_names_each_dispatcher_and_needs_four() {
    let td = TempDir::new().unwrap();
    write(td.path(), "src/status.ts", STATUS);
    write(
        td.path(),
        "src/a.ts",
        "import type { Run } from './status'\n\nexport function label(run: Run): string {\n  return run?.status === `queued` ? 'waits' : run.status != 'running' ? 'ended' : 'works'\n}\n",
    );
    write(
        td.path(),
        "src/b.ts",
        "import type { Status } from './status'\n\nexport function over(status: Status): boolean {\n  return status === 'done' || status === 'failed' || status === 'queued'\n}\n",
    );
    write(
        td.path(),
        "src/c.ts",
        "import type { Run } from './status'\n\nexport const live = (runs: Run[]) =>\n  runs.filter(run => ['queued', 'running'].includes(run.status!))\n",
    );
    // Three dispatchers in three files: one short.
    assert_eq!(findings(td.path(), "repeated-dispatch"), []);
    write(
        td.path(),
        "src/c.ts",
        "import type { Run, Status } from './status'\n\nexport const live = (runs: Run[]) =>\n  runs.filter(run => ['queued', 'running'].includes(run.status!))\n\nexport function tone(status: Status): string {\n  if (status === 'failed') return 'red'\n  return status === 'done' ? 'green' : 'blue'\n}\n",
    );
    let notes = [
        "src/a.ts:4 `label` tests 2 of 4 members",
        "src/b.ts:4 `over` tests 3 of 4 members",
        "src/c.ts:4 `live` tests 2 of 4 members",
        "src/c.ts:7 `tone` tests 2 of 4 members",
    ];
    let message = "`Status` is tested member by member in 4 functions across 3 files";
    assert_eq!(
        findings(td.path(), "repeated-dispatch"),
        [("src/status.ts:1".to_string(), message.to_string(), 4, notes.map(String::from).to_vec())]
    );
}

#[test]
fn a_union_inside_a_larger_one_is_reported_as_the_larger_one() {
    let td = TempDir::new().unwrap();
    write(td.path(), "src/status.ts", STATUS);
    write(td.path(), "src/ended.ts", "export type Ended = 'running' | 'done' | 'failed'\n");
    for name in ["a", "b", "c", "d"] {
        let text = format!(
            "import type {{ Status }} from './status'\n\nexport function {name}(status: Status): boolean {{\n  return status === 'running' || status === 'done' || status === 'failed'\n}}\n"
        );
        write(td.path(), &format!("src/{name}.ts"), &text);
    }
    let found = findings(td.path(), "repeated-dispatch");
    assert_eq!(found.iter().map(|(at, ..)| at.as_str()).collect::<Vec<_>>(), ["src/status.ts:1"]);
}

#[test]
fn a_value_its_file_compares_with_another_literal_is_no_member() {
    let td = TempDir::new().unwrap();
    write(td.path(), "src/status.ts", STATUS);
    let check = |name: &str| {
        format!(
            "export function {name}(checks: {{ state: string }}[]): number {{\n  return checks.filter(check => check.state === 'failed' || check.state === 'running').length\n}}\n"
        )
    };
    for name in ["a", "b", "c", "d"] {
        write(td.path(), &format!("src/{name}.ts"), &check(name));
    }
    assert_eq!(findings(td.path(), "repeated-dispatch").len(), 1);
    // A check also passes or is skipped: `check.state` holds a check's states, not a `Status`.
    let passed = "\n\nexport function passed(checks: { state: string }[]): number {\n  return checks.filter(check => check.state === 'passed').length\n}\n";
    write(td.path(), "src/a.ts", &(check("a") + passed));
    write(td.path(), "src/b.ts", &(check("b") + passed));
    assert_eq!(findings(td.path(), "repeated-dispatch"), []);
}

#[test]
fn duplicate_union_witnesses_the_copy_in_another_file() {
    let td = TempDir::new().unwrap();
    write(td.path(), "src/api/types.ts", "export type ApiOperation = 'build' | 'dev' | 'preview' | 'prerender'\n");
    // An alias of the union is no second declaration of its members.
    write(td.path(), "src/cli/parse.ts", "export type Command = 'dev' | 'build' | 'preview' | 'prerender'\nexport type Verb = Command\n");
    let message = "`ApiOperation` has the same 4 members as `Command` in src/cli/parse.ts";
    let expected = [("src/api/types.ts:1".to_string(), message.to_string(), 2, vec!["src/cli/parse.ts:1 as `Command`".to_string()])];
    assert_eq!(findings(td.path(), "duplicate-union"), expected);
    // Two declarations in one file are left to that file.
    write(td.path(), "src/api/types.ts", "export type ApiOperation = 'build' | 'dev'\n");
    write(
        td.path(),
        "src/cli/parse.ts",
        "export type Command = 'dev' | 'build' | 'preview'\nexport type Verb = 'preview' | 'dev' | 'build'\n",
    );
    assert_eq!(findings(td.path(), "duplicate-union"), []);
}
