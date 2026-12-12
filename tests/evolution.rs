//! The history rules on real repositories: each commit is built here, then slopzero reads the window.

mod support;

use std::path::Path;
use std::process::Command;
use support::{commit, git, json, repo, write};
use tempfile::TempDir;

/// An empty repository on `main`.
fn history() -> TempDir {
    let td = repo(&[]);
    git(td.path(), &["checkout", "-q", "main"]);
    td
}

/// Commits everything with author and committer time `days` after 2026-01-01.
fn commit_on(dir: &Path, message: &str, days: i64) {
    let date = format!("{} +0000", 1_767_225_600 + days * 86_400);
    git(dir, &["add", "-A"]);
    let out = Command::new("git")
        .current_dir(dir)
        .args(["commit", "-q", "-m", message])
        .env("GIT_AUTHOR_DATE", &date)
        .env("GIT_COMMITTER_DATE", &date)
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
}

fn sha(dir: &Path, rev: &str) -> String {
    let out = Command::new("git").current_dir(dir).args(["rev-parse", "--short=7", rev]).output().unwrap();
    String::from_utf8(out.stdout).unwrap().trim().to_string()
}

/// The findings of `rule` alone.
fn found(dir: &Path, rule: &str, args: &[&str]) -> Vec<serde_json::Value> {
    let (_, report) = json(dir, &[args, &["--only", rule, "--fail-on", "none"]].concat());
    report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == rule).cloned().collect()
}

fn notes(finding: &serde_json::Value) -> Vec<String> {
    finding["witness"].as_array().unwrap().iter().map(|w| w["note"].as_str().unwrap().to_string()).collect()
}

/// `load` with each of `guards` as the first statements of its body.
fn loader(name: &str, guards: &[&str]) -> String {
    let guards: String = guards.iter().map(|g| format!("  {g}\n")).collect();
    format!(
        "export function {name}(read: (path: string) => string, path: string) {{\n{guards}  const started = Date.now()\n  const text = read(path)\n  const lines = text.split('\\n')\n  const kept = lines.filter((line) => line.length > 0)\n  console.info(path, Date.now() - started)\n  return kept.join('\\n')\n}}\n"
    )
}

const GUARDS: [(&str, &str); 3] = [
    ("if (!path) return ''", "Read nothing without a path"),
    ("if (path.endsWith('/')) throw new Error('a directory')", "Refuse directories"),
    ("if (path.startsWith('http')) return ''", "Leave remote paths to the fetcher"),
];

/// `src/load.ts` holding `name`, then one commit per guard of `GUARDS`, each kept.
fn guarded(name: &str) -> TempDir {
    let td = history();
    write(td.path(), "src/load.ts", &loader(name, &[]));
    commit(td.path(), "Add the loader");
    for i in 0..GUARDS.len() {
        let guards: Vec<&str> = GUARDS[..=i].iter().map(|(g, _)| *g).collect();
        write(td.path(), "src/load.ts", &loader(name, &guards));
        commit(td.path(), GUARDS[i].1);
    }
    td
}

#[test]
fn a_function_patched_with_guards_that_stayed_is_reported_whatever_the_commits_say() {
    let td = guarded("load");
    let dir = td.path();
    let found = found(dir, "patch-pileup", &[]);
    assert_eq!(found.len(), 1, "{found:?}");
    let finding = &found[0];
    assert_eq!((finding["measure"].as_u64(), finding["span"]["line"].as_u64()), (Some(3), Some(1)));
    assert!(finding["message"].as_str().unwrap().contains("0 of the commits are named as fixes"), "{finding}");
    let notes = notes(finding);
    assert_eq!(
        notes[0],
        format!("{} Leave remote paths to the fetcher, added the guard at :4 `if (path.startsWith('http')) return ''`", sha(dir, "HEAD"))
    );
    assert_eq!(notes.len(), 3, "{notes:?}");

    write(dir, "src/load.ts", &loader("load", &[]));
    commit(dir, "Simplify the loader");
    assert_eq!(self::found(dir, "patch-pileup", &[]), Vec::<serde_json::Value>::new(), "guards that are gone pile up nothing");
    write(dir, "src/load.ts", &loader("load", &[GUARDS[0].0, GUARDS[1].0]));
    commit(dir, "Bring the checks back");
    assert_eq!(self::found(dir, "patch-pileup", &[]), Vec::<serde_json::Value>::new(), "guards brought back in one commit are one patch");

    let parser = guarded("parseLines");
    assert_eq!(self::found(parser.path(), "patch-pileup", &[]), Vec::<serde_json::Value>::new(), "a parser's guards are its job");
}

#[test]
fn the_commit_that_writes_a_function_is_not_a_patch_of_it() {
    let td = history();
    let dir = td.path();
    write(dir, "src/load.ts", "export const version = 1\n");
    commit(dir, "Add the module");
    for i in 0..GUARDS.len() {
        let guards: Vec<&str> = GUARDS[..=i].iter().map(|(g, _)| *g).collect();
        write(dir, "src/load.ts", &format!("export const version = 1\n{}", loader("load", &guards)));
        commit(dir, GUARDS[i].1);
    }
    assert_eq!(found(dir, "patch-pileup", &[]), Vec::<serde_json::Value>::new(), "two later commits added a guard");
}

#[test]
fn a_guard_that_comes_with_a_feature_is_not_a_patch() {
    let td = guarded("load");
    let dir = td.path();
    git(dir, &["reset", "-q", "--hard", "HEAD~1"]);
    let mut grown = loader("load", &[GUARDS[0].0, GUARDS[1].0, GUARDS[2].0]);
    let extra: String = (0..6).map(|i| format!("  console.info('step {i}')\n")).collect();
    grown = grown.replace("  return kept", &format!("{extra}  return kept"));
    write(dir, "src/load.ts", &grown);
    commit(dir, "Log each step and leave remote paths to the fetcher");
    assert_eq!(found(dir, "patch-pileup", &[]), Vec::<serde_json::Value>::new());
}

#[test]
fn a_change_that_adds_another_surviving_guard_worsens_the_pileup() {
    let td = guarded("load");
    let dir = td.path();
    git(dir, &["checkout", "-q", "-b", "elsewhere"]);
    write(dir, "src/other.ts", "export const other = 1\n");
    commit(dir, "Add another module");
    assert_eq!(found(dir, "patch-pileup", &["--diff", "main"]), Vec::<serde_json::Value>::new(), "the pileup is inherited");

    git(dir, &["checkout", "-q", "-b", "more", "main"]);
    let guards: Vec<&str> = GUARDS.iter().map(|(g, _)| *g).chain(["if (path.length > 4096) return ''"]).collect();
    write(dir, "src/load.ts", &loader("load", &guards));
    commit(dir, "Skip long paths");
    let found = found(dir, "patch-pileup", &["--diff", "main"]);
    assert_eq!(found.len(), 1, "{found:?}");
    let finding = &found[0];
    assert_eq!(
        (finding["status"].as_str(), finding["measure"].as_u64(), finding["base_measure"].as_u64()),
        (Some("worsened"), Some(4), Some(3))
    );
}

/// `Editor` with `fields` written into its body; `zoom` assigned in the constructor when `zoom` holds.
fn editor(fields: &str, zoom: bool) -> String {
    let zoom = if zoom { "    this.zoom = 1\n" } else { "" };
    format!(
        "export class Editor {{\n  static readonly MAX = 3\n  onClick = () => this.a\n  a = 0\n  b = ''\n{fields}  constructor(private readonly store: string) {{\n    this.a = 1\n{zoom}  }}\n  render() {{\n    return this.a\n  }}\n}}\n"
    )
}

#[test]
fn a_class_whose_fields_grew_commit_after_commit_is_reported_with_each_addition() {
    let td = history();
    let dir = td.path();
    let steps = [
        ("", false, "Add the editor"),
        ("  draft = ''\n  stroke = 0\n", false, "Draw strokes"),
        ("  draft = ''\n  stroke = 0\n", true, "Zoom"),
        ("  draft = ''\n  stroke = 0\n  selection: string[] = []\n", true, "Select"),
    ];
    for (fields, zoom, message) in steps {
        write(dir, "src/editor.ts", &editor(fields, zoom));
        commit(dir, message);
    }
    let found = found(dir, "state-accretion", &[]);
    assert_eq!(found.len(), 1, "{found:?}");
    let finding = &found[0];
    assert_eq!(finding["message"], "the class `Editor` grew its state in 3 commits, by 4 fields, and now holds 7");
    assert_eq!(finding["measure"], 4);
    assert_eq!(
        notes(finding),
        [
            format!("{} +selection", sha(dir, "HEAD")),
            format!("{} +zoom", sha(dir, "HEAD~1")),
            format!("{} +draft +stroke", sha(dir, "HEAD~2"))
        ]
    );

    write(dir, "src/editor.ts", &editor("  selection: string[] = []\n  tool = ''\n  color = ''\n  width = 1\n", true));
    commit(dir, "Pick tools instead of strokes");
    assert_eq!(self::found(dir, "state-accretion", &[]), Vec::<serde_json::Value>::new(), "state that also shrank is being reworked");
}

#[test]
fn a_module_whose_mutable_bindings_grew_is_reported_and_constants_do_not_count() {
    let td = history();
    let dir = td.path();
    let steps = [
        ("let count = 0\nconst LIMIT = 10\n", "Count calls"),
        ("let count = 0\nconst LIMIT = 10\nlet last = ''\n", "Remember the last call"),
        ("let count = 0\nconst LIMIT = 10\nlet last = ''\nconst seen = new Set<string>()\n", "Remember every caller"),
        (
            "let count = 0\nconst LIMIT = 10\nlet last = ''\nconst seen = new Set<string>()\nexport var queue: string[] = []\n",
            "Queue calls",
        ),
    ];
    for (state, message) in steps {
        write(dir, "src/calls.ts", &format!("{state}\nexport function call(name: string) {{\n  return name\n}}\n"));
        commit(dir, message);
    }
    let found = found(dir, "state-accretion", &[]);
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0]["message"], "the module grew its state in 3 commits, by 3 state slots, and now holds 4");
    assert_eq!(notes(&found[0])[0], format!("{} +queue", sha(dir, "HEAD")));

    let td = history();
    let dir = td.path();
    for (i, message) in ["Add limits", "Add a timeout", "Add a delay", "Add a size"].iter().enumerate() {
        let constants: String = (0..=i).map(|n| format!("const LIMIT_{n} = {n}\n")).collect();
        write(dir, "src/limits.ts", &format!("let count = 0\n{constants}"));
        commit(dir, message);
    }
    assert_eq!(self::found(dir, "state-accretion", &[]), Vec::<serde_json::Value>::new());
}

/// `Canvas` with a `useState` cell per name in `cells`.
fn canvas(cells: &[&str]) -> String {
    let state: String = cells.iter().map(|c| format!("  const [{c}, set_{c}] = useState(0)\n")).collect();
    let shown: Vec<String> = cells.iter().map(|c| format!("{{{c}}}")).collect();
    format!("import {{ useState }} from 'react'\n\nexport function Canvas() {{\n{state}  return <div>{}</div>\n}}\n", shown.join(""))
}

#[test]
fn a_component_whose_state_cells_grew_commit_after_commit_is_reported() {
    let td = history();
    let dir = td.path();
    let steps: [(&[&str], &str); 4] = [
        (&["width", "height", "scale"], "Draw the canvas"),
        (&["width", "height", "scale", "draft", "stroke"], "Draw strokes"),
        (&["width", "height", "scale", "draft", "stroke", "zoom"], "Zoom"),
        (&["width", "height", "scale", "draft", "stroke", "zoom", "selection"], "Select"),
    ];
    for (cells, message) in steps {
        write(dir, "src/Canvas.tsx", &canvas(cells));
        commit(dir, message);
    }
    let found = found(dir, "state-accretion", &[]);
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0]["message"], "the component `Canvas` grew its state in 3 commits, by 4 state cells, and now holds 7");
    assert_eq!(notes(&found[0])[2], format!("{} +draft +stroke", sha(dir, "HEAD~2")));
}

/// `total` with a branch per name in `names`, inside a loop.
fn totals(names: &[&str]) -> String {
    let branches: String = names.iter().map(|n| format!("    if (item.kind === '{n}') {{\n      sum += item.size\n    }}\n")).collect();
    format!(
        "export function total(items: {{ kind: string; size: number }}[]) {{\n  let sum = 0\n  for (const item of items) {{\n{branches}  }}\n  return sum\n}}\n"
    )
}

/// `describe` with one case per name in `names`, each testing its own flag.
fn dispatch(names: &[&str]) -> String {
    let cases: String = names
        .iter()
        .map(|n| format!("    case '{n}':\n      if (flags.{n}) {{\n        return '{n}!'\n      }}\n      return '{n}'\n"))
        .collect();
    format!(
        "export function describe(kind: string, flags: Record<string, boolean>) {{\n  switch (kind) {{\n{cases}    default:\n      return kind\n  }}\n}}\n"
    )
}

#[test]
fn a_function_that_gained_a_branch_in_each_of_four_commits_is_reported_and_a_dispatch_is_not() {
    let names = ["a", "b", "c", "d", "e", "f", "g", "h"];
    for (render, path, rule_fires) in [(totals as fn(&[&str]) -> String, "src/total.ts", true), (dispatch, "src/describe.ts", false)] {
        let td = history();
        let dir = td.path();
        write(dir, path, &render(&names[..4]));
        commit(dir, "Add it");
        for n in 4..names.len() {
            write(dir, path, &render(&names[..=n]));
            commit(dir, &format!("Support {}", names[n]));
        }
        let found = found(dir, "branch-accretion", &[]);
        assert_eq!(found.len(), usize::from(rule_fires), "{path}: {found:?}");
        if rule_fires {
            assert_eq!(found[0]["measure"], 4);
            assert_eq!(notes(&found[0])[0], format!("{} +`if (item.kind === 'h') {{` at :25", sha(dir, "HEAD")));
        }
    }
}

/// `Options` with `members`, exported or not.
fn options(export: &str, members: &str) -> String {
    format!(
        "{export}interface Options {{\n  name: string\n{members}}}\n\nexport function open(options: Options) {{\n  return options.name\n}}\n"
    )
}

#[test]
fn an_exported_interface_that_kept_gaining_optional_members_is_reported() {
    let steps = [
        ("  size: number\n", "Add options"),
        ("  size: number\n  retries?: number\n", "Retry"),
        ("  size: number\n  retries?: number\n  timeout?: number\n  signal?: AbortSignal\n", "Time out"),
        ("  size: number\n  retries?: number\n  timeout?: number\n  signal?: AbortSignal\n  resumeCommand?: string\n", "Resume"),
        ("  retries?: number\n  timeout?: number\n  signal?: AbortSignal\n  resumeCommand?: string\n  saved?: boolean\n", "Save"),
    ];
    for (export, fires) in [("export ", true), ("", false)] {
        let td = history();
        let dir = td.path();
        for (members, message) in steps {
            write(dir, "src/options.ts", &options(export, members));
            commit(dir, message);
        }
        let found = found(dir, "interface-churn", &[]);
        assert_eq!(found.len(), usize::from(fires), "{export:?}: {found:?}");
        if fires {
            assert_eq!(found[0]["measure"], 4);
            assert_eq!(notes(&found[0])[0], format!("{} +saved? -size", sha(dir, "HEAD")));
        }
    }
}

/// `build` as ten statements calling the `version`th set of helpers.
fn rewritten(version: usize) -> String {
    let calls: String = (0..8).map(|i| format!("  out.push(step{version}x{i}(input))\n")).collect();
    format!("export function build(input: string) {{\n  const out: string[] = []\n{calls}  return out\n}}\n")
}

#[test]
fn a_function_rewritten_again_and_again_within_a_month_is_reported_and_one_spread_over_months_is_not() {
    for (days_apart, fires) in [(2, true), (10, false)] {
        let td = history();
        let dir = td.path();
        for version in 0..7 {
            write(dir, "src/build.ts", &rewritten(version));
            commit_on(dir, &format!("Build it way {version}"), version as i64 * days_apart);
        }
        let found = found(dir, "function-churn-thrash", &[]);
        assert_eq!(found.len(), usize::from(fires), "{days_apart} days apart: {found:?}");
        if fires {
            assert_eq!(found[0]["measure"], 6);
            assert_eq!(notes(&found[0])[0], format!("{} 2026-01-13 replaced 80% of the body", sha(dir, "HEAD")));
        }
    }
}

#[test]
fn a_commit_that_only_moves_a_function_does_not_change_it() {
    let td = history();
    let dir = td.path();
    let mut above = String::new();
    let mut version = 0;
    write(dir, "src/build.ts", &rewritten(version));
    commit_on(dir, "Build it", 0);
    for day in 1..=6 {
        if day % 2 == 0 {
            above.push_str(&format!("export const mark{day} = {day}\n"));
        } else {
            version += 1;
        }
        write(dir, "src/build.ts", &format!("{above}{}", rewritten(version)));
        commit_on(dir, &format!("Change {day}"), day * 2);
    }
    assert_eq!(found(dir, "function-churn-thrash", &[]), Vec::<serde_json::Value>::new(), "three of the six commits only moved it");
}

const SPREAD: [&str; 4] = ["src/api/order.ts", "src/api/user.ts", "src/ui/order-view.ts", "src/ui/user-view.ts"];

/// Writes version `i` of each file of `SPREAD`.
fn touch_spread(dir: &Path, i: usize) {
    for (n, path) in SPREAD.iter().enumerate() {
        write(dir, path, &format!("export const value{n} = {i}\n"));
    }
}

#[test]
fn files_in_several_directories_that_always_change_together_are_one_finding() {
    let td = history();
    let dir = td.path();
    for i in 0..4 {
        touch_spread(dir, i);
        commit(dir, &format!("Rename the field, part {i}"));
    }
    let found = found(dir, "shotgun-surgery", &[]);
    assert_eq!(found.len(), 1, "{found:?}");
    let finding = &found[0];
    assert_eq!((finding["path"].as_str(), finding["measure"].as_u64()), (Some("src/api/order.ts"), Some(4)));
    let others: Vec<&str> = finding["witness"].as_array().unwrap().iter().take(3).map(|w| w["path"].as_str().unwrap()).collect();
    assert_eq!(others, &SPREAD[1..]);

    let td = history();
    let dir = td.path();
    touch_spread(dir, 0);
    commit(dir, "Add the views");
    for i in 1..5 {
        touch_spread(dir, i);
        commit(dir, &format!("release 1.0.{i}"));
    }
    assert_eq!(
        self::found(dir, "shotgun-surgery", &[]),
        Vec::<serde_json::Value>::new(),
        "release commits touch files for reasons of their own"
    );
}

#[test]
fn a_shallow_clone_does_not_read_its_oldest_commit_as_adding_every_file() {
    let td = history();
    let dir = td.path();
    for i in 0..5 {
        touch_spread(dir, i);
        commit(dir, &format!("Rename the field, part {i}"));
    }
    assert_eq!(found(dir, "shotgun-surgery", &[]).len(), 1, "five commits change all four files");
    let clone = TempDir::new().unwrap();
    let url = format!("file://{}", dir.display());
    git(clone.path(), &["clone", "-q", "--depth", "4", &url, "shallow"]);
    let shallow = clone.path().join("shallow");
    assert_eq!(found(&shallow, "shotgun-surgery", &[]), Vec::<serde_json::Value>::new(), "three commits are left after the boundary");
}
