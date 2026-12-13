//! The false positives and the lost true positive a benchmark of 18 open telefunc pull requests
//! found after the checker's types reached the value domain, each rebuilt from its cause.

mod support;

use support::{json, repo, write};

/// The messages of `rule` when the worktree writes `head` over the `base` committed on `main`.
fn delta(base: &[(&str, &str)], head: &[(&str, &str)], rule: &str) -> Vec<String> {
    let td = repo(base);
    for (path, text) in head {
        write(td.path(), path, text);
    }
    let (_, report) = json(td.path(), &["--diff", "main", "--only", rule, "--fail-on", "none"]);
    report["findings"].as_array().unwrap().iter().map(|f| f["message"].as_str().unwrap().to_string()).collect()
}

const ASSERT: &str = "export function assert(ok: unknown, message?: string): asserts ok {\n  if (!ok) throw new Error(message)\n}\n";

const PING: &str = "import { assert } from './assert'

const MAX = 64

export class Mux {
  handlePing(entry: { reset(): void }, ended: number[]) {
    assert(ended.length <= MAX, 'PING over entry cap')
    entry.reset()
  }
}
";

#[test]
fn a_check_on_a_value_the_function_no_longer_has_is_not_lost() {
    let base = [("src/mux.ts", PING), ("src/assert.ts", ASSERT)];
    let gone = PING.replace(", ended: number[]", "").replace("    assert(ended.length <= MAX, 'PING over entry cap')\n", "");
    assert_eq!(delta(&base, &[("src/mux.ts", &gone)], "deleted-invariant"), Vec::<String>::new());
    let kept = PING.replace("    assert(ended.length <= MAX, 'PING over entry cap')\n", "    console.log(ended.length)\n");
    assert_eq!(
        delta(&base, &[("src/mux.ts", &kept)], "deleted-invariant"),
        ["`handlePing` lost 1 check(s) with nothing in their place: assert"],
        "`ended` is still read, unchecked"
    );
}

const WANTS: &str = "import { assert } from './assert'

export class Broadcast {
  wants: { version: number } | null = null
  subscribe(wait: (version: number) => void) {
    const { wants } = this
    assert(wants !== null)
    wait(wants.version)
  }
}
";

#[test]
fn a_check_turned_into_a_silent_default_is_lost() {
    let base = [("src/broadcast.ts", WANTS), ("src/assert.ts", ASSERT)];
    let silent = WANTS.replace(
        "    const { wants } = this\n    assert(wants !== null)\n    wait(wants.version)\n",
        "    wait(this.wants?.version ?? 0)\n",
    );
    assert_eq!(
        delta(&base, &[("src/broadcast.ts", &silent)], "deleted-invariant"),
        ["`subscribe` lost 1 check(s) with nothing in their place: assert"]
    );
}

const LOAD: &str = "import { assert } from './assert'

export function isFilePath(path: string): boolean {
  return path.endsWith('.telefunc.ts')
}

export function load(paths: string[], wanted: string) {
  return paths.map((path) => {
    if (!path) return false
    assert(isFilePath(wanted))
    return path === wanted
  })
}
";

#[test]
fn a_check_turned_into_an_early_exit_is_not_lost() {
    let base = [("src/load.ts", LOAD), ("src/assert.ts", ASSERT)];
    let checked = "    if (!path) return false\n    assert(isFilePath(wanted))\n";
    let guard = LOAD.replace(checked, "    if (!path || !isFilePath(wanted)) return false\n");
    assert_eq!(delta(&base, &[("src/load.ts", &guard)], "deleted-invariant"), Vec::<String>::new());
    let dropped = LOAD.replace(checked, "    if (!path) return false\n");
    assert_eq!(
        delta(&base, &[("src/load.ts", &dropped)], "deleted-invariant"),
        ["`an anonymous function` lost 1 check(s) with nothing in their place: assert"],
        "an early exit on another value checks nothing about `wanted`"
    );
}

const FILES: &str = "import { assert } from './assert'

type Loaded = { files: string[]; provider: string }

export function loadFiles(load: () => Loaded | null, registered: () => Record<string, string> | null) {
  const res = load()
  if (res) {
    const { files, provider } = res
    assert(Object.keys(files).length > 0, `nothing found by ${provider}`)
    return files
  }
  const found = registered()
  if (found) {
    const names = Object.keys(found)
    assert(Object.keys(names).length > 0, 'nothing registered')
    return names
  }
  return []
}
";

#[test]
fn a_check_rewritten_through_its_object_or_into_an_exit_on_a_renamed_value_is_kept() {
    let base = [("src/files.ts", FILES), ("src/assert.ts", ASSERT)];
    let head = FILES
        .replace("    const { files, provider } = res\n", "")
        .replace("assert(Object.keys(files).length > 0, `nothing found by ${provider}`)", "assert(res.files.length > 0, `nothing found by ${res.provider}`)")
        .replace("    return files\n", "    return res.files\n")
        .replace(
            "  if (found) {\n    const names = Object.keys(found)\n    assert(Object.keys(names).length > 0, 'nothing registered')\n    return names\n  }\n",
            "  if (found && Object.keys(found).length > 0) return Object.keys(found)\n",
        );
    assert_eq!(delta(&base, &[("src/files.ts", &head)], "deleted-invariant"), Vec::<String>::new());
}
