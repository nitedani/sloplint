//! The React domain read across files: what a component's callbacks and helpers do comes from the
//! callees' summaries, and only a callback that runs after the effect returns can read stale state.

mod support;

use serde_json::Value;
use support::{json, write};
use tempfile::TempDir;

/// Per finding of `rules`: its path, line, and its trace as `path:line note`.
fn findings(files: &[(&str, &str)], rules: &str) -> Vec<(String, u64, Vec<String>)> {
    let dir = TempDir::new().unwrap();
    for (path, text) in files {
        write(dir.path(), path, text);
    }
    let (code, report) = json(dir.path(), &["--only", rules, "--fail-on", "none"]);
    assert_eq!(code, 0, "{report}");
    let step = |s: &Value| format!("{}:{} {}", s["path"].as_str().unwrap(), s["span"]["line"], s["note"].as_str().unwrap());
    let found = report["findings"].as_array().unwrap().iter();
    found
        .map(|f| {
            let trace = f["trace"].as_array().map(|t| t.iter().map(step).collect()).unwrap_or_default();
            (f["path"].as_str().unwrap().to_string(), f["span"]["line"].as_u64().unwrap(), trace)
        })
        .collect()
}

fn ticker(effect: &str) -> String {
    format!(
        "import {{ useEffect, useState }} from 'react'\n\n\
         export function Ticker() {{\n  const [count, setCount] = useState(0)\n  useEffect(() => {{\n    {effect}\n  }}, [])\n  return <p>{{count}}</p>\n}}\n"
    )
}

#[test]
fn a_synchronous_read_is_fresh() {
    // The effect body runs right after the render it belongs to: its `count` is that render's.
    let sync = ticker("document.title = 'ticking'\n    setCount(count + 1)");
    assert_eq!(findings(&[("src/Ticker.tsx", &sync)], "stale-state-in-deferred-callback"), Vec::new());
    // The same read in a timer the effect leaves running sees only the first render's `count`.
    let deferred = ticker("const id = setTimeout(() => setCount(count + 1), 1000)\n    return () => clearTimeout(id)");
    let found = findings(&[("src/Ticker.tsx", &deferred)], "stale-state-in-deferred-callback");
    assert_eq!(found.iter().map(|(path, line, _)| (path.as_str(), *line)).collect::<Vec<_>>(), [("src/Ticker.tsx", 6)]);
}

#[test]
fn a_callback_a_helper_keeps_runs_later() {
    // `every` hands its callback to `setInterval`: its summary says so, so the callback is deferred.
    let every =
        "export function every(ms: number, tick: () => void) {\n  const id = setInterval(tick, ms)\n  return () => clearInterval(id)\n}\n";
    let ticker = "import { useEffect, useState } from 'react'\nimport { every } from './every'\n\n\
        export function Ticker() {\n  const [count, setCount] = useState(0)\n  useEffect(() => every(1000, () => setCount(count + 1)), [])\n  return <p>{count}</p>\n}\n";
    let found = findings(&[("src/every.ts", every), ("src/Ticker.tsx", ticker)], "stale-state-in-deferred-callback");
    assert_eq!(found.iter().map(|(path, line, _)| (path.as_str(), *line)).collect::<Vec<_>>(), [("src/Ticker.tsx", 6)]);
    // A helper that calls its callback before it returns runs it in the effect body itself.
    let now = "export function every(ms: number, tick: () => void) {\n  if (ms > 0) tick()\n}\n";
    assert_eq!(findings(&[("src/every.ts", now), ("src/Ticker.tsx", ticker)], "stale-state-in-deferred-callback"), Vec::new());
}

#[test]
fn a_mutation_inside_a_helper_is_traced_to_its_write() {
    let rename = "export type User = { name: string }\n\nexport function rename(user: User, name: string) {\n  user.name = name\n}\n";
    let profile = "import { useState } from 'react'\nimport { rename, type User } from './rename'\n\n\
        export function Profile() {\n  const [user, setUser] = useState<User>({ name: '' })\n  const save = (name: string) => {\n    rename(user, name)\n    setUser(user)\n  }\n\
        \x20 return <input value={user.name} onChange={(e) => save(e.target.value)} />\n}\n";
    let found = findings(&[("src/rename.ts", rename), ("src/Profile.tsx", profile)], "direct-state-or-prop-mutation");
    assert_eq!(found.len(), 1, "{found:?}");
    let (path, line, trace) = &found[0];
    assert_eq!((path.as_str(), *line), ("src/Profile.tsx", 7));
    assert_eq!(trace[1..], ["src/rename.ts:4 `rename` changes it here", "src/Profile.tsx:8 `setUser` gets the same object"]);
    // A helper that copies before it writes leaves the cell as it was.
    let copies = "export type User = { name: string }\n\nexport function rename(user: User, name: string) {\n  const next = { ...user }\n  next.name = name\n  return next\n}\n";
    assert_eq!(findings(&[("src/rename.ts", copies), ("src/Profile.tsx", profile)], "direct-state-or-prop-mutation"), Vec::new());
}
