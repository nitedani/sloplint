//! Single-key deletion in a path-copying ternary search tree.

mod support;

use serde_json::{Value, json};
use support::{assert_default_cli_proof_rule_roundtrip, commit, default_cli_proof_findings, repo, run_proof_study, write};
use tempfile::TempDir;

const RULE: &str = "valued-branch-pruning";
const PARENT: &str = "child.left === undefined && child.mid === undefined && child.right === undefined";
const FIX: &str = "child.value === undefined && child.left === undefined && child.mid === undefined && child.right === undefined";

// The insertion, lookup and reconstruction branches of Effect's path-copying trie.
const TREE: &str = r#"
import { dual } from "./functions"
import * as Option from "./option"

interface Node {
  key: string
  count: number
  value?: { value: number }
  left?: Node
  mid?: Node
  right?: Node
}

const make = (root: Node) => ({ root })

export const insert = dual(3, (tree, key, value) => {
  if (key.length === 0) return tree
  const dirs = []
  const path = []
  let n = tree.root ?? {key: key[0], count: 0}
  let count = n.count + 1
  let i = 0
  while (i < key.length) {
    const c = key[i]
    path.push(n)
    if (c > n.key) {
      dirs.push(1)
      if (n.right === undefined) n = {key: c, count}
      else n = n.right
    } else if (c < n.key) {
      dirs.push(-1)
      if (n.left === undefined) n = {key: c, count}
      else n = n.left
    } else {
      if (i === key.length - 1) {
        if (n.value !== undefined) count -= 1
        path[path.length - 1] = {key: n.key, count, value: {value}, left: n.left, mid: n.mid, right: n.right}
      } else if (n.mid === undefined) {
        dirs.push(0)
        n = {key: key[i + 1], count}
      } else {
        dirs.push(0)
        n = n.mid
      }
      i += 1
    }
  }
  for (let j = path.length - 2; j >= 0; --j) {
    const p = path[j]
    const d = dirs[j]
    if (d === -1) path[j] = {key: p.key, count, value: p.value, left: path[j+1], mid: p.mid, right: p.right}
    else if (d === 1) path[j] = {key: p.key, count, value: p.value, left: p.left, mid: p.mid, right: path[j+1]}
    else path[j] = {key: p.key, count, value: p.value, left: p.left, mid: path[j+1], right: p.right}
  }
  path[0].count = count
  return make(path[0])
})

export const lookup = dual(2, (tree, key) => {
  let n = tree.root
  if (n === undefined || key.length === 0) return Option.none()
  let i = 0
  while (i < key.length) {
    const c = key[i]
    if (c < n.key) {
      if (n.left === undefined) return Option.none()
      else n = n.left
    } else if (c > n.key) {
      if (n.right === undefined) return Option.none()
      else n = n.right
    } else {
      if (i === key.length - 1) return n.value === undefined ? Option.none() : Option.some(n.value.value)
      else if (n.mid === undefined) return Option.none()
      else { n = n.mid; ++i }
    }
  }
  return Option.none()
})

export const remove = dual(2, (tree, key) => {
  let n = tree.root
  if (n === undefined || key.length === 0) return tree
  const count = n.count - 1
  const dirs = []
  const path = []
  let i = 0
  while (i < key.length) {
    const c = key[i]
    if (c > n.key) {
      if (n.right === undefined) return tree
      else { path.push(n); dirs.push(1); n = n.right }
    } else if (c < n.key) {
      if (n.left === undefined) return tree
      else { path.push(n); dirs.push(-1); n = n.left }
    } else {
      if (i === key.length - 1) {
        if (n.value !== undefined) { path.push(n); dirs.push(0); i++ }
        else return tree
      } else if (n.mid === undefined) return tree
      else { path.push(n); dirs.push(0); n = n.mid; i++ }
    }
  }
  const leaf = path[path.length - 1]
  path[path.length - 1] = {key: leaf.key, count, left: leaf.left, mid: leaf.mid, right: leaf.right}
  for (let j = path.length - 2; j >= 0; j--) {
    const p = path[j]
    const d = dirs[j]
    const child = path[j + 1]
    const chosen = child.left === undefined && child.mid === undefined && child.right === undefined ? undefined : child
    if (d === -1) path[j] = {key: p.key, count, value: p.value, left: chosen, mid: p.mid, right: p.right}
    else if (d === 1) path[j] = {key: p.key, count, value: p.value, left: p.left, mid: p.mid, right: chosen}
    else path[j] = {key: p.key, count, value: p.value, left: p.left, mid: chosen, right: p.right}
  }
  path[0].count = count
  return make(path[0])
})
"#;

fn fixture(path: &str, source: &str) -> TempDir {
    let dir = TempDir::new().unwrap();
    write(dir.path(), path, source);
    dir
}

fn case(dir: &TempDir, diff: Option<&str>) -> Value {
    let doc = run_proof_study(dir.path(), "trie-pruning", diff);
    assert_eq!(doc["cases"].as_array().unwrap().len(), 1, "{doc}");
    doc["cases"][0].clone()
}

#[test]
fn parent_and_renamed_tree_lose_a_terminal_sibling() {
    let renamed = [
        ("insert", "add"),
        ("lookup", "fetch"),
        ("remove", "erase"),
        ("key", "letter"),
        ("value", "payload"),
        ("mid", "down"),
        ("left", "lo"),
        ("right", "hi"),
        ("root", "top"),
        ("count", "size"),
        ("child", "next"),
        ("chosen", "link"),
        ("dirs", "turns"),
        ("path", "trace"),
        ("make", "wrap"),
        ("Option", "Maybe"),
        ("dual", "curry"),
    ]
    .into_iter()
    .fold(TREE.to_owned(), |s, (from, to)| s.replace(from, to));
    for (path, src) in [("src/internal/trie.ts", TREE), ("lib/letters.ts", renamed.as_str())] {
        let dir = fixture(path, src);
        let proof = case(&dir, None);
        assert_eq!(proof["status"], "witness", "{proof}");
        let data = &proof["interactive"];
        assert_eq!(data["mask"], 0b0111);
        assert_eq!(data["total_cases"], 33320);
        assert_eq!(data["cases_by_insertions"], json!([26390, 14, 364, 6552]));
        assert_eq!(data["failures"], 1212);
        assert_eq!(data["failures_by_insertions"], json!([0, 0, 36, 1176]));
        assert_eq!(data["witness"], json!({"inserts":["aa","ab"],"remove":"ab","lost":"aa","expected":0}));
        let (exit, findings) = default_cli_proof_findings(dir.path(), RULE, None);
        assert_eq!(exit, 1);
        assert_eq!(findings.len(), 1);
        assert_eq!(findings[0]["priority"], "P1");
        assert_eq!(findings[0]["path"], path);
        if src == TREE {
            assert_default_cli_proof_rule_roundtrip(dir.path(), RULE, None);
        }
    }
}

#[test]
fn repaired_and_reordered_checks_preserve_the_map() {
    let dir = repo(&[("tree.ts", TREE)]);
    for test in [FIX, "child.right === undefined && (child.mid === undefined && undefined === child.value) && child.left === undefined"] {
        write(dir.path(), "tree.ts", &TREE.replace(PARENT, test));
        commit(dir.path(), "check every slot");
        let proof = case(&dir, Some("main..HEAD"));
        assert_eq!(proof["status"], "exhaustive_within_scope");
        assert_eq!(proof["interactive"]["mask"], 15);
        assert_eq!(proof["interactive"]["total_cases"], 33320);
        assert_eq!(proof["interactive"]["failures"], 0);
        assert_eq!(proof["interactive"]["diff_contrast"], json!({"base_failures":1212, "head_failures":0}));
        assert!(default_cli_proof_findings(dir.path(), RULE, None).1.is_empty());
    }
}

#[test]
fn omitting_the_middle_edge_erases_an_extension() {
    let source = TREE.replace("child.mid === undefined", "child.value === undefined");
    let dir = fixture("tree.ts", &source);
    let proof = case(&dir, None);
    assert_eq!(proof["status"], "witness");
    let data = &proof["interactive"];
    assert_eq!(data["mask"], 0b1101);
    assert_eq!(data["total_cases"], 33320);
    assert_eq!(data["failures"], 2184);
    assert_eq!(data["witness"], json!({"inserts":["aa","aaa"],"remove":"aa","lost":"aaa","expected":1}));
    assert_eq!(default_cli_proof_findings(dir.path(), RULE, None).1.len(), 1);
}

#[test]
fn unsupported_operations_and_incomplete_joins_are_silent() {
    let controls = [
        ("child.right === undefined", "empty(child.right)"),
        ("mid: leaf.mid", "mid: undefined"),
        ("n = n.mid; i++", "n = n.mid; i += n.width"),
        ("n = n.right", "n = load(n.right)"),
        ("c > n.key", "compare(c, n.key) > 0"),
        ("export const insert", "const insert"),
        ("export const lookup", "const lookup"),
        ("right: chosen", "right: child"),
        ("child = path[j + 1]", "child = path[j]"),
        ("dirs.push(-1)", "dirs.push(1)"),
        ("return make(path[0])", "return tree"),
        ("({ root })", "({ root: undefined })"),
        ("child.mid === undefined", "child.mid === undefined || child.value === undefined"),
        ("child.right === undefined", "p.right === undefined"),
        ("child.left === undefined", "child.left === undefined && isEmpty(child.value)"),
    ];
    let dir = TempDir::new().unwrap();
    for (index, (from, to)) in controls.iter().enumerate() {
        write(dir.path(), &format!("tree{index}.ts"), &TREE.replace(from, to));
    }
    let doc = run_proof_study(dir.path(), "trie-pruning", None);
    let cases = doc["cases"].as_array().unwrap();
    assert_eq!(cases.len(), controls.len());
    for proof in cases {
        assert_eq!(proof["status"], "unknown", "{proof}");
    }
    assert!(default_cli_proof_findings(dir.path(), RULE, None).1.is_empty());
}
