mod support;

use serde_json::Value;
use std::process::Command;
use support::{json, write};
use tempfile::tempdir;

const APP_PKG: (&str, &str) = ("package.json", r#"{ "name": "app", "private": true, "type": "module", "main": "src/index.ts" }"#);

const STRICT_TSCONFIG: (&str, &str) = (
    "tsconfig.json",
    r#"{
  "compilerOptions": {
    "strict": true,
    "exactOptionalPropertyTypes": true,
    "module": "esnext",
    "moduleResolution": "bundler",
    "target": "es2022"
  }
}"#,
);

fn scan(files: &[(&str, &str)], extra_args: &[&str]) -> (tempfile::TempDir, Value) {
    let dir = tempdir().unwrap();
    for (path, text) in files {
        write(dir.path(), path, text);
    }
    let mut args = vec!["--fail-on", "none"];
    args.extend_from_slice(extra_args);
    let (code, report) = json(dir.path(), &args);
    assert_eq!(code, 0, "slopzero failed: {report}");
    (dir, report)
}

fn rule_findings<'a>(report: &'a Value, rule: &str) -> Vec<&'a Value> {
    report["findings"].as_array().into_iter().flatten().filter(|f| f["rule"].as_str() == Some(rule)).collect()
}

fn verified_patch_files(report: &Value) -> Vec<(String, String)> {
    let patches = report["plan"]["patches"].as_array().cloned().unwrap_or_default();
    let mut out = Vec::new();
    for mv in report["moves"].as_array().unwrap_or(&Vec::new()) {
        let Some(pid) = mv["patchId"].as_str() else { continue };
        for patch in &patches {
            if patch["id"].as_str() == Some(pid) {
                for f in patch["files"].as_array().unwrap_or(&Vec::new()) {
                    let path = f["path"].as_str().unwrap_or_default().to_string();
                    let mut diff = String::new();
                    if let Some(h) = f["header"].as_str() {
                        diff.push_str(h);
                    }
                    for hunk in f["hunks"].as_array().unwrap_or(&Vec::new()) {
                        if let Some(u) = hunk.as_str() {
                            diff.push_str(u);
                            diff.push('\n');
                        }
                    }
                    out.push((path, diff));
                }
            }
        }
    }
    out
}

#[test]
fn four_pass_boolean_sort_chain_collapses_and_matches_all_1956_permutations() {
    let index_ts = r#"export interface TaskItem {
  id: string;
  urgent: boolean;
  pinned: boolean;
  ready: boolean;
  archived: boolean;
}

export function sortTasks(items: TaskItem[]): TaskItem[] {
  return items
    .sort((a, b) => Number(a.archived) - Number(b.archived))
    .sort((a, b) => (a.ready ? -1 : 0) - (b.ready ? -1 : 0))
    .sort((a, b) => (a.pinned === b.pinned ? 0 : a.pinned ? -1 : 1))
    .sort((a, b) => Number(b.urgent) - Number(a.urgent));
}
"#;

    let (dir, report) = scan(&[APP_PKG, STRICT_TSCONFIG, ("src/index.ts", index_ts)], &[]);
    let findings = rule_findings(&report, "redundant-sort-pass");
    assert_eq!(findings.len(), 1, "expected 1 redundant-sort-pass finding, got: {report:#}");
    assert!(
        findings[0]["message"].as_str().unwrap_or("").contains("4 consecutive pure boolean `.sort()` passes"),
        "unexpected message: {:?}",
        findings[0]["message"]
    );

    let patched = verified_patch_files(&report);
    assert!(
        patched.iter().any(|(p, d)| p == "src/index.ts" && d.contains("new Map") && d.contains("writeIndex")),
        "expected Judge-verified bin-scatter patch on src/index.ts, got moves={:#?}, advice={:#?}",
        report["moves"],
        report["plan"]["advice"]
    );

    let fix_out =
        Command::new(env!("CARGO_BIN_EXE_slopzero")).current_dir(dir.path()).args(["--fix", "--fail-on", "none"]).output().unwrap();
    assert_eq!(fix_out.status.code(), Some(0), "fix failed: {}", String::from_utf8_lossy(&fix_out.stderr));

    // Write the original implementation side-by-side AFTER `--fix` so Node can compare
    // exact runtime permutations and object identity (`===`) across all 1,956 non-empty subsets!
    write(dir.path(), "orig.ts", index_ts);

    // Re-scan only the project (`src/index.ts`) by removing temporary `orig.ts` after checking or checking src/index.ts.
    let patched_src = std::fs::read_to_string(dir.path().join("src/index.ts")).unwrap();
    assert!(!patched_src.contains(".sort("), "all 4 pure passes should be replaced by linear bin-scatter:\n{patched_src}");

    // Verify 0 findings across ALL rules on the fixed project.
    let verify_dir = tempdir().unwrap();
    write(verify_dir.path(), APP_PKG.0, APP_PKG.1);
    write(verify_dir.path(), STRICT_TSCONFIG.0, STRICT_TSCONFIG.1);
    write(verify_dir.path(), "src/index.ts", &patched_src);
    let (post_code, post_report) = json(verify_dir.path(), &["--fail-on", "none"]);
    assert_eq!(post_code, 0, "post-fix scan failed: {post_report}");
    assert!(
        rule_findings(&post_report, "redundant-sort-pass").is_empty(),
        "expected 0 redundant-sort-pass findings after --fix: {post_report:#}"
    );
    assert_eq!(
        post_report["findings"].as_array().map_or(0, Vec::len),
        0,
        "expected 0 total findings after --fix across all rules: {post_report:#}"
    );

    let harness = r#"
import assert from 'node:assert/strict';
import { sortTasks as sortOrig } from './orig.ts';
import { sortTasks as sortFixed } from './src/index.ts';

// 6 overlapping items (predicates are NOT mutually exclusive, plus ties with distinct object identities!)
const universe = [
  { id: 'u0', urgent: true,  pinned: true,  ready: true,  archived: false },
  { id: 'u1', urgent: true,  pinned: false, ready: true,  archived: true  },
  { id: 'u2', urgent: false, pinned: true,  ready: false, archived: false },
  { id: 'u3', urgent: false, pinned: true,  ready: false, archived: false }, // exact tie with u2 (distinct identity)
  { id: 'u4', urgent: false, pinned: false, ready: true,  archived: false },
  { id: 'u5', urgent: false, pinned: false, ready: false, archived: true  },
];

let checked = 0;
function checkPerm(arr) {
  const a = arr.slice();
  const b = arr.slice();
  const ra = sortOrig(a);
  const rb = sortFixed(b);
  assert.equal(ra, a, 'orig must return mutated array');
  assert.equal(rb, b, 'fixed must return exact mutated array');
  assert.equal(a.length, b.length);
  for (let i = 0; i < a.length; i++) {
    assert.equal(a[i], b[i], `mismatch at index ${i} for input [${arr.map(x => x.id).join(',')}]`);
  }
  checked++;
}

// Generate all ordered subsets (permutations of every size 1..=6 -> 6 + 30 + 120 + 360 + 720 + 720 = 1,956 arrays) + empty.
const used = new Array(universe.length).fill(false);
const cur = [];
function dfs() {
  checkPerm(cur);
  for (let i = 0; i < universe.length; i++) {
    if (used[i]) continue;
    used[i] = true;
    cur.push(universe[i]);
    dfs();
    cur.pop();
    used[i] = false;
  }
}
dfs();
assert.equal(checked, 1957, 'expected empty + all 1,956 non-empty ordered subsets');
console.log(`EXHAUSTIVE-PERMS-OK:${checked}`);
"#;
    write(dir.path(), "verify.mjs", harness);
    let node_out = Command::new("node").current_dir(dir.path()).arg("verify.mjs").output().unwrap();
    assert_eq!(
        node_out.status.code(),
        Some(0),
        "Node exhaustive permutation proof failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&node_out.stdout),
        String::from_utf8_lossy(&node_out.stderr)
    );
    assert!(String::from_utf8_lossy(&node_out.stdout).contains("EXHAUSTIVE-PERMS-OK:1957"));
}

#[test]
fn vike_resolve_precedence_keeps_nontransitive_prefix_and_collapses_safe_suffix() {
    let sorter_ts = r#"export type SortReturn = -1 | 0 | 1;

export function makeFirst<T>(getValue: (element: T) => boolean | null): (a: T, b: T) => SortReturn {
  return (a: T, b: T) => {
    const val1 = getValue(a);
    const val2 = getValue(b);
    if (val1 === val2) return 0;
    if (val1 === true || val2 === false) return -1;
    return 1;
  };
}

export function makeLast<T>(getValue: (element: T) => boolean | null): (a: T, b: T) => SortReturn {
  return makeFirst((element: T) => {
    const val = getValue(element);
    if (val === null) return null;
    return !val;
  });
}
"#;

    let route_ts = r#"export function isStaticRouteString(routeString: string): boolean {
  return !routeString.includes('@') && !routeString.includes('*');
}

export function staticSegmentScore(routeString: string): number {
  let score = 0;
  for (const part of routeString.split('/')) {
    if (part.length > 0 && !part.startsWith('@') && part !== '*') score++;
  }
  return score;
}
"#;

    let resolve_ts = r#"import { isStaticRouteString, staticSegmentScore } from './route.ts';
import { makeFirst } from './sorter.ts';

export type RouteType = 'STRING' | 'FUNCTION' | 'FILESYSTEM';

export interface RouteMatch {
  id: string;
  precedence?: number | null;
  routeString?: string;
  routeType: RouteType;
}

// Non-transitive partial comparator: ties any route without `routeString` (e.g. `fn(0)`) with
// both `/*` and `/@id`, while strictly preferring `/@id` over `/*`!
function sortMatches(a: RouteMatch, b: RouteMatch): -1 | 0 | 1 {
  const p1 = a.precedence ?? 0;
  const p2 = b.precedence ?? 0;
  if (p1 !== p2) return p1 > p2 ? -1 : 1;
  if (!b.routeString || !a.routeString) return 0;
  const s1 = staticSegmentScore(a.routeString);
  const s2 = staticSegmentScore(b.routeString);
  if (s1 !== s2) return s1 > s2 ? -1 : 1;
  const g1 = a.routeString.includes('*') ? 1 : 0;
  const g2 = b.routeString.includes('*') ? 1 : 0;
  if (g1 !== g2) return g1 < g2 ? -1 : 1;
  return 0;
}

export function sortRoutePrecedence<T extends RouteMatch>(routeMatches: T[]): T[] {
  return routeMatches
    .sort(sortMatches)
    .sort(makeFirst((r) => r.routeType === 'FUNCTION' && !!r.precedence && r.precedence < 0))
    .sort(makeFirst((r) => r.routeType === 'STRING' && isStaticRouteString(r.routeString ?? '') === false))
    .sort(makeFirst((r) => r.routeType === 'FUNCTION' && !r.precedence))
    .sort(makeFirst((r) => r.routeType === 'STRING' && isStaticRouteString(r.routeString ?? '') === true))
    .sort(makeFirst((r) => r.routeType === 'FILESYSTEM'))
    .sort(makeFirst((r) => r.routeType === 'FUNCTION' && !!r.precedence && r.precedence > 0));
}
"#;

    let index_ts = r#"export { sortRoutePrecedence } from './resolve.ts';
export { makeFirst, makeLast } from './sorter.ts';
"#;

    let (dir, report) = scan(
        &[
            APP_PKG,
            STRICT_TSCONFIG,
            ("src/sorter.ts", sorter_ts),
            ("src/route.ts", route_ts),
            ("src/resolve.ts", resolve_ts),
            ("src/index.ts", index_ts),
        ],
        &[],
    );

    let findings = rule_findings(&report, "redundant-sort-pass");
    assert_eq!(findings.len(), 1, "expected 1 redundant-sort-pass finding on Vike shape: {report:#}");
    let msg = findings[0]["message"].as_str().unwrap_or("");
    assert!(msg.contains("6 consecutive pure boolean `.sort()` passes"), "unexpected message: {msg}");
    assert!(msg.contains("sortMatches"), "expected message to note preserved leading comparator `sortMatches`: {msg}");
    assert!(
        findings[0]["witness"].as_array().is_some_and(|w| !w.is_empty()),
        "expected witness pointing to preserved non-transitive comparator: {:?}",
        findings[0]
    );

    let patched = verified_patch_files(&report);
    assert!(
        patched.iter().any(|(p, d)| p == "src/resolve.ts" && d.contains("routeMatches.sort(sortMatches);")),
        "expected Judge-verified patch keeping `routeMatches.sort(sortMatches);`, got moves={:#?}, advice={:#?}",
        report["moves"],
        report["plan"]["advice"]
    );

    let fix_out =
        Command::new(env!("CARGO_BIN_EXE_slopzero")).current_dir(dir.path()).args(["--fix", "--fail-on", "none"]).output().unwrap();
    assert_eq!(fix_out.status.code(), Some(0), "fix failed: {}", String::from_utf8_lossy(&fix_out.stderr));
    write(dir.path(), "src/resolve_orig.ts", resolve_ts);

    let patched_resolve = std::fs::read_to_string(dir.path().join("src/resolve.ts")).unwrap();
    assert!(
        patched_resolve.contains("routeMatches.sort(sortMatches);"),
        "leading non-transitive sortMatches MUST remain intact:\n{patched_resolve}"
    );
    assert!(!patched_resolve.contains("makeFirst("), "all 6 pure boolean makeFirst passes should be collapsed:\n{patched_resolve}");

    // Re-scan the clean fixed project under ALL rules to verify 0 regressions!
    let verify_dir = tempdir().unwrap();
    write(verify_dir.path(), APP_PKG.0, APP_PKG.1);
    write(verify_dir.path(), STRICT_TSCONFIG.0, STRICT_TSCONFIG.1);
    write(verify_dir.path(), "src/sorter.ts", sorter_ts);
    write(verify_dir.path(), "src/route.ts", route_ts);
    write(verify_dir.path(), "src/resolve.ts", &patched_resolve);
    write(verify_dir.path(), "src/index.ts", index_ts);
    let (post_code, post_report) = json(verify_dir.path(), &["--fail-on", "none"]);
    assert_eq!(post_code, 0);
    assert!(rule_findings(&post_report, "redundant-sort-pass").is_empty(), "{post_report:#}");
    assert_eq!(
        post_report["findings"].as_array().map_or(0, Vec::len),
        0,
        "expected 0 findings after --fix across all rules: {post_report:#}"
    );

    // Execute Node.js proof including the Astra Round 4 §3 `[/*, fn(0), /@id]` witness AND exhaustive permutations!
    let harness = r#"
import assert from 'node:assert/strict';
import { sortRoutePrecedence as origSort } from './src/resolve_orig.ts';
import { sortRoutePrecedence as fixedSort } from './src/resolve.ts';

// Astra Round 4 §3 exact 3-element witness: `[/*, fn(0), /@id]`
const catchAll = { id: '/*', routeType: 'STRING', routeString: '/*' };
const fnZero   = { id: 'fn(0)', routeType: 'FUNCTION', precedence: 0 };
const paramRt  = { id: '/@id', routeType: 'STRING', routeString: '/@id' };

const witnessOrig = [catchAll, fnZero, paramRt];
const witnessFixed = [catchAll, fnZero, paramRt];
origSort(witnessOrig);
fixedSort(witnessFixed);
assert.deepEqual(witnessOrig.map(r => r.id), ['fn(0)', '/*', '/@id'], 'original non-transitive order');
assert.deepEqual(witnessFixed.map(r => r.id), ['fn(0)', '/*', '/@id'], 'fixed must preserve exact non-transitive order');
for (let i = 0; i < 3; i++) {
  assert.equal(witnessOrig[i], witnessFixed[i], 'exact object identity on 3-element witness');
}

// Exhaustive check over all ordered subsets of 6 diverse routes (1,957 arrays).
const routes = [
  catchAll,
  fnZero,
  paramRt,
  { id: '/static', routeType: 'STRING', routeString: '/static' },
  { id: 'fs', routeType: 'FILESYSTEM' },
  { id: 'fn(+1)', routeType: 'FUNCTION', precedence: 1 },
];

let checked = 0;
const used = new Array(routes.length).fill(false);
const cur = [];
function dfs() {
  const a = cur.slice();
  const b = cur.slice();
  origSort(a);
  fixedSort(b);
  assert.equal(a.length, b.length);
  for (let i = 0; i < a.length; i++) {
    assert.equal(a[i], b[i], `order/identity mismatch at ${i} for [${cur.map(x => x.id).join(',')}]`);
  }
  checked++;
  for (let i = 0; i < routes.length; i++) {
    if (used[i]) continue;
    used[i] = true;
    cur.push(routes[i]);
    dfs();
    cur.pop();
    used[i] = false;
  }
}
dfs();
assert.equal(checked, 1957);
console.log(`VIKE-WITNESS-AND-PERMS-OK:${checked}`);
"#;
    write(dir.path(), "verify.mjs", harness);
    let node_out = Command::new("node").current_dir(dir.path()).arg("verify.mjs").output().unwrap();
    assert_eq!(
        node_out.status.code(),
        Some(0),
        "Node Vike witness proof failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&node_out.stdout),
        String::from_utf8_lossy(&node_out.stderr)
    );
    assert!(String::from_utf8_lossy(&node_out.stdout).contains("VIKE-WITNESS-AND-PERMS-OK:1957"));
}

#[test]
fn sequential_statements_with_make_first_and_make_last_collapse_cleanly() {
    let index_ts = r#"export interface Item {
  id: string;
  weight?: number;
  featured: boolean;
  deprecated: boolean;
  verified: boolean;
}

function makeFirst<T>(pred: (item: T) => boolean): (a: T, b: T) => -1 | 0 | 1 {
  return (a, b) => {
    const va = pred(a);
    const vb = pred(b);
    if (va === vb) return 0;
    return va ? -1 : 1;
  };
}

function makeLast<T>(pred: (item: T) => boolean): (a: T, b: T) => -1 | 0 | 1 {
  return makeFirst((item) => !pred(item));
}

function partialWeight(a: Item, b: Item): number {
  if (a.weight === undefined || b.weight === undefined) return 0;
  return b.weight - a.weight;
}

export function sortCatalog(items: Item[]): Item[] {
  items.sort(partialWeight);
  items.sort(makeLast((x) => x.deprecated));
  items.sort(makeFirst((x) => x.verified));
  items.sort(makeFirst((x) => x.featured));
  return items;
}
"#;

    let (dir, report) = scan(&[APP_PKG, STRICT_TSCONFIG, ("src/index.ts", index_ts)], &[]);
    let findings = rule_findings(&report, "redundant-sort-pass");
    assert_eq!(findings.len(), 1, "expected 1 finding on sequential statement chain: {report:#}");
    assert!(
        findings[0]["message"].as_str().unwrap_or("").contains("partialWeight"),
        "expected message to mention kept `partialWeight`: {:?}",
        findings[0]["message"]
    );

    let fix_out =
        Command::new(env!("CARGO_BIN_EXE_slopzero")).current_dir(dir.path()).args(["--fix", "--fail-on", "none"]).output().unwrap();
    assert_eq!(fix_out.status.code(), Some(0));
    write(dir.path(), "orig.ts", index_ts);

    let fixed_src = std::fs::read_to_string(dir.path().join("src/index.ts")).unwrap();
    assert!(fixed_src.contains("items.sort(partialWeight);"), "prefix statement must stay untouched:\n{fixed_src}");
    assert!(!fixed_src.contains("makeFirst(") && !fixed_src.contains("makeLast("), "unused private factories pruned:\n{fixed_src}");

    let harness = r#"
import assert from 'node:assert/strict';
import { sortCatalog as orig } from './orig.ts';
import { sortCatalog as fixed } from './src/index.ts';

const items = [
  { id: 'a', weight: 1, featured: false, deprecated: false, verified: false },
  { id: 'b', featured: false, deprecated: false, verified: false },
  { id: 'c', weight: 10, featured: false, deprecated: false, verified: false },
  { id: 'd', weight: 5, featured: true, deprecated: true, verified: false },
  { id: 'e', weight: 2, featured: false, deprecated: true, verified: true },
];
const a = items.slice();
const b = items.slice();
assert.deepEqual(orig(a), fixed(b));
for (let i = 0; i < a.length; i++) assert.equal(a[i], b[i]);
console.log('SEQ-OK');
"#;
    write(dir.path(), "verify.mjs", harness);
    let node_out = Command::new("node").current_dir(dir.path()).arg("verify.mjs").output().unwrap();
    assert_eq!(node_out.status.code(), Some(0), "{}", String::from_utf8_lossy(&node_out.stderr));
    assert!(String::from_utf8_lossy(&node_out.stdout).contains("SEQ-OK"));
}

#[test]
fn negative_controls_produce_zero_findings() {
    // 1. Fewer than 3 pure boolean passes (2 passes, or 1 partial + 2 pure).
    let (_, r1) = scan(
        &[
            APP_PKG,
            STRICT_TSCONFIG,
            (
                "src/index.ts",
                r#"export interface Item { a: boolean; b: boolean; score?: number }
function partial(x: Item, y: Item): number {
  if (x.score === undefined || y.score === undefined) return 0;
  return x.score - y.score;
}
export function sortTwo(xs: Item[]): Item[] {
  return xs
    .sort((a, b) => Number(b.a) - Number(a.a))
    .sort((a, b) => Number(b.b) - Number(a.b));
}
export function sortPrefixPlusTwo(xs: Item[]): Item[] {
  return xs
    .sort(partial)
    .sort((a, b) => Number(b.a) - Number(a.a))
    .sort((a, b) => Number(b.b) - Number(a.b));
}
"#,
            ),
        ],
        &["--only", "redundant-sort-pass"],
    );
    assert!(rule_findings(&r1, "redundant-sort-pass").is_empty(), "< 3 pure passes must not fire: {r1:#}");

    // 2. Comparator returning `null` / non-transitive partial order (`boolean | null` predicate).
    let (_, r2) = scan(
        &[
            APP_PKG,
            STRICT_TSCONFIG,
            (
                "src/index.ts",
                r#"export interface Item { a: boolean; b: boolean; c: boolean; opt?: boolean; kind: string }
function makeFirst<T>(pred: (x: T) => boolean | null): (a: T, b: T) => -1 | 0 | 1 {
  return (a, b) => {
    const va = pred(a);
    const vb = pred(b);
    if (va === null || vb === null || va === vb) return 0;
    return va ? -1 : 1;
  };
}
function nullablePred(x: Item): boolean | null {
  return x.kind === 'unknown' ? null : x.a;
}
export function sortWithNullable(xs: Item[]): Item[] {
  return xs
    .sort(makeFirst((x) => x.a))
    .sort(makeFirst((x) => (x.kind === 'skip' ? null : x.b)))
    .sort(makeFirst(nullablePred))
    .sort(makeFirst((x) => x.c));
}
export function sortWithOptionalField(xs: Item[]): Item[] {
  return xs
    .sort(makeFirst((x) => x.a))
    .sort(makeFirst((x) => x.b))
    .sort(makeFirst((x) => x.opt ?? null));
}
"#,
            ),
        ],
        &["--only", "redundant-sort-pass"],
    );
    assert!(rule_findings(&r2, "redundant-sort-pass").is_empty(), "nullable / non-transitive predicates must not fire: {r2:#}");

    // 3. Impure predicates (mutating outer counter, mutating item, Math.random, Date.now, reading xs).
    let (_, r3) = scan(
        &[
            APP_PKG,
            STRICT_TSCONFIG,
            (
                "src/index.ts",
                r#"export interface Item { a: boolean; b: boolean; c: boolean; seen: boolean }
export function sortImpureCounter(xs: Item[]): Item[] {
  let count = 0;
  return xs
    .sort((a, b) => { count++; return Number(b.a) - Number(a.a); })
    .sort((a, b) => Number(b.b) - Number(a.b))
    .sort((a, b) => Number(b.c) - Number(a.c));
}
export function sortImpureRandom(xs: Item[]): Item[] {
  return xs
    .sort((a, b) => Number(b.a && Math.random() > 0.5) - Number(a.a && Math.random() > 0.5))
    .sort((a, b) => Number(b.b) - Number(a.b))
    .sort((a, b) => Number(b.c) - Number(a.c));
}
export function sortReadsTarget(xs: Item[]): Item[] {
  return xs
    .sort((a, b) => Number(b.a) - Number(a.a))
    .sort((a, b) => Number(b.b) - Number(a.b))
    .sort((a, b) => Number(b === xs[0]) - Number(a === xs[0]));
}
"#,
            ),
        ],
        &["--only", "redundant-sort-pass"],
    );
    assert!(rule_findings(&r3, "redundant-sort-pass").is_empty(), "impure predicates must not fire: {r3:#}");

    // 4. Intervening read or mutation (`splice`, `console.log`, element read) of `xs` between sorts.
    let (_, r4) = scan(
        &[
            APP_PKG,
            STRICT_TSCONFIG,
            (
                "src/index.ts",
                r#"export interface Item { a: boolean; b: boolean; c: boolean; d: boolean }
export function sortWithInterveningSplice(xs: Item[]): Item[] {
  xs.sort((a, b) => Number(b.a) - Number(a.a));
  xs.sort((a, b) => Number(b.b) - Number(a.b));
  xs.splice(0, 1);
  xs.sort((a, b) => Number(b.c) - Number(a.c));
  xs.sort((a, b) => Number(b.d) - Number(a.d));
  return xs;
}
export function sortWithInterveningRead(xs: Item[]): Item | undefined {
  xs.sort((a, b) => Number(b.a) - Number(a.a));
  const mid = xs[0];
  xs.sort((a, b) => Number(b.b) - Number(a.b));
  xs.sort((a, b) => Number(b.c) - Number(a.c));
  return mid;
}
"#,
            ),
        ],
        &["--only", "redundant-sort-pass"],
    );
    assert!(rule_findings(&r4, "redundant-sort-pass").is_empty(), "intervening read/splice must not fire: {r4:#}");
}
