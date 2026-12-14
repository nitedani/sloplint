//! End-to-end tests for Wave 6A: `stale-snapshot-before-mutation` detection and
//! Judge-verified auto-reorder synthesis (`RepairDeliverySnapshot`).

mod support;

use serde_json::Value;
use support::{json, slopzero, write};
use tempfile::TempDir;

const RULE: &str = "stale-snapshot-before-mutation";

const BASE_PKG: &str = r#"{ "name": "app", "private": true, "type": "module" }"#;
const BASE_TSCONFIG: &str = r#"{
  "compilerOptions": {
    "target": "ES2022",
    "module": "ESNext",
    "moduleResolution": "Bundler",
    "strict": true,
    "noEmit": true
  }
}"#;

fn run_plan(files: &[(&str, &str)]) -> (TempDir, Value) {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", BASE_PKG);
    write(td.path(), "tsconfig.json", BASE_TSCONFIG);
    for (path, text) in files {
        write(td.path(), path, text);
    }
    let (_, report) = json(td.path(), &["--budget", "none", "--fail-on", "none"]);
    (td, report)
}

fn rule_findings<'a>(report: &'a Value, rule: &str) -> Vec<&'a Value> {
    report["findings"].as_array().into_iter().flatten().filter(|f| f["rule"].as_str() == Some(rule)).collect()
}

fn verified_move_clearing<'a>(report: &'a Value, rule: &str) -> Option<&'a Value> {
    let prefix = format!("{rule}:");
    report["moves"].as_array()?.iter().find(|mv| {
        mv["kind"] == "repair-safety"
            && mv["proof"]["kind"] == "semantic"
            && mv["clears"].as_array().is_some_and(|clears| clears.iter().any(|k| k.as_str().is_some_and(|s| s.starts_with(&prefix))))
    })
}

#[test]
fn vike_15e3f2ddc_detects_and_synthesizes_verified_reorder() {
    let src = "\
const cacheControlDisable = 'no-store, max-age=0'

export function resolveHeadersResponseFinal(
  pageContext: {
    headersResponse?: Headers
  },
  statusCode: number,
) {
  const headers: [string, string][] = []
  const headersResponse = pageContext.headersResponse || new Headers()
  headersResponse.forEach((value, key) => {
    headers.push([key, value])
  })
  // 5xx error pages are temporary and shouldn't be cached.
  // This overrides any previously set Cache-Control value.
  if (statusCode >= 500) headersResponse.set('Cache-Control', cacheControlDisable)
  return headers
}
";
    let (td, report) = run_plan(&[("src/headersResponse.ts", src)]);
    let hits = rule_findings(&report, RULE);
    assert_eq!(hits.len(), 1, "expected 1 `{RULE}` finding, got: {hits:?}");
    assert_eq!(hits[0]["span"]["line"], 11, "finding should anchor on snapshot statement: {hits:?}");
    let mv = verified_move_clearing(&report, RULE);
    assert!(
        mv.is_some(),
        "expected Judge-verified `repair-safety` move clearing `{RULE}`.\nmoves: {}\nadvice: {}",
        report["moves"],
        report["plan"]["advice"]
    );
    assert_eq!(report["plan"]["endstate"]["zero_regressions"], true, "endstate: {}", report["plan"]["endstate"]);

    // Apply the fix via `--fix --fix-rules` and verify 0 findings remain and comments survive.
    let fix_out = slopzero(td.path(), &["--fix", "--fix-rules", RULE, "--budget", "none"]);
    assert!(
        fix_out.status.success(),
        "slopzero --fix failed: {}{}",
        String::from_utf8_lossy(&fix_out.stdout),
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let fixed = std::fs::read_to_string(td.path().join("src/headersResponse.ts")).unwrap();
    let set_pos = fixed.find("headersResponse.set('Cache-Control'").expect("set call preserved");
    let copy_pos = fixed.find("headersResponse.forEach(").expect("forEach preserved");
    assert!(set_pos < copy_pos, "expected mutation before snapshot after reorder:\n{fixed}");
    assert!(fixed.contains("// 5xx error pages are temporary"), "expected comment preserved:\n{fixed}");

    let (_, after_report) = json(td.path(), &["--budget", "none", "--fail-on", "none"]);
    assert!(rule_findings(&after_report, RULE).is_empty(), "expected 0 `{RULE}` findings after fix, got: {}", after_report["findings"]);
}

#[test]
fn renamed_variables_and_local_alias_detect_and_reorder() {
    let src = "\
export function collectMeta(ctx: { hdrs: Headers }, isErr: boolean): [string, string][] {
  const h = ctx.hdrs
  const pairs: [string, string][] = []
  h.forEach((v, k) => {
    pairs.push([k, v])
  })
  if (isErr) {
    h.set('X-Error', '1')
  }
  return pairs
}
";
    let (td, report) = run_plan(&[("src/meta.ts", src)]);
    let hits = rule_findings(&report, RULE);
    assert_eq!(hits.len(), 1, "expected 1 finding for renamed alias, got: {hits:?}");
    assert!(
        verified_move_clearing(&report, RULE).is_some(),
        "expected verified reorder move, moves: {}, advice: {}",
        report["moves"],
        report["plan"]["advice"]
    );
    assert_eq!(report["plan"]["endstate"]["zero_regressions"], true);

    let fix_out = slopzero(td.path(), &["--fix", "--fix-rules", RULE, "--budget", "none"]);
    assert!(fix_out.status.success());
    let fixed = std::fs::read_to_string(td.path().join("src/meta.ts")).unwrap();
    assert!(fixed.find("h.set('X-Error'").unwrap() < fixed.find("h.forEach(").unwrap(), "fixed:\n{fixed}");
}

#[test]
fn alias_mutation_through_original_member_and_multiple_container_kinds() {
    let src = "\
export function viaMemberAlias(ctx: { meta: Map<string, string> }, mark: boolean) {
  const m = ctx.meta
  const copy = new Map(m)
  if (mark) {
    ctx.meta.set('marked', 'yes')
  }
  return copy
}

export function arraySpread(items: string[], extra: string) {
  const out = [...items]
  items.push(extra)
  return out
}

export function objectSpread(cfg: { timeout: number; retries: number }) {
  const out = { ...cfg }
  cfg.retries = 3
  return out
}

export function setCopy(tags: Set<string>, admin: boolean) {
  const out = new Set(tags)
  if (admin) tags.add('admin')
  return out
}
";
    let (_, report) = run_plan(&[("src/containers.ts", src)]);
    let hits = rule_findings(&report, RULE);
    assert_eq!(hits.len(), 4, "expected 4 container findings, got: {hits:?}");
    assert_eq!(report["plan"]["endstate"]["zero_regressions"], true);
}

#[test]
fn negative_controls_suppress_safe_and_intentional_patterns() {
    let src = "\
const cacheControlDisable = 'no-store, max-age=0'

// 1. Already reordered (Vike a3fb52e39)
export function resolveHeadersOrdered(pageContext: { headersResponse?: Headers }, statusCode: number) {
  const headersResponse = pageContext.headersResponse || new Headers()
  if (statusCode >= 500) headersResponse.set('Cache-Control', cacheControlDisable)
  const headers: [string, string][] = []
  headersResponse.forEach((value, key) => {
    headers.push([key, value])
  })
  return headers
}

// 2. Recopied after mutation
export function recopiedAfterWrite(src: Map<string, string>, add: boolean) {
  let out = Array.from(src.entries())
  if (add) {
    src.set('k', 'v')
    out = Array.from(src.entries())
  }
  return out
}

// 3. Live Headers returned directly
export function returnsLiveBuilder(src: Headers, isErr: boolean) {
  const ignored = Array.from(src.entries())
  if (isErr) src.set('Cache-Control', cacheControlDisable)
  void ignored
  return src
}

// 4. Intentional { before, after } snapshot pair
export function beforeAndAfter(src: Headers) {
  const before = new Headers(src)
  src.set('X-Step', '2')
  return { before, after: src }
}

// 5. Write to an unrelated builder
export function unrelatedBuilder(primary: Headers, secondary: Headers) {
  const out = Array.from(primary.entries())
  secondary.set('Cache-Control', cacheControlDisable)
  return out
}

// 6. Mirror update on snapshot (case-folded header key)
export function mirroredUpdate(src: Headers, isErr: boolean) {
  const out: [string, string][] = []
  src.forEach((v, k) => out.push([k, v]))
  if (isErr) {
    src.set('Cache-Control', cacheControlDisable)
    out.push(['cache-control', cacheControlDisable])
  }
  return out
}

// 7. Mutation only on a strictly disjoint early-return path
export function disjointEarlyReturn(src: Headers, abort: boolean) {
  const out = new Headers(src)
  if (abort) {
    src.set('Cache-Control', cacheControlDisable)
    return new Headers(src)
  }
  return out
}
";
    let (_, report) = run_plan(&[("src/controls.ts", src)]);
    let hits = rule_findings(&report, RULE);
    assert!(hits.is_empty(), "expected 0 findings on negative controls, got: {hits:?}");
}

#[test]
fn escaping_callback_and_read_block_auto_reorder_but_still_report_finding() {
    let src = "\
export function withEscapingRead(
  ctx: { headersResponse?: Headers },
  statusCode: number,
  onFlush: (cb: () => [string, string][]) => void,
) {
  const headers: [string, string][] = []
  const headersResponse = ctx.headersResponse || new Headers()
  headersResponse.forEach((value, key) => {
    headers.push([key, value])
  })
  onFlush(() => headers)
  if (statusCode >= 500) {
    headersResponse.set('Cache-Control', 'no-store, max-age=0')
  }
  return headers
}
";
    let (_, report) = run_plan(&[("src/escaping.ts", src)]);
    let hits = rule_findings(&report, RULE);
    assert_eq!(hits.len(), 1, "finding must still be reported when reorder is unsafe: {hits:?}");
    assert!(
        verified_move_clearing(&report, RULE).is_none(),
        "unsafe reorder must NOT be emitted when escaping callback reads snapshot between copy and write: {}",
        report["moves"]
    );
}
