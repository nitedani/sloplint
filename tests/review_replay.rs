//! End-to-end integration tests for `--study replay` (React Strict Mode Effect Replay Destination Prover).

mod support;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;
use support::{code, commit, repo, slopzero, write};
use tempfile::TempDir;

const REACT_ROUTER_BUGGY_5E195EC59: &str = r#"
import * as React from 'react'

type To = string | { pathname?: string; search?: string; hash?: string }
interface NavigateProps {
  to: To
  replace?: boolean
  state?: unknown
  relative?: 'route' | 'path'
}

declare function useNavigate(): (to: To, opts?: { replace?: boolean; state?: unknown; relative?: 'route' | 'path' }) => void

export function Navigate({ to, replace, state, relative }: NavigateProps): null {
  const navigate = useNavigate()
  const activeRef = React.useRef(false)
  React.useLayoutEffect(() => {
    activeRef.current = true
  })
  React.useEffect(() => {
    if (activeRef.current) {
      navigate(to, { replace, state, relative })
    }
  }, [navigate, to, replace, state, relative])
  return null
}
"#;

const REACT_ROUTER_FIXED_C4E960758: &str = r#"
import * as React from 'react'

type To = string | { pathname?: string; search?: string; hash?: string }
interface Path {
  pathname: string
  search: string
  hash: string
}
interface NavigateProps {
  to: To
  replace?: boolean
  state?: unknown
  relative?: 'route' | 'path'
}

declare function useNavigate(): (to: To, opts?: { replace?: boolean; state?: unknown; relative?: 'route' | 'path' }) => void
declare function useResolvedPath(to: To, opts?: { relative?: 'route' | 'path' }): Path
declare function createPath(path: Partial<Path>): string

export function Navigate({ to, replace, state, relative }: NavigateProps): null {
  const navigate = useNavigate()
  const resolved = useResolvedPath(to, { relative })
  const path = createPath(resolved)
  React.useEffect(() => {
    navigate(path, { replace, state })
  }, [navigate, path, replace, state])
  return null
}
"#;

const REACT_ROUTER_FIXED_USEMEMO_RESOLVETO: &str = r#"
import * as React from 'react'

type To = string | { pathname?: string; search?: string; hash?: string }
interface Path {
  pathname: string
  search: string
  hash: string
}

declare function useNavigate(): (to: To, opts?: { replace?: boolean; state?: unknown }) => void
declare function useLocation(): { pathname: string }
declare function resolveTo(to: To, matches: string[], pathname: string, isPathRelative: boolean): Path
declare function createPath(path: Partial<Path>): string

export function MemoNavigate({ to, replace, state, relative }: { to: To; replace?: boolean; state?: unknown; relative?: 'route' | 'path' }): null {
  const navigate = useNavigate()
  const { pathname: locationPathname } = useLocation()
  const path = React.useMemo(
    () => createPath(resolveTo(to, ['/'], locationPathname, relative === 'path')),
    [to, locationPathname, relative],
  )
  React.useEffect(() => {
    navigate(path, { replace, state })
  }, [navigate, path, replace, state])
  return null
}
"#;

const ABSOLUTE_LITERAL_CONTROL: &str = r#"
import { useEffect } from 'react'

declare function useNavigate(): (to: string, opts?: { replace?: boolean }) => void

export function DashboardRedirect(): null {
  const navigate = useNavigate()
  useEffect(() => {
    navigate('/dashboard', { replace: true })
  }, [navigate])
  return null
}
"#;

const RELATIVE_LITERAL_DRIFT: &str = r#"
import { useEffect } from 'react'

declare function useNavigate(): (to: string, opts?: { replace?: boolean }) => void

export function SettingsRedirect(): null {
  const navigate = useNavigate()
  useEffect(() => {
    navigate('settings', { replace: true })
  }, [navigate])
  return null
}
"#;

const RUN_ONCE_REF_GUARD: &str = r#"
import { useEffect, useRef } from 'react'

declare function useNavigate(): (to: string, opts?: { replace?: boolean }) => void

export function GuardedRedirect({ to }: { to: string }): null {
  const navigate = useNavigate()
  const didRunRef = useRef(false)
  useEffect(() => {
    if (didRunRef.current) return
    didRunRef.current = true
    navigate(to, { replace: true })
  }, [navigate, to])
  return null
}
"#;

fn metric<'a>(case: &'a Value, name: &str) -> &'a str {
    case["summary_metrics"]
        .as_array()
        .unwrap()
        .iter()
        .find(|pair| pair[0] == name)
        .unwrap_or_else(|| panic!("missing metric {name} in {case}"))[1]
        .as_str()
        .unwrap()
}

fn extract_script<'a>(html: &'a str, tag_open: &str) -> &'a str {
    html.split_once(tag_open).unwrap_or_else(|| panic!("missing {tag_open}")).1.split_once("</script>").unwrap().0
}

#[test]
fn react_router_5e195ec59_proves_12_of_12_strict_mode_relative_drifts_and_36_controls() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"rr-buggy","private":true,"type":"module"}"#);
    write(td.path(), "src/components.tsx", REACT_ROUTER_BUGGY_5E195EC59);

    let out = slopzero(td.path(), &["--study", "replay", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["study"], "replay");
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected 1 replay case: {report}");

    let c = &cases[0];
    assert_eq!(c["study"], "replay");
    assert_eq!(c["status"], "witness");
    assert_eq!(metric(c, "Strict Mode relative drift"), "12 / 12");
    assert_eq!(metric(c, "Controls passing"), "36 / 36");
    assert_eq!(metric(c, "Published locations (Strict / Plain)"), "48 / 24");
    assert!(c["headline"].as_str().unwrap().contains("/a -> /a/b -> /a/b/b"), "headline: {}", c["headline"]);

    let obs = c["observations"].as_array().unwrap();
    assert!(
        obs.iter().any(|o| {
            let s = o.as_str().unwrap();
            s.contains("/a/b") && s.contains("/a/b/b")
        }),
        "expected /a/b -> /a/b/b witness in observations: {obs:?}"
    );

    let alts = c["alternatives"].as_array().unwrap();
    assert!(alts.iter().any(|a| a["id"] == "render-resolved" && a["breaks"] == false), "alts: {alts:?}");
    let fix_code = alts.iter().find(|a| a["id"] == "render-resolved").unwrap()["code"].as_str().unwrap();
    assert!(fix_code.contains("useResolvedPath(to, { relative })"), "fix_code: {fix_code}");
    assert!(fix_code.contains("createPath(resolved)"), "fix_code: {fix_code}");
}

#[test]
fn react_router_c4e960758_render_resolved_is_exhaustive_with_zero_drifts() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"rr-fixed","private":true,"type":"module"}"#);
    write(td.path(), "src/components.tsx", REACT_ROUTER_FIXED_C4E960758);
    write(td.path(), "src/memo_navigate.tsx", REACT_ROUTER_FIXED_USEMEMO_RESOLVETO);

    let out = slopzero(td.path(), &["--study", "replay", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 2, "expected 2 resolved cases: {report}");

    for c in cases {
        assert_eq!(c["status"], "exhaustive_within_scope", "case: {c}");
        assert_eq!(metric(c, "Strict Mode relative drift"), "0 / 12");
        assert_eq!(metric(c, "Controls passing"), "36 / 36");
        assert_eq!(metric(c, "Published locations (Strict / Plain)"), "48 / 24");
    }
}

#[test]
fn absolute_literal_relative_literal_and_ref_guard_classify_accurately() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"replay-matrix","private":true,"type":"module"}"#);
    write(td.path(), "src/absolute.tsx", ABSOLUTE_LITERAL_CONTROL);
    write(td.path(), "src/relative_lit.tsx", RELATIVE_LITERAL_DRIFT);
    write(td.path(), "src/ref_guard.tsx", RUN_ONCE_REF_GUARD);

    let out = slopzero(td.path(), &["--study", "replay", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 3, "expected 3 replay cases: {report}");

    let by_path = |needle: &str| {
        cases.iter().find(|c| c["id"].as_str().unwrap().contains(needle)).unwrap_or_else(|| panic!("missing case for {needle}: {cases:?}"))
    };

    let abs = by_path("src/absolute.tsx");
    assert_eq!(abs["status"], "exhaustive_within_scope");
    assert_eq!(metric(abs, "Strict Mode relative drift"), "0 / 12");

    let rel = by_path("src/relative_lit.tsx");
    assert_eq!(rel["status"], "witness");
    assert_eq!(metric(rel, "Strict Mode relative drift"), "6 / 6");
    assert!(rel["headline"].as_str().unwrap().contains("/a -> /a/settings -> /a/settings/settings"), "headline: {}", rel["headline"]);

    let guard = by_path("src/ref_guard.tsx");
    assert_eq!(guard["status"], "unknown");
    let reason = guard["unknown_reason"].as_str().unwrap();
    assert!(
        reason.contains("didRunRef.current") && reason.contains("legitimate later updates"),
        "expected ref-guard explanation: {reason}"
    );
}

#[test]
fn diff_highlights_regression_and_json_html_compact_round_trip() {
    let td = repo(&[("src/components.tsx", REACT_ROUTER_FIXED_C4E960758)]);
    write(td.path(), "src/components.tsx", REACT_ROUTER_BUGGY_5E195EC59);
    commit(td.path(), "regress Navigate to unresolved effect target");

    let json_out = slopzero(td.path(), &["--diff", "main..HEAD", "--study", "replay", "--format", "json"]);
    assert_eq!(code(&json_out), 0, "stderr: {}", String::from_utf8_lossy(&json_out.stderr));
    let mut json_report: Value = serde_json::from_slice(&json_out.stdout).unwrap();
    let case = &json_report["cases"][0];
    assert_eq!(case["status"], "witness");
    assert!(case["headline"].as_str().unwrap().starts_with("Regression:"), "headline: {}", case["headline"]);
    assert_eq!(metric(case, "Diff vs base"), "regression: 0/12 -> 12/12 Strict Mode relative drift");
    assert_eq!(case["interactive"]["kind"], "replay");
    assert!(case["interactive"]["entries"].as_array().unwrap().len() >= 6);

    let html_out = slopzero(td.path(), &["--diff", "main..HEAD", "--study", "replay", "--format", "html"]);
    assert_eq!(code(&html_out), 0, "stderr: {}", String::from_utf8_lossy(&html_out.stderr));
    let html = String::from_utf8(html_out.stdout).unwrap();
    assert!(html.contains("buildReplayLab"), "report.js should contain buildReplayLab");
    let embedded = extract_script(&html, r#"<script type="application/json" id="slopzero-data">"#);
    let mut html_report: Value = serde_json::from_str(embedded).unwrap();
    json_report["analysis_ms"] = serde_json::json!(0);
    json_report["study_ms"] = serde_json::json!(0);
    html_report["analysis_ms"] = serde_json::json!(0);
    html_report["study_ms"] = serde_json::json!(0);
    assert_eq!(html_report, json_report);

    let compact_out = slopzero(td.path(), &["--diff", "main..HEAD", "--study", "replay", "--format", "html", "--compact"]);
    assert_eq!(code(&compact_out), 0, "stderr: {}", String::from_utf8_lossy(&compact_out.stderr));
    let compact = String::from_utf8(compact_out.stdout).unwrap();
    let gz = extract_script(&compact, r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#);
    let mut compact_report: Value = serde_json::from_reader(GzDecoder::new(STANDARD.decode(gz).unwrap().as_slice())).unwrap();
    compact_report["analysis_ms"] = serde_json::json!(0);
    compact_report["study_ms"] = serde_json::json!(0);
    assert_eq!(compact_report, json_report);

    let all_out = slopzero(td.path(), &["--study", "all", "--format", "json"]);
    assert_eq!(code(&all_out), 0, "stderr: {}", String::from_utf8_lossy(&all_out.stderr));
    let all_report: Value = serde_json::from_slice(&all_out.stdout).unwrap();
    assert!(
        all_report["cases"].as_array().unwrap().iter().any(|c| c["study"] == "replay"),
        "expected replay case inside --study all: {all_report}"
    );
}
