//! End-to-end integration tests for `--study route-match` (Route vs Active-State Hook
//! Pathname Parity Prover).

mod support;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;
use std::path::Path;
use std::process::Command;
use support::{code, commit, repo, slopzero, write};
use tempfile::TempDir;

// ---------------------------------------------------------------------------
// Fixture 1: Multi-file router shape (`utils.ts`, `index.ts`, `hooks.tsx`)
// ---------------------------------------------------------------------------

const ROUTER_UTILS: &str = r#"
export interface Location {
  pathname: string;
  search?: string;
  hash?: string;
}

export interface RouteObject {
  path?: string;
  caseSensitive?: boolean;
  index?: boolean;
  children?: RouteObject[];
}

interface RouteMeta {
  relativePath: string;
  caseSensitive: boolean;
  childrenIndex: number;
  route: RouteObject;
}

interface RouteBranch {
  path: string;
  score: number;
  routesMeta: RouteMeta[];
}

export interface PathPattern {
  path: string;
  caseSensitive?: boolean;
  end?: boolean;
}

export interface PathMatch {
  params: Record<string, string | undefined>;
  pathname: string;
  pathnameBase: string;
  pattern: PathPattern;
}

export interface RouteMatch {
  params: Record<string, string | undefined>;
  pathname: string;
  pathnameBase: string;
  route: RouteObject;
}

function warning(_cond: boolean, _message: string): void {}

function compareIndexes(a: number[], b: number[]): number {
  const siblings = a.length === b.length && a.slice(0, -1).every((n, i) => n === b[i]);
  return siblings ? a[a.length - 1] - b[b.length - 1] : 0;
}

function rankRouteBranches(branches: RouteBranch[]): void {
  branches.sort((a, b) =>
    a.score !== b.score
      ? b.score - a.score
      : compareIndexes(
          a.routesMeta.map((meta) => meta.childrenIndex),
          b.routesMeta.map((meta) => meta.childrenIndex),
        ),
  );
}

function flattenRoutes(routes: RouteObject[]): RouteBranch[] {
  return routes.map((route, idx) => ({
    path: route.path || "/",
    score: 1,
    routesMeta: [
      {
        relativePath: route.path || "/",
        caseSensitive: Boolean(route.caseSensitive),
        childrenIndex: idx,
        route,
      },
    ],
  }));
}

export function stripBasename(pathname: string, basename: string): string | null {
  if (basename === "/") return pathname;
  if (!pathname.toLowerCase().startsWith(basename.toLowerCase())) return null;
  const startIndex = basename.endsWith("/") ? basename.length - 1 : basename.length;
  const nextChar = pathname.charAt(startIndex);
  if (nextChar && nextChar !== "/") return null;
  return pathname.slice(startIndex) || "/";
}

export function parsePath(path: string): Partial<Location> {
  return { pathname: path };
}

export function decodePath(value: string): string {
  try {
    return value
      .split("/")
      .map((v) => decodeURIComponent(v).replace(/\//g, "%2F"))
      .join("/");
  } catch (error) {
    warning(false, `Malformed URL path "${value}" (${error})`);
    return value;
  }
}

type CompiledParam = { paramName: string; isOptional?: boolean };

function compilePath(path: string, caseSensitive = false, end = true): [RegExp, CompiledParam[]] {
  const params: CompiledParam[] = [];
  let regexpSource =
    "^" +
    path
      .replace(/\/*\*?$/, "")
      .replace(/^\/*/, "/")
      .replace(/[\\.*+^${}|()[\]]/g, "\\$&")
      .replace(/\/:([\w-]+)(\?)?/g, (_: string, paramName: string, isOptional: string | undefined) => {
        params.push({ paramName, isOptional: isOptional != null });
        return isOptional ? "/?([^\\/]+)?" : "/([^\\/]+)";
      });

  if (end) {
    regexpSource += "\\/*$";
  }
  const matcher = new RegExp(regexpSource, caseSensitive ? undefined : "i");
  return [matcher, params];
}

export function matchPath(pattern: PathPattern | string, pathname: string): PathMatch | null {
  if (typeof pattern === "string") {
    pattern = { path: pattern, caseSensitive: false, end: true };
  }
  const [matcher, compiledParams] = compilePath(pattern.path, pattern.caseSensitive, pattern.end);
  const match = pathname.match(matcher);
  if (!match) return null;

  const matchedPathname = match[0];
  const pathnameBase = matchedPathname.replace(/(.)\/+$/, "$1");
  const captureGroups = match.slice(1);
  const params = compiledParams.reduce<Record<string, string | undefined>>((memo, { paramName, isOptional }, index) => {
    const value = captureGroups[index];
    if (isOptional && !value) {
      memo[paramName] = undefined;
    } else {
      memo[paramName] = (value || "").replace(/%2F/g, "/");
    }
    return memo;
  }, {});

  return { params, pathname: matchedPathname, pathnameBase, pattern };
}

function matchRouteBranch(branch: RouteBranch, pathname: string, _allowPartial = false): RouteMatch[] | null {
  const { routesMeta } = branch;
  let matchedPathname = "/";
  const matches: RouteMatch[] = [];
  for (let i = 0; i < routesMeta.length; ++i) {
    const meta = routesMeta[i];
    const end = i === routesMeta.length - 1;
    const remainingPathname = matchedPathname === "/" ? pathname : pathname.slice(matchedPathname.length) || "/";
    const match = matchPath({ path: meta.relativePath, caseSensitive: meta.caseSensitive, end }, remainingPathname);
    if (!match) return null;
    matches.push({ params: match.params, pathname: match.pathname, pathnameBase: match.pathnameBase, route: meta.route });
    if (match.pathnameBase !== "/") {
      matchedPathname = match.pathnameBase;
    }
  }
  return matches;
}

export function matchRoutesImpl(
  routes: RouteObject[],
  locationArg: Partial<Location> | string,
  basename: string,
  allowPartial: boolean,
): RouteMatch[] | null {
  const location = typeof locationArg === "string" ? parsePath(locationArg) : locationArg;
  const pathname = stripBasename(location.pathname || "/", basename);
  if (pathname == null) return null;

  const branches = flattenRoutes(routes);
  rankRouteBranches(branches);

  let matches: RouteMatch[] | null = null;
  for (let i = 0; matches == null && i < branches.length; ++i) {
    const decoded = decodePath(pathname);
    matches = matchRouteBranch(branches[i], decoded, allowPartial);
  }
  return matches;
}

export function matchRoutes(
  routes: RouteObject[],
  locationArg: Partial<Location> | string,
  basename = "/",
): RouteMatch[] | null {
  return matchRoutesImpl(routes, locationArg, basename, false);
}
"#;

const ROUTER_INDEX_PARENT: &str = r#"
export { matchPath, matchRoutes, parsePath, stripBasename } from "./utils";
export type { Location, PathMatch, PathPattern, RouteMatch, RouteObject } from "./utils";
"#;

const ROUTER_INDEX_FIXED: &str = r#"
export {
  decodePath as UNSAFE_decodePath,
  matchPath,
  matchRoutes,
  parsePath,
  stripBasename,
} from "./utils";
export type { Location, PathMatch, PathPattern, RouteMatch, RouteObject } from "./utils";
"#;

const HOOKS_PARENT: &str = r#"
import { matchPath, matchRoutes, parsePath } from "@remix-run/router";
import type { Location, PathMatch, PathPattern, RouteMatch, RouteObject } from "@remix-run/router";

function useMemo<T>(factory: () => T, _deps: unknown[]): T {
  return factory();
}

export function useLocation(): Location {
  return { pathname: "/" };
}

export function useMatch(pattern: PathPattern | string): PathMatch | null {
  const { pathname } = useLocation();
  return useMemo(() => matchPath(pattern, pathname), [pathname, pattern]);
}

export function useRoutesImpl(
  routes: RouteObject[],
  locationArg?: Partial<Location> | string,
  parentPathnameBase = "/",
): RouteMatch[] | null {
  const locationFromContext = useLocation();

  let location: Partial<Location>;
  if (locationArg) {
    location = typeof locationArg === "string" ? parsePath(locationArg) : locationArg;
  } else {
    location = locationFromContext;
  }

  const pathname = location.pathname || "/";
  let remainingPathname = pathname;
  if (parentPathnameBase !== "/") {
    const parentSegments = parentPathnameBase.replace(/^\//, "").split("/");
    const segments = pathname.replace(/^\//, "").split("/");
    remainingPathname = "/" + segments.slice(parentSegments.length).join("/");
  }

  return matchRoutes(routes, { pathname: remainingPathname });
}
"#;

const HOOKS_FIXED: &str = r#"
import {
  UNSAFE_decodePath as decodePath,
  matchPath,
  matchRoutes,
  parsePath,
} from "@remix-run/router";
import type { Location, PathMatch, PathPattern, RouteMatch, RouteObject } from "@remix-run/router";

function useMemo<T>(factory: () => T, _deps: unknown[]): T {
  return factory();
}

export function useLocation(): Location {
  return { pathname: "/" };
}

export function useMatch(pattern: PathPattern | string): PathMatch | null {
  const { pathname } = useLocation();
  return useMemo(() => matchPath(pattern, decodePath(pathname)), [pathname, pattern]);
}

export function useRoutesImpl(
  routes: RouteObject[],
  locationArg?: Partial<Location> | string,
  parentPathnameBase = "/",
): RouteMatch[] | null {
  const locationFromContext = useLocation();

  let location: Partial<Location>;
  if (locationArg) {
    location = typeof locationArg === "string" ? parsePath(locationArg) : locationArg;
  } else {
    location = locationFromContext;
  }

  const pathname = location.pathname || "/";
  let remainingPathname = pathname;
  if (parentPathnameBase !== "/") {
    const parentSegments = parentPathnameBase.replace(/^\//, "").split("/");
    const segments = pathname.replace(/^\//, "").split("/");
    remainingPathname = "/" + segments.slice(parentSegments.length).join("/");
  }

  return matchRoutes(routes, { pathname: remainingPathname });
}
"#;

fn run_json(dir: &Path, extra_args: &[&str]) -> Value {
    let mut args = vec!["--study", "route-match", "--format", "json"];
    args.extend_from_slice(extra_args);
    let out = slopzero(dir, &args);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    serde_json::from_slice(&out.stdout).expect("valid JSON study report")
}

fn metric<'a>(case: &'a Value, label: &str) -> &'a str {
    case["summary_metrics"]
        .as_array()
        .unwrap()
        .iter()
        .find(|m| m[0].as_str() == Some(label))
        .unwrap_or_else(|| panic!("missing metric `{label}` in {case}"))[1]
        .as_str()
        .unwrap()
}

fn extract_script<'a>(html: &'a str, tag_open: &str) -> &'a str {
    html.split_once(tag_open).unwrap_or_else(|| panic!("missing {tag_open}")).1.split_once("</script>").unwrap().0
}

fn decode_gzip_base64_json(encoded: &str) -> Value {
    let gz = STANDARD.decode(encoded).expect("valid base64");
    serde_json::from_reader(GzDecoder::new(gz.as_slice())).expect("valid gzipped JSON")
}

fn strip_timings(mut value: Value) -> Value {
    value["analysis_ms"] = serde_json::json!(0);
    value["study_ms"] = serde_json::json!(0);
    value
}

#[test]
fn multi_file_router_proves_exact_90_of_135_broken_and_0_of_135_fixed() {
    // Broken parent: raw pathname passed to matchPath in useMatch vs decodePath in matchRoutesImpl.
    let broken = TempDir::new().unwrap();
    write(broken.path(), "packages/router/utils.ts", ROUTER_UTILS);
    write(broken.path(), "packages/router/index.ts", ROUTER_INDEX_PARENT);
    write(broken.path(), "packages/react-router/lib/hooks.tsx", HOOKS_PARENT);

    let report = run_json(broken.path(), &[]);
    assert_eq!(report["study"], "route-match");
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected 1 case, got: {report}");
    let c = &cases[0];
    assert_eq!(c["study"], "route-match");
    assert_eq!(c["status"], "witness");
    assert!(c["interactive"].is_null(), "interactive must be None for buildCard rendering");
    assert_eq!(metric(c, "Disagreements"), "90/135");
    assert_eq!(metric(c, "Lost matches"), "54");
    assert_eq!(metric(c, "Changed captures"), "36");
    assert_eq!(metric(c, "Matching hits"), "18");
    assert_eq!(metric(c, "Matching nonmatches"), "27");
    assert!(metric(c, "Uppercase %2F control").contains("x%2Fy agrees on both"), "metric: {}", metric(c, "Uppercase %2F control"));
    assert!(metric(c, "Route pipeline").contains("replace(/%2F/g, '/')"), "route pipeline: {}", metric(c, "Route pipeline"));
    assert!(metric(c, "Hook pipeline").contains("replace(/%2F/g, '/')"), "hook pipeline: {}", metric(c, "Hook pipeline"));

    let obs = c["observations"].as_array().unwrap().iter().map(|v| v.as_str().unwrap()).collect::<Vec<_>>().join("\n");
    assert!(obs.contains("/%61rt/q"), "missing lost-match witness: {obs}");
    assert!(obs.contains("/art/a%20b"), "missing changed-capture witness: {obs}");
    assert!(obs.contains("/art/x%2Fy") && obs.contains("Some(\"x/y\")"), "missing uppercase %2F control: {obs}");
    assert!(obs.contains("/art/x%2fy") && obs.contains("Some(\"x%2fy\")"), "missing lowercase %2f contrast: {obs}");

    // Fixed head: useMatch imports UNSAFE_decodePath as decodePath via index.ts -> utils.ts.
    let fixed = TempDir::new().unwrap();
    write(fixed.path(), "packages/router/utils.ts", ROUTER_UTILS);
    write(fixed.path(), "packages/router/index.ts", ROUTER_INDEX_FIXED);
    write(fixed.path(), "packages/react-router/lib/hooks.tsx", HOOKS_FIXED);

    let report_fix = run_json(fixed.path(), &[]);
    let cases_fix = report_fix["cases"].as_array().unwrap();
    assert_eq!(cases_fix.len(), 1, "expected 1 case, got: {report_fix}");
    let cf = &cases_fix[0];
    assert_eq!(cf["status"], "exhaustive_within_scope");
    assert_eq!(metric(cf, "Disagreements"), "0/135");
    assert_eq!(metric(cf, "Lost matches"), "0");
    assert_eq!(metric(cf, "Changed captures"), "0");
    assert_eq!(metric(cf, "Matching hits"), "108");
    assert_eq!(metric(cf, "Matching nonmatches"), "27");
    let digests = cf["source_digests"].as_array().unwrap().iter().map(|d| d[0].as_str().unwrap()).collect::<Vec<_>>();
    assert!(digests.contains(&"packages/router/index.ts"), "expected re-export barrel digest: {digests:?}");
    assert!(digests.contains(&"packages/router/utils.ts"), "expected utils digest: {digests:?}");
    assert!(digests.contains(&"packages/react-router/lib/hooks.tsx"), "expected hooks digest: {digests:?}");
}

#[test]
fn renamed_functions_and_files_preserve_exact_verdict() {
    let matcher_src = r#"
export function unslashUrl(raw: string): string {
  try {
    return raw.split("/").map((seg) => decodeURIComponent(seg).replace(/\//g, "%2F")).join("/");
  } catch {
    return raw;
  }
}

function buildPatternRegex(spec: string, caseSensitive = false, end = true): RegExp {
  let src = "^" + spec.replace(/\/:([\w-]+)/g, "/([^\\/]+)");
  if (end) src += "\\/*$";
  return new RegExp(src, caseSensitive ? undefined : "i");
}

export function evalPattern(spec: string, target: string): { id: string } | null {
  const re = buildPatternRegex(spec, false, true);
  const hit = target.match(re);
  if (!hit) return null;
  return { id: (hit[1] || "").replace(/%2F/g, "/") };
}

export function selectTree(entries: { expr: string }[], state: { pathname: string }): { id: string } | null {
  const clean = unslashUrl(state.pathname);
  for (let i = 0; i < entries.length; i++) {
    const out = evalPattern(entries[i].expr, clean);
    if (out) return out;
  }
  return null;
}
"#;

    let barrel_src = r#"export { unslashUrl as internalDecode, evalPattern, selectTree } from "./core";"#;

    let active_broken = r#"
import { evalPattern, selectTree } from "./barrel";

function readBrowserUrl(): { pathname: string } {
  return { pathname: "/" };
}

export function useActiveBadge(spec: string) {
  const { pathname } = readBrowserUrl();
  return evalPattern(spec, pathname);
}

export function usePageTree(entries: { expr: string }[]) {
  const cur = readBrowserUrl();
  return selectTree(entries, cur);
}
"#;

    let active_fixed = r#"
import { internalDecode, evalPattern, selectTree } from "./barrel";

function readBrowserUrl(): { pathname: string } {
  return { pathname: "/" };
}

export function useActiveBadge(spec: string) {
  const { pathname } = readBrowserUrl();
  return evalPattern(spec, internalDecode(pathname));
}

export function usePageTree(entries: { expr: string }[]) {
  const cur = readBrowserUrl();
  return selectTree(entries, cur);
}
"#;

    let td_broken = TempDir::new().unwrap();
    write(td_broken.path(), "src/nav/core.ts", matcher_src);
    write(td_broken.path(), "src/nav/barrel.ts", barrel_src);
    write(td_broken.path(), "src/nav/active.tsx", active_broken);

    let r_broken = run_json(td_broken.path(), &[]);
    let c_broken = &r_broken["cases"][0];
    assert_eq!(c_broken["status"], "witness");
    assert_eq!(metric(c_broken, "Disagreements"), "90/135");
    assert_eq!(metric(c_broken, "Lost matches"), "54");
    assert_eq!(metric(c_broken, "Changed captures"), "36");

    let td_fixed = TempDir::new().unwrap();
    write(td_fixed.path(), "src/nav/core.ts", matcher_src);
    write(td_fixed.path(), "src/nav/barrel.ts", barrel_src);
    write(td_fixed.path(), "src/nav/active.tsx", active_fixed);

    let r_fixed = run_json(td_fixed.path(), &[]);
    let c_fixed = &r_fixed["cases"][0];
    assert_eq!(c_fixed["status"], "exhaustive_within_scope");
    assert_eq!(metric(c_fixed, "Disagreements"), "0/135");
    assert_eq!(metric(c_fixed, "Matching hits"), "108");
    assert_eq!(metric(c_fixed, "Matching nonmatches"), "27");
}

#[test]
fn single_path_matcher_without_paired_sibling_stays_clean() {
    let td = TempDir::new().unwrap();
    write(
        td.path(),
        "src/single.ts",
        r#"
function useCurrentLocation(): { pathname: string } {
  return { pathname: "/" };
}

export function checkPath(pattern: string, pathname: string): string | null {
  const re = new RegExp("^" + pattern.replace(/\/:([\w-]+)/g, "/([^\\/]+)") + "\\/*$", "i");
  const m = pathname.match(re);
  return m ? (m[1] || "").replace(/%2F/g, "/") : null;
}

export function useSingleCheck(pattern: string): string | null {
  const { pathname } = useCurrentLocation();
  return checkPath(pattern, pathname);
}
"#,
    );

    let report = run_json(td.path(), &[]);
    assert_eq!(report["cases"].as_array().unwrap().len(), 0, "single reader should stay clean: {report}");
}

#[test]
fn unknown_cases_emit_unknown_status() {
    // 1. Custom malformed UTF-8 escape handler
    let td_malformed = TempDir::new().unwrap();
    write(
        td_malformed.path(),
        "src/malformed.ts",
        r#"
function decodeBad(v: string): string {
  try {
    return v.split("/").map((s) => decodeURIComponent(s).replace(/\//g, "%2F")).join("/");
  } catch {
    return "/";
  }
}
function matchPat(pat: string, p: string) {
  const re = new RegExp("^" + pat.replace(/\/:([\w-]+)/g, "/([^\\/]+)") + "\\/*$", "i");
  const m = p.match(re);
  return m ? (m[1] || "").replace(/%2F/g, "/") : null;
}
function matchAll(routes: { path: string }[], loc: { pathname: string }) {
  return matchPat(routes[0].path, decodeBad(loc.pathname));
}
function useLoc() { return { pathname: "/" }; }
export function useHook(p: string) { const { pathname } = useLoc(); return matchPat(p, pathname); }
export function useTree(r: { path: string }[]) { return matchAll(r, useLoc()); }
"#,
    );
    let r_mf = run_json(td_malformed.path(), &[]);
    assert_eq!(r_mf["cases"][0]["status"], "unknown", "{r_mf}");
    assert!(r_mf["cases"][0]["unknown_reason"].as_str().unwrap().contains("malformed"), "{r_mf}");

    // 2. Ambiguous branch ranking (score sort without tie-breaker)
    let td_ambig = TempDir::new().unwrap();
    write(
        td_ambig.path(),
        "src/ambig.ts",
        r#"
function decodeSegs(v: string): string {
  try { return v.split("/").map((s) => decodeURIComponent(s).replace(/\//g, "%2F")).join("/"); } catch { return v; }
}
function matchPat(pat: string, p: string) {
  const re = new RegExp("^" + pat.replace(/\/:([\w-]+)/g, "/([^\\/]+)") + "\\/*$", "i");
  const m = p.match(re);
  return m ? (m[1] || "").replace(/%2F/g, "/") : null;
}
function rankBranches(branches: { path: string; score: number }[]) {
  branches.sort((a, b) => b.score - a.score);
}
function matchAll(branches: { path: string; score: number }[], loc: { pathname: string }) {
  rankBranches(branches);
  return matchPat(branches[0].path, decodeSegs(loc.pathname));
}
function useLoc() { return { pathname: "/" }; }
export function useHook(p: string) { const { pathname } = useLoc(); return matchPat(p, decodeSegs(pathname)); }
export function useTree(r: { path: string; score: number }[]) { return matchAll(r, useLoc()); }
"#,
    );
    let r_amb = run_json(td_ambig.path(), &[]);
    assert_eq!(r_amb["cases"][0]["status"], "unknown", "{r_amb}");
    assert!(r_amb["cases"][0]["unknown_reason"].as_str().unwrap().contains("ambiguous branch ranking"), "{r_amb}");

    // 3. Custom opaque decoder
    let td_opaque = TempDir::new().unwrap();
    write(
        td_opaque.path(),
        "src/opaque.ts",
        r#"
function customDecode(v: string): string {
  return v.replace(/[0-9]+/g, "X");
}
function decodeSegs(v: string): string {
  try { return v.split("/").map((s) => decodeURIComponent(s).replace(/\//g, "%2F")).join("/"); } catch { return v; }
}
function matchPat(pat: string, p: string) {
  const re = new RegExp("^" + pat.replace(/\/:([\w-]+)/g, "/([^\\/]+)") + "\\/*$", "i");
  const m = p.match(re);
  return m ? (m[1] || "").replace(/%2F/g, "/") : null;
}
function matchAll(routes: { path: string }[], loc: { pathname: string }) {
  return matchPat(routes[0].path, decodeSegs(loc.pathname));
}
function useLoc() { return { pathname: "/" }; }
export function useHook(p: string) { const { pathname } = useLoc(); return matchPat(p, customDecode(pathname)); }
export function useTree(r: { path: string }[]) { return matchAll(r, useLoc()); }
"#,
    );
    let r_op = run_json(td_opaque.path(), &[]);
    assert_eq!(r_op["cases"][0]["status"], "unknown", "{r_op}");
    assert!(r_op["cases"][0]["unknown_reason"].as_str().unwrap().contains("custom opaque decoder"), "{r_op}");

    // 4. Unpaired readers (same matcher, different location sources)
    let td_unpaired = TempDir::new().unwrap();
    write(
        td_unpaired.path(),
        "src/unpaired.ts",
        r#"
function matchPat(pat: string, p: string) {
  const re = new RegExp("^" + pat.replace(/\/:([\w-]+)/g, "/([^\\/]+)") + "\\/*$", "i");
  const m = p.match(re);
  return m ? (m[1] || "").replace(/%2F/g, "/") : null;
}
function usePrimaryLocation() { return { pathname: "/" }; }
function useShadowLocation() { return { pathname: "/" }; }
export function useHookA(p: string) { const { pathname } = usePrimaryLocation(); return matchPat(p, pathname); }
export function useHookB(p: string) { const { pathname } = useShadowLocation(); return matchPat(p, pathname); }
"#,
    );
    let r_up = run_json(td_unpaired.path(), &[]);
    assert_eq!(r_up["cases"][0]["status"], "unknown", "{r_up}");
    assert!(r_up["cases"][0]["unknown_reason"].as_str().unwrap().contains("unpaired readers"), "{r_up}");
}

#[test]
fn diff_contrast_and_formats_and_thread_determinism() {
    let td = repo(&[
        ("packages/router/utils.ts", ROUTER_UTILS),
        ("packages/router/index.ts", ROUTER_INDEX_PARENT),
        ("packages/react-router/lib/hooks.tsx", HOOKS_PARENT),
    ]);
    write(td.path(), "packages/router/index.ts", ROUTER_INDEX_FIXED);
    write(td.path(), "packages/react-router/lib/hooks.tsx", HOOKS_FIXED);
    commit(td.path(), "fix: decode pathname in useMatch");

    // 1. `--diff HEAD~1..HEAD --study route-match` contrast
    let diff_report = run_json(td.path(), &["--diff", "HEAD~1..HEAD"]);
    assert!(diff_report["base"].is_string());
    assert!(diff_report["head"].is_string());
    let dc = &diff_report["cases"][0];
    assert_eq!(dc["status"], "exhaustive_within_scope");
    let diff_metric = metric(dc, "Diff contrast");
    assert!(diff_metric.contains("resolved: disagreements dropped from 90/135"), "diff metric: {diff_metric}");
    let obs = dc["observations"].as_array().unwrap().iter().map(|v| v.as_str().unwrap()).collect::<Vec<_>>().join("\n");
    assert!(obs.contains("Replayed base witnesses on head") && obs.contains("/%61rt/q") && obs.contains("/art/a%20b"), "{obs}");

    // 2. Text, JSON, HTML, compact HTML round-trip + `--study all`
    let text_out = slopzero(td.path(), &["--study", "route-match", "--format", "text"]);
    assert_eq!(code(&text_out), 0);
    let text = String::from_utf8(text_out.stdout).unwrap();
    assert!(text.contains("[route-match]") && text.contains("0/135"), "{text}");

    let json_val = run_json(td.path(), &[]);
    let html_out = slopzero(td.path(), &["--study", "route-match", "--format", "html"]);
    assert_eq!(code(&html_out), 0);
    let html = String::from_utf8(html_out.stdout).unwrap();
    let embedded = extract_script(&html, r#"<script type="application/json" id="slopzero-data">"#);
    assert_eq!(strip_timings(serde_json::from_str(embedded).unwrap()), strip_timings(json_val.clone()));

    let compact_out = slopzero(td.path(), &["--study", "route-match", "--format", "html", "--compact"]);
    assert_eq!(code(&compact_out), 0);
    let compact = String::from_utf8(compact_out.stdout).unwrap();
    let gz = extract_script(&compact, r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#);
    assert_eq!(strip_timings(decode_gzip_base64_json(gz)), strip_timings(json_val.clone()));

    let all_out = slopzero(td.path(), &["--study", "all", "--format", "json"]);
    assert_eq!(code(&all_out), 0);
    let all_json: Value = serde_json::from_slice(&all_out.stdout).unwrap();
    assert!(all_json["cases"].as_array().unwrap().iter().any(|c| c["study"] == "route-match"), "expected route-match in --study all");

    // 3. 1-vs-4 thread determinism
    let run_with_threads = |threads: &str| -> Value {
        let out = Command::new(env!("CARGO_BIN_EXE_slopzero"))
            .env("RAYON_NUM_THREADS", threads)
            .args(["--study", "route-match", "--format", "json"])
            .arg(td.path())
            .output()
            .unwrap();
        assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
        strip_timings(serde_json::from_slice(&out.stdout).unwrap())
    };
    assert_eq!(run_with_threads("1"), run_with_threads("4"));
}
