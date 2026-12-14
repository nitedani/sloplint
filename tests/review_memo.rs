//! End-to-end integration tests for `--study memo` (Cache-Key Omission & Equivalence Prover).

mod support;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;
use support::{code, commit, repo, slopzero, write};
use tempfile::TempDir;

const VUE_BUGGY_PARSE_TS: &str = r#"
interface SFCParseOptions {
  sourceMap?: boolean
  filename?: string
  sourceRoot?: string
  pad?: boolean | 'line' | 'space'
  ignoreEmpty?: boolean
  compiler?: { parse: (src: string, opts?: any) => any }
}

const DEFAULT_FILENAME = 'anonymous.vue'
declare function createCache<T>(): Map<string, T>
declare const CompilerDOM: { parse: (src: string, opts?: any) => any }
declare function isEmpty(node: any): boolean
declare function hasSrc(node: any): boolean
declare function createBlock(node: any, source: string, pad: any): any

export const parseCache = createCache<any>()

export function parse(
  source: string,
  {
    sourceMap = true,
    filename = DEFAULT_FILENAME,
    sourceRoot = '',
    pad = false,
    ignoreEmpty = true,
    compiler = CompilerDOM,
  }: SFCParseOptions = {},
) {
  const sourceKey =
    source + sourceMap + filename + sourceRoot + pad + compiler.parse
  const cache = parseCache.get(sourceKey)
  if (cache) {
    return cache
  }

  const descriptor = {
    filename,
    source,
    styles: [] as any[],
    customBlocks: [] as any[],
  }
  const ast = compiler.parse(source)
  ast.children.forEach((node: any) => {
    if (node.type !== 1) {
      return
    }
    if (ignoreEmpty && node.tag !== 'template' && isEmpty(node) && !hasSrc(node)) {
      return
    }
    if (node.tag === 'style') {
      descriptor.styles.push(createBlock(node, source, pad))
    }
  })

  const result = { descriptor, errors: [] }
  parseCache.set(sourceKey, result)
  return result
}
"#;

const VUE_FIXED_PARSE_TS: &str = r#"
interface SFCParseOptions {
  sourceMap?: boolean
  filename?: string
  sourceRoot?: string
  pad?: boolean | 'line' | 'space'
  ignoreEmpty?: boolean
  compiler?: { parse: (src: string, opts?: any) => any }
}

const DEFAULT_FILENAME = 'anonymous.vue'
declare function createCache<T>(): Map<string, T>
declare const CompilerDOM: { parse: (src: string, opts?: any) => any }
declare function isEmpty(node: any): boolean
declare function hasSrc(node: any): boolean
declare function createBlock(node: any, source: string, pad: any): any

export const parseCache = createCache<any>()

function genCacheKey(source: string, options: SFCParseOptions): string {
  return (
    source +
    JSON.stringify(
      {
        ...options,
        compiler: { parse: options.compiler?.parse },
      },
      (_, val) => (typeof val === 'function' ? val.toString() : val),
    )
  )
}

export function parse(source: string, options: SFCParseOptions = {}) {
  const sourceKey = genCacheKey(source, options)
  const cache = parseCache.get(sourceKey)
  if (cache) {
    return cache
  }

  const {
    sourceMap = true,
    filename = DEFAULT_FILENAME,
    sourceRoot = '',
    pad = false,
    ignoreEmpty = true,
    compiler = CompilerDOM,
  } = options

  const descriptor = {
    filename,
    source,
    styles: [] as any[],
    customBlocks: [] as any[],
  }
  const ast = compiler.parse(source)
  ast.children.forEach((node: any) => {
    if (node.type !== 1) {
      return
    }
    if (ignoreEmpty && node.tag !== 'template' && isEmpty(node) && !hasSrc(node)) {
      return
    }
    if (node.tag === 'style') {
      descriptor.styles.push(createBlock(node, source, pad))
    }
  })

  const result = { descriptor, errors: [] }
  parseCache.set(sourceKey, result)
  return result
}
"#;

const LOSSY_NAN_KEY_TS: &str = r#"
const DEFAULT_FILENAME = 'anonymous.vue'
declare function createCache<T>(): Map<number, T>
declare const CompilerDOM: { parse: (src: string) => any }

export const parseCache = createCache<any>()

export function parseWithNumericKey(
  source: string,
  {
    sourceMap = true,
    filename = DEFAULT_FILENAME,
    sourceRoot = '',
    pad = false,
    compiler = CompilerDOM,
  } = {},
) {
  const sourceKey =
    Number(source + sourceMap + filename + sourceRoot + pad) + Number(compiler.parse)
  const cache = parseCache.get(sourceKey)
  if (cache) {
    return cache
  }

  const descriptor = { filename, source }
  const result = { descriptor, errors: [] }
  parseCache.set(sourceKey, result)
  return result
}
"#;

fn run_memo_json(dir: &std::path::Path, extra: &[&str]) -> Value {
    let mut args = vec!["--study", "memo", "--format", "json"];
    args.extend_from_slice(extra);
    let out = slopzero(dir, &args);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    serde_json::from_slice(&out.stdout).expect("valid JSON study report")
}

fn extract_script<'a>(html: &'a str, tag_open: &str) -> &'a str {
    html.split_once(tag_open).unwrap_or_else(|| panic!("missing {tag_open}")).1.split_once("</script>").unwrap().0
}

#[test]
fn vue_b010cb993_omitted_ignore_empty_produces_two_call_witness_and_key_refinement() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"vue-memo","private":true,"type":"module"}"#);
    write(td.path(), "src/parse.ts", VUE_BUGGY_PARSE_TS);

    let report = run_memo_json(td.path(), &[]);
    assert_eq!(report["study"], "memo");
    let cases = report["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1, "report: {report}");

    let c = &cases[0];
    assert_eq!(c["status"], "witness", "case: {c}");
    assert!(c["headline"].as_str().unwrap().contains("ignoreEmpty"), "headline: {}", c["headline"]);
    assert!(c["headline"].as_str().unwrap().contains("0/"), "expected repaired 0/N in headline: {}", c["headline"]);

    let input = c["input"].as_str().unwrap();
    assert!(input.contains("ignoreEmpty=true") && input.contains("ignoreEmpty=false"), "input: {input}");

    let obs: Vec<&str> = c["observations"].as_array().unwrap().iter().filter_map(Value::as_str).collect();
    assert!(obs.iter().any(|o| o.contains("Forward witness (A -> B)")), "obs: {obs:?}");
    assert!(obs.iter().any(|o| o.contains("Reverse witness (B -> A)")), "obs: {obs:?}");
    assert!(obs.iter().any(|o| o.contains("(ignoreEmpty ? '1' : '0') + '|' + sourceKey")), "obs: {obs:?}");

    let interactive = &c["interactive"];
    assert_eq!(interactive["kind"], "memo");
    assert_eq!(interactive["omitted_inputs"], serde_json::json!(["ignoreEmpty"]));
    assert_eq!(interactive["refined_key_expr"], "(ignoreEmpty ? '1' : '0') + '|' + sourceKey");
    let scenarios = interactive["scenarios"].as_array().unwrap();
    assert_eq!(scenarios.len(), 2);
    assert_eq!(scenarios[0]["stale_raw"], true);
    assert_eq!(scenarios[0]["stale_fixed"], false);
    assert_eq!(scenarios[0]["key_a_raw"], scenarios[0]["key_b_raw"]);
    assert_ne!(scenarios[0]["key_a_fixed"], scenarios[0]["key_b_fixed"]);
    assert_eq!(scenarios[1]["stale_raw"], true);
    assert_eq!(scenarios[1]["stale_fixed"], false);
}

#[test]
fn vue_b8d58ec4f_fixed_key_helper_and_direct_inclusion_are_exhaustive_within_scope() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"vue-fixed","private":true,"type":"module"}"#);
    write(td.path(), "src/parse.ts", VUE_FIXED_PARSE_TS);
    write(
        td.path(),
        "src/direct.ts",
        r#"
const cache = new Map<string, { styles: string[] }>()
export function parseDirect(source: string, { ignoreEmpty = true, pad = false } = {}) {
  const key = (ignoreEmpty ? '1' : '0') + '|' + source + '|' + pad
  const hit = cache.get(key)
  if (hit) return hit
  const styles: string[] = []
  if (!ignoreEmpty) styles.push('empty')
  const result = { styles }
  cache.set(key, result)
  return result
}
"#,
    );

    let report = run_memo_json(td.path(), &[]);
    let cases = report["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 2, "cases: {cases:?}");
    for c in cases {
        assert_eq!(c["status"], "exhaustive_within_scope", "case: {c}");
        assert!(c["headline"].as_str().unwrap().starts_with("0/"), "headline: {}", c["headline"]);
    }
}

#[test]
fn lossy_number_coercion_nan_collision_proves_stale_source_witness() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"lossy-nan","private":true,"type":"module"}"#);
    write(td.path(), "src/parse.ts", LOSSY_NAN_KEY_TS);

    let report = run_memo_json(td.path(), &[]);
    let cases = report["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1, "report: {report}");

    let c = &cases[0];
    assert_eq!(c["status"], "witness", "case: {c}");
    assert!(c["headline"].as_str().unwrap().contains("NaN"), "headline: {}", c["headline"]);
    let sc = &c["interactive"]["scenarios"][0];
    assert_eq!(sc["key_a_raw"], "NaN");
    assert_eq!(sc["key_b_raw"], "NaN");
    assert_eq!(sc["stale_raw"], true);
    assert_eq!(sc["stale_fixed"], false);
    assert_ne!(sc["key_a_fixed"], sc["key_b_fixed"]);
}

#[test]
fn negative_controls_logging_only_and_cache_bypass_are_exhaustive_within_scope() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"memo-controls","private":true,"type":"module"}"#);
    write(
        td.path(),
        "src/logging.ts",
        r#"
const renderCache = new Map<string, string>()
export function renderText(input: string, { debug = false, logger }: { debug?: boolean; logger?: { info: (m: string) => void } } = {}) {
  const hit = renderCache.get(input)
  if (hit) return hit
  if (debug) {
    console.debug('cache miss', input)
    logger?.info('rendering ' + input)
  }
  const out = input.trim()
  renderCache.set(input, out)
  return out
}
"#,
    );
    write(
        td.path(),
        "src/bypass.ts",
        r#"
const configCache = new Map<string, { env: string; ready: boolean }>()
export function loadConfig(env: string, { noCache = false } = {}) {
  if (!noCache) {
    const cached = configCache.get(env)
    if (cached) return cached
  }
  const res = { env, ready: true }
  if (!noCache) {
    configCache.set(env, res)
  }
  return res
}
"#,
    );

    let report = run_memo_json(td.path(), &[]);
    let cases = report["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 2, "cases: {cases:?}");
    for c in cases {
        assert_eq!(c["status"], "exhaustive_within_scope", "case: {c}");
    }
    let logging_case = cases.iter().find(|c| c["title"].as_str().unwrap().contains("renderText")).unwrap();
    let obs_text = logging_case["observations"].to_string();
    assert!(obs_text.contains("debug"), "expected excluded logging-only option note: {obs_text}");

    let bypass_case = cases.iter().find(|c| c["title"].as_str().unwrap().contains("loadConfig")).unwrap();
    let bypass_obs = bypass_case["observations"].to_string();
    assert!(bypass_obs.contains("noCache"), "expected excluded bypass guard note: {bypass_obs}");
}

#[test]
fn plain_object_cache_and_unknown_abstentions_work_accurately() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"memo-variants","private":true,"type":"module"}"#);
    write(
        td.path(),
        "src/plain_obj.ts",
        r#"
const table: Record<string, string> = {}
export function formatLabel(text: string, { uppercase = false } = {}) {
  if (text in table) return table[text]
  const out = uppercase ? text.toUpperCase() : text
  table[text] = out
  return out
}
"#,
    );
    write(
        td.path(),
        "src/cleared.ts",
        r#"
const sharedCache = new Map<string, string>()
export function resetSharedCache() {
  sharedCache.clear()
}
export function computeCleared(input: string, { strict = false } = {}) {
  const hit = sharedCache.get(input)
  if (hit) return hit
  const out = strict ? input.toUpperCase() : input
  sharedCache.set(input, out)
  return out
}
"#,
    );
    write(
        td.path(),
        "src/comparator.ts",
        r#"
declare function createCustomCache<T>(opts: { equals: (a: string, b: string) => boolean }): Map<string, T>
const customCache = createCustomCache<string>({ equals: (a, b) => a === b })
export function computeComparator(input: string, { trim = true } = {}) {
  const hit = customCache.get(input)
  if (hit) return hit
  const out = trim ? input.trim() : input
  customCache.set(input, out)
  return out
}
"#,
    );
    write(
        td.path(),
        "src/opaque.ts",
        r#"
declare function externalTransform(input: string, options: { mode?: string }): string
const opaqueCache = new Map<string, string>()
export function computeOpaque(input: string, options: { mode?: string } = {}) {
  const hit = opaqueCache.get(input)
  if (hit) return hit
  const out = externalTransform(input, options)
  opaqueCache.set(input, out)
  return out
}
"#,
    );

    let report = run_memo_json(td.path(), &[]);
    let cases = report["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 4, "cases: {cases:?}");

    let status_of = |fn_name: &str| {
        cases
            .iter()
            .find(|c| c["title"].as_str().unwrap().contains(fn_name))
            .unwrap_or_else(|| panic!("missing case for {fn_name}: {cases:?}"))["status"]
            .as_str()
            .unwrap()
            .to_owned()
    };

    assert_eq!(status_of("formatLabel"), "witness");
    assert_eq!(status_of("computeCleared"), "unknown");
    assert_eq!(status_of("computeComparator"), "unknown");
    assert_eq!(status_of("computeOpaque"), "unknown");
}

#[test]
fn diff_flags_regression_from_fixed_to_omitted_and_html_json_roundtrip_matches() {
    let td = repo(&[("src/parse.ts", VUE_FIXED_PARSE_TS)]);
    write(td.path(), "src/parse.ts", VUE_BUGGY_PARSE_TS);
    commit(td.path(), "regress cache key");

    let json_report = run_memo_json(td.path(), &["--diff", "main..HEAD"]);
    assert!(json_report["base"].is_string());
    assert!(json_report["head"].is_string());
    let cases = json_report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1);
    assert_eq!(cases[0]["status"], "witness");
    assert!(cases[0]["headline"].as_str().unwrap().contains("regression from base"), "headline: {}", cases[0]["headline"]);
    let metrics = cases[0]["summary_metrics"].as_array().unwrap();
    assert!(metrics.iter().any(|m| m[0] == "Diff" && m[1].as_str().unwrap().contains("regression")), "metrics: {metrics:?}");

    // HTML round-trip check
    let html_out = slopzero(td.path(), &["--diff", "main..HEAD", "--study", "memo", "--format", "html"]);
    assert_eq!(code(&html_out), 0, "stderr: {}", String::from_utf8_lossy(&html_out.stderr));
    let html = String::from_utf8(html_out.stdout).unwrap();
    assert!(html.contains("buildMemoLab"), "HTML must include buildMemoLab renderer");
    let embedded = extract_script(&html, r#"<script type="application/json" id="slopzero-data">"#);
    let mut parsed_html: Value = serde_json::from_str(embedded).unwrap();
    let mut expected = json_report;
    parsed_html["analysis_ms"] = serde_json::json!(0);
    parsed_html["study_ms"] = serde_json::json!(0);
    expected["analysis_ms"] = serde_json::json!(0);
    expected["study_ms"] = serde_json::json!(0);
    assert_eq!(parsed_html, expected);

    // Compact HTML round-trip check
    let compact_out = slopzero(td.path(), &["--diff", "main..HEAD", "--study", "memo", "--format", "html", "--compact"]);
    assert_eq!(code(&compact_out), 0);
    let compact = String::from_utf8(compact_out.stdout).unwrap();
    let gz = extract_script(&compact, r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#);
    let mut decoded: Value = serde_json::from_reader(GzDecoder::new(STANDARD.decode(gz).unwrap().as_slice())).unwrap();
    decoded["analysis_ms"] = serde_json::json!(0);
    decoded["study_ms"] = serde_json::json!(0);
    assert_eq!(decoded, expected);

    // `--study all` also includes `memo`
    let all_out = slopzero(td.path(), &["--study", "all", "--format", "json"]);
    assert_eq!(code(&all_out), 0);
    let all_json: Value = serde_json::from_slice(&all_out.stdout).unwrap();
    assert!(all_json["cases"].as_array().unwrap().iter().any(|c| c["study"] == "memo"), "all_json: {all_json}");
}
