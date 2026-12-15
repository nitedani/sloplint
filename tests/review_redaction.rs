//! End-to-end integration tests for `symbol-log-redaction-bypass` (Log Redaction Traversal Disagreement
//! Prover).

mod support;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;
use support::{assert_default_cli_proof_rule_roundtrip, code, commit, default_cli_proof_findings, repo, run_proof_study, slopzero, write};
use tempfile::TempDir;

const NEST_BROKEN_REDACT_UTIL: &str = r#"
export const DEFAULT_REDACT_CENSOR = '[REDACTED]';
const CIRCULAR = '[Circular]';

export type Redactor = (value: unknown) => unknown;

export function createRedactor(
  paths: string[],
  censor: string = DEFAULT_REDACT_CENSOR,
): Redactor | undefined {
  const keys = new Set<string>();
  const dottedPaths: string[][] = [];
  for (const path of paths) {
    const segments = path
      .split('.')
      .map(segment => segment.trim().toLowerCase())
      .filter(segment => segment.length > 0);
    if (segments.length === 1) {
      keys.add(segments[0]);
    } else if (segments.length > 1) {
      dottedPaths.push(segments);
    }
  }
  if (keys.size === 0 && dottedPaths.length === 0) {
    return undefined;
  }
  const contextLength = Math.max(0, ...dottedPaths.map(s => s.length - 1));
  const parentSegments = new Set(dottedPaths.flatMap(s => s.slice(0, -1)));

  return (value: unknown) => {
    const path: string[] = [];
    const ancestors: object[] = [];
    const visited = new Map<string, Map<object, unknown>>();

    const isRedacted = (key: string): boolean => {
      if (keys.has(key)) return true;
      return dottedPaths.some(segments => {
        const last = segments.length - 1;
        if (segments[last] !== key || last > path.length) return false;
        for (let i = 1; i <= last; i++) {
          if (segments[last - i] !== path[path.length - i]) return false;
        }
        return true;
      });
    };

    const visitProperty = (key: string, propertyValue: unknown) => {
      const normalizedKey = key.toLowerCase();
      if (isRedacted(normalizedKey)) return censor;
      if (typeof propertyValue !== 'object' || propertyValue === null) return propertyValue;
      path.push(parentSegments.has(normalizedKey) ? normalizedKey : '');
      const redacted = visit(propertyValue);
      path.pop();
      return redacted;
    };

    const redactObject = (object: object) => {
      const source = object as Record<string, unknown>;
      const keysToVisit = Object.keys(source);
      let changes: Map<string, unknown> | undefined;
      for (const key of keysToVisit) {
        const original = source[key];
        const redacted = visitProperty(key, original);
        if (!Object.is(redacted, original)) {
          changes ??= new Map();
          changes.set(key, redacted);
        }
      }
      if (!changes) {
        return object;
      }
      if (Object.getPrototypeOf(object) === Object.prototype) {
        const copy: Record<string, unknown> = { ...source };
        for (const [key, redacted] of changes) {
          copy[key] = redacted;
        }
        return copy;
      }
      const descriptors = Object.getOwnPropertyDescriptors(object);
      for (const [key, redacted] of changes) {
        descriptors[key] = {
          value: redacted,
          enumerable: descriptors[key].enumerable,
          writable: true,
          configurable: true,
        };
      }
      return Object.create(Object.getPrototypeOf(object), descriptors);
    };

    const visit = (current: unknown): unknown => {
      if (typeof current !== 'object' || current === null) return current;
      if (ancestors.includes(current)) return CIRCULAR;
      const context = contextLength > 0 ? JSON.stringify(path.slice(-contextLength)) : '';
      let results = visited.get(context);
      if (!results) {
        results = new Map();
        visited.set(context, results);
      }
      if (results.has(current)) return results.get(current);
      ancestors.push(current);
      const redacted = redactObject(current);
      ancestors.pop();
      results.set(current, redacted);
      return redacted;
    };

    return visit(value);
  };
}
"#;

const NEST_FIXED_REDACT_UTIL: &str = r#"
export const DEFAULT_REDACT_CENSOR = '[REDACTED]';
const CIRCULAR = '[Circular]';

export type Redactor = (value: unknown) => unknown;

export function createRedactor(
  paths: string[],
  censor: string = DEFAULT_REDACT_CENSOR,
): Redactor | undefined {
  const keys = new Set<string>();
  const dottedPaths: string[][] = [];
  for (const path of paths) {
    const segments = path
      .split('.')
      .map(segment => segment.trim().toLowerCase())
      .filter(segment => segment.length > 0);
    if (segments.length === 1) {
      keys.add(segments[0]);
    } else if (segments.length > 1) {
      dottedPaths.push(segments);
    }
  }
  if (keys.size === 0 && dottedPaths.length === 0) {
    return undefined;
  }
  const contextLength = Math.max(0, ...dottedPaths.map(s => s.length - 1));
  const parentSegments = new Set(dottedPaths.flatMap(s => s.slice(0, -1)));

  return (value: unknown) => {
    const path: string[] = [];
    const ancestors: object[] = [];
    const visited = new Map<string, Map<object, unknown>>();

    const isRedacted = (key: string): boolean => {
      if (keys.has(key)) return true;
      return dottedPaths.some(segments => {
        const last = segments.length - 1;
        if (segments[last] !== key || last > path.length) return false;
        for (let i = 1; i <= last; i++) {
          if (segments[last - i] !== path[path.length - i]) return false;
        }
        return true;
      });
    };

    const visitProperty = (key: string | symbol, propertyValue: unknown) => {
      const normalizedKey = typeof key === 'string' ? key.toLowerCase() : '';
      if (isRedacted(normalizedKey)) return censor;
      if (typeof propertyValue !== 'object' || propertyValue === null) return propertyValue;
      path.push(parentSegments.has(normalizedKey) ? normalizedKey : '');
      const redacted = visit(propertyValue);
      path.pop();
      return redacted;
    };

    const redactObject = (object: object) => {
      const source = object as Record<string | symbol, unknown>;
      const keysToVisit: (string | symbol)[] = Object.keys(source);
      for (const symbol of Object.getOwnPropertySymbols(object)) {
        if (Object.prototype.propertyIsEnumerable.call(object, symbol)) {
          keysToVisit.push(symbol);
        }
      }
      let changes: Map<string | symbol, unknown> | undefined;
      for (const key of keysToVisit) {
        const original = source[key];
        const redacted = visitProperty(key, original);
        if (!Object.is(redacted, original)) {
          changes ??= new Map();
          changes.set(key, redacted);
        }
      }
      if (!changes) {
        return object;
      }
      if (Object.getPrototypeOf(object) === Object.prototype) {
        const copy: Record<string | symbol, unknown> = { ...source };
        for (const [key, redacted] of changes) {
          copy[key] = redacted;
        }
        return copy;
      }
      const descriptors: Record<string | symbol, PropertyDescriptor> = Object.getOwnPropertyDescriptors(object);
      for (const [key, redacted] of changes) {
        descriptors[key] = {
          value: redacted,
          enumerable: descriptors[key].enumerable,
          writable: true,
          configurable: true,
        };
      }
      return Object.create(Object.getPrototypeOf(object), descriptors);
    };

    const visit = (current: unknown): unknown => {
      if (typeof current !== 'object' || current === null) return current;
      if (ancestors.includes(current)) return CIRCULAR;
      const context = contextLength > 0 ? JSON.stringify(path.slice(-contextLength)) : '';
      let results = visited.get(context);
      if (!results) {
        results = new Map();
        visited.set(context, results);
      }
      if (results.has(current)) return results.get(current);
      ancestors.push(current);
      const redacted = redactObject(current);
      ancestors.pop();
      results.set(current, redacted);
      return redacted;
    };

    return visit(value);
  };
}
"#;

const NEST_CONSOLE_LOGGER: &str = r#"
import { inspect, InspectOptions } from 'util';
import { createRedactor, Redactor } from './utils/redact.util';

export class ConsoleLogger {
  protected inspectOptions: InspectOptions = { depth: 5 };
  private readonly redactor?: Redactor;

  constructor(opts: { redact?: string[]; json?: boolean } = {}) {
    if (opts.redact) {
      this.redactor = createRedactor(opts.redact);
    }
  }

  protected redact(value: unknown): unknown {
    return this.redactor ? this.redactor(value) : value;
  }

  printMessages(messages: unknown[], asJson = false) {
    if (this.redactor) {
      messages = messages.map(message => this.redact(message));
    }
    if (asJson) {
      for (const message of messages) {
        process.stdout.write(JSON.stringify(message) + '\n');
      }
      return;
    }
    for (const message of messages) {
      const outputText = inspect(message, this.inspectOptions);
      process.stdout.write(outputText + '\n');
    }
  }
}
"#;

const FRESH_STRING_CLONE_LOGGER: &str = r#"
function stripSecrets(value: unknown, blocked: Set<string>): unknown {
  if (typeof value !== 'object' || value === null) return value;
  const out: Record<string, unknown> = {};
  for (const k of Object.keys(value as Record<string, unknown>)) {
    out[k] = blocked.has(k.toLowerCase()) ? '[REDACTED]' : stripSecrets((value as Record<string, unknown>)[k], blocked);
  }
  return out;
}

export function emitSafe(payload: unknown, blocked: Set<string>) {
  const cleaned = stripSecrets(payload, blocked);
  console.log(cleaned);
}
"#;

const JSON_ONLY_LOGGER: &str = r#"
import { createRedactor } from './utils/redact.util';

export function emitJsonLog(payload: unknown, keys: string[]) {
  const mask = createRedactor(keys);
  const safe = mask ? mask(payload) : payload;
  process.stdout.write(JSON.stringify(safe) + '\n');
}
"#;

const CUSTOM_INSPECT_HOOK_LOGGER: &str = r#"
import { inspect } from 'node:util';
import { createRedactor } from './utils/redact.util';

const customInspectSymbol = Symbol.for('nodejs.util.inspect.custom');

export class CustomEnvelope {
  constructor(public readonly payload: unknown) {}

  [customInspectSymbol]() {
    return '<custom-envelope>';
  }
}

export function logEnvelope(raw: unknown, keys: string[]) {
  const mask = createRedactor(keys);
  const cleaned = mask ? mask(raw) : raw;
  const wrapped = new CustomEnvelope(cleaned);
  return inspect(wrapped);
}
"#;

const PROXY_OPAQUE_LOGGER: &str = r#"
import { inspect } from 'node:util';
import { createRedactor } from './utils/redact.util';

export function logProxied(raw: object, keys: string[]) {
  const mask = createRedactor(keys);
  const cleaned = (mask ? mask(raw) : raw) as object;
  const wrapped = new Proxy(cleaned, {
    get(target, prop, recv) {
      return Reflect.get(target, prop, recv);
    },
  });
  return inspect(wrapped);
}
"#;

const IDENTITY_CACHE_DOTTED_REDACTOR: &str = r#"
export function maskWithWeakCache(root: unknown, paths: string[]) {
  const dotted = paths.map(p => p.split('.').map(s => s.toLowerCase()));
  const seen = new WeakMap<object, unknown>();
  const curPath: string[] = [];

  const matches = (key: string) =>
    dotted.some(segs => segs.length === 2 && segs[1] === key && curPath[curPath.length - 1] === segs[0]);

  const walk = (val: unknown): unknown => {
    if (typeof val !== 'object' || val === null) return val;
    if (seen.has(val)) return seen.get(val);
    const src = val as Record<string | symbol, unknown>;
    const copy: Record<string | symbol, unknown> = { ...src };
    seen.set(val, copy);
    for (const k of Object.keys(src)) {
      const low = k.toLowerCase();
      if (matches(low)) {
        copy[k] = '[REDACTED]';
      } else {
        curPath.push(low);
        copy[k] = walk(src[k]);
        curPath.pop();
      }
    }
    for (const sym of Object.getOwnPropertySymbols(val)) {
      if (Object.prototype.propertyIsEnumerable.call(val, sym)) {
        curPath.push('');
        copy[sym] = walk(src[sym]);
        curPath.pop();
      }
    }
    return copy;
  };

  return walk(root);
}

export function writeLog(payload: unknown, paths: string[]) {
  console.log(maskWithWeakCache(payload, paths));
}
"#;

const FIXTURE_SENTINEL: &str = "FIXTURE_ONLY_ULTRA_SECRET_987654321";

fn extract_script<'a>(html: &'a str, tag_open: &str) -> &'a str {
    html.split_once(tag_open).unwrap_or_else(|| panic!("missing {tag_open}")).1.split_once("</script>").unwrap().0
}

fn decode_gzip_base64_json(encoded: &str) -> Value {
    let gz = STANDARD.decode(encoded).expect("valid base64");
    serde_json::from_reader(GzDecoder::new(gz.as_slice())).expect("valid gzipped JSON")
}

fn metric<'a>(case: &'a Value, key: &str) -> &'a str {
    case["summary_metrics"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row[0].as_str() == Some(key))
        .unwrap_or_else(|| panic!("missing metric {key} in {case}"))[1]
        .as_str()
        .unwrap()
}

#[test]
fn nest_shape_broken_proves_48_leaks_and_240_controls_and_fixed_proves_0_leaks() {
    // 1. Broken parent (Object.keys + spread/descriptors/identity return + util.inspect)
    let broken_td = TempDir::new().unwrap();
    write(broken_td.path(), "package.json", r#"{"name":"nest-broken","private":true}"#);
    write(broken_td.path(), "src/services/utils/redact.util.ts", NEST_BROKEN_REDACT_UTIL);
    write(broken_td.path(), "src/services/console-logger.service.ts", NEST_CONSOLE_LOGGER);

    let report = run_proof_study(broken_td.path(), "redaction", None);
    assert_eq!(report["study"], "redaction");
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected 1 redaction pair, got: {report}");

    let c = &cases[0];
    assert_eq!(c["study"], "redaction");
    assert_eq!(c["status"], "witness");
    assert_eq!(metric(c, "Enumerable Symbol shapes exposed"), "48/48");
    assert_eq!(metric(c, "Ordinary string controls clean"), "48/48");
    assert_eq!(metric(c, "Non-enumerable Symbol controls clean"), "48/48");
    assert_eq!(metric(c, "JSON.stringify controls clean"), "144/144");
    assert_eq!(metric(c, "Total clean controls"), "240/240");
    assert_eq!(c["interactive"]["kind"], "redaction");
    assert_eq!(c["interactive"]["paths"].as_array().unwrap().len(), 3);
    assert!(c["headline"].as_str().unwrap().contains("enumerable symbol property"));

    assert_default_cli_proof_rule_roundtrip(broken_td.path(), "symbol-log-redaction-bypass", None);

    // 2. Fixed head (also traverses enumerable Object.getOwnPropertySymbols)
    let fixed_td = TempDir::new().unwrap();
    write(fixed_td.path(), "package.json", r#"{"name":"nest-fixed","private":true}"#);
    write(fixed_td.path(), "src/services/utils/redact.util.ts", NEST_FIXED_REDACT_UTIL);
    write(fixed_td.path(), "src/services/console-logger.service.ts", NEST_CONSOLE_LOGGER);

    let report = run_proof_study(fixed_td.path(), "redaction", None);
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected 1 redaction pair, got: {report}");
    let c = &cases[0];
    assert_eq!(c["status"], "exhaustive_within_scope");
    assert_eq!(metric(c, "Enumerable Symbol shapes exposed"), "0/48");
    assert_eq!(metric(c, "Total clean controls"), "240/240");
    let (_, fixed_findings) = default_cli_proof_findings(fixed_td.path(), "symbol-log-redaction-bypass", None);
    assert!(fixed_findings.is_empty(), "fixed head should emit 0 findings: {fixed_findings:?}");
}

#[test]
fn renamed_and_moved_bindings_preserve_exact_verdict() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"renamed-fixture","private":true}"#);
    write(
        td.path(),
        "lib/alpha/tree_walker.ts",
        r#"
export function buildFilter(targets: string[], replacement: string) {
  const denied = new Set(targets.map(t => t.toLowerCase()));
  const check = (k: string) => denied.has(k.toLowerCase());
  const step = (node: unknown): unknown => {
    if (typeof node !== 'object' || node === null) return node;
    const rec = node as Record<string, unknown>;
    let dirty = false;
    const next: Record<string, unknown> = { ...rec };
    for (const k of Object.keys(rec)) {
      if (check(k)) {
        next[k] = replacement;
        dirty = true;
      } else {
        const sub = step(rec[k]);
        if (sub !== rec[k]) {
          next[k] = sub;
          dirty = true;
        }
      }
    }
    if (!dirty) return node;
    return next;
  };
  return step;
}
"#,
    );
    write(
        td.path(),
        "lib/beta/output_channel.ts",
        r#"
import { inspect as renderObj } from 'node:util';
import { buildFilter as makeMask } from '../alpha/tree_walker';

export function emitEntry(entry: unknown) {
  const run = makeMask(['token'], '***');
  return renderObj(run(entry));
}
"#,
    );

    let report = run_proof_study(td.path(), "redaction", None);
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected 1 renamed pair, got: {report}");
    assert_eq!(cases[0]["status"], "witness");
    assert_eq!(metric(&cases[0], "Enumerable Symbol shapes exposed"), "48/48");
    assert_eq!(metric(&cases[0], "Total clean controls"), "240/240");
    let (_, findings) = default_cli_proof_findings(td.path(), "symbol-log-redaction-bypass", None);
    assert_eq!(findings.len(), 1, "expected 1 renamed finding: {findings:?}");
}

#[test]
fn clean_negative_controls_fresh_clone_and_json_only_sink_report_zero_leaks() {
    // 1. Fresh string-only clone drops all Symbol keys -> 0/48 leaks
    let fresh_td = TempDir::new().unwrap();
    write(fresh_td.path(), "package.json", r#"{"name":"fresh-clone","private":true}"#);
    write(fresh_td.path(), "src/logger.ts", FRESH_STRING_CLONE_LOGGER);

    let report = run_proof_study(fresh_td.path(), "redaction", None);
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "got: {report}");
    assert_eq!(cases[0]["status"], "exhaustive_within_scope");
    assert_eq!(metric(&cases[0], "Enumerable Symbol shapes exposed"), "0/48");
    let (_, findings) = default_cli_proof_findings(fresh_td.path(), "symbol-log-redaction-bypass", None);
    assert!(findings.is_empty());

    // 2. JSON.stringify-only logger paired with string-only redactor -> 0/48 leaks
    let json_td = TempDir::new().unwrap();
    write(json_td.path(), "package.json", r#"{"name":"json-only","private":true}"#);
    write(json_td.path(), "src/utils/redact.util.ts", NEST_BROKEN_REDACT_UTIL);
    write(json_td.path(), "src/json-logger.ts", JSON_ONLY_LOGGER);

    let report = run_proof_study(json_td.path(), "redaction", None);
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "got: {report}");
    assert_eq!(cases[0]["status"], "exhaustive_within_scope");
    assert_eq!(metric(&cases[0], "Enumerable Symbol shapes exposed"), "0/48");
    assert_eq!(metric(&cases[0], "Total clean controls"), "240/240");
    let (_, findings) = default_cli_proof_findings(json_td.path(), "symbol-log-redaction-bypass", None);
    assert!(findings.is_empty());
}

#[test]
fn opaque_custom_inspect_hook_and_proxy_yield_unknown() {
    // 1. Custom Symbol.for('nodejs.util.inspect.custom') hook -> Unknown
    let hook_td = TempDir::new().unwrap();
    write(hook_td.path(), "package.json", r#"{"name":"custom-inspect","private":true}"#);
    write(hook_td.path(), "src/utils/redact.util.ts", NEST_BROKEN_REDACT_UTIL);
    write(hook_td.path(), "src/custom-logger.ts", CUSTOM_INSPECT_HOOK_LOGGER);

    let report = run_proof_study(hook_td.path(), "redaction", None);
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "got: {report}");
    assert_eq!(cases[0]["status"], "unknown");
    assert!(cases[0]["unknown_reason"].as_str().unwrap().contains("inspect.custom"));
    let (_, findings) = default_cli_proof_findings(hook_td.path(), "symbol-log-redaction-bypass", None);
    assert!(findings.is_empty());

    // 2. Proxy wrapper -> Unknown
    let proxy_td = TempDir::new().unwrap();
    write(proxy_td.path(), "package.json", r#"{"name":"proxy-logger","private":true}"#);
    write(proxy_td.path(), "src/utils/redact.util.ts", NEST_BROKEN_REDACT_UTIL);
    write(proxy_td.path(), "src/proxy-logger.ts", PROXY_OPAQUE_LOGGER);

    let report = run_proof_study(proxy_td.path(), "redaction", None);
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "got: {report}");
    assert_eq!(cases[0]["status"], "unknown");
    assert!(cases[0]["unknown_reason"].as_str().unwrap().contains("Proxy"));
    let (_, findings) = default_cli_proof_findings(proxy_td.path(), "symbol-log-redaction-bypass", None);
    assert!(findings.is_empty());
}

#[test]
fn identity_only_weakmap_cache_on_dotted_paths_yields_shared_alias_witness() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"weakmap-cache","private":true}"#);
    write(td.path(), "src/mask.ts", IDENTITY_CACHE_DOTTED_REDACTOR);

    let report = run_proof_study(td.path(), "redaction", None);
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "got: {report}");
    assert_eq!(cases[0]["status"], "witness");
    assert!(cases[0]["headline"].as_str().unwrap().contains("cached by identity"));
    let (_, findings) = default_cli_proof_findings(td.path(), "symbol-log-redaction-bypass", None);
    assert_eq!(findings.len(), 1, "expected 1 shared-alias finding: {findings:?}");
}

#[test]
fn rendered_text_json_html_and_compact_html_never_leak_fixture_secret_sentinel() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"sentinel-check","private":true}"#);
    write(td.path(), "src/utils/redact.util.ts", NEST_BROKEN_REDACT_UTIL);
    let caller = format!(
        r#"
import {{ inspect }} from 'node:util';
import {{ createRedactor }} from './utils/redact.util';

export function logWithLiteralSecret() {{
  const mask = createRedactor(['password']);
  if (!mask) return '';
  return inspect(mask({{ password: '{FIXTURE_SENTINEL}' }}));
}}
"#
    );
    write(td.path(), "src/caller.ts", &caller);

    let text_out = slopzero(td.path(), &["--fail-on", "none", "--format", "text"]);
    assert_eq!(code(&text_out), 0);
    let text = String::from_utf8(text_out.stdout).unwrap();
    assert!(!text.contains(FIXTURE_SENTINEL), "sentinel leaked into text report: {text}");
    assert!(text.contains("symbol-log-redaction-bypass"), "missing rule in text report: {text}");
    assert!(text.contains("MARK_A_0001") && text.contains("MARK_B_0002"), "expected synthetic markers in text report: {text}");

    let json_out = slopzero(td.path(), &["--fail-on", "none", "--format", "json"]);
    assert_eq!(code(&json_out), 0);
    let json_str = String::from_utf8(json_out.stdout).unwrap();
    assert!(!json_str.contains(FIXTURE_SENTINEL), "sentinel leaked into JSON report");
    let json_val: Value = serde_json::from_str(&json_str).unwrap();
    assert!(json_val["findings"].as_array().unwrap().iter().any(|f| f["rule"] == "symbol-log-redaction-bypass"));

    let html_out = slopzero(td.path(), &["--fail-on", "none", "--format", "html"]);
    assert_eq!(code(&html_out), 0);
    let html = String::from_utf8(html_out.stdout).unwrap();
    assert!(!html.contains(FIXTURE_SENTINEL), "sentinel leaked into HTML report");
    let embedded = extract_script(&html, r#"<script type="application/json" id="slopzero-data">"#);
    let parsed_html: Value = serde_json::from_str(embedded).unwrap();
    assert!(parsed_html["findings"].as_array().unwrap().iter().any(|f| f["rule"] == "symbol-log-redaction-bypass"));

    let compact_out = slopzero(td.path(), &["--fail-on", "none", "--format", "html", "--compact"]);
    assert_eq!(code(&compact_out), 0);
    let compact = String::from_utf8(compact_out.stdout).unwrap();
    assert!(!compact.contains(FIXTURE_SENTINEL), "sentinel leaked into compact HTML");
    let gz = extract_script(&compact, r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#);
    let decoded = decode_gzip_base64_json(gz);
    assert!(!decoded.to_string().contains(FIXTURE_SENTINEL), "sentinel leaked into decoded compact payload");
    assert!(decoded["findings"].as_array().unwrap().iter().any(|f| f["rule"] == "symbol-log-redaction-bypass"));
}

#[test]
fn diff_mode_contrasts_broken_vs_fixed_revisions() {
    // Base = fixed (0/48), Head = broken (48/48) -> regression
    let td = repo(&[
        ("package.json", r#"{"name":"diff-redaction","private":true}"#),
        ("src/services/utils/redact.util.ts", NEST_FIXED_REDACT_UTIL),
        ("src/services/console-logger.service.ts", NEST_CONSOLE_LOGGER),
    ]);
    write(td.path(), "src/services/utils/redact.util.ts", NEST_BROKEN_REDACT_UTIL);
    commit(td.path(), "drop symbol traversal");

    let report = run_proof_study(td.path(), "redaction", Some("HEAD~1..HEAD"));
    assert!(report["base"].is_string());
    assert!(report["head"].is_string());
    let c = &report["cases"][0];
    assert_eq!(c["status"], "witness");
    assert!(c["headline"].as_str().unwrap().starts_with("Regression:"));
    assert!(metric(c, "Diff contrast").contains("0/48 to 48/48"));
    let (_, reg_findings) = default_cli_proof_findings(td.path(), "symbol-log-redaction-bypass", Some("HEAD~1..HEAD"));
    assert_eq!(reg_findings.len(), 1, "regression diff should emit 1 finding: {reg_findings:?}");

    // Reverse: Base = broken (48/48), Head = fixed (0/48) -> resolved
    write(td.path(), "src/services/utils/redact.util.ts", NEST_FIXED_REDACT_UTIL);
    commit(td.path(), "restore symbol traversal");

    let report2 = run_proof_study(td.path(), "redaction", Some("HEAD~1..HEAD"));
    let c2 = &report2["cases"][0];
    assert_eq!(c2["status"], "exhaustive_within_scope");
    assert!(metric(c2, "Diff contrast").contains("48/48 to 0/48"));
    let (_, fixed_findings) = default_cli_proof_findings(td.path(), "symbol-log-redaction-bypass", Some("HEAD~1..HEAD"));
    assert!(fixed_findings.is_empty(), "resolved diff should emit 0 findings: {fixed_findings:?}");
}
