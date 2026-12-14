//! End-to-end integration tests for `--study schema` (Schema Composition Acceptance-Boundary
//! Prover).

mod support;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;
use std::io::Read;
use support::{code, commit, repo, slopzero, write};
use tempfile::TempDir;

// ---------------------------------------------------------------------------
// Zod-shape 3-file fixtures (broken parent vs fixed head)
// ---------------------------------------------------------------------------

const ZOD_SCHEMAS_TS: &str = r#"
export interface Issue {
  code: string;
  keys?: string[];
}

export interface ParseResult {
  value: unknown;
  issues: Issue[];
}

export interface Schema {
  type: 'object' | 'number' | 'intersection';
  strict?: boolean;
  shape?: Record<string, Schema>;
  left?: Schema;
  right?: Schema;
  independent?: boolean;
  run: (input: unknown) => ParseResult;
}

export function number(): Schema {
  return {
    type: 'number',
    run(input: unknown): ParseResult {
      if (typeof input !== 'number') {
        return { value: input, issues: [{ code: 'invalid_type' }] };
      }
      return { value: input, issues: [] };
    },
  };
}

export function object(shape: Record<string, Schema>): Schema {
  return {
    type: 'object',
    strict: false,
    shape,
    run(input: unknown): ParseResult {
      if (typeof input !== 'object' || input === null || Array.isArray(input)) {
        return { value: input, issues: [{ code: 'invalid_type' }] };
      }
      const rec = input as Record<string, unknown>;
      const issues: Issue[] = [];
      for (const key of Object.keys(shape)) {
        if (key in rec) {
          issues.push(...shape[key].run(rec[key]).issues);
        }
      }
      return { value: rec, issues };
    },
  };
}

export function strictObject(shape: Record<string, Schema>): Schema {
  return {
    type: 'object',
    strict: true,
    shape,
    run(input: unknown): ParseResult {
      if (typeof input !== 'object' || input === null || Array.isArray(input)) {
        return { value: input, issues: [{ code: 'invalid_type' }] };
      }
      const rec = input as Record<string, unknown>;
      const issues: Issue[] = [];
      const extra: string[] = [];
      for (const key of Object.keys(rec)) {
        if (!(key in shape)) {
          extra.push(key);
        } else {
          issues.push(...shape[key].run(rec[key]).issues);
        }
      }
      if (extra.length > 0) {
        issues.push({ code: 'unrecognized_keys', keys: extra });
      }
      return { value: rec, issues };
    },
  };
}

export function intersection(
  left: Schema,
  right: Schema,
  opts?: { independent?: boolean },
): Schema {
  const independent = opts?.independent === true;
  return {
    type: 'intersection',
    left,
    right,
    independent,
    run(input: unknown): ParseResult {
      const l = left.run(input);
      const r = right.run(input);
      if (independent) {
        return { value: input, issues: [...l.issues, ...r.issues] };
      }
      const rightUnrec = new Set(
        r.issues.filter(i => i.code === 'unrecognized_keys').flatMap(i => i.keys ?? []),
      );
      const leftUnrec = new Set(
        l.issues.filter(i => i.code === 'unrecognized_keys').flatMap(i => i.keys ?? []),
      );
      const merged: Issue[] = [];
      for (const issue of l.issues) {
        if (issue.code === 'unrecognized_keys') {
          const shared = (issue.keys ?? []).filter(k => rightUnrec.has(k));
          if (shared.length > 0) merged.push({ code: 'unrecognized_keys', keys: shared });
        } else {
          merged.push(issue);
        }
      }
      for (const issue of r.issues) {
        if (issue.code === 'unrecognized_keys') {
          const shared = (issue.keys ?? []).filter(k => leftUnrec.has(k));
          if (shared.length > 0) merged.push({ code: 'unrecognized_keys', keys: shared });
        } else {
          merged.push(issue);
        }
      }
      return { value: input, issues: merged };
    },
  };
}
"#;

const ZOD_BROKEN_IMPORTER_TS: &str = r#"
import { intersection, number, object, strictObject, type Schema } from './schemas';

export interface JsonSchema {
  $schema?: string;
  type?: string;
  properties?: Record<string, JsonSchema>;
  additionalProperties?: boolean;
  allOf?: JsonSchema[];
}

function convertObject(schema: JsonSchema): Schema {
  const shape: Record<string, Schema> = {};
  for (const [key, prop] of Object.entries(schema.properties ?? {})) {
    shape[key] = fromJsonSchema(prop);
  }
  return schema.additionalProperties === false ? strictObject(shape) : object(shape);
}

export function fromJsonSchema(schema: JsonSchema): Schema {
  const dialect = 'https://json-schema.org/draft/2020-12/schema';
  if (Array.isArray(schema.allOf) && schema.allOf.length > 0) {
    return schema.allOf.map(sub => fromJsonSchema(sub)).reduce((acc, next) => intersection(acc, next));
  }
  if (schema.type === 'object' || schema.properties) {
    return convertObject(schema);
  }
  return dialect ? number() : number();
}
"#;

const ZOD_FIXED_IMPORTER_TS: &str = r#"
import { intersection, number, object, strictObject, type Schema } from './schemas';

export interface JsonSchema {
  $schema?: string;
  type?: string;
  properties?: Record<string, JsonSchema>;
  additionalProperties?: boolean;
  allOf?: JsonSchema[];
}

function convertObject(schema: JsonSchema): Schema {
  const shape: Record<string, Schema> = {};
  for (const [key, prop] of Object.entries(schema.properties ?? {})) {
    shape[key] = fromJsonSchema(prop);
  }
  return schema.additionalProperties === false ? strictObject(shape) : object(shape);
}

export function fromJsonSchema(schema: JsonSchema): Schema {
  const dialect = 'https://json-schema.org/draft/2020-12/schema';
  if (Array.isArray(schema.allOf) && schema.allOf.length > 0) {
    return schema.allOf
      .map(sub => fromJsonSchema(sub))
      .reduce((acc, next) => intersection(acc, next, { independent: true }));
  }
  if (schema.type === 'object' || schema.properties) {
    return convertObject(schema);
  }
  return dialect ? number() : number();
}
"#;

const ZOD_EXPORTER_TS: &str = r#"
import type { Schema } from './schemas';

export function toJsonSchema(schema: Schema): Record<string, unknown> {
  switch (schema.type) {
    case 'number':
      return { type: 'number' };
    case 'object': {
      const properties: Record<string, unknown> = {};
      for (const [k, v] of Object.entries(schema.shape ?? {})) {
        properties[k] = toJsonSchema(v);
      }
      return schema.strict
        ? { type: 'object', properties, additionalProperties: false }
        : { type: 'object', properties };
    }
    case 'intersection': {
      const left = toJsonSchema(schema.left!);
      const right = toJsonSchema(schema.right!);
      if (schema.independent) {
        return { allOf: [left, right] };
      }
      delete left.additionalProperties;
      delete right.additionalProperties;
      return { allOf: [left, right] };
    }
  }
}
"#;

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

fn metric<'a>(case: &'a Value, name: &str) -> &'a str {
    case["summary_metrics"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row[0].as_str() == Some(name))
        .and_then(|row| row[1].as_str())
        .unwrap_or_else(|| panic!("missing metric {name:?} in {case}"))
}

fn extract_script<'a>(html: &'a str, marker: &str) -> &'a str {
    let start = html.find(marker).expect("script marker") + marker.len();
    let rest = &html[start..];
    let end = rest.find("</script>").expect("closing script");
    rest[..end].trim()
}

fn decode_gzip_base64_json(encoded: &str) -> Value {
    let compressed = STANDARD.decode(encoded).expect("valid base64");
    let mut decoder = GzDecoder::new(&compressed[..]);
    let mut raw = String::new();
    decoder.read_to_string(&mut raw).expect("valid gzip");
    serde_json::from_str(&raw).expect("valid json")
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[test]
fn zod_shape_broken_parent_proves_592_false_accepts_and_fixed_head_proves_zero() {
    // 1. Broken parent: importer uses ordinary intersection -> 592/592 across all 3 stages.
    let broken_td = TempDir::new().unwrap();
    write(broken_td.path(), "package.json", r#"{"name":"zod-broken","private":true}"#);
    write(broken_td.path(), "src/schemas.ts", ZOD_SCHEMAS_TS);
    write(broken_td.path(), "src/from-json-schema.ts", ZOD_BROKEN_IMPORTER_TS);
    write(broken_td.path(), "src/to-json-schema.ts", ZOD_EXPORTER_TS);

    let out = slopzero(broken_td.path(), &["--study", "schema", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected 1 schema case, got: {report}");

    let c = &cases[0];
    assert_eq!(c["study"], "schema");
    assert_eq!(c["status"], "witness");
    assert!(c["headline"].as_str().unwrap().contains("This object fails the first schema but passes the validator built from both"));
    assert_eq!(metric(c, "Imported composite false accepts"), "592/592");
    assert_eq!(metric(c, "Exported schema false accepts"), "592/592");
    assert_eq!(metric(c, "Re-imported schema false accepts"), "592/592");
    assert_eq!(metric(c, "Valid inputs agreed"), "432/432");
    assert_eq!(metric(c, "Wrong-kind controls rejected"), "384/384");
    assert_eq!(metric(c, "Control pairs clean"), "576/576");
    assert!(c["input"].as_str().unwrap().contains("{ b: 1 }"));
    assert!(c["input"].as_str().unwrap().contains("closed {a}"));
    assert_eq!(c["interactive"]["kind"], "schema");

    // Also included in `--study all`.
    let all_out = slopzero(broken_td.path(), &["--study", "all", "--format", "json"]);
    assert_eq!(code(&all_out), 0);
    let all_report: Value = serde_json::from_slice(&all_out.stdout).unwrap();
    assert!(all_report["cases"].as_array().unwrap().iter().any(|x| x["study"] == "schema" && x["status"] == "witness"));

    // 2. Fixed head: importer marks allOf intersections independent -> 0/592 across all 3 stages.
    let fixed_td = TempDir::new().unwrap();
    write(fixed_td.path(), "package.json", r#"{"name":"zod-fixed","private":true}"#);
    write(fixed_td.path(), "src/schemas.ts", ZOD_SCHEMAS_TS);
    write(fixed_td.path(), "src/from-json-schema.ts", ZOD_FIXED_IMPORTER_TS);
    write(fixed_td.path(), "src/to-json-schema.ts", ZOD_EXPORTER_TS);

    let out = slopzero(fixed_td.path(), &["--study", "schema", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected 1 schema case, got: {report}");
    let c = &cases[0];
    assert_eq!(c["status"], "exhaustive_within_scope");
    assert_eq!(metric(c, "Imported composite false accepts"), "0/592");
    assert_eq!(metric(c, "Exported schema false accepts"), "0/592");
    assert_eq!(metric(c, "Re-imported schema false accepts"), "0/592");
    assert_eq!(metric(c, "Valid inputs agreed"), "432/432");
    assert_eq!(metric(c, "Wrong-kind controls rejected"), "384/384");
}

#[test]
fn renamed_and_moved_bindings_preserve_exact_verdict() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"renamed-schema","private":true}"#);
    write(
        td.path(),
        "lib/runtime/combinators.ts",
        r#"
export interface Rule {
  tag: 'obj' | 'num' | 'combine';
  closed?: boolean;
  fields?: Record<string, Rule>;
  first?: Rule;
  second?: Rule;
  preserveMemberRejections?: boolean;
  check: (x: unknown) => { errors: Array<{ kind: string; keys?: string[] }> };
}

export function openRec(fields: Record<string, Rule>): Rule {
  return { tag: 'obj', closed: false, fields, check: () => ({ errors: [] }) };
}

export function closedRec(fields: Record<string, Rule>): Rule {
  return { tag: 'obj', closed: true, fields, check: () => ({ errors: [] }) };
}

export function numRule(): Rule {
  return { tag: 'num', check: () => ({ errors: [] }) };
}

export function combineAll(first: Rule, second: Rule, cfg?: { preserveMemberRejections?: boolean }): Rule {
  return {
    tag: 'combine',
    first,
    second,
    preserveMemberRejections: cfg?.preserveMemberRejections === true,
    check(x: unknown) {
      const a = first.check(x);
      const b = second.check(x);
      if (cfg?.preserveMemberRejections) {
        return { errors: [...a.errors, ...b.errors] };
      }
      const bKeys = new Set(b.errors.filter(e => e.kind === 'extra_keys').flatMap(e => e.keys ?? []));
      const kept = a.errors.map(e =>
        e.kind === 'extra_keys' ? { kind: 'extra_keys', keys: (e.keys ?? []).filter(k => bKeys.has(k)) } : e,
      );
      return { errors: kept };
    },
  };
}
"#,
    );
    write(
        td.path(),
        "lib/compiler/parse_spec.ts",
        r#"
import { combineAll as joinRules, openRec, closedRec, numRule, type Rule } from '../runtime/combinators';

export function compileSpec(doc: { allOf?: unknown[]; properties?: Record<string, unknown>; additionalProperties?: boolean }): Rule {
  if (Array.isArray(doc.allOf) && doc.allOf.length > 0) {
    let acc = compileSpec(doc.allOf[0] as never);
    for (let i = 1; i < doc.allOf.length; i++) {
      acc = joinRules(acc, compileSpec(doc.allOf[i] as never));
    }
    return acc;
  }
  if (doc.properties) {
    const fields: Record<string, Rule> = {};
    for (const [k, v] of Object.entries(doc.properties)) {
      fields[k] = compileSpec(v as never);
    }
    return doc.additionalProperties === false ? closedRec(fields) : openRec(fields);
  }
  return numRule();
}
"#,
    );
    write(
        td.path(),
        "lib/compiler/emit_spec.ts",
        r#"
import type { Rule } from '../runtime/combinators';

export function emitSpec(node: Rule): Record<string, unknown> {
  if (node.tag === 'combine') {
    const l = emitSpec(node.first!);
    const r = emitSpec(node.second!);
    if (node.preserveMemberRejections) {
      return { allOf: [l, r] };
    }
    return {
      type: 'object',
      properties: Object.assign({}, l.properties as Record<string, unknown>, r.properties as Record<string, unknown>),
    };
  }
  return { type: 'object', properties: {} };
}
"#,
    );

    let out = slopzero(td.path(), &["--study", "schema", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected 1 renamed case, got: {report}");
    assert_eq!(cases[0]["status"], "witness");
    assert_eq!(metric(&cases[0], "Imported composite false accepts"), "592/592");
    assert_eq!(metric(&cases[0], "Exported schema false accepts"), "592/592");
    assert_eq!(metric(&cases[0], "Re-imported schema false accepts"), "592/592");
}

#[test]
fn negative_controls_ordinary_intersection_open_only_and_closed_only_emit_no_witness() {
    // 1. Ordinary intersection with NO declarative `allOf` importer -> 0 cases!
    let ord_td = TempDir::new().unwrap();
    write(ord_td.path(), "package.json", r#"{"name":"ordinary-intersection","private":true}"#);
    write(ord_td.path(), "src/schemas.ts", ZOD_SCHEMAS_TS);

    let out = slopzero(ord_td.path(), &["--study", "schema", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert!(report["cases"].as_array().unwrap().is_empty(), "ordinary intersection must not emit cases: {report}");

    // 2. Open-only importer (open/open control: never enforces additionalProperties: false) -> clean!
    let open_td = TempDir::new().unwrap();
    write(open_td.path(), "package.json", r#"{"name":"open-only","private":true}"#);
    write(open_td.path(), "src/schemas.ts", ZOD_SCHEMAS_TS);
    write(
        open_td.path(),
        "src/open-importer.ts",
        r#"
import { intersection, number, object, type Schema } from './schemas';

export function importOpenOnly(schema: { allOf?: unknown[]; properties?: Record<string, unknown> }): Schema {
  if (Array.isArray(schema.allOf) && schema.allOf.length > 0) {
    return schema.allOf.map(s => importOpenOnly(s as never)).reduce((a, b) => intersection(a, b));
  }
  if (schema.properties) {
    const shape: Record<string, Schema> = {};
    for (const [k, v] of Object.entries(schema.properties)) shape[k] = importOpenOnly(v as never);
    return object(shape);
  }
  return number();
}
"#,
    );

    let out = slopzero(open_td.path(), &["--study", "schema", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "got: {report}");
    assert_eq!(cases[0]["status"], "exhaustive_within_scope");

    // 3. Closed-only importer (closed/closed control: always builds strictObject) -> clean!
    let closed_td = TempDir::new().unwrap();
    write(closed_td.path(), "package.json", r#"{"name":"closed-only","private":true}"#);
    write(closed_td.path(), "src/schemas.ts", ZOD_SCHEMAS_TS);
    write(
        closed_td.path(),
        "src/closed-importer.ts",
        r#"
import { intersection, number, strictObject, type Schema } from './schemas';

export function importClosedOnly(schema: { allOf?: unknown[]; properties?: Record<string, unknown> }): Schema {
  if (Array.isArray(schema.allOf) && schema.allOf.length > 0) {
    return schema.allOf.map(s => importClosedOnly(s as never)).reduce((a, b) => intersection(a, b));
  }
  if (schema.properties) {
    const shape: Record<string, Schema> = {};
    for (const [k, v] of Object.entries(schema.properties)) shape[k] = importClosedOnly(v as never);
    return strictObject(shape);
  }
  return number();
}
"#,
    );

    let out = slopzero(closed_td.path(), &["--study", "schema", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "got: {report}");
    assert_eq!(cases[0]["status"], "exhaustive_within_scope");
}

#[test]
fn lossy_exporter_paired_with_clean_importer_proves_export_witness() {
    // 1. Clean independent validator + flattened-open exporter -> 0/592 composite, 592/592 exported!
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"lossy-exporter","private":true}"#);
    write(
        td.path(),
        "src/schemas.ts",
        r#"
export interface Schema {
  type: 'object' | 'number' | 'intersection';
  strict?: boolean;
  shape?: Record<string, Schema>;
  left?: Schema;
  right?: Schema;
  run: (x: unknown) => { value: unknown; issues: Array<{ code: string }> };
}
export function number(): Schema { return { type: 'number', run: x => ({ value: x, issues: [] }) }; }
export function object(shape: Record<string, Schema>): Schema { return { type: 'object', strict: false, shape, run: x => ({ value: x, issues: [] }) }; }
export function strictObject(shape: Record<string, Schema>): Schema { return { type: 'object', strict: true, shape, run: x => ({ value: x, issues: [] }) }; }
export function intersection(left: Schema, right: Schema): Schema {
  return {
    type: 'intersection',
    left,
    right,
    run(x: unknown) {
      const l = left.run(x);
      const r = right.run(x);
      return { value: x, issues: [...l.issues, ...r.issues] };
    },
  };
}
"#,
    );
    write(td.path(), "src/from-json-schema.ts", ZOD_BROKEN_IMPORTER_TS);
    write(
        td.path(),
        "src/to-json-schema.ts",
        r#"
import type { Schema } from './schemas';

export function toJsonSchema(schema: Schema): Record<string, unknown> {
  if (schema.type === 'intersection') {
    const left = toJsonSchema(schema.left!);
    const right = toJsonSchema(schema.right!);
    return {
      type: 'object',
      properties: { ...(left.properties as Record<string, unknown>), ...(right.properties as Record<string, unknown>) },
    };
  }
  return { type: 'object', properties: {}, ...(schema.strict ? { additionalProperties: false } : {}) };
}
"#,
    );

    let out = slopzero(td.path(), &["--study", "schema", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let c = &report["cases"][0];
    assert_eq!(c["status"], "witness");
    assert_eq!(metric(c, "Imported composite false accepts"), "0/592");
    assert_eq!(metric(c, "Exported schema false accepts"), "592/592");
    assert_eq!(metric(c, "Re-imported schema false accepts"), "592/592");

    // 2. Clean validator + flattened-closed merged-properties exporter -> 0/592 composite, 254/592 exported!
    write(
        td.path(),
        "src/to-json-schema.ts",
        r#"
import type { Schema } from './schemas';

export function toJsonSchema(schema: Schema): Record<string, unknown> {
  if (schema.type === 'intersection') {
    const left = toJsonSchema(schema.left!);
    const right = toJsonSchema(schema.right!);
    return {
      type: 'object',
      properties: { ...(left.properties as Record<string, unknown>), ...(right.properties as Record<string, unknown>) },
      additionalProperties: left.additionalProperties === false || right.additionalProperties === false ? false : true,
    };
  }
  return { type: 'object', properties: {}, ...(schema.strict ? { additionalProperties: false } : {}) };
}
"#,
    );

    let out2 = slopzero(td.path(), &["--study", "schema", "--format", "json"]);
    assert_eq!(code(&out2), 0, "stderr: {}", String::from_utf8_lossy(&out2.stderr));
    let report2: Value = serde_json::from_slice(&out2.stdout).unwrap();
    let c2 = &report2["cases"][0];
    assert_eq!(c2["status"], "witness");
    assert_eq!(metric(c2, "Imported composite false accepts"), "0/592");
    assert_eq!(metric(c2, "Exported schema false accepts"), "254/592");
    assert_eq!(metric(c2, "Re-imported schema false accepts"), "254/592");
}

#[test]
fn opaque_refinement_dynamic_codegen_and_unresolved_combinator_yield_unknown() {
    // 1. Dynamic Function codegen -> Unknown
    let dyn_td = TempDir::new().unwrap();
    write(dyn_td.path(), "package.json", r#"{"name":"dyn-schema","private":true}"#);
    write(
        dyn_td.path(),
        "src/compile.ts",
        r#"
export function fromSchema(schema: { allOf?: unknown[]; additionalProperties?: boolean; properties?: Record<string, unknown> }) {
  if (Array.isArray(schema.allOf)) {
    const fn = new Function('x', 'return true;');
    return fn;
  }
  return schema.additionalProperties === false ? {} : {};
}
"#,
    );
    let out = slopzero(dyn_td.path(), &["--study", "schema", "--format", "json"]);
    assert_eq!(code(&out), 0);
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["cases"][0]["status"], "unknown");
    assert!(report["cases"][0]["unknown_reason"].as_str().unwrap().contains("Function"));

    // 2. Opaque superRefine on allOf -> Unknown
    let ref_td = TempDir::new().unwrap();
    write(ref_td.path(), "package.json", r#"{"name":"refine-schema","private":true}"#);
    write(ref_td.path(), "src/schemas.ts", ZOD_SCHEMAS_TS);
    write(
        ref_td.path(),
        "src/from-json-schema.ts",
        r#"
import { intersection, number, object, strictObject } from './schemas';

export function fromJsonSchema(schema: { allOf?: unknown[]; properties?: Record<string, unknown>; additionalProperties?: boolean }): unknown {
  if (Array.isArray(schema.allOf)) {
    return (schema.allOf.map(s => fromJsonSchema(s as never)).reduce((a, b) => intersection(a as never, b as never)) as { superRefine: (f: () => void) => unknown }).superRefine(() => {});
  }
  return schema.additionalProperties === false ? strictObject({}) : object({});
}
"#,
    );
    let out2 = slopzero(ref_td.path(), &["--study", "schema", "--format", "json"]);
    assert_eq!(code(&out2), 0);
    let report2: Value = serde_json::from_slice(&out2.stdout).unwrap();
    assert_eq!(report2["cases"][0]["status"], "unknown");
    assert!(report2["cases"][0]["unknown_reason"].as_str().unwrap().contains("refinement"));

    // 3. Unresolved external combinator -> Unknown
    let ext_td = TempDir::new().unwrap();
    write(ext_td.path(), "package.json", r#"{"name":"ext-schema","private":true}"#);
    write(
        ext_td.path(),
        "src/from-json-schema.ts",
        r#"
import { intersection, object, strictObject } from 'external-unknown-schema-pkg';

export function fromJsonSchema(schema: { allOf?: unknown[]; properties?: Record<string, unknown>; additionalProperties?: boolean }): unknown {
  if (Array.isArray(schema.allOf)) {
    return schema.allOf.map(s => fromJsonSchema(s as never)).reduce((a, b) => intersection(a, b));
  }
  return schema.additionalProperties === false ? strictObject({}) : object({});
}
"#,
    );
    let out3 = slopzero(ext_td.path(), &["--study", "schema", "--format", "json"]);
    assert_eq!(code(&out3), 0);
    let report3: Value = serde_json::from_slice(&out3.stdout).unwrap();
    assert_eq!(report3["cases"][0]["status"], "unknown");
    assert!(report3["cases"][0]["unknown_reason"].as_str().unwrap().contains("could not be resolved"));
}

#[test]
fn diff_mode_contrasts_broken_vs_fixed_revisions() {
    // Base = fixed (0/592), Head = broken (592/592) -> regression
    let td = repo(&[
        ("package.json", r#"{"name":"diff-schema","private":true}"#),
        ("src/schemas.ts", ZOD_SCHEMAS_TS),
        ("src/from-json-schema.ts", ZOD_FIXED_IMPORTER_TS),
        ("src/to-json-schema.ts", ZOD_EXPORTER_TS),
    ]);
    write(td.path(), "src/from-json-schema.ts", ZOD_BROKEN_IMPORTER_TS);
    commit(td.path(), "drop independent flag on allOf intersection");

    let out = slopzero(td.path(), &["--diff", "HEAD~1..HEAD", "--study", "schema", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert!(report["base"].is_string());
    assert!(report["head"].is_string());
    let c = &report["cases"][0];
    assert_eq!(c["status"], "witness");
    assert!(c["headline"].as_str().unwrap().starts_with("Regression:"));
    assert!(metric(c, "Diff contrast").contains("0/592 to 592/592"));

    // Reverse: Base = broken (592/592), Head = fixed (0/592) -> resolved
    write(td.path(), "src/from-json-schema.ts", ZOD_FIXED_IMPORTER_TS);
    commit(td.path(), "restore independent flag on allOf intersection");

    let out2 = slopzero(td.path(), &["--diff", "HEAD~1..HEAD", "--study", "schema", "--format", "json"]);
    assert_eq!(code(&out2), 0, "stderr: {}", String::from_utf8_lossy(&out2.stderr));
    let report2: Value = serde_json::from_slice(&out2.stdout).unwrap();
    let c2 = &report2["cases"][0];
    assert_eq!(c2["status"], "exhaustive_within_scope");
    assert!(metric(c2, "Diff contrast").contains("592/592 to 0/592"));
}

#[test]
fn text_json_html_and_compact_html_round_trip_render_schema_lab() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"schema-render","private":true}"#);
    write(td.path(), "src/schemas.ts", ZOD_SCHEMAS_TS);
    write(td.path(), "src/from-json-schema.ts", ZOD_BROKEN_IMPORTER_TS);
    write(td.path(), "src/to-json-schema.ts", ZOD_EXPORTER_TS);

    let text_out = slopzero(td.path(), &["--study", "schema", "--format", "text"]);
    assert_eq!(code(&text_out), 0);
    let text = String::from_utf8(text_out.stdout).unwrap();
    assert!(text.contains("592/592"));
    assert!(text.contains("{ b: 1 }"));

    let html_out = slopzero(td.path(), &["--study", "schema", "--format", "html"]);
    assert_eq!(code(&html_out), 0);
    let html = String::from_utf8(html_out.stdout).unwrap();
    assert!(html.contains("buildSchemaLab"));
    let embedded = extract_script(&html, r#"<script type="application/json" id="slopzero-data">"#);
    let parsed_html: Value = serde_json::from_str(embedded).unwrap();
    let interactive = &parsed_html["cases"][0]["interactive"];
    assert_eq!(interactive["kind"], "schema");
    assert_eq!(interactive["orders"].as_array().unwrap().len(), 2);
    assert_eq!(interactive["inputs"].as_array().unwrap().len(), 3);
    assert_eq!(interactive["cells"].as_array().unwrap().len(), 6);

    let compact_out = slopzero(td.path(), &["--study", "schema", "--format", "html", "--compact"]);
    assert_eq!(code(&compact_out), 0);
    let compact = String::from_utf8(compact_out.stdout).unwrap();
    let gz = extract_script(&compact, r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#);
    let decoded = decode_gzip_base64_json(gz);
    assert_eq!(decoded["cases"][0]["status"], "witness");
    assert_eq!(decoded["cases"][0]["interactive"]["kind"], "schema");
}
