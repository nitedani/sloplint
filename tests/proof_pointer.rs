//! End-to-end and library-level proof tests for `json-pointer-resolution-bug`
//! (Exact Node-Identity Local JSON Pointer Traversal Prover).

mod support;

use serde_json::Value;
use support::{assert_default_cli_proof_rule_roundtrip, commit, default_cli_proof_findings, repo, run_proof_study, write};
use tempfile::TempDir;

const ZOD_SHARED_HEADER: &str = r#"
export type JSONSchema = boolean | {
  readonly type?: string
  readonly $ref?: string
  readonly $defs?: Record<string, JSONSchema>
  readonly definitions?: Record<string, JSONSchema>
  readonly properties?: Record<string, JSONSchema>
  readonly [key: string]: unknown
}

export interface ConversionContext {
  readonly version: "draft-2020-12" | "draft-7"
  readonly rootSchema: JSONSchema
  readonly defs: Record<string, JSONSchema>
  readonly refs: Map<string, unknown>
}

export function convertSchema(schema: JSONSchema, ctx: ConversionContext): unknown {
  if (typeof schema === "boolean") {
    return { kind: "boolean", allowed: schema }
  }
  if (schema.$ref) {
    const refPath = schema.$ref
    if (ctx.refs.has(refPath)) {
      return ctx.refs.get(refPath)
    }
    const resolved = resolveRef(refPath, ctx)
    const converted = convertSchema(resolved, ctx)
    ctx.refs.set(refPath, converted)
    return converted
  }
  return { kind: "object", type: schema.type ?? "any" }
}
"#;

const ZOD_PARENT_RESOLVER: &str = r##"
function decodeJSONPointerSegment(segment: string): string {
  return segment.replace(/~1/g, "/").replace(/~0/g, "~")
}

export function resolveRef(ref: string, ctx: ConversionContext): JSONSchema {
  if (!ref.startsWith("#")) {
    throw new Error(`External $ref is not supported: ${ref}`)
  }
  const path = ref.slice(1).split("/").filter(Boolean)
  if (path.length === 0) {
    return ctx.rootSchema
  }
  const defsKey = ctx.version === "draft-2020-12" ? "$defs" : "definitions"
  if (path[0] === defsKey) {
    const defName = path[1] === undefined ? undefined : decodeJSONPointerSegment(path[1])
    if (!defName || !ctx.defs[defName]) {
      throw new Error(`Definition not found: ${ref}`)
    }
    return ctx.defs[defName]!
  }
  throw new Error(`Unsupported $ref format: ${ref}`)
}
"##;

const ZOD_FIX_RESOLVER: &str = r##"
function decodeJSONPointerSegment(segment: string): string {
  return segment.replace(/~1/g, "/").replace(/~0/g, "~")
}

export function resolveRef(ref: string, ctx: ConversionContext): JSONSchema {
  if (!ref.startsWith("#")) {
    throw new Error(`External $ref is not supported: ${ref}`)
  }
  const refPath = ref.slice(1)
  if (refPath === "") {
    return ctx.rootSchema
  }
  if (refPath !== "" && !refPath.startsWith("/")) {
    throw new Error(`Unsupported $ref format: ${ref}`)
  }
  let target: unknown = ctx.rootSchema
  for (const segment of refPath.split("/").filter(Boolean)) {
    const key = decodeJSONPointerSegment(segment)
    if (typeof target !== "object" || target === null || !Object.prototype.hasOwnProperty.call(target, key)) {
      throw new Error(`Definition not found: ${ref}`)
    }
    target = (target as Record<string, unknown>)[key]
  }
  if (typeof target === "boolean" || (typeof target === "object" && target !== null && !Array.isArray(target))) {
    return target as JSONSchema
  }
  throw new Error(`Resolved $ref is not a valid JSON Schema: ${ref}`)
}
"##;

const FULL_RFC6901_RESOLVER: &str = r##"
function decodeJSONPointerSegment(segment: string): string {
  return segment.replace(/~1/g, "/").replace(/~0/g, "~")
}

/**
 * Resolves a local RFC 6901 JSON Pointer strictly, including empty-string keys.
 */
export function resolveRef(ref: string, ctx: ConversionContext): JSONSchema {
  if (!ref.startsWith("#")) {
    throw new Error(`External $ref is not supported: ${ref}`)
  }
  const refPath = ref.slice(1)
  if (refPath === "") {
    return ctx.rootSchema
  }
  if (!refPath.startsWith("/")) {
    throw new Error(`Unsupported $ref format: ${ref}`)
  }
  let target: unknown = ctx.rootSchema
  for (const segment of refPath.slice(1).split("/")) {
    const key = decodeJSONPointerSegment(segment)
    if (typeof target !== "object" || target === null || !Object.hasOwn(target, key)) {
      throw new Error(`Definition not found: ${ref}`)
    }
    target = (target as Record<string, unknown>)[key]
  }
  if (typeof target === "boolean" || (typeof target === "object" && target !== null && !Array.isArray(target))) {
    return target as JSONSchema
  }
  throw new Error(`Resolved $ref is not a valid JSON Schema: ${ref}`)
}
"##;

const PKG_JSON: &str = r#"{ "name": "pointer-fixture", "private": true, "type": "module" }"#;

fn make_single_file_project(rel: &str, body: &str) -> TempDir {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", PKG_JSON);
    write(td.path(), rel, body);
    td
}

fn find_case<'a>(doc: &'a Value, fn_name: &str) -> &'a Value {
    doc["cases"]
        .as_array()
        .expect("cases array")
        .iter()
        .find(|c| c["title"].as_str().is_some_and(|t| t.starts_with(&format!("{fn_name} "))))
        .unwrap_or_else(|| panic!("missing case for `{fn_name}` in {doc}"))
}

#[test]
fn zod_parent_proves_exact_424_of_576_and_emits_default_cli_finding() {
    let src = format!("{ZOD_SHARED_HEADER}\n{ZOD_PARENT_RESOLVER}");
    let td = make_single_file_project("src/from-json-schema.ts", &src);

    let report = run_proof_study(td.path(), "pointer", None);
    let case = find_case(&report, "resolveRef");
    assert_eq!(case["status"].as_str(), Some("witness"), "{case}");

    let inter = &case["interactive"];
    assert_eq!(inter["total_decisions"].as_u64(), Some(576));
    assert_eq!(inter["wrong_decisions"].as_u64(), Some(424));
    assert_eq!(inter["families"]["direct"]["wrong"].as_u64(), Some(8));
    assert_eq!(inter["families"]["direct"]["total"].as_u64(), Some(32));
    assert_eq!(inter["families"]["outside"]["wrong"].as_u64(), Some(32));
    assert_eq!(inter["families"]["outside"]["total"].as_u64(), Some(32));
    assert_eq!(inter["families"]["parent"]["wrong"].as_u64(), Some(0));
    assert_eq!(inter["families"]["parent"]["total"].as_u64(), Some(128));
    assert_eq!(inter["families"]["nested"]["wrong"].as_u64(), Some(128));
    assert_eq!(inter["families"]["nested"]["total"].as_u64(), Some(128));
    assert_eq!(inter["families"]["missing"]["wrong"].as_u64(), Some(128));
    assert_eq!(inter["families"]["missing"]["total"].as_u64(), Some(128));
    assert_eq!(inter["families"]["scalar"]["wrong"].as_u64(), Some(128));
    assert_eq!(inter["families"]["scalar"]["total"].as_u64(), Some(128));

    assert_eq!(inter["witness"]["fragment"].as_str(), Some("#/$defs/a"));
    assert_eq!(inter["witness"]["expected"].as_str(), Some("false"));
    assert_eq!(inter["witness"]["actual"].as_str(), Some("missing/thrown"));

    // Caller conversion/caching evidence is paired with the resolver sites.
    let obs = case["observations"].as_array().unwrap();
    assert!(
        obs.iter().any(|o| o.as_str().is_some_and(|s| s.contains("convertSchema") && s.contains("caches_by_ref=true"))),
        "missing caller conversion/cache evidence: {obs:?}"
    );

    // Default CLI (zero flags) emits `json-pointer-resolution-bug` across all formats + 1-vs-4 threads.
    assert_default_cli_proof_rule_roundtrip(td.path(), "json-pointer-resolution-bug", None);
    let (_, findings) = default_cli_proof_findings(td.path(), "json-pointer-resolution-bug", None);
    assert_eq!(findings.len(), 1, "{findings:?}");
    assert_eq!(findings[0]["priority"].as_str(), Some("P1"));
    assert!(
        findings[0]["message"].as_str().unwrap_or("").contains("#/$defs/a"),
        "expected shortest witness #/$defs/a in message: {}",
        findings[0]
    );
}

#[test]
fn zod_fix_is_0_of_576_in_scope_and_exposes_empty_token_extension_1_of_1() {
    let parent_src = format!("{ZOD_SHARED_HEADER}\n{ZOD_PARENT_RESOLVER}");
    let fix_src = format!("{ZOD_SHARED_HEADER}\n{ZOD_FIX_RESOLVER}");
    let td = repo(&[("package.json", PKG_JSON), ("src/from-json-schema.ts", &parent_src)]);

    write(td.path(), "src/from-json-schema.ts", &fix_src);
    commit(td.path(), "fix: walk own properties and allow boolean schemas");

    let diff_report = run_proof_study(td.path(), "pointer", Some("main"));
    let case = find_case(&diff_report, "resolveRef");
    assert_eq!(case["status"].as_str(), Some("exhaustive_within_scope"), "{case}");

    let inter = &case["interactive"];
    assert_eq!(inter["total_decisions"].as_u64(), Some(576));
    assert_eq!(inter["wrong_decisions"].as_u64(), Some(0));
    assert_eq!(inter["empty_token_extension"]["total"].as_u64(), Some(1));
    assert_eq!(inter["empty_token_extension"]["wrong"].as_u64(), Some(1));
    assert_eq!(inter["empty_token_extension"]["fragment"].as_str(), Some("#/$defs/"));
    assert_eq!(inter["empty_token_extension"]["actual"].as_str(), Some(r#"{"":false}"#));
    assert_eq!(inter["empty_token_extension"]["expected"].as_str(), Some("false"));

    let obs = case["observations"].as_array().unwrap();
    assert!(
        obs.iter().any(|o| o.as_str().is_some_and(|s| s.contains("424 -> 0"))),
        "expected base-to-head diff contrast 424 -> 0: {obs:?}"
    );

    // Default CLI on upstream Zod fix emits 0 findings (in-scope is 0/576).
    let (_, findings) = default_cli_proof_findings(td.path(), "json-pointer-resolution-bug", None);
    assert!(findings.is_empty(), "expected 0 CLI findings on 0/576 in-scope fix: {findings:?}");
}

#[test]
fn explicit_empty_key_contract_with_filter_boolean_emits_witness() {
    let contracted_fix = format!(
        "{ZOD_SHARED_HEADER}\n{}",
        ZOD_FIX_RESOLVER.replace(
            "export function resolveRef(",
            "/** Strict RFC 6901 JSON Pointer resolver supporting empty keys. */\nexport function resolveRef(",
        )
    );
    let td = make_single_file_project("src/strict-pointer.ts", &contracted_fix);

    let report = run_proof_study(td.path(), "pointer", None);
    let case = find_case(&report, "resolveRef");
    assert_eq!(case["status"].as_str(), Some("witness"), "{case}");
    assert_eq!(case["interactive"]["wrong_decisions"].as_u64(), Some(0));
    assert_eq!(case["interactive"]["empty_token_extension"]["wrong"].as_u64(), Some(1));
    assert_eq!(case["interactive"]["witness"]["fragment"].as_str(), Some("#/$defs/"));

    let (_, findings) = default_cli_proof_findings(td.path(), "json-pointer-resolution-bug", None);
    assert_eq!(findings.len(), 1, "{findings:?}");
}

#[test]
fn full_rfc6901_resolver_is_0_of_576_and_0_of_1_empty_token_with_zero_cli_findings() {
    let src = format!("{ZOD_SHARED_HEADER}\n{FULL_RFC6901_RESOLVER}");
    let td = make_single_file_project("src/rfc6901.ts", &src);

    let report = run_proof_study(td.path(), "pointer", None);
    let case = find_case(&report, "resolveRef");
    assert_eq!(case["status"].as_str(), Some("exhaustive_within_scope"), "{case}");
    assert_eq!(case["interactive"]["total_decisions"].as_u64(), Some(576));
    assert_eq!(case["interactive"]["wrong_decisions"].as_u64(), Some(0));
    assert_eq!(case["interactive"]["empty_token_extension"]["total"].as_u64(), Some(1));
    assert_eq!(case["interactive"]["empty_token_extension"]["wrong"].as_u64(), Some(0));

    let (_, findings) = default_cli_proof_findings(td.path(), "json-pointer-resolution-bug", None);
    assert!(findings.is_empty(), "full RFC 6901 resolver must emit 0 CLI findings: {findings:?}");
}

#[test]
fn reversed_decode_order_mutation_fails_exact_104_starting_at_tilde01_and_replace_all_stays_clean() {
    let reversed_fix = format!(
        "{ZOD_SHARED_HEADER}\n{}",
        ZOD_FIX_RESOLVER.replace(r#".replace(/~1/g, "/").replace(/~0/g, "~")"#, r#".replace(/~0/g, "~").replace(/~1/g, "/")"#,)
    );
    let td_bad = make_single_file_project("src/reversed.ts", &reversed_fix);
    let report_bad = run_proof_study(td_bad.path(), "pointer", None);
    let case_bad = find_case(&report_bad, "resolveRef");
    assert_eq!(case_bad["status"].as_str(), Some("witness"), "{case_bad}");
    assert_eq!(case_bad["interactive"]["wrong_decisions"].as_u64(), Some(104));
    assert_eq!(case_bad["interactive"]["families"]["direct"]["wrong"].as_u64(), Some(8));
    assert_eq!(case_bad["interactive"]["families"]["outside"]["wrong"].as_u64(), Some(8));
    assert_eq!(case_bad["interactive"]["families"]["parent"]["wrong"].as_u64(), Some(32));
    assert_eq!(case_bad["interactive"]["families"]["nested"]["wrong"].as_u64(), Some(56));
    assert_eq!(case_bad["interactive"]["families"]["missing"]["wrong"].as_u64(), Some(0));
    assert_eq!(case_bad["interactive"]["families"]["scalar"]["wrong"].as_u64(), Some(0));
    assert_eq!(case_bad["interactive"]["witness"]["fragment"].as_str(), Some("#/$defs/~01"));

    let (_, bad_findings) = default_cli_proof_findings(td_bad.path(), "json-pointer-resolution-bug", None);
    assert_eq!(bad_findings.len(), 1, "{bad_findings:?}");

    // Safe control: `replaceAll` with global regex and with string literals both preserve 0 failures.
    let replace_all_regex = format!(
        "{ZOD_SHARED_HEADER}\n{}",
        FULL_RFC6901_RESOLVER.replace(r#".replace(/~1/g, "/").replace(/~0/g, "~")"#, r#".replaceAll(/~1/g, "/").replaceAll(/~0/g, "~")"#,)
    );
    let td_safe1 = make_single_file_project("src/safe-replace-all-re.ts", &replace_all_regex);
    let r1 = run_proof_study(td_safe1.path(), "pointer", None);
    let c1 = find_case(&r1, "resolveRef");
    assert_eq!(c1["status"].as_str(), Some("exhaustive_within_scope"), "{c1}");
    assert_eq!(c1["interactive"]["wrong_decisions"].as_u64(), Some(0));
    assert!(default_cli_proof_findings(td_safe1.path(), "json-pointer-resolution-bug", None).1.is_empty());

    let replace_all_str = format!(
        "{ZOD_SHARED_HEADER}\n{}",
        FULL_RFC6901_RESOLVER.replace(r#".replace(/~1/g, "/").replace(/~0/g, "~")"#, r#".replaceAll("~1", "/").replaceAll("~0", "~")"#,)
    );
    let td_safe2 = make_single_file_project("src/safe-replace-all-str.ts", &replace_all_str);
    let r2 = run_proof_study(td_safe2.path(), "pointer", None);
    let c2 = find_case(&r2, "resolveRef");
    assert_eq!(c2["status"].as_str(), Some("exhaustive_within_scope"), "{c2}");
    assert_eq!(c2["interactive"]["wrong_decisions"].as_u64(), Some(0));
    assert!(default_cli_proof_findings(td_safe2.path(), "json-pointer-resolution-bug", None).1.is_empty());
}

#[test]
fn renamed_files_and_cross_file_imported_decoder_preserve_exact_counts() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", PKG_JSON);
    write(
        td.path(),
        "src/alpha/unescape.ts",
        r#"
export function unescToken(rawPart: string): string {
  return rawPart.replace(/~1/g, "/").replace(/~0/g, "~")
}
"#,
    );
    write(
        td.path(),
        "src/alpha/walker.ts",
        r##"
import { unescToken } from "./unescape"

interface Bag {
  readonly spec: "draft-2020-12" | "draft-7"
  readonly top: unknown
  readonly map: Record<string, unknown>
}

export function locateNode(ptr: string, bag: Bag): unknown {
  if (!ptr.startsWith("#")) {
    throw new Error("remote unsupported")
  }
  const chunks = ptr.slice(1).split("/").filter(Boolean)
  if (chunks.length === 0) {
    return bag.top
  }
  const bucket = bag.spec === "draft-2020-12" ? "$defs" : "definitions"
  if (chunks[0] === bucket) {
    const label = chunks[1] === undefined ? undefined : unescToken(chunks[1])
    if (!label || !bag.map[label]) {
      throw new Error("missing")
    }
    return bag.map[label]!
  }
  throw new Error("bad")
}
"##,
    );

    let report = run_proof_study(td.path(), "pointer", None);
    let case = find_case(&report, "locateNode");
    assert_eq!(case["status"].as_str(), Some("witness"), "{case}");
    assert_eq!(case["interactive"]["total_decisions"].as_u64(), Some(576));
    assert_eq!(case["interactive"]["wrong_decisions"].as_u64(), Some(424));
    assert_eq!(case["interactive"]["witness"]["fragment"].as_str(), Some("#/$defs/a"));

    // Flip the imported decoder in `src/alpha/unescape.ts` and switch `walker.ts` to full loop -> exact 104/576.
    write(
        td.path(),
        "src/alpha/unescape.ts",
        r#"
export function unescToken(rawPart: string): string {
  return rawPart.replace(/~0/g, "~").replace(/~1/g, "/")
}
"#,
    );
    write(
        td.path(),
        "src/alpha/walker.ts",
        r##"
import { unescToken } from "./unescape"

interface Bag {
  readonly top: unknown
}

export function locateNode(ptr: string, bag: Bag): unknown {
  if (!ptr.startsWith("#")) {
    throw new Error("remote unsupported")
  }
  const tail = ptr.slice(1)
  if (tail === "") {
    return bag.top
  }
  if (!tail.startsWith("/")) {
    throw new Error("bad")
  }
  let cur: unknown = bag.top
  for (const part of tail.split("/").filter(Boolean)) {
    const k = unescToken(part)
    if (typeof cur !== "object" || cur === null || !Object.hasOwn(cur, k)) {
      throw new Error("missing")
    }
    cur = (cur as Record<string, unknown>)[k]
  }
  if (typeof cur === "boolean" || (typeof cur === "object" && cur !== null && !Array.isArray(cur))) {
    return cur
  }
  throw new Error("non-schema")
}
"##,
    );

    let report2 = run_proof_study(td.path(), "pointer", None);
    let case2 = find_case(&report2, "locateNode");
    assert_eq!(case2["status"].as_str(), Some("witness"), "{case2}");
    assert_eq!(case2["interactive"]["wrong_decisions"].as_u64(), Some(104));
    assert_eq!(case2["interactive"]["witness"]["fragment"].as_str(), Some("#/$defs/~01"));
}

#[test]
fn non_global_replace_decode_before_split_and_loop_falsy_check_are_caught() {
    // 1. Non-global `.replace("~1", "/").replace("~0", "~")`
    let non_global = format!(
        "{ZOD_SHARED_HEADER}\n{}",
        FULL_RFC6901_RESOLVER.replace(r#".replace(/~1/g, "/").replace(/~0/g, "~")"#, r#".replace("~1", "/").replace("~0", "~")"#,)
    );
    let td1 = make_single_file_project("src/non-global.ts", &non_global);
    let r1 = run_proof_study(td1.path(), "pointer", None);
    let c1 = find_case(&r1, "resolveRef");
    assert_eq!(c1["status"].as_str(), Some("witness"), "{c1}");
    assert_eq!(c1["interactive"]["multi_escape_extension"]["wrong"].as_u64(), Some(2));
    assert_eq!(default_cli_proof_findings(td1.path(), "json-pointer-resolution-bug", None).1.len(), 1);

    // 2. Decode before split (`ref.slice(2).replace(/~1/g, "/").replace(/~0/g, "~").split("/")`)
    let decode_before_split = r##"
export function resolvePtr(ref: string, root: Record<string, unknown>): unknown {
  if (!ref.startsWith("#")) throw new Error("remote")
  if (ref === "#") return root
  let cur: unknown = root
  for (const key of ref.slice(2).replace(/~1/g, "/").replace(/~0/g, "~").split("/")) {
    if (typeof cur !== "object" || cur === null || !Object.hasOwn(cur, key)) {
      throw new Error("missing")
    }
    cur = (cur as Record<string, unknown>)[key]
  }
  return cur
}
"##;
    let td2 = make_single_file_project("src/decode-before-split.ts", decode_before_split);
    let r2 = run_proof_study(td2.path(), "pointer", None);
    let c2 = find_case(&r2, "resolvePtr");
    assert_eq!(c2["status"].as_str(), Some("witness"), "{c2}");
    assert!(c2["interactive"]["wrong_decisions"].as_u64().unwrap_or(0) > 0);
    assert_eq!(default_cli_proof_findings(td2.path(), "json-pointer-resolution-bug", None).1.len(), 1);

    // 3. Truthiness check inside loop rejecting `false`
    let falsy_loop = r##"
export function resolvePtr(ref: string, root: Record<string, unknown>): unknown {
  if (!ref.startsWith("#")) throw new Error("remote")
  if (ref === "#") return root
  let cur: unknown = root
  for (const seg of ref.slice(2).split("/")) {
    const key = seg.replace(/~1/g, "/").replace(/~0/g, "~")
    if (typeof cur !== "object" || cur === null) throw new Error("missing")
    cur = (cur as Record<string, unknown>)[key]
    if (!cur) throw new Error("missing")
  }
  return cur
}
"##;
    let td3 = make_single_file_project("src/falsy-loop.ts", falsy_loop);
    let r3 = run_proof_study(td3.path(), "pointer", None);
    let c3 = find_case(&r3, "resolvePtr");
    assert_eq!(c3["status"].as_str(), Some("witness"), "{c3}");
    assert_eq!(c3["interactive"]["witness"]["fragment"].as_str(), Some("#/$defs/a"));
    assert_eq!(default_cli_proof_findings(td3.path(), "json-pointer-resolution-bug", None).1.len(), 1);
}

#[test]
fn soundness_blockers_emit_unknown_and_zero_cli_findings() {
    let blockers: &[(&str, &str)] = &[
        (
            "remote_base_url",
            r##"
export function resolveRef(ref: string, ctx: { root: unknown; baseUrl: string; remotes: Map<string, unknown> }): unknown {
  if (!ref.startsWith("#")) {
    const targetUrl = new URL(ref, ctx.baseUrl)
    return ctx.remotes.get(targetUrl.href)
  }
  let cur: unknown = ctx.root
  for (const seg of ref.slice(2).split("/")) {
    const key = seg.replace(/~0/g, "~").replace(/~1/g, "/")
    if (typeof cur !== "object" || cur === null || !Object.hasOwn(cur, key)) throw new Error("missing")
    cur = (cur as Record<string, unknown>)[key]
  }
  return cur
}
"##,
        ),
        (
            "dynamic_anchor",
            r##"
export function resolveRef(ref: string, root: Record<string, unknown>): unknown {
  if (!ref.startsWith("#")) throw new Error("remote")
  if (root.$dynamicAnchor === ref.slice(1)) return root
  let cur: unknown = root
  for (const seg of ref.slice(2).split("/")) {
    const key = seg.replace(/~0/g, "~").replace(/~1/g, "/")
    if (typeof cur !== "object" || cur === null || !Object.hasOwn(cur, key)) throw new Error("missing")
    cur = (cur as Record<string, unknown>)[key]
  }
  return cur
}
"##,
        ),
        (
            "cyclic_recursion",
            r##"
export function resolveRef(ref: string, root: Record<string, unknown>): unknown {
  if (!ref.startsWith("#")) throw new Error("remote")
  let cur: unknown = root
  for (const seg of ref.slice(2).split("/")) {
    const key = seg.replace(/~0/g, "~").replace(/~1/g, "/")
    if (typeof cur !== "object" || cur === null || !Object.hasOwn(cur, key)) throw new Error("missing")
    cur = (cur as Record<string, unknown>)[key]
    if (typeof cur === "object" && cur !== null && typeof (cur as Record<string, unknown>).$ref === "string") {
      cur = resolveRef((cur as Record<string, unknown>).$ref as string, root)
    }
  }
  return cur
}
"##,
        ),
        (
            "array_indexing",
            r##"
export function resolveRef(ref: string, root: Record<string, unknown>): unknown {
  if (!ref.startsWith("#")) throw new Error("remote")
  let cur: unknown = root
  for (const seg of ref.slice(2).split("/")) {
    const key = seg.replace(/~0/g, "~").replace(/~1/g, "/")
    if (Array.isArray(cur)) {
      if (key === "-") throw new Error("append token unsupported")
      cur = cur[Number(key)]
      continue
    }
    if (typeof cur !== "object" || cur === null || !Object.hasOwn(cur, key)) throw new Error("missing")
    cur = (cur as Record<string, unknown>)[key]
  }
  return cur
}
"##,
        ),
        (
            "uri_percent_decoding",
            r##"
export function resolveRef(ref: string, root: Record<string, unknown>): unknown {
  if (!ref.startsWith("#")) throw new Error("remote")
  let cur: unknown = root
  for (const seg of ref.slice(2).split("/")) {
    const key = decodeURIComponent(seg).replace(/~0/g, "~").replace(/~1/g, "/")
    if (typeof cur !== "object" || cur === null || !Object.hasOwn(cur, key)) throw new Error("missing")
    cur = (cur as Record<string, unknown>)[key]
  }
  return cur
}
"##,
        ),
    ];

    for &(label, code) in blockers {
        let td = make_single_file_project(&format!("src/{label}.ts"), code);
        let report = run_proof_study(td.path(), "pointer", None);
        let case = find_case(&report, "resolveRef");
        assert_eq!(case["status"].as_str(), Some("unknown"), "blocker `{label}` should be Unknown: {case}");
        let (_, findings) = default_cli_proof_findings(td.path(), "json-pointer-resolution-bug", None);
        assert!(findings.is_empty(), "blocker `{label}` must emit 0 CLI findings: {findings:?}");
    }
}

#[test]
fn unrelated_url_hash_router_and_generic_rfc6901_resolver_emit_zero_findings() {
    // Unrelated URL hash router must not be misclassified as a JSON Pointer resolver.
    let hash_router = r##"
export function matchHashRoute(hash: string, routes: Record<string, string>): string | null {
  if (!hash.startsWith("#")) {
    return null
  }
  const parts = hash.slice(1).split("/").filter(Boolean)
  if (parts.length === 0) return routes.home ?? null
  return routes[parts[0]] ?? null
}
"##;
    let td_router = make_single_file_project("src/hash-router.ts", hash_router);
    let r_router = run_proof_study(td_router.path(), "pointer", None);
    assert!(r_router["cases"].as_array().unwrap().is_empty(), "hash router must produce 0 pointer cases: {r_router}");
    assert!(default_cli_proof_findings(td_router.path(), "json-pointer-resolution-bug", None).1.is_empty());

    // Healthy generic RFC 6901 JSON Pointer resolver (no schema terminal filter) must be ExhaustiveWithinScope with 0 findings.
    let generic_ok = r##"
export function getByPointer(doc: unknown, pointer: string): unknown {
  if (!pointer.startsWith("#")) throw new Error("local pointer required")
  const rest = pointer.slice(1)
  if (rest === "") return doc
  if (!rest.startsWith("/")) throw new Error("invalid pointer")
  let cur: unknown = doc
  for (const raw of rest.slice(1).split("/")) {
    const key = raw.replace(/~1/g, "/").replace(/~0/g, "~")
    if (typeof cur !== "object" || cur === null || !Object.hasOwn(cur, key)) {
      return undefined
    }
    cur = (cur as Record<string, unknown>)[key]
  }
  return cur
}
"##;
    let td_gen = make_single_file_project("src/generic-pointer.ts", generic_ok);
    let r_gen = run_proof_study(td_gen.path(), "pointer", None);
    let c_gen = find_case(&r_gen, "getByPointer");
    assert_eq!(c_gen["status"].as_str(), Some("exhaustive_within_scope"), "{c_gen}");
    assert_eq!(c_gen["interactive"]["wrong_decisions"].as_u64(), Some(0));
    assert_eq!(c_gen["interactive"]["empty_token_extension"]["wrong"].as_u64(), Some(0));
    assert!(default_cli_proof_findings(td_gen.path(), "json-pointer-resolution-bug", None).1.is_empty());
}
