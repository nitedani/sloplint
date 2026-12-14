//! End-to-end integration tests for `--study limits` (SQL Cardinality & Dropped-Limit Prover).

mod support;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;
use std::path::Path;
use std::process::Command;
use support::{code, commit, repo, slopzero, write};
use tempfile::TempDir;

const DIALECT_BROKEN_TEMPLATE: &str = r#"
type SqlTag = (strings: TemplateStringsArray, ...values: unknown[]) => unknown;
declare const sql: SqlTag & { raw(s: string): unknown };

export interface SelectSpec {
  fields: unknown;
  table: unknown;
  where?: unknown;
  orderBy?: unknown;
  limit?: number | object;
  offset?: number | object;
}

export interface SetOpSpec {
  left: unknown;
  right: unknown;
  type: 'union' | 'intersect' | 'except';
  isAll: boolean;
  orderBy?: unknown;
  limit?: number | object;
  offset?: number | object;
}

export class DialectSerializer {
  buildSelect(config: SelectSpec) {
    const { fields, table, where, orderBy, limit, offset } = config;
    const whereChunk = where ? sql` where ${where}` : undefined;
    const orderByChunk = orderBy ? sql` order by ${orderBy}` : undefined;
    const limitChunk = limit ? sql` limit ${limit}` : undefined;
    const offsetChunk = offset ? sql` offset ${offset}` : undefined;
    return sql`select ${fields} from ${table}${whereChunk}${orderByChunk}${limitChunk}${offsetChunk}`;
  }

  buildSetOperation(config: SetOpSpec) {
    const { left, right, type, isAll, orderBy, limit, offset } = config;
    const opChunk = sql.raw(` ${type}${isAll ? ' all' : ''} `);
    const orderByChunk = orderBy ? sql` order by ${orderBy}` : undefined;
    const limitChunk = limit ? sql` limit ${limit}` : undefined;
    const offsetChunk = offset ? sql` offset ${offset}` : undefined;
    return sql`${left}${opChunk}${right}${orderByChunk}${limitChunk}${offsetChunk}`;
  }

  buildNestedPresence(config: SelectSpec) {
    if (config.limit !== undefined) {
      return config.limit;
    }
    return null;
  }
}
"#;

const DIALECT_FIXED_TEMPLATE: &str = r#"
type SqlTag = (strings: TemplateStringsArray, ...values: unknown[]) => unknown;
declare const sql: SqlTag & { raw(s: string): unknown };

export interface SelectSpec {
  fields: unknown;
  table: unknown;
  where?: unknown;
  orderBy?: unknown;
  limit?: number | object;
  offset?: number | object;
}

export interface SetOpSpec {
  left: unknown;
  right: unknown;
  type: 'union' | 'intersect' | 'except';
  isAll: boolean;
  orderBy?: unknown;
  limit?: number | object;
  offset?: number | object;
}

export class DialectSerializer {
  buildSelect(config: SelectSpec) {
    const { fields, table, where, orderBy, limit, offset } = config;
    const whereChunk = where ? sql` where ${where}` : undefined;
    const orderByChunk = orderBy ? sql` order by ${orderBy}` : undefined;
    const limitChunk =
      typeof limit === 'object' || (typeof limit === 'number' && limit >= 0) ? sql` limit ${limit}` : undefined;
    const offsetChunk =
      typeof offset === 'object' || (typeof offset === 'number' && offset >= 0) ? sql` offset ${offset}` : undefined;
    return sql`select ${fields} from ${table}${whereChunk}${orderByChunk}${limitChunk}${offsetChunk}`;
  }

  buildSetOperation(config: SetOpSpec) {
    const { left, right, type, isAll, orderBy, limit, offset } = config;
    const opChunk = sql.raw(` ${type}${isAll ? ' all' : ''} `);
    const orderByChunk = orderBy ? sql` order by ${orderBy}` : undefined;
    const limitChunk =
      typeof limit === 'object' || (typeof limit === 'number' && limit >= 0) ? sql` limit ${limit}` : undefined;
    const offsetChunk =
      typeof offset === 'object' || (typeof offset === 'number' && offset >= 0) ? sql` offset ${offset}` : undefined;
    return sql`${left}${opChunk}${right}${orderByChunk}${limitChunk}${offsetChunk}`;
  }

  buildNestedPresence(config: SelectSpec) {
    if (config.limit !== undefined) {
      return config.limit;
    }
    return null;
  }
}
"#;

const RENAMED_BROKEN: &str = r#"
declare function q(strings: TemplateStringsArray, ...values: unknown[]): unknown;

export function assembleSimple(opts: { cols: unknown; src: unknown; capSize?: number; skipRows?: number }) {
  const { cols, src, capSize, skipRows } = opts;
  const capFrag = capSize ? q` LIMIT ${capSize}` : undefined;
  const skipFrag = skipRows ? q` OFFSET ${skipRows}` : undefined;
  return q`SELECT ${cols} FROM ${src}${capFrag}${skipFrag}`;
}

export function assembleMerged(opts: { first: unknown; second: unknown; capSize?: number; skipRows?: number }) {
  const { first, second, capSize, skipRows } = opts;
  const capFrag = capSize ? q` LIMIT ${capSize}` : undefined;
  const skipFrag = skipRows ? q` OFFSET ${skipRows}` : undefined;
  return q`SELECT * FROM ${first} UNION ALL SELECT * FROM ${second}${capFrag}${skipFrag}`;
}
"#;

const OFFSET_ZERO_NEAR_MISS: &str = r#"
declare function tag(strings: TemplateStringsArray, ...values: unknown[]): unknown;

export function paginateSafeLimitTruthyOffset(opts: { limit?: number; offset?: number }) {
  const { limit, offset } = opts;
  const limitPart = limit != null ? tag` LIMIT ${limit}` : undefined;
  const offsetPart = offset ? tag` OFFSET ${offset}` : undefined;
  return tag`SELECT * FROM items${limitPart}${offsetPart}`;
}

export function paginateInCheck(opts: { limit?: number; offset?: number }) {
  const limitPart = 'limit' in opts ? tag` LIMIT ${opts.limit}` : undefined;
  const offsetPart = opts.offset ? tag` OFFSET ${opts.offset}` : undefined;
  return tag`SELECT * FROM items${limitPart}${offsetPart}`;
}

export function paginateBrokenOffset(opts: { limit?: number; offset?: number }) {
  const { limit, offset } = opts;
  const limitPart = limit !== undefined ? tag` LIMIT ${limit}` : undefined;
  const offsetPart = typeof offset === 'number' && offset > 1 ? tag` OFFSET ${offset}` : undefined;
  return tag`SELECT * FROM items${limitPart}${offsetPart}`;
}
"#;

const INNER_VS_OUTER_LIMITS: &str = r#"
declare function q(strings: TemplateStringsArray, ...values: unknown[]): unknown;

export function innerZeroBlocksOuterDrop(limit?: number) {
  const inner = q`SELECT * FROM items LIMIT 0`;
  const outerLimit = limit ? q` LIMIT ${limit}` : undefined;
  return q`SELECT * FROM (${inner}) sub${outerLimit}`;
}

export function innerTwoStillLeaksOneRow(limit?: number) {
  const inner = q`SELECT * FROM items LIMIT 2`;
  const outerLimit = limit ? q` LIMIT ${limit}` : undefined;
  return q`SELECT * FROM (${inner}) sub${outerLimit}`;
}

export function innerDroppedLeaksThroughOuterOne(innerLimit?: number) {
  const innerLim = innerLimit ? q` LIMIT ${innerLimit}` : undefined;
  const inner = q`SELECT * FROM items${innerLim}`;
  return q`SELECT * FROM (${inner}) sub LIMIT 1`;
}
"#;

const BUILDER_STYLES: &str = r#"
export function pushArrayBuilder(limit?: number, offset?: number) {
  const parts: string[] = ['SELECT * FROM records'];
  if (limit) {
    parts.push(`LIMIT ${limit}`);
  }
  if (offset) {
    parts.push(`OFFSET ${offset}`);
  }
  return parts.join(' ');
}

export function concatStringBuilder(limit?: number, offset?: number) {
  let query = 'SELECT * FROM records';
  if (limit !== undefined) {
    query += ' LIMIT ' + limit;
  }
  if (offset) {
    query += ' OFFSET ' + offset;
  }
  return query;
}
"#;

const UNKNOWN_CASES: &str = r#"
declare const sql: ((strings: TemplateStringsArray, ...values: unknown[]) => unknown) & { raw(s: string): unknown };

export function coercedLimit(raw?: string) {
  const limit = parseInt(raw ?? '', 10);
  const limitChunk = limit ? sql` LIMIT ${limit}` : undefined;
  return sql`SELECT * FROM items${limitChunk}`;
}

export function rawSqlTailHole(limit?: number, extraTail = '') {
  const limitChunk = limit ? sql` LIMIT ${limit}` : undefined;
  const tail = sql.raw(extraTail);
  return sql`SELECT * FROM items${limitChunk}${tail}`;
}

export function unprovenBinding(hasCap: boolean, limit?: number) {
  const limitChunk = hasCap ? sql` LIMIT ${limit}` : undefined;
  return sql`SELECT * FROM items${limitChunk}`;
}

export function zeroAsUnlimitedDefault(limit = 0) {
  const limitChunk = limit ? sql` LIMIT ${limit}` : undefined;
  return sql`SELECT * FROM items${limitChunk}`;
}

export function negativeSentinelApi(limit?: number) {
  const limitChunk = limit !== -1 && limit !== undefined ? sql` LIMIT ${limit}` : undefined;
  return sql`SELECT * FROM items${limitChunk}`;
}

export function distinctUnionSetOp(limit?: number) {
  const limitChunk = limit ? sql` LIMIT ${limit}` : undefined;
  return sql`SELECT * FROM a UNION SELECT * FROM b${limitChunk}`;
}
"#;

fn strip_timings(mut value: Value) -> Value {
    value["analysis_ms"] = serde_json::json!(0);
    value["study_ms"] = serde_json::json!(0);
    value
}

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
        .and_then(|row| row[1].as_str())
        .unwrap_or_else(|| panic!("missing metric `{key}` in {case}"))
}

fn parse_ratio(s: &str) -> (usize, usize) {
    let first_tok = s.split_whitespace().next().unwrap();
    let (a, b) = first_tok.split_once('/').unwrap();
    (a.parse().unwrap(), b.parse().unwrap())
}

fn slopzero_with_threads(dir: &Path, args: &[&str], threads: &str) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_slopzero")).current_dir(dir).env("RAYON_NUM_THREADS", threads).args(args).output().unwrap()
}

#[test]
fn three_dialect_drizzle_fixture_proves_39_of_39_broken_and_0_of_39_fixed() {
    let td_bad = TempDir::new().unwrap();
    write(td_bad.path(), "package.json", r#"{"name":"sql-dialects","private":true,"type":"module"}"#);
    write(td_bad.path(), "src/pg/dialect.ts", DIALECT_BROKEN_TEMPLATE);
    write(td_bad.path(), "src/mysql/dialect.ts", DIALECT_BROKEN_TEMPLATE);
    write(td_bad.path(), "src/sqlite/dialect.ts", DIALECT_BROKEN_TEMPLATE);

    let out_bad = slopzero(td_bad.path(), &["--study", "limits", "--format", "json"]);
    assert_eq!(code(&out_bad), 0, "stderr: {}", String::from_utf8_lossy(&out_bad.stderr));
    let rep_bad: Value = serde_json::from_slice(&out_bad.stdout).unwrap();
    let cases_bad = rep_bad["cases"].as_array().unwrap();
    assert_eq!(cases_bad.len(), 6, "expected 6 dialect sites (3 simple + 3 compound): {rep_bad}");

    let (mut bad_wrong, mut bad_total, mut extra_rows, mut ctrl_clean, mut ctrl_total, mut empty_clean) = (0, 0, 0, 0, 0, 0);
    for c in cases_bad {
        assert_eq!(c["study"], "limits");
        assert_eq!(c["status"], "witness", "{c}");
        assert_eq!(c["headline"], "A page size of zero lets one row through because the query drops its limit.");
        assert!(c["interactive"].is_null(), "new Round 8 studies use disclosure-only cards without bespoke JS interpreter");
        assert!(c["sites"].as_array().unwrap().len() >= 3, "expected guard, assembly, and presence sites: {c}");
        let (w, t) = parse_ratio(metric(c, "Zero-limit violations"));
        bad_wrong += w;
        bad_total += t;
        extra_rows += metric(c, "Extra rows at limit 0").parse::<usize>().unwrap();
        let (cc, ct) = parse_ratio(metric(c, "Pagination controls"));
        ctrl_clean += cc;
        ctrl_total += ct;
        let (ec, _) = parse_ratio(metric(c, "Empty-input control"));
        empty_clean += ec;
    }
    assert_eq!((bad_wrong, bad_total), (39, 39));
    assert_eq!(extra_rows, 138);
    assert_eq!((ctrl_clean, ctrl_total), (273, 273));
    assert_eq!(empty_clean, 6);

    // Fixed head: 0/39 violations, all 6 cases ExhaustiveWithinScope, 273/273 controls clean.
    let td_fix = TempDir::new().unwrap();
    write(td_fix.path(), "package.json", r#"{"name":"sql-dialects","private":true,"type":"module"}"#);
    write(td_fix.path(), "src/pg/dialect.ts", DIALECT_FIXED_TEMPLATE);
    write(td_fix.path(), "src/mysql/dialect.ts", DIALECT_FIXED_TEMPLATE);
    write(td_fix.path(), "src/sqlite/dialect.ts", DIALECT_FIXED_TEMPLATE);

    let out_fix = slopzero(td_fix.path(), &["--study", "limits", "--format", "json"]);
    assert_eq!(code(&out_fix), 0, "stderr: {}", String::from_utf8_lossy(&out_fix.stderr));
    let rep_fix: Value = serde_json::from_slice(&out_fix.stdout).unwrap();
    let cases_fix = rep_fix["cases"].as_array().unwrap();
    assert_eq!(cases_fix.len(), 6, "{rep_fix}");

    let (mut fix_wrong, mut fix_total, mut fix_ctrl_clean, mut fix_ctrl_total) = (0, 0, 0, 0);
    for c in cases_fix {
        assert_eq!(c["status"], "exhaustive_within_scope", "{c}");
        let (w, t) = parse_ratio(metric(c, "Zero-limit violations"));
        fix_wrong += w;
        fix_total += t;
        let (cc, ct) = parse_ratio(metric(c, "Pagination controls"));
        fix_ctrl_clean += cc;
        fix_ctrl_total += ct;
    }
    assert_eq!((fix_wrong, fix_total), (0, 39));
    assert_eq!((fix_ctrl_clean, fix_ctrl_total), (273, 273));
}

#[test]
fn renamed_identifiers_and_moved_files_preserve_exact_verdict() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"renamed-fixture","private":true,"type":"module"}"#);
    write(td.path(), "src/arbitrary/path/engine_x.ts", RENAMED_BROKEN);

    let out = slopzero(td.path(), &["--study", "limits", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let rep: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = rep["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 2, "{rep}");

    let simple = cases.iter().find(|c| c["title"].as_str().unwrap().contains("assembleSimple")).unwrap();
    let merged = cases.iter().find(|c| c["title"].as_str().unwrap().contains("assembleMerged")).unwrap();
    assert_eq!(simple["status"], "witness");
    assert_eq!(metric(simple, "Zero-limit violations"), "4/4");
    assert_eq!(metric(simple, "Extra rows at limit 0"), "10");
    assert_eq!(merged["status"], "witness");
    assert_eq!(metric(merged, "Zero-limit violations"), "9/9");
    assert_eq!(metric(merged, "Extra rows at limit 0"), "36");
}

#[test]
fn offset_zero_truthiness_omission_is_clean_while_offset_one_drop_is_witness() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"offset-check","private":true,"type":"module"}"#);
    write(td.path(), "src/paginate.ts", OFFSET_ZERO_NEAR_MISS);

    let out = slopzero(td.path(), &["--study", "limits", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let rep: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = rep["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 3, "{rep}");

    let safe = cases.iter().find(|c| c["title"].as_str().unwrap().contains("paginateSafeLimitTruthyOffset")).unwrap();
    assert_eq!(safe["status"], "exhaustive_within_scope", "{safe}");
    assert_eq!(metric(safe, "Zero-limit violations"), "0/4");
    assert_eq!(metric(safe, "OFFSET 0 omission"), "harmless (preserves cardinality)");

    let in_check = cases.iter().find(|c| c["title"].as_str().unwrap().contains("paginateInCheck")).unwrap();
    assert_eq!(in_check["status"], "exhaustive_within_scope", "{in_check}");
    assert_eq!(metric(in_check, "Zero-limit violations"), "0/4");

    let broken_off = cases.iter().find(|c| c["title"].as_str().unwrap().contains("paginateBrokenOffset")).unwrap();
    assert_eq!(broken_off["status"], "witness", "{broken_off}");
    let (cc, ct) = parse_ratio(metric(broken_off, "Pagination controls"));
    assert!(cc < ct, "dropping OFFSET 1 must violate pagination controls: {broken_off}");
}

#[test]
fn inner_vs_outer_limits_and_builder_styles_are_proved_accurately() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"inner-outer","private":true,"type":"module"}"#);
    write(td.path(), "src/nested.ts", INNER_VS_OUTER_LIMITS);
    write(td.path(), "src/builders.ts", BUILDER_STYLES);

    let out = slopzero(td.path(), &["--study", "limits", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let rep: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = rep["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 5, "{rep}");

    let inner_zero = cases.iter().find(|c| c["title"].as_str().unwrap().contains("innerZeroBlocksOuterDrop")).unwrap();
    assert_eq!(inner_zero["status"], "exhaustive_within_scope", "inner LIMIT 0 makes outer drop unreachable: {inner_zero}");

    let inner_two = cases.iter().find(|c| c["title"].as_str().unwrap().contains("innerTwoStillLeaksOneRow")).unwrap();
    assert_eq!(inner_two["status"], "witness", "{inner_two}");
    assert_eq!(metric(inner_two, "Extra rows at limit 0"), "7", "1 + 2 + 2 + 2 = 7 extra rows: {inner_two}");

    let inner_drop = cases.iter().find(|c| c["title"].as_str().unwrap().contains("innerDroppedLeaksThroughOuterOne")).unwrap();
    assert_eq!(inner_drop["status"], "witness", "{inner_drop}");

    let push_b = cases.iter().find(|c| c["title"].as_str().unwrap().contains("pushArrayBuilder")).unwrap();
    assert_eq!(push_b["status"], "witness", "{push_b}");
    assert_eq!(metric(push_b, "Zero-limit violations"), "4/4");

    let concat_b = cases.iter().find(|c| c["title"].as_str().unwrap().contains("concatStringBuilder")).unwrap();
    assert_eq!(concat_b["status"], "exhaustive_within_scope", "{concat_b}");
}

#[test]
fn unmodeled_coercions_raw_holes_sentinels_and_distinct_union_return_unknown() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"unknown-cases","private":true,"type":"module"}"#);
    write(td.path(), "src/unknowns.ts", UNKNOWN_CASES);

    let out = slopzero(td.path(), &["--study", "limits", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let rep: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = rep["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 6, "{rep}");
    for c in cases {
        assert_eq!(c["status"], "unknown", "expected unknown for {c}");
        assert!(c["unknown_reason"].as_str().is_some_and(|r| !r.is_empty()), "{c}");
    }
}

#[test]
fn diff_contrast_formats_round_trip_and_thread_count_determinism() {
    let td = repo(&[("src/dialect.ts", DIALECT_BROKEN_TEMPLATE)]);
    write(td.path(), "src/dialect.ts", DIALECT_FIXED_TEMPLATE);
    commit(td.path(), "guard zero limit with typeof number && >= 0");

    // Broken base -> fixed head: resolved!
    let resolved = slopzero(td.path(), &["--diff", "HEAD~1..HEAD", "--study", "limits", "--format", "json"]);
    assert_eq!(code(&resolved), 0, "stderr: {}", String::from_utf8_lossy(&resolved.stderr));
    let j_res: Value = serde_json::from_slice(&resolved.stdout).unwrap();
    let res_cases = j_res["cases"].as_array().unwrap();
    assert_eq!(res_cases.len(), 2);
    for c in res_cases {
        assert_eq!(c["status"], "exhaustive_within_scope");
        let contrast = metric(c, "Diff contrast");
        assert!(contrast.starts_with("resolved:"), "expected resolved contrast, got: {contrast}");
    }

    // Reverse diff (fixed base -> broken head): regression!
    let regressed = slopzero(td.path(), &["--diff", "HEAD..HEAD~1", "--study", "limits", "--format", "json"]);
    assert_eq!(code(&regressed), 0, "stderr: {}", String::from_utf8_lossy(&regressed.stderr));
    let j_reg: Value = serde_json::from_slice(&regressed.stdout).unwrap();
    let reg_cases = j_reg["cases"].as_array().unwrap();
    assert_eq!(reg_cases.len(), 2);
    for c in reg_cases {
        assert_eq!(c["status"], "witness");
        let contrast = metric(c, "Diff contrast");
        assert!(contrast.starts_with("regression:"), "expected regression contrast, got: {contrast}");
    }

    // Text, JSON, HTML, and compact HTML round-trip on broken revision.
    let td_round = TempDir::new().unwrap();
    write(td_round.path(), "package.json", r#"{"name":"round-trip","private":true,"type":"module"}"#);
    write(td_round.path(), "src/dialect.ts", DIALECT_BROKEN_TEMPLATE);

    let txt_out = slopzero(td_round.path(), &["--study", "limits", "--format", "text"]);
    assert_eq!(code(&txt_out), 0);
    let txt = String::from_utf8(txt_out.stdout).unwrap();
    assert!(txt.contains("A page size of zero lets one row through because the query drops its limit."), "{txt}");
    assert!(txt.contains("[limits]"), "{txt}");

    let j1_out = slopzero_with_threads(td_round.path(), &["--study", "limits", "--format", "json"], "1");
    let j4_out = slopzero_with_threads(td_round.path(), &["--study", "limits", "--format", "json"], "4");
    assert_eq!(code(&j1_out), 0);
    assert_eq!(code(&j4_out), 0);
    let j1: Value = serde_json::from_slice(&j1_out.stdout).unwrap();
    let j4: Value = serde_json::from_slice(&j4_out.stdout).unwrap();
    assert_eq!(strip_timings(j1.clone()), strip_timings(j4), "1-thread vs 4-thread JSON must match");

    let html_out = slopzero(td_round.path(), &["--study", "limits", "--format", "html"]);
    assert_eq!(code(&html_out), 0);
    let html = String::from_utf8(html_out.stdout).unwrap();
    assert!(
        html.contains("study-evidence") && html.contains("buildCardBody"),
        "HTML must use shared one-sentence/one-disclosure Evidence card"
    );
    let embedded = extract_script(&html, r#"<script type="application/json" id="slopzero-data">"#);
    assert_eq!(strip_timings(serde_json::from_str(embedded).unwrap()), strip_timings(j1.clone()));

    let compact_out = slopzero(td_round.path(), &["--study", "limits", "--format", "html", "--compact"]);
    assert_eq!(code(&compact_out), 0);
    let compact = String::from_utf8(compact_out.stdout).unwrap();
    let gz = extract_script(&compact, r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#);
    assert_eq!(strip_timings(decode_gzip_base64_json(gz)), strip_timings(j1));

    let all_out = slopzero(td_round.path(), &["--study", "all", "--format", "json"]);
    assert_eq!(code(&all_out), 0);
    let all_json: Value = serde_json::from_slice(&all_out.stdout).unwrap();
    assert!(all_json["cases"].as_array().unwrap().iter().any(|c| c["study"] == "limits"), "expected limits case inside --study all");
}
