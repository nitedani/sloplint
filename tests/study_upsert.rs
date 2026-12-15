//! End-to-end integration tests for `sql-upsert-conflict-truncation` (SQL Upsert Conflict-Action Prover).

mod support;

use serde_json::Value;
use std::path::Path;
use support::{assert_default_cli_proof_rule_roundtrip, commit, default_cli_proof_findings, repo, run_proof_study, write};
use tempfile::TempDir;

const DRIZZLE_INSERT_BROKEN_TS: &str = r#"
import type { SQLiteSyncDialect } from '../dialect';

declare const sql: {
  (strings: TemplateStringsArray, ...values: unknown[]): unknown;
  join(chunks: unknown[], sep?: unknown): unknown;
};

export interface SQLiteInsertConfig {
  table: unknown;
  values: unknown[];
  onConflict?: unknown;
  returning?: unknown;
}

export class SQLiteInsertBase {
  config: SQLiteInsertConfig;
  private dialect: SQLiteSyncDialect;

  constructor(table: unknown, values: unknown[], dialect: SQLiteSyncDialect) {
    this.config = { table, values };
    this.dialect = dialect;
  }

  onConflictDoNothing(config: { target?: unknown; where?: unknown } = {}): this {
    if (config.target === undefined) {
      this.config.onConflict = sql`do nothing`;
    } else {
      const targetSql = Array.isArray(config.target) ? sql`${config.target}` : sql`${[config.target]}`;
      const whereSql = config.where ? sql` where ${config.where}` : sql``;
      this.config.onConflict = sql`${targetSql} do nothing${whereSql}`;
    }
    return this;
  }

  onConflictDoUpdate(config: { target: unknown; set: Record<string, unknown>; where?: unknown }): this {
    const whereSql = config.where ? sql` where ${config.where}` : undefined;
    const targetSql = Array.isArray(config.target) ? sql`${config.target}` : sql`${[config.target]}`;
    const setSql = this.dialect.buildUpdateSet(this.config.table, config.set);
    this.config.onConflict = sql`${targetSql} do update set ${setSql}${whereSql}`;
    return this;
  }

  getSQL(): unknown {
    return this.dialect.buildInsertQuery(this.config);
  }
}
"#;

const DRIZZLE_DIALECT_BROKEN_TS: &str = r#"
import type { SQLiteInsertConfig } from './query-builders/insert';

declare const sql: {
  (strings: TemplateStringsArray, ...values: unknown[]): unknown;
  join(chunks: unknown[], sep?: unknown): unknown;
};

export class SQLiteSyncDialect {
  buildUpdateSet(_table: unknown, set: Record<string, unknown>): unknown {
    return sql`${set}`;
  }

  buildInsertQuery({ table, values, onConflict, returning }: SQLiteInsertConfig): unknown {
    const valuesSql = sql.join(values);
    const returningSql = returning ? sql` returning ${returning}` : undefined;
    const onConflictSql = onConflict ? sql` on conflict ${onConflict}` : undefined;
    return sql`insert into ${table} values ${valuesSql}${onConflictSql}${returningSql}`;
  }
}
"#;

const DRIZZLE_INSERT_FIXED_TS: &str = r#"
import type { SQLiteSyncDialect } from '../dialect';

declare const sql: {
  (strings: TemplateStringsArray, ...values: unknown[]): unknown;
  join(chunks: unknown[], sep?: unknown): unknown;
};

export interface SQLiteInsertConfig {
  table: unknown;
  values: unknown[];
  onConflict?: unknown[];
  returning?: unknown;
}

export class SQLiteInsertBase {
  config: SQLiteInsertConfig;
  private dialect: SQLiteSyncDialect;

  constructor(table: unknown, values: unknown[], dialect: SQLiteSyncDialect) {
    this.config = { table, values };
    this.dialect = dialect;
  }

  onConflictDoNothing(config: { target?: unknown; where?: unknown } = {}): this {
    if (!this.config.onConflict) this.config.onConflict = [];

    if (config.target === undefined) {
      this.config.onConflict.push(sql` on conflict do nothing`);
    } else {
      const targetSql = Array.isArray(config.target) ? sql`${config.target}` : sql`${[config.target]}`;
      const whereSql = config.where ? sql` where ${config.where}` : sql``;
      this.config.onConflict.push(sql` on conflict ${targetSql} do nothing${whereSql}`);
    }
    return this;
  }

  onConflictDoUpdate(config: { target: unknown; set: Record<string, unknown>; where?: unknown }): this {
    if (!this.config.onConflict) this.config.onConflict = [];

    const whereSql = config.where ? sql` where ${config.where}` : undefined;
    const targetSql = Array.isArray(config.target) ? sql`${config.target}` : sql`${[config.target]}`;
    const setSql = this.dialect.buildUpdateSet(this.config.table, config.set);
    this.config.onConflict.push(sql` on conflict ${targetSql} do update set ${setSql}${whereSql}`);
    return this;
  }

  getSQL(): unknown {
    return this.dialect.buildInsertQuery(this.config);
  }
}
"#;

const DRIZZLE_DIALECT_FIXED_TS: &str = r#"
import type { SQLiteInsertConfig } from './query-builders/insert';

declare const sql: {
  (strings: TemplateStringsArray, ...values: unknown[]): unknown;
  join(chunks: unknown[], sep?: unknown): unknown;
};

export class SQLiteSyncDialect {
  buildUpdateSet(_table: unknown, set: Record<string, unknown>): unknown {
    return sql`${set}`;
  }

  buildInsertQuery({ table, values, onConflict, returning }: SQLiteInsertConfig): unknown {
    const valuesSql = sql.join(values);
    const returningSql = returning ? sql` returning ${returning}` : undefined;
    const onConflictSql = onConflict?.length ? sql.join(onConflict) : undefined;
    return sql`insert into ${table} values ${valuesSql}${onConflictSql}${returningSql}`;
  }
}
"#;

const DRIZZLE_DIALECT_REVERSED_TARGETED_TS: &str = r#"
import type { SQLiteInsertConfig } from './query-builders/insert';

declare const sql: {
  (strings: TemplateStringsArray, ...values: unknown[]): unknown;
  join(chunks: unknown[], sep?: unknown): unknown;
};

export class SQLiteSyncDialect {
  buildUpdateSet(_table: unknown, set: Record<string, unknown>): unknown {
    return sql`${set}`;
  }

  buildInsertQuery({ table, values, onConflict, returning }: SQLiteInsertConfig): unknown {
    const valuesSql = sql.join(values);
    const returningSql = returning ? sql` returning ${returning}` : undefined;
    let onConflictSql: unknown = undefined;
    if (onConflict?.length) {
      const targeted = onConflict.filter((c) => c !== 'fallback');
      const fallback = onConflict.filter((c) => c === 'fallback');
      const ordered = [...targeted.reverse(), ...fallback];
      onConflictSql = sql.join(ordered);
    }
    return sql`insert into ${table} values ${valuesSql}${onConflictSql}${returningSql}`;
  }
}
"#;

const DRIZZLE_DIALECT_REVERSED_ALL_TS: &str = r#"
import type { SQLiteInsertConfig } from './query-builders/insert';

declare const sql: {
  (strings: TemplateStringsArray, ...values: unknown[]): unknown;
  join(chunks: unknown[], sep?: unknown): unknown;
};

export class SQLiteSyncDialect {
  buildUpdateSet(_table: unknown, set: Record<string, unknown>): unknown {
    return sql`${set}`;
  }

  buildInsertQuery({ table, values, onConflict, returning }: SQLiteInsertConfig): unknown {
    const valuesSql = sql.join(values);
    const returningSql = returning ? sql` returning ${returning}` : undefined;
    const onConflictSql = onConflict?.length ? sql.join([...onConflict].reverse()) : undefined;
    return sql`insert into ${table} values ${valuesSql}${onConflictSql}${returningSql}`;
  }
}
"#;

const RENAMED_WRITER_BROKEN_TS: &str = r#"
import type { QueryRenderer } from './renderer';

declare const q: {
  (strings: TemplateStringsArray, ...values: unknown[]): unknown;
  join(chunks: unknown[]): unknown;
};

export interface WritePlan {
  relation: unknown;
  rows: unknown[];
  collisionHandlers?: unknown;
}

export class RowInserter {
  private plan: WritePlan;
  private renderer: QueryRenderer;

  constructor(relation: unknown, rows: unknown[], renderer: QueryRenderer) {
    this.plan = { relation, rows };
    this.renderer = renderer;
  }

  ignoreCollision(opts: { keys?: unknown } = {}): this {
    if (opts.keys === undefined) {
      this.plan.collisionHandlers = q`do nothing`;
    } else {
      const keyFrag = Array.isArray(opts.keys) ? q`${opts.keys}` : q`${[opts.keys]}`;
      this.plan.collisionHandlers = q`${keyFrag} do nothing`;
    }
    return this;
  }

  mergeCollision(opts: { keys: unknown; set: Record<string, unknown> }): this {
    const keyFrag = Array.isArray(opts.keys) ? q`${opts.keys}` : q`${[opts.keys]}`;
    const patchFrag = q`${opts.set}`;
    this.plan.collisionHandlers = q`${keyFrag} do update set ${patchFrag}`;
    return this;
  }

  compileQuery(): unknown {
    return this.renderer.formatInsert(this.plan);
  }
}
"#;

const RENAMED_RENDERER_BROKEN_TS: &str = r#"
import type { WritePlan } from './writer';

declare const q: {
  (strings: TemplateStringsArray, ...values: unknown[]): unknown;
  join(chunks: unknown[]): unknown;
};

export class QueryRenderer {
  formatInsert(plan: WritePlan): unknown {
    const body = q.join(plan.rows);
    const tail = plan.collisionHandlers ? q` on conflict ${plan.collisionHandlers}` : undefined;
    return q`insert into ${plan.relation} values ${body}${tail}`;
  }
}
"#;

const RENAMED_WRITER_FIXED_TS: &str = r#"
import type { QueryRenderer } from './renderer';

declare const q: {
  (strings: TemplateStringsArray, ...values: unknown[]): unknown;
  join(chunks: unknown[]): unknown;
};

export interface WritePlan {
  relation: unknown;
  rows: unknown[];
  collisionHandlers?: unknown[];
}

export class RowInserter {
  private plan: WritePlan;
  private renderer: QueryRenderer;

  constructor(relation: unknown, rows: unknown[], renderer: QueryRenderer) {
    this.plan = { relation, rows };
    this.renderer = renderer;
  }

  ignoreCollision(opts: { keys?: unknown } = {}): this {
    if (!this.plan.collisionHandlers) this.plan.collisionHandlers = [];
    if (opts.keys === undefined) {
      this.plan.collisionHandlers.push(q` on conflict do nothing`);
    } else {
      const keyFrag = Array.isArray(opts.keys) ? q`${opts.keys}` : q`${[opts.keys]}`;
      this.plan.collisionHandlers.push(q` on conflict ${keyFrag} do nothing`);
    }
    return this;
  }

  mergeCollision(opts: { keys: unknown; set: Record<string, unknown> }): this {
    if (!this.plan.collisionHandlers) this.plan.collisionHandlers = [];
    const keyFrag = Array.isArray(opts.keys) ? q`${opts.keys}` : q`${[opts.keys]}`;
    const patchFrag = q`${opts.set}`;
    this.plan.collisionHandlers.push(q` on conflict ${keyFrag} do update set ${patchFrag}`);
    return this;
  }

  compileQuery(): unknown {
    return this.renderer.formatInsert(this.plan);
  }
}
"#;

const RENAMED_RENDERER_FIXED_TS: &str = r#"
import type { WritePlan } from './writer';

declare const q: {
  (strings: TemplateStringsArray, ...values: unknown[]): unknown;
  join(chunks: unknown[]): unknown;
};

export class QueryRenderer {
  formatInsert(plan: WritePlan): unknown {
    const body = q.join(plan.rows);
    const tail = plan.collisionHandlers?.length ? q.join(plan.collisionHandlers) : undefined;
    return q`insert into ${plan.relation} values ${body}${tail}`;
  }
}
"#;

fn metric<'a>(case: &'a Value, key: &str) -> Option<&'a str> {
    case["summary_metrics"].as_array()?.iter().find_map(|pair| {
        let arr = pair.as_array()?;
        (arr.first()?.as_str()? == key).then(|| arr.get(1)?.as_str())?
    })
}

fn run_upsert(dir: &Path, diff: Option<&str>) -> Value {
    run_proof_study(dir, "upsert", diff)
}

fn write_drizzle_fixture(dir: &Path, insert_src: &str, dialect_src: &str) {
    write(dir, "package.json", r#"{"name":"upsert-fixture","private":true,"type":"module"}"#);
    write(dir, "src/sqlite-core/query-builders/insert.ts", insert_src);
    write(dir, "src/sqlite-core/dialect.ts", dialect_src);
}

#[test]
fn drizzle_shape_broken_fixed_and_reversed_mutations_prove_exact_counts() {
    // 1. Broken overwrite parent: 150/158 truncated, 588/1264 changed, 192 unhandled, 214/214 clean controls.
    let broken_dir = TempDir::new().unwrap();
    write_drizzle_fixture(broken_dir.path(), DRIZZLE_INSERT_BROKEN_TS, DRIZZLE_DIALECT_BROKEN_TS);

    let report = run_upsert(broken_dir.path(), None);
    assert_eq!(report["study"], "upsert");
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected 1 upsert case: {report}");
    let c = &cases[0];
    assert_eq!(c["status"], "witness");
    assert_eq!(c["interactive"], Value::Null);
    assert_eq!(metric(c, "Truncated lists"), Some("150/158"));
    assert_eq!(metric(c, "Changed actions"), Some("588/1264"));
    assert_eq!(metric(c, "Newly unhandled conflicts"), Some("192"));
    assert_eq!(metric(c, "Clean controls"), Some("214/214 clean"));
    let input = c["input"].as_str().unwrap();
    assert!(input.contains("onConflictDoUpdate({ target: A }) followed by onConflictDoNothing()"), "input: {input}");
    assert!(input.contains("conflict mask {A} -> expected update, actual ignore"), "input: {input}");
    assert!(c["source_digests"].as_array().unwrap().len() == 2, "expected both insert.ts and dialect.ts digests: {}", c["source_digests"]);

    // 2. Fixed push + sql.join head: 0/158 truncated, 0/1264 changed, 0 unhandled, ExhaustiveWithinScope.
    let fixed_dir = TempDir::new().unwrap();
    write_drizzle_fixture(fixed_dir.path(), DRIZZLE_INSERT_FIXED_TS, DRIZZLE_DIALECT_FIXED_TS);

    let fix_report = run_upsert(fixed_dir.path(), None);
    let fix_cases = fix_report["cases"].as_array().unwrap();
    assert_eq!(fix_cases.len(), 1, "fixed report: {fix_report}");
    let fc = &fix_cases[0];
    assert_eq!(fc["status"], "exhaustive_within_scope");
    assert_eq!(metric(fc, "Truncated lists"), Some("0/158"));
    assert_eq!(metric(fc, "Changed actions"), Some("0/1264"));
    assert_eq!(metric(fc, "Newly unhandled conflicts"), Some("0"));
    assert_eq!(metric(fc, "Clean controls"), Some("214/214 clean"));

    // 3. Reversed-order targeted join mutation (keeps fallback last): 360/1264 changed actions -> Witness.
    let rev_targeted_dir = TempDir::new().unwrap();
    write_drizzle_fixture(rev_targeted_dir.path(), DRIZZLE_INSERT_FIXED_TS, DRIZZLE_DIALECT_REVERSED_TARGETED_TS);

    let rev_report = run_upsert(rev_targeted_dir.path(), None);
    let rev_cases = rev_report["cases"].as_array().unwrap();
    assert_eq!(rev_cases.len(), 1, "rev targeted report: {rev_report}");
    let rc = &rev_cases[0];
    assert_eq!(rc["status"], "witness");
    assert_eq!(metric(rc, "Truncated lists"), Some("0/158"));
    assert_eq!(metric(rc, "Changed actions"), Some("360/1264"));
    assert_eq!(metric(rc, "Newly unhandled conflicts"), Some("0"));
    assert_eq!(metric(rc, "Clean controls"), Some("214/214 clean"));

    // 4. Reversed-order full join mutation (`sql.join([...onConflict].reverse())`): 432/1264 changed actions -> Witness.
    let rev_all_dir = TempDir::new().unwrap();
    write_drizzle_fixture(rev_all_dir.path(), DRIZZLE_INSERT_FIXED_TS, DRIZZLE_DIALECT_REVERSED_ALL_TS);

    let rev_all_report = run_upsert(rev_all_dir.path(), None);
    let rac = &rev_all_report["cases"][0];
    assert_eq!(rac["status"], "witness");
    assert_eq!(metric(rac, "Truncated lists"), Some("0/158"));
    assert_eq!(metric(rac, "Changed actions"), Some("432/1264"));
    assert_eq!(metric(rac, "Clean controls"), Some("214/214 clean"));
}

#[test]
fn renamed_classes_methods_slots_and_files_preserve_exact_verdict() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"renamed-upsert","private":true,"type":"module"}"#);
    write(td.path(), "src/writer.ts", RENAMED_WRITER_BROKEN_TS);
    write(td.path(), "src/renderer.ts", RENAMED_RENDERER_BROKEN_TS);

    let broken = run_upsert(td.path(), None);
    let cases = broken["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "renamed broken: {broken}");
    assert_eq!(cases[0]["status"], "witness");
    assert_eq!(metric(&cases[0], "Truncated lists"), Some("150/158"));
    assert_eq!(metric(&cases[0], "Changed actions"), Some("588/1264"));
    assert_eq!(metric(&cases[0], "Newly unhandled conflicts"), Some("192"));
    assert_eq!(metric(&cases[0], "Clean controls"), Some("214/214 clean"));
    assert!(
        cases[0]["input"].as_str().unwrap().contains("mergeCollision({ target: A }) followed by ignoreCollision()"),
        "expected renamed method names in witness: {}",
        cases[0]["input"]
    );

    write(td.path(), "src/writer.ts", RENAMED_WRITER_FIXED_TS);
    write(td.path(), "src/renderer.ts", RENAMED_RENDERER_FIXED_TS);
    let fixed = run_upsert(td.path(), None);
    let fix_cases = fixed["cases"].as_array().unwrap();
    assert_eq!(fix_cases.len(), 1, "renamed fixed: {fixed}");
    assert_eq!(fix_cases[0]["status"], "exhaustive_within_scope");
    assert_eq!(metric(&fix_cases[0], "Truncated lists"), Some("0/158"));
    assert_eq!(metric(&fix_cases[0], "Changed actions"), Some("0/1264"));
}

#[test]
fn non_chainable_deliberate_replace_and_unmodeled_apis_return_clean_or_unknown() {
    // 1. Non-chainable void mutators -> clean (0 cases).
    let void_dir = TempDir::new().unwrap();
    write(void_dir.path(), "package.json", r#"{"name":"void-mutator","private":true,"type":"module"}"#);
    write(
        void_dir.path(),
        "src/mutator.ts",
        r#"
declare const sql: (strings: TemplateStringsArray, ...v: unknown[]) => unknown;
export class StatementMutator {
  config: { onConflict?: unknown } = {};
  applyIgnore(target?: unknown): void {
    this.config.onConflict = target ? sql`${target} do nothing` : sql`do nothing`;
  }
  applyUpdate(target: unknown, set: unknown): void {
    this.config.onConflict = sql`${target} do update set ${set}`;
  }
  build(): unknown {
    return sql`insert into t values (1) on conflict ${this.config.onConflict}`;
  }
}
"#,
    );
    let void_rep = run_upsert(void_dir.path(), None);
    assert_eq!(void_rep["cases"], serde_json::json!([]));

    // 2. Deliberate replacement API (`setConflict*` / `replaceConflict*`) -> Unknown.
    let replace_dir = TempDir::new().unwrap();
    write(replace_dir.path(), "package.json", r#"{"name":"replace-api","private":true,"type":"module"}"#);
    write(
        replace_dir.path(),
        "src/replace.ts",
        r#"
declare const sql: (strings: TemplateStringsArray, ...v: unknown[]) => unknown;
export class UpsertBuilder {
  config: { onConflict?: unknown } = {};
  setConflictIgnore(target?: unknown): this {
    this.config.onConflict = target ? sql`${target} do nothing` : sql`do nothing`;
    return this;
  }
  replaceConflictUpdate(target: unknown, set: unknown): this {
    this.config.onConflict = sql`${target} do update set ${set}`;
    return this;
  }
  build(): unknown {
    return sql`insert into t values (1) on conflict ${this.config.onConflict}`;
  }
}
"#,
    );
    let rep_res = run_upsert(replace_dir.path(), None);
    assert_eq!(rep_res["cases"][0]["status"], "unknown", "{rep_res}");
    assert!(
        rep_res["cases"][0]["unknown_reason"].as_str().unwrap().contains("deliberate replacement API"),
        "expected deliberate replacement API reason: {rep_res}"
    );

    // 3. Uncontrolled raw SQL interpolation -> Unknown.
    let raw_dir = TempDir::new().unwrap();
    write(raw_dir.path(), "package.json", r#"{"name":"raw-sql","private":true,"type":"module"}"#);
    write(
        raw_dir.path(),
        "src/raw.ts",
        r#"
declare const sql: { (s: TemplateStringsArray, ...v: unknown[]): unknown; raw(s: string): unknown };
export class RawUpsertBuilder {
  config: { onConflict?: unknown } = {};
  onConflictIgnore(target?: string): this {
    this.config.onConflict = sql.raw(`on conflict ${target ?? ''} do nothing`);
    return this;
  }
  onConflictUpdate(target: string, setExpr: string): this {
    this.config.onConflict = sql.raw(`on conflict (${target}) do update set ${setExpr}`);
    return this;
  }
  build(): unknown {
    return sql`insert into t values (1) ${this.config.onConflict}`;
  }
}
"#,
    );
    let raw_res = run_upsert(raw_dir.path(), None);
    assert_eq!(raw_res["cases"][0]["status"], "unknown", "{raw_res}");
    assert!(raw_res["cases"][0]["unknown_reason"].as_str().unwrap().contains("raw SQL"), "expected raw SQL reason: {raw_res}");

    // 4. Overlapping named constraint (`ON CONSTRAINT`) -> Unknown.
    let constraint_dir = TempDir::new().unwrap();
    write(constraint_dir.path(), "package.json", r#"{"name":"constraint-api","private":true,"type":"module"}"#);
    write(
        constraint_dir.path(),
        "src/constraint.ts",
        r#"
declare const sql: (s: TemplateStringsArray, ...v: unknown[]) => unknown;
export class NamedConstraintBuilder {
  config: { onConflict?: unknown } = {};
  ignoreConstraint(name: string): this {
    this.config.onConflict = sql`on constraint ${name} do nothing`;
    return this;
  }
  updateConstraint(name: string, set: unknown): this {
    this.config.onConflict = sql`on constraint ${name} do update set ${set}`;
    return this;
  }
  build(): unknown {
    return sql`insert into t values (1) on conflict ${this.config.onConflict}`;
  }
}
"#,
    );
    let con_res = run_upsert(constraint_dir.path(), None);
    assert_eq!(con_res["cases"][0]["status"], "unknown", "{con_res}");
    assert!(con_res["cases"][0]["unknown_reason"].as_str().unwrap().contains("ON CONSTRAINT"), "expected ON CONSTRAINT reason: {con_res}");

    // 5. Redundant-only targetless ignore builder -> ExhaustiveWithinScope (0 behavioral differences).
    let redundant_dir = TempDir::new().unwrap();
    write(redundant_dir.path(), "package.json", r#"{"name":"redundant-only","private":true,"type":"module"}"#);
    write(
        redundant_dir.path(),
        "src/redundant.ts",
        r#"
declare const sql: (s: TemplateStringsArray, ...v: unknown[]) => unknown;
export class TargetlessOnlyBuilder {
  config: { onConflict?: unknown } = {};
  ignoreDuplicates(): this {
    this.config.onConflict = sql`do nothing`;
    return this;
  }
  skipConflicts(): this {
    this.config.onConflict = sql`do nothing`;
    return this;
  }
  build(): unknown {
    return sql`insert into t values (1) on conflict ${this.config.onConflict}`;
  }
}
"#,
    );
    let red_res = run_upsert(redundant_dir.path(), None);
    assert_eq!(red_res["cases"][0]["status"], "exhaustive_within_scope", "{red_res}");
    assert_eq!(metric(&red_res["cases"][0], "Changed actions"), Some("0/24"));

    // 6. Factory-object fluent builder (non-class) proves overwrite witness.
    let factory_dir = TempDir::new().unwrap();
    write(factory_dir.path(), "package.json", r#"{"name":"factory-builder","private":true,"type":"module"}"#);
    write(
        factory_dir.path(),
        "src/factory.ts",
        r#"
declare const sql: (s: TemplateStringsArray, ...v: unknown[]) => unknown;
export function createUpsert() {
  const cfg: { onConflict?: unknown } = {};
  const builder = {
    skipOnConflict(opts: { target?: unknown } = {}) {
      cfg.onConflict = opts.target === undefined ? sql`do nothing` : sql`${opts.target} do nothing`;
      return builder;
    },
    updateOnConflict(opts: { target: unknown; set: unknown }) {
      cfg.onConflict = sql`${opts.target} do update set ${opts.set}`;
      return builder;
    },
    toSQL() {
      return sql`insert into t values (1) on conflict ${cfg.onConflict}`;
    },
  };
  return builder;
}
"#,
    );
    let fac_res = run_upsert(factory_dir.path(), None);
    assert_eq!(fac_res["cases"].as_array().unwrap().len(), 1, "{fac_res}");
    assert_eq!(fac_res["cases"][0]["status"], "witness", "{fac_res}");
    assert_eq!(metric(&fac_res["cases"][0], "Truncated lists"), Some("150/158"));
    assert_eq!(metric(&fac_res["cases"][0], "Changed actions"), Some("588/1264"));
}

#[test]
fn diff_contrast_shows_resolution_and_regression() {
    // Broken base -> fixed head (resolved: 150/158 -> 0/158, 588 -> 0, unhandled 192 -> 0).
    let td = repo(&[
        ("package.json", r#"{"name":"diff-upsert","private":true,"type":"module"}"#),
        ("src/sqlite-core/query-builders/insert.ts", DRIZZLE_INSERT_BROKEN_TS),
        ("src/sqlite-core/dialect.ts", DRIZZLE_DIALECT_BROKEN_TS),
    ]);
    write(td.path(), "src/sqlite-core/query-builders/insert.ts", DRIZZLE_INSERT_FIXED_TS);
    write(td.path(), "src/sqlite-core/dialect.ts", DRIZZLE_DIALECT_FIXED_TS);
    commit(td.path(), "fix sqlite chained onConflict clauses");

    let report = run_upsert(td.path(), Some("HEAD~1..HEAD"));
    assert!(report["base"].is_string());
    assert!(report["head"].is_string());
    let c = &report["cases"][0];
    assert_eq!(c["status"], "exhaustive_within_scope");
    let diff = metric(c, "Diff contrast").expect("Diff contrast metric");
    assert!(diff.contains("resolved"), "expected resolved diff contrast: {diff}");
    assert!(diff.contains("150/158"), "expected base truncated count: {diff}");
    assert!(diff.contains("588 -> 0"), "expected changed actions delta: {diff}");
    assert!(diff.contains("192 -> 0"), "expected unhandled conflicts delta: {diff}");

    // Fixed base -> broken head (regression: 0/158 -> 150/158, 0 -> 588).
    write(td.path(), "src/sqlite-core/query-builders/insert.ts", DRIZZLE_INSERT_BROKEN_TS);
    write(td.path(), "src/sqlite-core/dialect.ts", DRIZZLE_DIALECT_BROKEN_TS);
    commit(td.path(), "regress chained onConflict clauses");

    let reg_report = run_upsert(td.path(), Some("HEAD~1..HEAD"));
    let rc = &reg_report["cases"][0];
    assert_eq!(rc["status"], "witness");
    let reg_diff = metric(rc, "Diff contrast").expect("Diff contrast metric");
    assert!(reg_diff.contains("regression"), "expected regression diff contrast: {reg_diff}");
    assert!(reg_diff.contains("0 -> 588"), "expected regression delta: {reg_diff}");
}

#[test]
fn default_cli_formats_clean_fix_and_thread_determinism() {
    let td = TempDir::new().unwrap();
    write_drizzle_fixture(td.path(), DRIZZLE_INSERT_BROKEN_TS, DRIZZLE_DIALECT_BROKEN_TS);
    assert_default_cli_proof_rule_roundtrip(td.path(), "sql-upsert-conflict-truncation", None);

    let td_ok = TempDir::new().unwrap();
    write_drizzle_fixture(td_ok.path(), DRIZZLE_INSERT_FIXED_TS, DRIZZLE_DIALECT_FIXED_TS);
    let (_, fixed_findings) = default_cli_proof_findings(td_ok.path(), "sql-upsert-conflict-truncation", None);
    assert!(fixed_findings.is_empty(), "expected 0 findings on fixed code: {fixed_findings:?}");
}
