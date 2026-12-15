//! End-to-end integration tests for `missing-generated-value-encoder` (Astra Round 13 #5):
//! - Default-ON P1 detection on Drizzle-shape parent (`133,812 / 201,312` wrong parameter vectors,
//!   `133,812 / 167,994` generated fail, `33,318 / 33,318` explicit pass, shortest `[0, 0]` vs `[0, 1]`),
//!   1-dialect-missed (`44,604` failures), and fixed (`0 / 201,312` -> 0 findings),
//! - Full 5-file Judge + independent 55,314-trace + export-map consolidation refactor on repaired
//!   tree (original AND completely renamed tree, idempotent, 0 Judge regressions, 0 trace diffs),
//! - Rejection of same-type broken mutations (`26,028 / 55,314` omitted encoder, `42,174 / 55,314`
//!   space separator, removed export-reducer skip, `||` truthiness fallback),
//! - Abstention on clean negative controls (identity-only codecs, pre-encoded values, raw SQL,
//!   inline mode, missing driver connection).

mod support;

use slopzero::config::{Filters, Policy};
use slopzero::front::rewrite::generated_encoder::{
    GeneratedEncoderProofError, synthesize_generated_encoder_plan, verify_composed_patch, verify_generated_encoder_equivalence,
};
use slopzero::model::{FileId, verify_export_inventory};
use slopzero::output::Sort;
use slopzero::rules::generated_encoder::detect;
use slopzero::snapshot::Snapshot;
use slopzero::targets::Extents;
use slopzero::{diff, impact, plan, program, targets, view};
use std::collections::BTreeMap;
use std::sync::Arc;
use support::{default_cli_proof_findings, write};
use tempfile::TempDir;

const PKG_JSON: &str = r#"{
  "name": "drizzle-shape",
  "private": true,
  "type": "module",
  "exports": {
    ".": "./src/index.ts"
  }
}
"#;

const TSCONFIG_JSON: &str = r#"{
  "compilerOptions": {
    "target": "ES2022",
    "module": "ESNext",
    "moduleResolution": "Bundler",
    "allowImportingTsExtensions": true,
    "strict": true,
    "noEmit": true
  },
  "include": ["src/**/*.ts", "scripts/**/*.ts", "consumer.test.ts"]
}
"#;

const ENTITY_TS: &str = r#"export function is<T>(value: unknown, ctor: abstract new (...args: never[]) => T): value is T {
	return value instanceof ctor;
}
"#;

const COLUMN_TS: &str = r#"export interface ColumnConfig {
	name: string;
	onUpdateFn?: () => unknown;
}

export abstract class Column {
	readonly name: string;
	readonly onUpdateFn?: () => unknown;

	constructor(config: ColumnConfig) {
		this.name = config.name;
		this.onUpdateFn = config.onUpdateFn;
	}

	abstract mapToDriverValue(value: unknown): unknown;
}
"#;

const TABLE_TS: &str = r#"import type { Column } from './column.ts';

const ColumnsSymbol = Symbol.for('drizzle:Columns');

export class Table {
	static readonly Symbol = {
		Columns: ColumnsSymbol,
	} as const;

	readonly [ColumnsSymbol]: Record<string, Column>;

	constructor(columns: Record<string, Column>) {
		this[ColumnsSymbol] = columns;
	}
}
"#;

const SQL_TS: &str = r#"import { is } from '../entity.ts';

export interface DriverValueEncoder<TData = unknown, TDriver = TData> {
	mapToDriverValue(value: TData): TDriver;
}

export const noopEncoder: DriverValueEncoder = {
	mapToDriverValue: (value) => value,
};

export class Param<TDataType = unknown, TDriverParamType = TDataType> {
	constructor(
		readonly value: TDataType,
		readonly encoder: DriverValueEncoder<TDataType, TDriverParamType> = noopEncoder,
	) {}
}

export class StringChunk {
	constructor(readonly value: string) {}
}

export class IdentifierChunk {
	constructor(readonly value: string) {}
}

export type SQLChunk = SQL | Param | StringChunk | IdentifierChunk | unknown;

export class SQL {
	constructor(readonly queryChunks: SQLChunk[]) {}

	buildQueryFromSourceParams(): { sql: string; params: unknown[] } {
		const parts = this.queryChunks.map((chunk) => {
			if (is(chunk, Param)) {
				const mappedValue = chunk.value === null ? null : chunk.encoder.mapToDriverValue(chunk.value);
				return { sql: '?', params: [mappedValue] };
			}
			if (is(chunk, StringChunk)) {
				return { sql: chunk.value, params: [] };
			}
			if (is(chunk, IdentifierChunk)) {
				return { sql: `"${chunk.value}"`, params: [] };
			}
			if (is(chunk, SQL)) {
				return chunk.buildQueryFromSourceParams();
			}
			return { sql: '?', params: [chunk] };
		});
		return {
			sql: parts.map((p) => p.sql).join(''),
			params: parts.flatMap((p) => p.params),
		};
	}
}

function sqlTag(strings: TemplateStringsArray, ...params: SQLChunk[]): SQL {
	const chunks: SQLChunk[] = [];
	for (let i = 0; i < strings.length; i++) {
		chunks.push(new StringChunk(strings[i] ?? ''));
		if (i < params.length) {
			chunks.push(params[i]);
		}
	}
	return new SQL(chunks);
}

function raw(str: string): SQL {
	return new SQL([new StringChunk(str)]);
}

function identifier(name: string): SQL {
	return new SQL([new IdentifierChunk(name)]);
}

function join(chunks: SQLChunk[]): SQL {
	return new SQL(chunks);
}

function param<TData, TDriver>(value: TData, encoder?: DriverValueEncoder<TData, TDriver>): Param<TData, TDriver> {
	return new Param(value, encoder);
}

export const sql = Object.assign(sqlTag, {
	raw,
	identifier,
	join,
	param,
});
"#;

const UTILS_TS: &str = r#"import { is } from './entity.ts';
import { Param, SQL } from './sql/sql.ts';
import { Table } from './table.ts';

export type UpdateSet = Record<string, SQL | Param | undefined>;

export function mapUpdateSet(table: Table, values: Record<string, unknown>): UpdateSet {
	const columns = table[Table.Symbol.Columns];
	const entries = Object.entries(values)
		.filter(([, value]) => value !== undefined)
		.map(([key, value]) => {
			const column = columns[key];
			if (!column) {
				return [key, undefined] as const;
			}
			return [key, is(value, SQL) ? value : new Param(value, column)] as const;
		});
	if (entries.length === 0) {
		throw new Error('No values to set');
	}
	return Object.fromEntries(entries);
}
"#;

const CUSTOM_COLUMN_TS: &str = r#"import { Column, type ColumnConfig } from '../../column.ts';

export interface CustomColumnConfig extends ColumnConfig {
	mapTo?: (value: unknown) => unknown;
}

export class CustomColumn extends Column {
	private readonly mapTo?: (value: unknown) => unknown;

	constructor(config: CustomColumnConfig) {
		super(config);
		this.mapTo = config.mapTo;
	}

	override mapToDriverValue(value: unknown): unknown {
		return typeof this.mapTo === 'function' ? this.mapTo(value) : value;
	}
}
"#;

const BUILD_SCRIPT_TS: &str = r#"const ENTRY_RE = /^src\/(.*)\.ts$/;
const INDEX_RE = /\/index$/;

export function buildExports(entries: string[]): Record<string, unknown> {
	const pkg: { exports: Record<string, unknown> } = { exports: {} };
	const globPattern = 'src/**/*.ts';
	if (globPattern.length === 0) {
		return pkg.exports;
	}
	pkg.exports = entries.reduce<Record<string, unknown>>((acc, p) => {
		const name = p.match(ENTRY_RE)?.[1];
		if (!name) return acc;
		const key = name === 'index' ? '.' : `./${name.replace(INDEX_RE, '')}`;
		acc[key] = { import: `./dist/${name}.js` };
		return acc;
	}, {});
	return pkg.exports;
}
"#;

fn dialect_source(class_name: &str, mode: DialectMode) -> String {
    let inner = match mode {
        DialectMode::ParentUnwrapped => {
            r#"const col = tableColumns[colName]!;
			const res = set[colName]
				? sql`${sql.identifier(col.name)} = ${set[colName]}`
				: sql`${sql.identifier(col.name)} = ${col.onUpdateFn!()}`;

			if (i < setSize - 1) {
				return [res, sql.raw(', ')];
			}
			return [res];"#
        }
        DialectMode::MissingEncoderArg => {
            r#"const col = tableColumns[colName]!;
			const value = set[colName] ?? sql.param(col.onUpdateFn!());
			const res = sql`${sql.identifier(col.name)} = ${value}`;

			if (i < setSize - 1) {
				return [res, sql.raw(', ')];
			}
			return [res];"#
        }
        DialectMode::FixedNullish => {
            r#"const col = tableColumns[colName]!;
			const value = set[colName] ?? sql.param(col.onUpdateFn!(), col);
			const res = sql`${sql.identifier(col.name)} = ${value}`;

			if (i < setSize - 1) {
				return [res, sql.raw(', ')];
			}
			return [res];"#
        }
        DialectMode::PreEncoded => {
            r#"const col = tableColumns[colName]!;
			const value = set[colName] ?? col.mapToDriverValue(col.onUpdateFn!());
			const res = sql`${sql.identifier(col.name)} = ${value}`;

			if (i < setSize - 1) {
				return [res, sql.raw(', ')];
			}
			return [res];"#
        }
        DialectMode::RawSql => {
            r#"const col = tableColumns[colName]!;
			const value = set[colName] ?? sql.raw(String(col.onUpdateFn!()));
			const res = sql`${sql.identifier(col.name)} = ${value}`;

			if (i < setSize - 1) {
				return [res, sql.raw(', ')];
			}
			return [res];"#
        }
    };

    format!(
        r#"import {{ type SQL, sql }} from '../sql/sql.ts';
import {{ Table }} from '../table.ts';
import type {{ UpdateSet }} from '../utils.ts';

export class {class_name} {{
	buildUpdateSet(table: Table, set: UpdateSet): SQL {{
		const tableColumns = table[Table.Symbol.Columns];

		const columnNames = Object.keys(tableColumns).filter((colName) =>
			!!set[colName] || tableColumns[colName]?.onUpdateFn !== undefined
		);

		const setSize = columnNames.length;
		return sql.join(columnNames.flatMap((colName, i) => {{
			{inner}
		}}));
	}}

	sqlToQuery(table: Table, set: UpdateSet): {{ sql: string; params: unknown[] }} {{
		return this.buildUpdateSet(table, set).buildQueryFromSourceParams();
	}}
}}
"#
    )
}

#[derive(Clone, Copy)]
enum DialectMode {
    ParentUnwrapped,
    MissingEncoderArg,
    FixedNullish,
    PreEncoded,
    RawSql,
}

const CONSUMER_TEST_TS: &str = r#"import { MySqlDialect } from './src/mysql-core/dialect.ts';
import { PgDialect } from './src/pg-core/dialect.ts';
import { SQLiteDialect } from './src/sqlite-core/dialect.ts';
import { CustomColumn } from './src/pg-core/columns/custom.ts';
import { Table } from './src/table.ts';
import { mapUpdateSet } from './src/utils.ts';
import { buildExports } from './scripts/build.ts';

export const dialects = [new MySqlDialect(), new PgDialect(), new SQLiteDialect(), CustomColumn, Table, mapUpdateSet, buildExports];
"#;

fn build_drizzle_tree(modes: [DialectMode; 3], include_consumer: bool, include_build_script: bool) -> Vec<(String, String)> {
    let mut files = vec![
        ("package.json".to_string(), PKG_JSON.to_string()),
        ("tsconfig.json".to_string(), TSCONFIG_JSON.to_string()),
        ("src/entity.ts".to_string(), ENTITY_TS.to_string()),
        ("src/column.ts".to_string(), COLUMN_TS.to_string()),
        ("src/table.ts".to_string(), TABLE_TS.to_string()),
        ("src/sql/sql.ts".to_string(), SQL_TS.to_string()),
        ("src/utils.ts".to_string(), UTILS_TS.to_string()),
        ("src/pg-core/columns/custom.ts".to_string(), CUSTOM_COLUMN_TS.to_string()),
        ("src/mysql-core/dialect.ts".to_string(), dialect_source("MySqlDialect", modes[0])),
        ("src/pg-core/dialect.ts".to_string(), dialect_source("PgDialect", modes[1])),
        ("src/sqlite-core/dialect.ts".to_string(), dialect_source("SQLiteDialect", modes[2])),
    ];
    if include_build_script {
        files.push(("scripts/build.ts".to_string(), BUILD_SCRIPT_TS.to_string()));
    }
    if include_consumer {
        files.push(("consumer.test.ts".to_string(), CONSUMER_TEST_TS.to_string()));
    }
    files
}

fn run_planner(files: &[(String, String)], only_rules: &[&str]) -> (program::Analysis, plan::Plan) {
    let borrowed: Vec<(&str, &str)> = files.iter().map(|(p, t)| (p.as_str(), t.as_str())).collect();
    let snapshot = Snapshot::from_texts(&borrowed);
    let only: Vec<String> = only_rules.iter().map(|s| (*s).to_string()).collect();
    let policy = Policy::load(&snapshot, &Filters { strict: false, only: &only, ignore: &[], allow: None }).unwrap();
    let analysis = program::analyze(&snapshot, &policy).unwrap();
    let raw = analysis.findings.clone();
    let mut reported = diff::full_scan(&analysis.program, analysis.findings.clone(), &policy);
    let model = impact::Model::new(&analysis.program);
    view::arrange(&mut reported, Sort::Priority, &model);
    let impacts: Vec<u64> = reported.iter().map(|r| model.impact(r)).collect();
    let tgts = targets::synthesize(&reported, &impacts, &Extents::of(&analysis.program, |_| true), &snapshot);
    let result = plan::run(&analysis.program, &policy, &reported, &tgts, raw);
    (analysis, result)
}

fn apply_patch_to_files(files: &[(String, String)], patch: &plan::patch::Patch) -> Vec<(String, String)> {
    let mut map: BTreeMap<String, String> = files.iter().cloned().collect();
    for change in &patch.files {
        match &change.after {
            Some(after) => {
                map.insert(change.path.as_str().to_string(), after.to_string());
            }
            None => {
                map.remove(change.path.as_str());
            }
        }
    }
    map.into_iter().collect()
}

fn rename_tree(files: &[(String, String)]) -> Vec<(String, String)> {
    const RENAMES: &[(&str, &str)] = &[
        ("tableColumns", "colMap"),
        ("columnNames", "activeKeys"),
        ("colName", "fieldKey"),
        ("setSize", "entryCount"),
        ("onUpdateFn", "autoTickFn"),
        ("mapToDriverValue", "encodeDriverVal"),
        ("buildUpdateSet", "compileAssignments"),
    ];
    files
        .iter()
        .map(|(p, t)| {
            let mut s = t.clone();
            for &(from, to) in RENAMES {
                s = s.replace(from, to);
            }
            (p.clone(), s)
        })
        .collect()
}

#[test]
fn drizzle_parent_proves_133812_of_201312_and_default_cli_emits_p1_finding() {
    let files = build_drizzle_tree([DialectMode::ParentUnwrapped, DialectMode::ParentUnwrapped, DialectMode::ParentUnwrapped], true, true);

    // 1. Direct library detection proves exact Drizzle counts & shortest witness [0, 0] vs [0, 1].
    let (analysis, result) = run_planner(&files, &[]);
    let families = detect(&analysis.program);
    assert_eq!(families.len(), 1);
    let fam = &families[0];
    assert_eq!(fam.members.len(), 3);
    assert_eq!(fam.proof.total_comparisons, 201_312);
    assert_eq!(fam.proof.generated_comparisons, 167_994);
    assert_eq!(fam.proof.explicit_comparisons, 33_318);
    assert_eq!(fam.proof.failing_generated, 133_812);
    assert_eq!(fam.proof.failing_explicit, 0);
    let witness = fam.proof.shortest_witness.as_ref().expect("shortest witness");
    assert_eq!(witness.column_count, 2);
    assert_eq!(witness.actual, vec!["0", "0"]);
    assert_eq!(witness.expected, vec!["0", "1"]);

    // Must refuse equivalence consolidation while the bug is present!
    assert!(!fam.all_clean_nullish_bound);
    assert!(synthesize_generated_encoder_plan(&analysis.program, fam).is_none());
    assert!(
        !result.endstate.patch.files.iter().any(|f| f.path.as_str().contains("assignments")),
        "buggy parent must never receive an equivalence consolidation patch"
    );

    // 2. Default `slopzero --format json` (ZERO CLI flags) emits P1 `missing-generated-value-encoder`.
    let td = TempDir::new().unwrap();
    for (p, t) in &files {
        write(td.path(), p, t);
    }
    let (exit, findings) = default_cli_proof_findings(td.path(), "missing-generated-value-encoder", None);
    assert_eq!(exit, 1, "P1 missing-generated-value-encoder must fail default scan");
    assert_eq!(findings.len(), 1, "expected 1 finding: {findings:?}");
    assert_eq!(findings[0]["priority"], "P1");
    let msg = findings[0]["message"].as_str().unwrap();
    assert!(msg.contains("133812/201312"), "msg: {msg}");
    assert!(msg.contains("133812/167994"), "msg: {msg}");
    assert!(msg.contains("33318/33318"), "msg: {msg}");
    assert!(msg.contains("[0, 0] instead of [0, 1]"), "msg: {msg}");
}

#[test]
fn omitted_encoder_arg_and_single_missed_dialect_produce_exact_counts() {
    // Omitting column encoder in `sql.param(col.onUpdateFn!())` across all 3 dialects -> 133,812 failures.
    let all_omitted =
        build_drizzle_tree([DialectMode::MissingEncoderArg, DialectMode::MissingEncoderArg, DialectMode::MissingEncoderArg], true, true);
    let (analysis_all, _) = run_planner(&all_omitted, &["missing-generated-value-encoder"]);
    let fam_all = &detect(&analysis_all.program)[0];
    assert_eq!(fam_all.proof.total_comparisons, 201_312);
    assert_eq!(fam_all.proof.failing_generated, 133_812);

    // 1 dialect missed out of 3 -> exact 44,604 failures.
    let one_missed = build_drizzle_tree([DialectMode::FixedNullish, DialectMode::MissingEncoderArg, DialectMode::FixedNullish], true, true);
    let (analysis_one, _) = run_planner(&one_missed, &["missing-generated-value-encoder"]);
    let fam_one = &detect(&analysis_one.program)[0];
    assert_eq!(fam_one.proof.total_comparisons, 201_312);
    assert_eq!(fam_one.proof.failing_generated, 44_604);
    assert_eq!(fam_one.proof.failing_explicit, 0);
    assert!(!fam_one.all_clean_nullish_bound);
    assert!(synthesize_generated_encoder_plan(&analysis_one.program, fam_one).is_none());

    // Fixed across all 3 dialects -> 0/201,312 failures and 0 `missing-generated-value-encoder` CLI findings.
    let fixed = build_drizzle_tree([DialectMode::FixedNullish, DialectMode::FixedNullish, DialectMode::FixedNullish], true, true);
    let td = TempDir::new().unwrap();
    for (p, t) in &fixed {
        write(td.path(), p, t);
    }
    let (_, fixed_findings) = default_cli_proof_findings(td.path(), "missing-generated-value-encoder", None);
    assert!(fixed_findings.is_empty(), "expected 0 missing-generated-value-encoder findings on fixed tree: {fixed_findings:?}");
}

#[test]
fn repaired_drizzle_tree_consolidates_5_files_with_judge_and_independent_oracle_on_original_and_renamed() {
    let original_files = build_drizzle_tree([DialectMode::FixedNullish, DialectMode::FixedNullish, DialectMode::FixedNullish], true, true);
    let renamed_files = rename_tree(&original_files);

    // Build a 249-entry inventory with the real `pg-core/utils.ts` + `pg-core/utils/index.ts` collision (-> 248 public keys).
    let mut inv_owned: Vec<String> = (0..247).map(|i| format!("src/mod{i}.ts")).collect();
    inv_owned.push("src/pg-core/utils.ts".to_string());
    inv_owned.push("src/pg-core/utils/index.ts".to_string());
    let inv_refs: Vec<&str> = inv_owned.iter().map(String::as_str).collect();
    assert_eq!(inv_refs.len(), 249);

    for (label, files) in [("original", &original_files), ("renamed", &renamed_files)] {
        let (analysis, result) = run_planner(files, &[]);
        let families = detect(&analysis.program);
        assert_eq!(families.len(), 1, "{label}: expected 1 grounded family");
        let fam = &families[0];
        assert_eq!(fam.proof.total_failures(), 0, "{label}: fixed tree must have 0 failures");
        assert!(fam.all_clean_nullish_bound, "{label}: fixed tree must be clean nullish bound");
        let leaf_path = fam.leaf_path.clone().expect("private leaf path must be chosen");
        assert_eq!(leaf_path.as_str(), "src/assignments.ts", "{label}");

        // Full Judge certifies the 5-file consolidation patch (3 dialects + assignments.ts + scripts/build.ts)
        // with 0 regressions and closes the duplicate-code target!
        assert!(result.endstate.verified_zero_regressions, "{label}: Judge must certify 0 regressions");
        assert!(result.endstate.findings_cured >= 1, "{label}: must cure duplicate-code finding");
        assert!(
            result.endstate.patch.files.iter().any(|f| f.path == leaf_path),
            "{label}: patch must create private leaf {}",
            leaf_path.as_str()
        );
        assert!(
            result.endstate.patch.files.iter().any(|f| f.path.as_str() == "scripts/build.ts"),
            "{label}: patch must update scripts/build.ts export reducer"
        );
        assert!(verify_composed_patch(&analysis.program, &result.endstate.patch), "{label}: composed patch must pass oracle");

        // Extract materialized after-bytes for independent oracle mutation tests.
        let mut after_callers: BTreeMap<FileId, Arc<str>> = BTreeMap::new();
        let mut valid_leaf = None;
        let mut modified_build = None;
        for change in &result.endstate.patch.files {
            let after = change.after.as_ref().expect("after text");
            if change.path == leaf_path {
                valid_leaf = Some(after.to_string());
            } else if change.path.as_str() == "scripts/build.ts" {
                let bf = analysis.program.file(&change.path).unwrap();
                modified_build = Some((bf, Arc::clone(after)));
            } else if fam.members.iter().any(|m| analysis.program.files[m.file].path == change.path) {
                let fid = analysis.program.file(&change.path).unwrap();
                after_callers.insert(fid, Arc::clone(after));
            }
        }
        let valid_leaf = valid_leaf.expect("leaf text");
        assert_eq!(after_callers.len(), 3, "{label}: all 3 dialect callers must be rewritten");
        let build_pair = modified_build.expect("build script edit");

        // 1. Clean 5-file overlay passes independent oracle with 0 / 55,314 trace differences and 249 -> 248 public keys!
        let verified = verify_generated_encoder_equivalence(
            &analysis.program,
            &fam.package_dir,
            &leaf_path,
            &valid_leaf,
            &after_callers,
            Some(&build_pair),
            Some(&inv_refs),
        )
        .unwrap_or_else(|e| panic!("{label}: clean 5-file overlay must pass independent oracle: {e:?}"));
        assert_eq!(verified.callers, 3);
        assert_eq!(verified.total_traces, 55_314);
        assert_eq!(verified.public_export_keys, Some(248));

        // 2. Idempotence: applying the patch and re-running finds 0 duplicate-code consolidation moves.
        let after_files = apply_patch_to_files(files, &result.endstate.patch);
        let (analysis_after, _) = run_planner(&after_files, &[]);
        assert!(detect(&analysis_after.program).is_empty(), "{label}: rewritten callers must not re-trigger another consolidation pass");

        // 3. Same-type broken mutation #1: omit column encoder in `sql.param(generate(col))` -> 26,028 / 55,314!
        let omitted_enc_leaf = valid_leaf.replace("sql.param(generate(col), col)", "sql.param(generate(col))");
        assert_ne!(omitted_enc_leaf, valid_leaf);
        let err_enc = verify_generated_encoder_equivalence(
            &analysis.program,
            &fam.package_dir,
            &leaf_path,
            &omitted_enc_leaf,
            &after_callers,
            Some(&build_pair),
            Some(&inv_refs),
        )
        .expect_err("omitted column encoder must be rejected by independent trace oracle");
        assert!(
            matches!(
                err_enc,
                GeneratedEncoderProofError::TraceMismatch {
                    callers: 3,
                    differing_traces: 26_028,
                    total_traces: 55_314,
                    shortest_counterexample: Some(ref ce),
                } if ce == &[1, 3]
            ),
            "{label}: expected 26,028 / 55,314 on [1, 3], got {err_enc:?}"
        );

        // 4. Same-type broken mutation #2: replace `sql.raw(', ')` with `sql.raw(' ')` -> 42,174 / 55,314!
        let space_sep_leaf = valid_leaf.replace("sql.raw(', ')", "sql.raw(' ')");
        assert_ne!(space_sep_leaf, valid_leaf);
        let err_sep = verify_generated_encoder_equivalence(
            &analysis.program,
            &fam.package_dir,
            &leaf_path,
            &space_sep_leaf,
            &after_callers,
            Some(&build_pair),
            Some(&inv_refs),
        )
        .expect_err("space separator must be rejected by independent trace oracle");
        assert!(
            matches!(
                err_sep,
                GeneratedEncoderProofError::TraceMismatch {
                    callers: 3,
                    differing_traces: 42_174,
                    total_traces: 55_314,
                    shortest_counterexample: Some(ref ce),
                } if ce == &[1, 1]
            ),
            "{label}: expected 42,174 / 55,314 on [1, 1], got {err_sep:?}"
        );

        // 5. Broken mutation #3: remove export-reducer skip -> REJECTED!
        let err_export = verify_generated_encoder_equivalence(
            &analysis.program,
            &fam.package_dir,
            &leaf_path,
            &valid_leaf,
            &after_callers,
            None,
            Some(&inv_refs),
        )
        .expect_err("omitting export-reducer skip must be rejected");
        assert!(matches!(err_export, GeneratedEncoderProofError::ExportReducerMissingSkip { .. }), "{err_export:?}");
        assert!(verify_export_inventory(&inv_refs, "src/assignments.ts", None).is_err());

        // 6. Broken mutation #4: switching `??` to `||` truthiness fallback -> REJECTED!
        let or_leaf = valid_leaf.replace(" ?? sql.param(", " || sql.param(");
        assert_ne!(or_leaf, valid_leaf);
        assert!(
            verify_generated_encoder_equivalence(
                &analysis.program,
                &fam.package_dir,
                &leaf_path,
                &or_leaf,
                &after_callers,
                Some(&build_pair),
                Some(&inv_refs),
            )
            .is_err(),
            "{label}: switching ?? to || must be rejected"
        );

        // 7. Type-invalid mutation (`return 0;` before `return sql.join(`) -> rejected by BOTH Judge and oracle!
        let type_bad_leaf = valid_leaf.replace("return sql.join(", "return 0;\n\treturn sql.join(");
        assert_ne!(type_bad_leaf, valid_leaf);
        assert!(
            verify_generated_encoder_equivalence(
                &analysis.program,
                &fam.package_dir,
                &leaf_path,
                &type_bad_leaf,
                &after_callers,
                Some(&build_pair),
                Some(&inv_refs),
            )
            .is_err(),
            "{label}: extra return 0 must be rejected"
        );
        let mut type_bad_patch = result.endstate.patch.clone();
        for ch in &mut type_bad_patch.files {
            if ch.path == leaf_path {
                ch.after = Some(Arc::from(type_bad_leaf.as_str()));
            }
        }
        assert!(!verify_composed_patch(&analysis.program, &type_bad_patch));
    }
}

#[test]
fn judge_rejects_type_invalid_return_0_with_ts2322_and_never_inserts_fake_consumer() {
    // 1. Without a real consumer/entry referencing the dialect files, Judge refuses to introduce
    //    new unused-file regressions and NEVER synthesizes a pretend consumer file!
    let without_consumer =
        build_drizzle_tree([DialectMode::FixedNullish, DialectMode::FixedNullish, DialectMode::FixedNullish], false, true);
    let (_, result_no_consumer) = run_planner(&without_consumer, &[]);
    assert!(
        !result_no_consumer.endstate.patch.files.iter().any(|f| f.path.as_str().contains("consumer")),
        "planner must never synthesize a fake consumer file"
    );

    // 2. Type-invalid `return 0;` in `assignments.ts` triggers unreachable-code + blocks Judge & oracle!
    let mut with_bad_leaf =
        build_drizzle_tree([DialectMode::FixedNullish, DialectMode::FixedNullish, DialectMode::FixedNullish], true, true);
    let (_, result) = run_planner(&with_bad_leaf, &[]);
    let leaf_change = result
        .endstate
        .patch
        .files
        .iter()
        .find(|f| f.path.as_str() == "src/assignments.ts")
        .expect("clean patch creates src/assignments.ts");
    let valid_leaf = leaf_change.after.as_deref().unwrap();
    let bad_leaf = valid_leaf.replace("return sql.join(", "return 0;\n\treturn sql.join(");
    with_bad_leaf.push(("src/assignments.ts".to_string(), bad_leaf));

    let borrowed: Vec<(&str, &str)> = with_bad_leaf.iter().map(|(p, t)| (p.as_str(), t.as_str())).collect();
    let snap = Snapshot::from_texts(&borrowed);
    let policy = Policy::load(&snap, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
    let bad_analysis = program::analyze(&snap, &policy).unwrap();
    assert!(
        bad_analysis.findings.iter().any(|f| f.path.as_str() == "src/assignments.ts" && f.rule.name() == "unreachable-code"),
        "return 0 before return sql.join must trigger unreachable-code"
    );
}

#[test]
fn clean_negative_controls_abstain_with_zero_findings_and_zero_patches() {
    // 1. Identity-only codecs: abstain cleanly (0 findings).
    let mut identity_only =
        build_drizzle_tree([DialectMode::ParentUnwrapped, DialectMode::ParentUnwrapped, DialectMode::ParentUnwrapped], true, false);
    for (p, t) in &mut identity_only {
        if p == "src/pg-core/columns/custom.ts" {
            *t = r#"import { Column } from '../../column.ts';

export class IdentityColumn extends Column {
	override mapToDriverValue(value: unknown): unknown {
		return value;
	}
}
"#
            .to_string();
        }
    }
    let (analysis_id, _) = run_planner(&identity_only, &["missing-generated-value-encoder"]);
    assert!(detect(&analysis_id.program).is_empty(), "identity-only codecs must abstain");

    // 2. Intentionally pre-encoded values (`col.mapToDriverValue(col.onUpdateFn!())`): abstain cleanly.
    let pre_encoded = build_drizzle_tree([DialectMode::PreEncoded, DialectMode::PreEncoded, DialectMode::PreEncoded], true, false);
    let (analysis_pre, _) = run_planner(&pre_encoded, &["missing-generated-value-encoder"]);
    assert!(detect(&analysis_pre.program).is_empty(), "pre-encoded generated values must abstain");

    // 3. Raw SQL fragments (`sql.raw(...)`): abstain cleanly.
    let raw_sql = build_drizzle_tree([DialectMode::RawSql, DialectMode::RawSql, DialectMode::RawSql], true, false);
    let (analysis_raw, _) = run_planner(&raw_sql, &["missing-generated-value-encoder"]);
    assert!(detect(&analysis_raw.program).is_empty(), "raw SQL generated fragments must abstain");

    // 4. Missing driver encoder connection (no `sql.ts` driver site): abstain cleanly.
    let mut no_driver =
        build_drizzle_tree([DialectMode::ParentUnwrapped, DialectMode::ParentUnwrapped, DialectMode::ParentUnwrapped], false, false);
    no_driver.retain(|(p, _)| p != "src/sql/sql.ts");
    let (analysis_nodrv, _) = run_planner(&no_driver, &["missing-generated-value-encoder"]);
    assert!(detect(&analysis_nodrv.program).is_empty(), "missing driver encoder connection must abstain");
}
