//! Planner solver (`ConsolidateGeneratedEncoder`) for clean multi-dialect SQL update-set
//! builder families flagged by `duplicate-code`.
//!
//! Strictly refuses consolidation whenever any dialect branch drops the column encoder
//! (never certifying a behavioral bug-fix as an equivalence refactor). When all dialect
//! branches already attach the column encoder via strict `??` fallback, synthesizes a
//! private type-only-import helper leaf (`assignments.ts`), updates any package export-reducer
//! build script so the helper remains private, proves equivalence with the independent
//! 55,314-trace + export-map oracle, and submits the atomic multi-file move to `Judge::judge`.

use super::{Edit, Generator, Move, MoveKind, PlanCx, Proof, Step, syntax};
use crate::front::rewrite::generated_encoder::synthesize_generated_encoder_plan;
use crate::model::FileId;
use crate::rules::generated_encoder::detect;

pub struct ConsolidateGeneratedEncoder;

impl Generator for ConsolidateGeneratedEncoder {
    fn seeds(&self, cx: &PlanCx) -> Vec<Move> {
        let program = cx.program;
        let dup_aims: Vec<usize> =
            cx.reported.iter().enumerate().filter(|(_, rep)| rep.finding.rule.name() == "duplicate-code").map(|(i, _)| i).collect();
        if dup_aims.is_empty() {
            return Vec::new();
        }

        let mut moves = Vec::new();
        for family in detect(program) {
            if cx.budget.expired() {
                break;
            }
            // Strictly refuse consolidation until all dialect branches already attach the encoder.
            if family.proof.total_failures() > 0 || !family.all_clean_nullish_bound {
                continue;
            }

            let member_ranges: Vec<(FileId, u32, u32)> = family
                .members
                .iter()
                .map(|m| {
                    let s = &program.files[m.file].generated_encoder.update_sites[m.site_index];
                    (m.file, s.method_bytes.0, s.method_bytes.1)
                })
                .collect();

            let overlaps_member = |file: FileId, start: u32, end: u32| -> bool {
                member_ranges.iter().any(|&(mf, ms, me)| mf == file && start < me && end > ms)
            };

            let mut matched_aims = Vec::new();
            for &aim in &dup_aims {
                let f = &cx.reported[aim].finding;
                let Some(primary_file) = program.file(&f.path) else { continue };
                if !overlaps_member(primary_file, f.span.start, f.span.end) {
                    continue;
                }
                let all_witnesses_in_family =
                    f.witness.iter().all(|w| program.file(&w.path).is_some_and(|wf| overlaps_member(wf, w.span.start, w.span.end)));
                if all_witnesses_in_family {
                    matched_aims.push(aim);
                }
            }
            if matched_aims.is_empty() {
                continue;
            }

            let Some(plan) = synthesize_generated_encoder_plan(program, &family) else {
                continue;
            };

            let mut edits = Vec::with_capacity(plan.candidate.edits.len() + 1);
            let mut first_at = None;
            let mut valid = true;
            for rep in plan.candidate.edits {
                let Some(src) = program.snapshot.text(&program.files[rep.file].path) else {
                    valid = false;
                    break;
                };
                let span = syntax::span(src, rep.start as usize..rep.end as usize);
                if first_at.is_none() {
                    first_at = Some((rep.file, span));
                }
                edits.push(Edit::Rewrite { file: rep.file, span, text: rep.text });
            }
            if !valid {
                continue;
            }
            let (leaf_path, leaf_text) = plan.created_file;
            edits.push(Edit::Create { path: leaf_path, text: leaf_text });

            moves.push(Move {
                kind: MoveKind::CleanArchitecture,
                edits,
                aims: matched_aims,
                proof: Proof::Semantic { strategy: plan.candidate.strategy, cascading: plan.candidate.cascading },
                steps: vec![Step { text: plan.candidate.step, at: first_at }],
                text: plan.candidate.text,
            });
        }
        moves
    }
}

#[cfg(test)]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::output::Sort;
    use crate::plan::recheck::Judge;
    use crate::snapshot::Snapshot;
    use crate::targets::Extents;
    use crate::{diff, impact, plan, program, targets, view};

    #[test]
    fn judge_blocks_type_invalid_return_zero_with_ts2322_while_accepting_clean_5_file_patch() {
        let dialect = |cls: &str| {
            format!(
                r#"import {{ type SQL, sql }} from '../sql/sql.ts';
import {{ Table }} from '../table.ts';
import type {{ UpdateSet }} from '../utils.ts';

export class {cls} {{
	buildUpdateSet(table: Table, set: UpdateSet): SQL {{
		const tableColumns = table[Table.Symbol.Columns];

		const columnNames = Object.keys(tableColumns).filter((colName) =>
			!!set[colName] || tableColumns[colName]?.onUpdateFn !== undefined
		);

		const setSize = columnNames.length;
		return sql.join(columnNames.flatMap((colName, i) => {{
			const col = tableColumns[colName]!;
			const value = set[colName] ?? sql.param(col.onUpdateFn!(), col);
			const res = sql`${{sql.identifier(col.name)}} = ${{value}}`;

			if (i < setSize - 1) {{
				return [res, sql.raw(', ')];
			}}
			return [res];
		}}));
	}}
}}
"#
            )
        };
        let mysql = dialect("MySqlDialect");
        let pg = dialect("PgDialect");
        let sqlite = dialect("SQLiteDialect");
        let files = [
            ("package.json", r#"{"name":"drizzle-judge","private":true,"type":"module","exports":{".":"./src/index.ts"}}"#),
            (
                "tsconfig.json",
                r#"{"compilerOptions":{"target":"ES2022","module":"ESNext","moduleResolution":"Bundler","allowImportingTsExtensions":true,"strict":true,"noEmit":true}}"#,
            ),
            (
                "src/entity.ts",
                "export function is<T>(value: unknown, ctor: abstract new (...args: never[]) => T): value is T { return value instanceof ctor; }\n",
            ),
            (
                "src/column.ts",
                "export abstract class Column { readonly name = ''; readonly onUpdateFn?: () => unknown; abstract mapToDriverValue(v: unknown): unknown; }\n",
            ),
            (
                "src/table.ts",
                "import type { Column } from './column.ts';\nconst C = Symbol.for('d:C');\nexport class Table { static readonly Symbol = { Columns: C } as const; readonly [C]: Record<string, Column> = {}; }\n",
            ),
            (
                "src/sql/sql.ts",
                r#"import { is } from '../entity.ts';
export interface DriverValueEncoder<T = unknown, D = T> { mapToDriverValue(value: T): D; }
export const noopEncoder: DriverValueEncoder = { mapToDriverValue: (v) => v };
export class Param<T = unknown, D = T> { constructor(readonly value: T, readonly encoder: DriverValueEncoder<T, D> = noopEncoder) {} }
export class SQL {
	constructor(readonly queryChunks: unknown[]) {}
	buildQueryFromSourceParams(): { sql: string; params: unknown[] } {
		const parts = this.queryChunks.map((chunk) => {
			if (is(chunk, Param)) {
				const mapped = chunk.value === null ? null : chunk.encoder.mapToDriverValue(chunk.value);
				return { sql: '?', params: [mapped] };
			}
			return { sql: '?', params: [chunk] };
		});
		return { sql: parts.map((p) => p.sql).join(''), params: parts.flatMap((p) => p.params) };
	}
}
function sqlTag(_s: TemplateStringsArray, ...chunks: unknown[]): SQL { return new SQL(chunks); }
function param<T, D>(value: T, encoder?: DriverValueEncoder<T, D>): Param<T, D> { return new Param(value, encoder); }
export const sql = Object.assign(sqlTag, {
	raw: (s: string) => new SQL([s]),
	identifier: (s: string) => new SQL([s]),
	join: (c: unknown[]) => new SQL(c),
	param,
});
"#,
            ),
            (
                "src/utils.ts",
                r#"import { is } from './entity.ts';
import { Param, SQL } from './sql/sql.ts';
import { Table } from './table.ts';
export type UpdateSet = Record<string, SQL | Param | undefined>;
export function mapUpdateSet(table: Table, values: Record<string, unknown>): UpdateSet {
	const cols = table[Table.Symbol.Columns];
	const entries = Object.entries(values).filter(([, v]) => v !== undefined).map(([k, v]) => [k, is(v, SQL) ? v : new Param(v, cols[k]!)] as const);
	if (entries.length === 0) throw new Error('empty');
	return Object.fromEntries(entries);
}
"#,
            ),
            (
                "src/pg-core/columns/custom.ts",
                r#"import { Column } from '../../column.ts';
export class CustomColumn extends Column {
	private mapTo?: (v: unknown) => unknown;
	override mapToDriverValue(value: unknown): unknown { return typeof this.mapTo === 'function' ? this.mapTo(value) : value; }
}
"#,
            ),
            ("src/mysql-core/dialect.ts", mysql.as_str()),
            ("src/pg-core/dialect.ts", pg.as_str()),
            ("src/sqlite-core/dialect.ts", sqlite.as_str()),
            (
                "scripts/build.ts",
                r#"const ENTRY_RE = /^src\/(.*)\.ts$/;
const INDEX_RE = /\/index$/;
export function buildExports(entries: string[]): Record<string, unknown> {
	const pkg: { exports: Record<string, unknown> } = { exports: {} };
	const glob = 'src/**/*.ts';
	if (glob.length === 0) return pkg.exports;
	pkg.exports = entries.reduce<Record<string, unknown>>((acc, p) => {
		const name = p.match(ENTRY_RE)?.[1];
		if (!name) return acc;
		const key = name === 'index' ? '.' : `./${name.replace(INDEX_RE, '')}`;
		acc[key] = name;
		return acc;
	}, {});
	return pkg.exports;
}
"#,
            ),
            (
                "consumer.test.ts",
                r#"import { MySqlDialect } from './src/mysql-core/dialect.ts';
import { PgDialect } from './src/pg-core/dialect.ts';
import { SQLiteDialect } from './src/sqlite-core/dialect.ts';
import { CustomColumn } from './src/pg-core/columns/custom.ts';
import { mapUpdateSet } from './src/utils.ts';
import { buildExports } from './scripts/build.ts';
export const refs = [MySqlDialect, PgDialect, SQLiteDialect, CustomColumn, mapUpdateSet, buildExports];
"#,
            ),
        ];

        let snapshot = Snapshot::from_texts(&files);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let analysis = program::analyze(&snapshot, &policy).unwrap();
        let raw = analysis.findings.clone();
        let mut reported = diff::full_scan(&analysis.program, analysis.findings.clone(), &policy);
        let model = impact::Model::new(&analysis.program);
        view::arrange(&mut reported, Sort::Priority, &model);
        let impacts: Vec<u64> = reported.iter().map(|r| model.impact(r)).collect();
        let tgts = targets::synthesize(&reported, &impacts, &Extents::of(&analysis.program, |_| true), &snapshot);
        let result = plan::run(&analysis.program, &policy, &reported, &tgts, raw.clone());

        assert!(result.endstate.verified_zero_regressions);
        assert!(
            result.endstate.patch.files.iter().any(|f| f.path.as_str() == "src/assignments.ts"),
            "expected src/assignments.ts in patch: {:?}",
            result.endstate.patch.files.iter().map(|f| f.path.as_str()).collect::<Vec<_>>()
        );
        assert!(result.endstate.patch.files.iter().any(|f| f.path.as_str() == "scripts/build.ts"), "expected scripts/build.ts in patch");
        assert!(
            result.endstate.patch.files.len() >= 5,
            "expected at least 5 files in patch (3 dialects + leaf + build script), got {:?}",
            result.endstate.patch.files.iter().map(|f| f.path.as_str()).collect::<Vec<_>>()
        );

        // Mutate the leaf to `return 0;` before `return sql.join(` and verify `Judge::judge` blocks it with TS2322!
        let mut mutated_files: Vec<(String, String)> = files.iter().map(|(p, t)| ((*p).to_string(), (*t).to_string())).collect();
        for ch in &result.endstate.patch.files {
            if let Some(after) = ch.after.as_deref() {
                let text = if ch.path.as_str() == "src/assignments.ts" {
                    after.replace("return sql.join(", "return 0;\n\treturn sql.join(")
                } else {
                    after.to_string()
                };
                if let Some(slot) = mutated_files.iter_mut().find(|(p, _)| p == ch.path.as_str()) {
                    slot.1 = text;
                } else {
                    mutated_files.push((ch.path.as_str().to_string(), text));
                }
            }
        }
        let mutated_refs: Vec<(&str, &str)> = mutated_files.iter().map(|(p, t)| (p.as_str(), t.as_str())).collect();
        let bad_snap = Snapshot::from_texts(&mutated_refs);
        let bad_patch = crate::plan::patch::Patch::between(&snapshot, &bad_snap).expect("build mutated patch");
        let judge = Judge::at(&analysis.program, &policy, raw);
        let checked = judge.judge(&bad_patch).expect("judge evaluates type-invalid patch");
        assert!(
            checked.regressions.iter().any(|(_, msg)| msg.contains("TS2322")),
            "Judge::judge must report TS2322 regression on `return 0`, got: {:?}",
            checked.regressions
        );
    }
}
