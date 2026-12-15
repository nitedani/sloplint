//! Planner solver (`ConsolidateLengthUnit`) for clean repaired string-schema Unicode length
//! guard families (`makeLengthCheck` + `countSource`).
//!
//! Strictly refuses consolidation whenever any runtime or compiled guard contradicts the Unicode
//! scalar contract (`total_failures > 0`) or deviates from the canonical fast-path windows. When
//! all 3 runtime checks and all 3 compiled templates already enforce exact canonical Unicode
//! scalar bounds, extracts one private import-free sibling leaf (`length-check.ts`), proves exact
//! equivalence over all `2,376` symbolic traces, and submits the atomic 3-file move to `Judge::judge`.

use super::{Edit, Generator, Move, MoveKind, PlanCx, Proof, Step, syntax};
use crate::front::rewrite::length_unit::synthesize_length_unit_plan;
use crate::model::FileId;
use crate::rules::length_unit::detect;

pub struct ConsolidateLengthUnit;

impl Generator for ConsolidateLengthUnit {
    fn seeds(&self, cx: &PlanCx) -> Vec<Move> {
        let program = cx.program;
        let candidate_aims: Vec<usize> = cx
            .reported
            .iter()
            .enumerate()
            .filter(|(_, rep)| matches!(rep.finding.rule.name(), "monkey-patch" | "duplicate-code" | "near-duplicate"))
            .map(|(i, _)| i)
            .collect();
        if candidate_aims.is_empty() {
            return Vec::new();
        }

        let mut moves = Vec::new();
        for family in detect(program) {
            if cx.budget.expired() {
                break;
            }
            if family.proof.total_failures() > 0 || !family.refactor_eligible {
                continue;
            }

            let mut member_ranges: Vec<(FileId, u32, u32)> = Vec::with_capacity(6);
            for r in family.runtime_checks.iter().flatten() {
                let rt = &program.files[r.file].length_unit.runtime_checks[r.index];
                let (s, e) = rt.assign_bytes.unwrap_or(rt.expr_bytes);
                member_ranges.push((r.file, s, e));
            }
            for c in family.compiled_templates.iter().flatten() {
                let ct = &program.files[c.file].length_unit.compiled_templates[c.index];
                member_ranges.push((c.file, ct.case_bytes.0, ct.case_bytes.1));
            }

            let overlaps_member = |file: FileId, start: u32, end: u32| -> bool {
                member_ranges.iter().any(|&(mf, ms, me)| mf == file && start < me && end > ms)
            };

            let mut matched_aims = Vec::new();
            for &aim in &candidate_aims {
                let f = &cx.reported[aim].finding;
                let Some(primary_file) = program.file(&f.path) else { continue };
                if !overlaps_member(primary_file, f.span.start, f.span.end) {
                    continue;
                }
                if f.rule.name() == "monkey-patch"
                    || f.witness.iter().all(|w| program.file(&w.path).is_some_and(|wf| overlaps_member(wf, w.span.start, w.span.end)))
                {
                    matched_aims.push(aim);
                }
            }
            if matched_aims.is_empty() {
                continue;
            }

            let Some(plan) = synthesize_length_unit_plan(program, &family) else {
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
    use crate::front::rewrite::length_unit::{LengthUnitProofError, verify_length_unit_equivalence};
    use crate::output::Sort;
    use crate::plan::patch::Patch;
    use crate::plan::recheck::Judge;
    use crate::rules::length_unit::detect;
    use crate::snapshot::Snapshot;
    use crate::targets::Extents;
    use crate::{diff, impact, plan, program, targets, view};

    #[test]
    fn judge_blocks_type_invalid_42_with_ts2739_while_accepting_clean_3_file_patch() {
        let files = [
            ("package.json", r#"{"name":"zod-judge-shape","type":"module","exports":{".":"./src/v4/core/index.ts"}}"#),
            (
                "tsconfig.json",
                r#"{"compilerOptions":{"target":"ES2022","module":"ESNext","moduleResolution":"Bundler","allowImportingTsExtensions":true,"strict":true,"noEmit":true}}"#,
            ),
            (
                "src/v4/core/util.ts",
                r#"export function codePointLength(str: string): number {
  const len = str.length;
  let count = len;
  for (let i = 0; i < len - 1; i++) {
    if ((str.charCodeAt(i) & 0xfc00) === 0xd800 && (str.charCodeAt(i + 1) & 0xfc00) === 0xdc00) {
      count--;
      i++;
    }
  }
  return count;
}
"#,
            ),
            (
                "src/v4/core/doc.ts",
                r#"export class Doc {
  lines: string[] = [];
  private seq = 0;
  write(line: string): void {
    this.lines.push(line);
  }
  var(prefix: string): string {
    this.seq += 1;
    return `${prefix}_${this.seq}`;
  }
}
"#,
            ),
            (
                "src/v4/core/checks.ts",
                r#"import * as util from "./util.ts";

export interface ParsePayload<T = string | unknown[]> {
  value: T;
  issues: Array<{ code: string; bound: number }>;
}

export interface CheckInst<T = string | unknown[]> {
  _zod: {
    check: (payload: ParsePayload<T>) => void;
  };
}

export interface MaxLengthDef {
  readonly check: "max_length";
  readonly maximum: number;
}

export interface MinLengthDef {
  readonly check: "min_length";
  readonly minimum: number;
}

export interface ExactLengthDef {
  readonly check: "length_equals";
  readonly length: number;
}

export function initMaxLength(inst: CheckInst, def: MaxLengthDef): void {
  inst._zod.check = (payload) => {
    const input = payload.value;
    const units = input.length;
    const len = typeof input === "string" && units > def.maximum ? util.codePointLength(input) : units;
    if (len <= def.maximum) return;
    payload.issues.push({ code: "too_big", bound: def.maximum });
  };
}

export function initMinLength(inst: CheckInst, def: MinLengthDef): void {
  inst._zod.check = (payload) => {
    const input = payload.value;
    const units = input.length;
    const len = typeof input === "string" && units >= def.minimum && units < def.minimum * 2 ? util.codePointLength(input) : units;
    if (len >= def.minimum) return;
    payload.issues.push({ code: "too_small", bound: def.minimum });
  };
}

export function initExactLength(inst: CheckInst, def: ExactLengthDef): void {
  inst._zod.check = (payload) => {
    const input = payload.value;
    const units = input.length;
    const len = typeof input === "string" && units >= def.length && units <= def.length * 2 ? util.codePointLength(input) : units;
    if (len === def.length) return;
    const tooBig = len > def.length;
    payload.issues.push({ code: tooBig ? "too_big" : "too_small", bound: def.length });
  };
}
"#,
            ),
            (
                "src/v4/core/compile.ts",
                r#"import type { ExactLengthDef, MaxLengthDef, MinLengthDef } from "./checks.ts";
import type { Doc } from "./doc.ts";

export type LengthDef = MaxLengthDef | MinLengthDef | ExactLengthDef;

export function emitLengthCheck(
  doc: Doc,
  def: LengthDef,
  currentAccessor: string,
  codePointLengthVar: string,
  registerConstant: (value: number, label: string) => string,
  failToken: string,
): void {
  const emitLengthVar = (guard: string) => {
    const lenVar = doc.var("len");
    doc.write(
      `const ${lenVar} = typeof ${currentAccessor} === "string" && ${guard} ? ${codePointLengthVar}(${currentAccessor}) : ${currentAccessor}.length;`,
    );
    return lenVar;
  };

  switch (def.check) {
    case "max_length": {
      const max = registerConstant(def.maximum, "max");
      const lenVar = emitLengthVar(`${currentAccessor}.length > ${max}`);
      doc.write(`if (${lenVar} > ${max}) return ${failToken};`);
      break;
    }
    case "min_length": {
      const min = registerConstant(def.minimum, "min");
      const lenVar = emitLengthVar(`${currentAccessor}.length >= ${min} && ${currentAccessor}.length < ${def.minimum * 2}`);
      doc.write(`if (${lenVar} < ${min}) return ${failToken};`);
      break;
    }
    case "length_equals": {
      const len = registerConstant(def.length, "len");
      const lenVar = emitLengthVar(`${currentAccessor}.length >= ${len} && ${currentAccessor}.length <= ${def.length * 2}`);
      doc.write(`if (${lenVar} !== ${len}) return ${failToken};`);
      break;
    }
  }
}
"#,
            ),
            (
                "src/v4/core/index.ts",
                r#"export { initExactLength, initMaxLength, initMinLength } from "./checks.ts";
export { emitLengthCheck } from "./compile.ts";
export { Doc } from "./doc.ts";
export { codePointLength } from "./util.ts";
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

        assert!(result.endstate.verified_zero_regressions, "expected 0 Judge regressions");
        assert!(
            result.endstate.patch.files.iter().any(|f| f.path.as_str() == "src/v4/core/length-check.ts"),
            "expected src/v4/core/length-check.ts in patch: {:?}",
            result.endstate.patch.files.iter().map(|f| f.path.as_str()).collect::<Vec<_>>()
        );
        assert_eq!(result.endstate.patch.files.len(), 3, "expected exactly 3 files in patch");

        // Build helper to overlay mutations on the clean 3-file patch and check with BOTH Judge and oracle.
        let apply_overlay = |mutate_leaf: &dyn Fn(&str) -> String, mutate_checks: &dyn Fn(&str) -> String| -> Snapshot {
            let mut next_files: Vec<(String, String)> = files.iter().map(|(p, t)| ((*p).to_string(), (*t).to_string())).collect();
            for ch in &result.endstate.patch.files {
                if let Some(after) = ch.after.as_deref() {
                    let text = if ch.path.as_str() == "src/v4/core/length-check.ts" {
                        mutate_leaf(after)
                    } else if ch.path.as_str() == "src/v4/core/checks.ts" {
                        mutate_checks(after)
                    } else {
                        after.to_string()
                    };
                    if let Some(slot) = next_files.iter_mut().find(|(p, _)| p == ch.path.as_str()) {
                        slot.1 = text;
                    } else {
                        next_files.push((ch.path.as_str().to_string(), text));
                    }
                }
            }
            let refs: Vec<(&str, &str)> = next_files.iter().map(|(p, t)| (p.as_str(), t.as_str())).collect();
            Snapshot::from_texts(&refs)
        };

        let judge = Judge::at(&analysis.program, &policy, raw);

        // Passing `42` as field name -> blocked by Judge with TS2739!
        let bad_42_snap = apply_overlay(&|s| s.to_string(), &|s| s.replace(", \"maximum\",", ", 42,"));
        let bad_42_patch = Patch::between(&snapshot, &bad_42_snap).expect("build mutated patch");
        let checked_42 = judge.judge(&bad_42_patch).expect("judge evaluates type-invalid 42");
        assert!(
            checked_42.regressions.iter().any(|(_, msg)| msg.contains("TS2739")),
            "Judge::judge must report TS2739 when passing 42 as field name, got: {:?}",
            checked_42.regressions
        );

        // Same-type broken mutation (1.5B) passes TypeScript & Judge (0 regressions) while oracle catches 43/2,376!
        let mut_15_snap = apply_overlay(&|s| s.replace("units <= def[key] * 2", "units <= def[key] * 1.5"), &|s| s.to_string());
        let mut_15_patch = Patch::between(&snapshot, &mut_15_snap).expect("build 1.5B patch");
        let checked_15 = judge.judge(&mut_15_patch).expect("judge evaluates same-type 1.5B patch");
        assert!(checked_15.regressions.is_empty(), "same-type 1.5B mutation passes Judge: {:?}", checked_15.regressions);

        let fam = &detect(&analysis.program)[0];
        let leaf_path = fam.leaf_path.as_ref().unwrap();
        let checks_file = fam.runtime_checks[0].unwrap().file;
        let compile_file = fam.compiled_templates[0].unwrap().file;
        let err_15 = verify_length_unit_equivalence(
            &analysis.program,
            &fam.package_dir,
            leaf_path,
            mut_15_snap.text(leaf_path).unwrap(),
            checks_file,
            mut_15_snap.text(&analysis.program.files[checks_file].path).unwrap(),
            compile_file,
            mut_15_snap.text(&analysis.program.files[compile_file].path).unwrap(),
        )
        .expect_err("independent oracle must reject 1.5B mutation");
        assert!(
            matches!(
                err_15,
                LengthUnitProofError::TraceMismatch {
                    changed_runtime_guards: 1,
                    changed_templates: 0,
                    result_diffs: 12,
                    scan_only_diffs: 31,
                    differing_traces: 43,
                    total_traces: 2_376,
                    ..
                }
            ),
            "expected 43/2,376 (12 result + 31 scan-only), got {err_15:?}"
        );
    }
}
