//! `tighten-types`: S3 oracle-proved type-tightening & callsite inference generator (+ N05).

use super::intent::{ErrorStyle, IntentMap};
use super::{Generator, Move, MoveKind, PlanCx, semantic_move};
use crate::front::rewrite::types::{
    AssertHint, FileTypeContext, FunctionHint, ParamInferenceRequest, TypeCandidate, TypeFinding, collect_enum_inventory,
    infer_closed_param_types_with_oracle, synthesize_file_type_fixes, synthesize_suppression_cluster, synthesize_type_predicate_helpers,
    verify_candidates_with_typechecker,
};
use crate::model::{FileId, Program};
use rayon::prelude::*;
use std::collections::BTreeMap;
use std::time::{Duration, Instant};

/// All 30 S3 type-tightening rules handled by `TightenTypes`.
pub const S3_RULES: &[&str] = &[
    "type-assertion",
    "unnecessary-type-assertion",
    "non-null-assertion",
    "double-cast",
    "any-type",
    "unsafe-any-leak",
    "unsafe-argument",
    "weak-boundary-type",
    "ts-ignore",
    "single-use-type-parameter",
    "in-narrowing",
    "unnecessary-type-arguments",
    "mutable-private-field",
    "unsafe-type-assertion",
    "unvalidated-parse",
    "redundant-type-constituent",
    "duplicate-type-constituent",
    "generated-empty-object-type",
    "reduce-initializer-cast",
    "non-null-asserted-chain-or-coalesce",
    "cast-and-probe",
    "suppression-cluster",
    "unchecked-cast-helper",
    "unsafe-enum-comparison",
    "unsafe-enum-assignment",
    "useless-default-assignment",
    "incompatible-accessors",
    "mixed-enum",
    "unchecked-rejection-parameter",
    "return-this-type",
];

pub struct TightenTypes;

impl Generator for TightenTypes {
    fn seeds(&self, cx: &PlanCx) -> Vec<Move> {
        let program = cx.program;
        let all_findings = collect_s3_findings(cx);
        if all_findings.is_empty() {
            return Vec::new();
        }
        let intent = IntentMap::build(program);

        let needs_enums = all_findings.iter().any(|f| matches!(f.rule, "unsafe-enum-comparison" | "unsafe-enum-assignment"));
        let enums = if needs_enums { collect_enum_inventory(program) } else { Vec::new() };

        let mut by_file: BTreeMap<FileId, Vec<TypeFinding>> = BTreeMap::new();
        let mut suppression_clusters: Vec<&TypeFinding> = Vec::new();
        for f in &all_findings {
            if f.rule == "suppression-cluster" {
                suppression_clusters.push(f);
            } else {
                by_file.entry(f.file).or_default().push(f.clone());
            }
        }

        // Build per-file function hints from `IntentMap` + `program.demand.callers`, then enrich
        // closed `any`-parameter functions using callsite types from the type checker.
        let mut hints_by_file: BTreeMap<FileId, Vec<FunctionHint>> = BTreeMap::new();
        let mut oracle_requests: Vec<ParamInferenceRequest> = Vec::new();
        for (&file, file_findings) in &by_file {
            let has_any = file_findings.iter().any(|f| matches!(f.rule, "any-type" | "unsafe-any-leak" | "unsafe-argument"));
            let hints = build_function_hints(program, &intent, file);
            if has_any {
                for h in &hints {
                    if h.closed && !h.callsites.is_empty() {
                        for (p_idx, inferred) in h.param_inferred_types.iter().enumerate() {
                            if inferred.is_none() {
                                oracle_requests.push(ParamInferenceRequest {
                                    file,
                                    fn_start: h.start,
                                    fn_end: h.end,
                                    param_idx: p_idx,
                                    callsites: h.callsites.clone(),
                                });
                            }
                        }
                    }
                }
            }
            hints_by_file.insert(file, hints);
        }

        if !oracle_requests.is_empty() && !cx.budget.expired() && cx.budget.left().is_none_or(|l| l >= Duration::from_secs(3)) {
            oracle_requests.truncate(24);
            let inferred_map = infer_closed_param_types_with_oracle(program, &oracle_requests);
            for (&file, hints) in &mut hints_by_file {
                for h in hints {
                    for (p_idx, slot) in h.param_inferred_types.iter_mut().enumerate() {
                        if slot.is_none()
                            && let Some(ty) = inferred_map.get(&(file, h.start, h.end, p_idx))
                        {
                            *slot = Some(ty.clone());
                        }
                    }
                }
            }
        }

        let by_file_vec: Vec<(FileId, Vec<TypeFinding>)> = by_file.into_iter().collect();
        let mut candidates: Vec<TypeCandidate> = by_file_vec
            .par_iter()
            .flat_map_iter(|(file, file_findings)| {
                let file = *file;
                let facts = &program.files[file];
                let Some(text) = program.snapshot.text(&facts.path) else {
                    return Vec::new();
                };
                let mod_intent = intent.module(file);
                let assert_hint = intent.conventions.assert_helper.as_ref().and_then(|h| {
                    if h.1 == facts.path {
                        Some(AssertHint { name: h.0.clone(), import_specifier: None })
                    } else {
                        intent.convention_import(program, file, h).map(|(name, spec)| AssertHint { name, import_specifier: Some(spec) })
                    }
                });
                let functions = hints_by_file.get(&file).map_or(&[][..], Vec::as_slice);
                let fctx = FileTypeContext {
                    file,
                    path: &facts.path,
                    text,
                    is_root: mod_intent.is_root,
                    supports_object_has_own: mod_intent.runtime.supports_object_has_own,
                    assert_hint: assert_hint.as_ref(),
                    functions,
                    findings: file_findings,
                    enums: &enums,
                };
                synthesize_file_type_fixes(&fctx)
            })
            .collect();

        for cluster in suppression_clusters {
            candidates.extend(synthesize_suppression_cluster(program, cluster, &all_findings));
        }

        // N05: upgrade boolean guard helpers (`isFoo`, `hasOwnProperty`) to type predicates + strip guarded casts.
        candidates.extend(synthesize_type_predicate_helpers(program, &all_findings));

        // On multi-file repos `Judge::judge` enforces zero new TS compiler diagnostics in
        // parallel batches; skip the redundant serial `tsrs` pre-pass in `seeds()` so we don't
        // burn the planning budget before `verify::finish` even starts. Keep the local pre-pass
        // for tiny/isolated `--only <local-rule>` fixtures where `Checks::schedule` has no
        // type-aware rules enabled.
        let verified: Vec<(Vec<usize>, crate::front::rewrite::RewriteCandidate)> = if program.files.len() <= 20 {
            let deadline = cx.budget.left().and_then(|left| Instant::now().checked_add((left * 2) / 5));
            verify_candidates_with_typechecker(program, candidates, deadline)
        } else {
            candidates
                .into_iter()
                .filter(|c| {
                    // Without the pre-pass typecheck on large repos, skip speculative blind cast strips
                    // (where `tsrs` did not prove redundancy) so batches aren't poisoned by TS2322/TS2345;
                    // keep `unnecessary-type-assertion`, `satisfies`, and runtime-guard variants.
                    !((c.cand.strategy == "strip-type-assertion"
                        && c.aims.iter().all(|&i| cx.reported[i].finding.rule.name() == "type-assertion"))
                        || c.cand.strategy == "strip-unsafe-assertion")
                })
                .map(|c| (c.aims, c.cand))
                .collect()
        };

        let mut moves = Vec::with_capacity(verified.len());
        for (aims, cand) in verified {
            if let Some(mv) = semantic_move(program, MoveKind::TightenTypes, aims, cand) {
                moves.push(mv);
            }
        }
        moves
    }
}

fn collect_s3_findings(cx: &PlanCx) -> Vec<TypeFinding> {
    let mut out = Vec::new();
    for (index, reported) in cx.reported.iter().enumerate() {
        let rule = reported.finding.rule.name();
        if !S3_RULES.contains(&rule) {
            continue;
        }
        let Some(file) = cx.program.file(&reported.finding.path) else { continue };
        let witnesses =
            reported.finding.witness.iter().filter_map(|w| Some((cx.program.file(&w.path)?, w.span.start, w.span.end))).collect();
        out.push(TypeFinding { index, rule, file, start: reported.finding.span.start, end: reported.finding.span.end, witnesses });
    }
    out
}

fn build_function_hints(program: &Program, intent: &IntentMap, file: FileId) -> Vec<FunctionHint> {
    let facts = &program.files[file];
    let first_id = program.functions_of(file).start;
    facts
        .functions
        .iter()
        .enumerate()
        .map(|(fn_idx, func)| {
            let global_id = first_id + fn_idx;
            let fi = intent.function(global_id);
            let callsites = program
                .demand
                .callers
                .get(global_id)
                .map_or(&[][..], Vec::as_slice)
                .iter()
                .filter_map(|&(caller_id, call_idx)| {
                    let (caller_file, caller_fn_idx) = program.calls.functions[caller_id];
                    let call = program.files[caller_file].functions[caller_fn_idx].calls.get(call_idx)?;
                    Some((caller_file, call.span.start, call.span.end))
                })
                .collect();
            FunctionHint {
                start: func.span.start,
                end: func.span.end,
                closed: fi.closed,
                can_throw: fi.can_throw || fi.error_style == ErrorStyle::Throws,
                asserts: fi.error_style == ErrorStyle::Asserts,
                returns_nullable: fi.error_style == ErrorStyle::ReturnsNullable,
                param_inferred_types: fi.param_inferred_types.clone(),
                callsites,
            }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{Filters, Policy};
    use crate::output::Sort;
    use crate::snapshot::Snapshot;
    use crate::targets::Extents;
    use crate::{diff, impact, plan, program, targets, view};

    fn run_plan(files: &[(&str, &str)], only: &[&str]) -> (Program, Vec<diff::Reported>, plan::Plan) {
        let snapshot = Snapshot::from_texts(files);
        let only: Vec<String> = only.iter().map(|s| (*s).to_string()).collect();
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &only, ignore: &[], allow: None }).unwrap();
        let analysis = program::analyze(&snapshot, &policy).unwrap();
        let raw = analysis.findings.clone();
        let mut reported = diff::full_scan(&analysis.program, analysis.findings, &policy);
        let model = impact::Model::new(&analysis.program);
        view::arrange(&mut reported, Sort::Priority, &model);
        let impacts: Vec<u64> = reported.iter().map(|r| model.impact(r)).collect();
        let tgts = targets::synthesize(&reported, &impacts, &Extents::of(&analysis.program, |_| true), &snapshot);
        let result = plan::run(&analysis.program, &policy, &reported, &tgts, raw);
        (analysis.program, reported, result)
    }

    #[test]
    fn s3_rule_registry_covers_all_thirty_rules() {
        assert_eq!(S3_RULES.len(), 30);
        let unique: std::collections::BTreeSet<&str> = S3_RULES.iter().copied().collect();
        assert_eq!(unique.len(), 30);
    }

    #[test]
    fn strips_redundant_type_assertion_and_rejects_unsound_cast_strip() {
        let code = "\
export function redundant(s: string): string {
  return (s as string).trim()
}
export function loadBearing(x: unknown): number {
  return (x as number) + 1
}
";
        let (_, reported, result) = run_plan(&[("src/a.ts", code)], &["type-assertion"]);
        assert_eq!(reported.len(), 2);
        assert_eq!(result.moves.len(), 1, "only redundant cast should pass semantic type verification");
        assert_eq!(result.moves[0].mv.kind, MoveKind::TightenTypes);
        let after = result.patches[0].files[0].after.as_deref().unwrap();
        assert!(after.contains("return s.trim()"), "got:\n{after}");
        assert!(after.contains("(x as number) + 1"), "load-bearing cast must remain untouched:\n{after}");
    }

    #[test]
    fn upgrades_stale_and_reasoned_ts_ignore_without_fabricating_reason() {
        let code = "\
export function clean(): number {
  // @ts-ignore
  return 42
}
export function realErrorWithReason(): number {
  // @ts-ignore legacy shim returns string
  return 'not-a-number'
}
export function bareRealError(): number {
  // @ts-ignore
  return 'still-not-a-number'
}
";
        let (_, reported, result) = run_plan(&[("src/a.ts", code)], &["ts-ignore"]);
        assert_eq!(reported.len(), 3);
        assert_eq!(result.moves.len(), 2, "stale + reasoned should fix; bare active must not invent a fake reason");
        let combined = result.endstate.patch.files[0].after.as_deref().unwrap();
        assert!(combined.contains("@ts-expect-error legacy shim returns string"), "got:\n{combined}");
        assert!(!combined.contains("enforced by TypeScript"), "must not fabricate boilerplate reason:\n{combined}");
    }

    #[test]
    fn infers_closed_any_parameter_from_callsites() {
        let code = "\
function formatId(id: any): string {
  return String(id)
}
export function run(): string {
  return formatId(42) + formatId('abc')
}
";
        let (_, reported, result) = run_plan(&[("src/a.ts", code)], &["any-type"]);
        assert_eq!(reported.len(), 1);
        assert!(!result.moves.is_empty(), "expected callsite-inferred move");
        let after = result.patches[0].files[0].after.as_deref().unwrap();
        assert!(after.contains("id: number | string"), "got:\n{after}");
    }

    #[test]
    fn marks_mutable_private_field_readonly() {
        let code = "\
export class Counter {
  private label: string
  constructor(label: string) {
    this.label = label
  }
  getLabel(): string {
    return this.label
  }
}
";
        let (_, reported, result) = run_plan(&[("src/a.ts", code)], &["mutable-private-field"]);
        assert_eq!(reported.len(), 1);
        assert_eq!(result.moves.len(), 1);
        let after = result.patches[0].files[0].after.as_deref().unwrap();
        assert!(after.contains("private readonly label: string"), "got:\n{after}");
    }
}
