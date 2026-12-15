//! Planner solver (`ConsolidateIndexPolicy`) for `divergent-index-policy`.
//!
//! Synthesizes a zero-import private internal leaf helper (`internal/decimalKey.ts`) with shared
//! decimal predicates and typed per-caller adapters, tries both the full caller group and clean
//! `>= 3`-caller subsets (so a 4th caller triggering a Judge regression such as `low-cohesion-class`
//! is automatically excluded while the clean 4-file edit still lands), proves 46-state symbolic
//! ASCII-digit DFA equivalence on final bytes, and submits atomic multi-file moves to `Judge::judge`.

use super::{Edit, Generator, Move, MoveKind, PlanCx, Proof, Step, syntax};
use crate::front::rewrite::index_policy::synthesize_index_policy_subset;
use crate::model::{FileId, IndexPolicyKind, MAX_INDEX_POLICY_CALLERS};
use crate::rules::index_policy::{IndexPolicyMember, RULE, detect};
use std::collections::{BTreeMap, BTreeSet};

pub struct ConsolidateIndexPolicy;

impl Generator for ConsolidateIndexPolicy {
    fn seeds(&self, cx: &PlanCx) -> Vec<Move> {
        let program = cx.program;
        let mut by_primary: BTreeMap<(FileId, u32, u32), Vec<usize>> = BTreeMap::new();
        for (aim, rep) in cx.reported.iter().enumerate() {
            if rep.finding.rule.name() != RULE.id {
                continue;
            }
            let Some(file) = program.file(&rep.finding.path) else { continue };
            by_primary.entry((file, rep.finding.span.start, rep.finding.span.end)).or_default().push(aim);
        }
        if by_primary.is_empty() {
            return Vec::new();
        }

        let mut moves = Vec::new();
        for group in detect(program) {
            if cx.budget.expired() {
                break;
            }
            let primary = &group.members[0];
            let site = &program.files[primary.file].index_policy.sites[primary.site_index];
            let key = (primary.file, site.span.start, site.span.end);
            let Some(aims) = by_primary.remove(&key) else { continue };

            let distinct_files: Vec<FileId> =
                group.members.iter().map(|m| m.file).collect::<BTreeSet<_>>().into_iter().take(MAX_INDEX_POLICY_CALLERS).collect();
            if distinct_files.len() < 3 {
                continue;
            }

            let mut candidate_subsets: Vec<BTreeSet<FileId>> = Vec::new();
            let mut push_subset = |set: BTreeSet<FileId>| {
                if set.len() >= 3 && !candidate_subsets.contains(&set) {
                    candidate_subsets.push(set);
                }
            };

            let all_set: BTreeSet<FileId> = distinct_files.iter().copied().collect();
            push_subset(all_set.clone());

            if distinct_files.len() > 3 {
                // Prefer a subset excluding `CanonicalArrayIndex` callers when 3+ regex callers remain.
                let non_canonical: BTreeSet<FileId> = group
                    .members
                    .iter()
                    .filter(|m| {
                        all_set.contains(&m.file)
                            && program.files[m.file].index_policy.sites[m.site_index].policy != IndexPolicyKind::CanonicalArrayIndex
                    })
                    .map(|m| m.file)
                    .collect();
                push_subset(non_canonical);

                // Also try each leave-one-out subset so any single caller causing a Judge regression is bypassed.
                for &drop_file in &distinct_files {
                    let mut sub = all_set.clone();
                    sub.remove(&drop_file);
                    push_subset(sub);
                }
            }

            for subset in candidate_subsets {
                if cx.budget.expired() {
                    break;
                }
                let selected_members: Vec<IndexPolicyMember> = group.members.iter().filter(|m| subset.contains(&m.file)).cloned().collect();
                let Some(plan) = synthesize_index_policy_subset(program, &group, &selected_members) else {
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
                    aims: aims.clone(),
                    proof: Proof::Semantic { strategy: plan.candidate.strategy, cascading: plan.candidate.cascading },
                    steps: vec![Step { text: plan.candidate.step, at: first_at }],
                    text: plan.candidate.text,
                });
            }
        }
        moves
    }
}

#[cfg(test)]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::front::rewrite::index_policy::{
        IndexProofError, synthesize_index_policy_subset, verify_composed_patch, verify_index_policy_equivalence,
    };
    use crate::model::{FileId, SymbolicOutcome};
    use crate::output::Sort;
    use crate::rules::index_policy::detect;
    use crate::snapshot::Snapshot;
    use crate::targets::Extents;
    use crate::{diff, impact, plan, program, targets, view};
    use std::collections::BTreeMap;
    use std::sync::Arc;

    const EFFECT_PKG_JSON: &str = r#"{
  "name": "effect-shape",
  "private": true,
  "type": "module",
  "exports": {
    "./*": "./src/*.ts",
    "./internal/*": null
  }
}"#;

    const SCHEMA_GETTER_TS: &str = r#"const digitsRegex = /^\d+$/

export function parseBracketPath(raw: string): Array<string | number> {
  return raw.split(".").map((segment) => (digitsRegex.test(segment) ? globalThis.Number(segment) : segment))
}
"#;

    const CONFIG_PROVIDER_TS: &str = r#"const indexRegex = /^(0|[1-9][0-9]*)$/

export function inferArrayLength(keys: ReadonlyArray<string>): number | undefined {
  if (keys.length === 0 || !keys.every((k) => indexRegex.test(k))) {
    return undefined
  }
  const maxIndex = Math.max(...keys.map((k) => parseInt(k, 10)))
  return maxIndex + 1
}
"#;

    const JSON_PATCH_TS: &str = r#"export function parsePatchIndex(token: string, length: number): number {
  if (token === "-") {
    return length
  }
  if (!/^(0|[1-9]\d*)$/.test(token)) {
    throw new Error(`Invalid array index: ${token}`)
  }
  return Number(token)
}
"#;

    // 4th caller inside a class that already triggers `low-cohesion-class` (two disconnected field/method groups).
    // Modifying this class changes its `low-cohesion-class` content key so full Judge rejects the 5-file edit
    // while accepting the clean 4-file edit (`internal/decimalKey.ts` + 3 callers).
    const OPTIC_LOW_COHESION_TS: &str = r#"export class OptionalAccessor {
  private readonly tag: string
  private readonly label: string

  constructor(tag: string, label: string) {
    this.tag = tag
    this.label = label
  }

  readTag(): string {
    return this.tag
  }

  formatTag(): string {
    return `[${this.tag}]`
  }

  hasTag(expected: string): boolean {
    return this.tag === expected
  }

  readLabel(): string {
    return this.label
  }

  formatLabel(): string {
    return `(${this.label})`
  }

  removeKey(target: Record<PropertyKey, unknown> | Array<unknown>, key: PropertyKey): string {
    const index = typeof key === "symbol" ? NaN : Number(key)
    if (Array.isArray(target) && (typeof key === "number" || (String(index) === key && Number.isInteger(index) && index >= 0 && index < 0xFFFFFFFF))) {
      target.splice(index, 1)
    } else if (!Array.isArray(target)) {
      delete target[key]
    }
    return this.label
  }
}
"#;

    const OPTIC_CLEAN_TS: &str = r#"export function deleteKey(target: Record<PropertyKey, unknown> | Array<unknown>, key: PropertyKey): void {
  const index = typeof key === "symbol" ? NaN : Number(key)
  if (Array.isArray(target) && (typeof key === "number" || (String(index) === key && Number.isInteger(index) && index >= 0 && index < 0xFFFFFFFF))) {
    target.splice(index, 1)
  } else if (!Array.isArray(target)) {
    delete target[key]
  }
}
"#;

    #[test]
    fn dual_oracle_excludes_low_cohesion_class_caller_and_rejects_00_same_type_mutation() {
        let files = [
            ("package.json", EFFECT_PKG_JSON),
            ("src/SchemaGetter.ts", SCHEMA_GETTER_TS),
            ("src/ConfigProvider.ts", CONFIG_PROVIDER_TS),
            ("src/JsonPatch.ts", JSON_PATCH_TS),
            ("src/Optic.ts", OPTIC_LOW_COHESION_TS),
        ];

        let snapshot = Snapshot::from_texts(&files);
        let only = vec!["divergent-index-policy".to_string(), "low-cohesion-class".to_string()];
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &only, ignore: &[], allow: None }).unwrap();
        let analysis = program::analyze(&snapshot, &policy).unwrap();
        let raw = analysis.findings.clone();
        let mut reported = diff::full_scan(&analysis.program, analysis.findings, &policy);
        let model = impact::Model::new(&analysis.program);
        view::arrange(&mut reported, Sort::Priority, &model);
        let impacts: Vec<u64> = reported.iter().map(|r| model.impact(r)).collect();
        let tgts = targets::synthesize(&reported, &impacts, &Extents::of(&analysis.program, |_| true), &snapshot);
        let result = plan::run(&analysis.program, &policy, &reported, &tgts, raw);

        // Full Judge rejects the 5-file move (which triggers a `low-cohesion-class` content-key regression on Optic.ts)
        // and lands the clean 4-file move (`src/internal/decimalKey.ts` + 3 callers) with 0 regressions.
        assert_eq!(result.endstate.findings_cured, 1);
        assert!(result.endstate.verified_zero_regressions);
        assert_eq!(result.endstate.patch.files.len(), 4, "expected 1 leaf + 3 callers, leaving Optic.ts untouched");
        assert!(
            !result.endstate.patch.files.iter().any(|f| f.path.as_str() == "src/Optic.ts"),
            "Optic.ts must remain untouched due to Judge low-cohesion-class regression"
        );

        let groups = detect(&analysis.program);
        assert_eq!(groups.len(), 1);
        let group = &groups[0];
        assert_eq!(group.leaf_path.as_str(), "src/internal/decimalKey.ts");
        assert_eq!(group.distinguishing_inputs, vec!["00".to_string(), "4294967295".to_string()]);

        let mut after_texts: BTreeMap<FileId, Arc<str>> = BTreeMap::new();
        let mut leaf_text = None;
        for change in &result.endstate.patch.files {
            if change.path == group.leaf_path {
                leaf_text = change.after.as_deref().map(str::to_owned);
            } else if let Some(fid) = analysis.program.file(&change.path) {
                after_texts.insert(fid, Arc::clone(change.after.as_ref().unwrap()));
            }
        }
        let valid_leaf = leaf_text.expect("created leaf helper must be in patch");

        // 1. Clean 4-file patch verifies 46 symbolic states per caller (46 * 3 = 138).
        let verified_states = verify_index_policy_equivalence(&analysis.program, &group.leaf_path, &valid_leaf, &after_texts)
            .expect("valid 4-file patch must pass 46-state symbolic DFA oracle");
        assert_eq!(verified_states, 138, "expected 46 symbolic states x 3 callers");
        assert!(verify_composed_patch(&analysis.program, &result.endstate.patch));

        // 2. Safe variant (`text.length <= 1` behind `hasDecimalDigits(text)`) still proves equivalent on all 46 states.
        let safe_leaf = valid_leaf.replace("text.length === 1", "text.length <= 1");
        assert_ne!(safe_leaf, valid_leaf);
        assert_eq!(verify_index_policy_equivalence(&analysis.program, &group.leaf_path, &safe_leaf, &after_texts), Ok(138));

        // 3. Deliberately broken `"00"` same-type mutation (`text.length === 1` -> `text.length <= 2`):
        // TypeScript types & Judge STILL pass, yet our 46-state symbolic DFA oracle rejects it with `"00"`!
        let broken_00_leaf = valid_leaf.replace("text.length === 1", "text.length <= 2");
        assert_ne!(broken_00_leaf, valid_leaf);
        let err_00 = verify_index_policy_equivalence(&analysis.program, &group.leaf_path, &broken_00_leaf, &after_texts)
            .expect_err("accepting 2-char 00 strings must be rejected by 46-state symbolic DFA oracle");
        assert!(
            matches!(err_00, IndexProofError::BehaviorMismatch { ref counterexample, .. } if counterexample == "00"),
            "expected shortest counterexample `00`, got {err_00:?}"
        );

        let mut broken_patch = result.endstate.patch.clone();
        for change in &mut broken_patch.files {
            if change.path == group.leaf_path {
                change.after = Some(Arc::from(broken_00_leaf.as_str()));
            }
        }
        assert!(!verify_composed_patch(&analysis.program, &broken_patch), "composed patch verifier must reject `00` mutation");

        // 4. Deliberately broken non-boolean return (`return 0`) must fail as UnsupportedLeafBody.
        let typebad_leaf = valid_leaf.replace("return digitsPattern.test(text)", "return 0");
        assert_ne!(typebad_leaf, valid_leaf);
        let err_bad = verify_index_policy_equivalence(&analysis.program, &group.leaf_path, &typebad_leaf, &after_texts)
            .expect_err("returning 0 from boolean helper must be rejected");
        assert!(matches!(err_bad, IndexProofError::UnsupportedLeafBody { .. }), "expected UnsupportedLeafBody, got {err_bad:?}");
    }

    #[test]
    fn dfa_oracle_rejects_relaxed_4294967295_bound_with_exact_counterexample() {
        let files = [
            ("package.json", EFFECT_PKG_JSON),
            ("src/SchemaGetter.ts", SCHEMA_GETTER_TS),
            ("src/ConfigProvider.ts", CONFIG_PROVIDER_TS),
            ("src/JsonPatch.ts", JSON_PATCH_TS),
            ("src/Optic.ts", OPTIC_CLEAN_TS),
        ];

        let snapshot = Snapshot::from_texts(&files);
        let only = vec!["divergent-index-policy".to_string()];
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &only, ignore: &[], allow: None }).unwrap();
        let analysis = program::analyze(&snapshot, &policy).unwrap();
        let groups = detect(&analysis.program);
        assert_eq!(groups.len(), 1);
        let group = &groups[0];

        // Synthesize the full 4-caller (5-file) plan including `isArrayIndexText`.
        let wide_plan = synthesize_index_policy_subset(&analysis.program, group, &group.members)
            .expect("4-caller clean synthesis must pass 46-state DFA oracle");
        let (leaf_path, valid_leaf) = wide_plan.created_file;
        assert!(valid_leaf.contains("text < \"4294967295\""), "expected strict upper bound in leaf:\n{valid_leaf}");

        let mut after_texts: BTreeMap<FileId, Arc<str>> = BTreeMap::new();
        for m in &group.members {
            let src = analysis.program.snapshot.text(&analysis.program.files[m.file].path).unwrap();
            let mut file_edits: Vec<(usize, usize, String)> = wide_plan
                .candidate
                .edits
                .iter()
                .filter(|e| e.file == m.file)
                .map(|e| (e.start as usize, e.end as usize, e.text.clone()))
                .collect();
            file_edits.sort_by_key(|(s, e, _)| (*s, *e));
            let mut out = String::new();
            let mut cur = 0usize;
            for (s, e, t) in file_edits {
                out.push_str(&src[cur..s]);
                out.push_str(&t);
                cur = e;
            }
            out.push_str(&src[cur..]);
            after_texts.insert(m.file, Arc::from(out));
        }

        // Clean 4-caller plan verifies 46 * 4 = 184 symbolic states.
        assert_eq!(verify_index_policy_equivalence(&analysis.program, &leaf_path, &valid_leaf, &after_texts), Ok(184));

        // Relax `< "4294967295"` by 1 to `<= "4294967295"`: must fail with shortest counterexample `"4294967295"`.
        let relaxed_leaf = valid_leaf.replace("text < \"4294967295\"", "text <= \"4294967295\"");
        assert_ne!(relaxed_leaf, valid_leaf);
        let err = verify_index_policy_equivalence(&analysis.program, &leaf_path, &relaxed_leaf, &after_texts)
            .expect_err("relaxing < 0xFFFFFFFF by 1 must fail 46-state DFA proof");
        assert!(
            matches!(
                err,
                IndexProofError::BehaviorMismatch {
                    ref counterexample,
                    expected: SymbolicOutcome::Bool(false),
                    actual: SymbolicOutcome::Bool(true),
                    ..
                } if counterexample == "4294967295"
            ),
            "expected shortest counterexample `4294967295`, got {err:?}"
        );
    }
}
