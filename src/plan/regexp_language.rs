//! Planner solver (`ConsolidateRegExpLanguage`) for `duplicate-regexp-language`.
//!
//! Synthesizes one zero-import sibling leaf utility module exporting the shared constant
//! extension-matcher regex, rewrites all callers to import it, independently proves exact DFA
//! product-automaton language equivalence on the final rewritten bytes, and submits the atomic
//! multi-file move (`Edit::Create` + caller `Edit::Rewrite`s) to `Judge::judge`.

use super::{Edit, Generator, Move, MoveKind, PlanCx, Proof, Step, syntax};
use crate::front::rewrite::regexp_language::synthesize_regexp_language;
use crate::model::FileId;
use crate::rules::regexp_language::{RULE, detect};
use std::collections::BTreeMap;

pub struct ConsolidateRegExpLanguage;

impl Generator for ConsolidateRegExpLanguage {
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
            let decl = &program.files[primary.file].regexp_language.decls[primary.decl_index];
            let key = (primary.file, decl.span.start, decl.span.end);
            let Some(aims) = by_primary.remove(&key) else { continue };
            let Some(plan) = synthesize_regexp_language(program, &group) else { continue };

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
                aims,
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
    use crate::front::rewrite::regexp_language::{RegExpProofError, verify_composed_patch, verify_regexp_language_equivalence};
    use crate::model::FileId;
    use crate::output::Sort;
    use crate::rules::regexp_language::detect;
    use crate::snapshot::Snapshot;
    use crate::targets::Extents;
    use crate::{diff, impact, plan, program, targets, view};
    use std::collections::BTreeMap;
    use std::sync::Arc;

    #[test]
    fn dfa_verifier_rejects_dropped_styl_with_shortest_counterexample_and_composed_patch_fails() {
        let files = [
            ("package.json", r#"{ "name": "vike-shape", "private": true, "type": "module", "exports": { ".": "./node/index.ts" } }"#),
            ("utils/keep.ts", "export function isNonEmpty(s: string): boolean {\n  return s.length > 0;\n}\n"),
            (
                "node/html/inferMediaType.ts",
                "const cssFileRE = /\\.(css|less|sass|scss|styl|stylus|pcss|postcss)($|\\?)/;\n\
                 export function inferMediaType(href: string): string | null {\n  if (cssFileRE.test(href)) return 'text/css';\n  return null;\n}\n",
            ),
            (
                "node/retrievePageAssets.ts",
                "import { inferMediaType } from './html/inferMediaType';\n\
                 const cssFileRE = /\\.(css|less|sass|scss|styl|stylus|pcss|postcss)($|\\?)/;\n\
                 export function isStyleAsset(src: string): boolean {\n  return cssFileRE.test(src) || inferMediaType(src) === 'text/css';\n}\n",
            ),
            (
                "node/plugin/plugins/extractStylesPlugin.ts",
                "const cssLangs = new RegExp(`\\\\.(css|less|sass|scss|styl|stylus|pcss|postcss)($|\\\\?)`);\n\
                 export function shouldExtract(id: string): boolean {\n  return cssLangs.test(id);\n}\n",
            ),
            (
                "node/index.ts",
                "export { inferMediaType } from './html/inferMediaType';\n\
                 export { isStyleAsset } from './retrievePageAssets';\n\
                 export { shouldExtract } from './plugin/plugins/extractStylesPlugin';\n",
            ),
        ];

        let snapshot = Snapshot::from_texts(&files);
        let only = vec!["duplicate-regexp-language".to_string()];
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &only, ignore: &[], allow: None }).unwrap();
        let analysis = program::analyze(&snapshot, &policy).unwrap();
        let raw = analysis.findings.clone();
        let mut reported = diff::full_scan(&analysis.program, analysis.findings, &policy);
        let model = impact::Model::new(&analysis.program);
        view::arrange(&mut reported, Sort::Priority, &model);
        let impacts: Vec<u64> = reported.iter().map(|r| model.impact(r)).collect();
        let tgts = targets::synthesize(&reported, &impacts, &Extents::of(&analysis.program, |_| true), &snapshot);
        let result = plan::run(&analysis.program, &policy, &reported, &tgts, raw);

        assert_eq!(result.endstate.findings_cured, 1);
        assert!(result.endstate.verified_zero_regressions);
        assert_eq!(result.endstate.patch.files.len(), 4, "expected 1 created leaf + 3 caller edits");

        let groups = detect(&analysis.program);
        assert_eq!(groups.len(), 1);
        let group = &groups[0];
        assert!(group.leaf_path.as_str().starts_with("utils/"), "expected sibling utils leaf: {}", group.leaf_path);

        let mut after_texts: BTreeMap<FileId, Arc<str>> = BTreeMap::new();
        let mut leaf_text = None;
        for change in &result.endstate.patch.files {
            if change.path == group.leaf_path {
                leaf_text = change.after.as_deref().map(str::to_owned);
            } else if let Some(fid) = analysis.program.file(&change.path) {
                after_texts.insert(fid, Arc::clone(change.after.as_ref().unwrap()));
            }
        }
        let valid_leaf = leaf_text.expect("created leaf module must be in patch");

        // 1. Valid 4-file patch passes independent DFA product-automaton verification (32 * 3 = 96 states).
        let total_states =
            verify_regexp_language_equivalence(&analysis.program, group, &group.leaf_path, &group.export_name, &valid_leaf, &after_texts)
                .expect("valid patch must pass DFA language proof");
        assert_eq!(total_states, 96, "expected 32 product states per caller across 3 callers");
        assert!(verify_composed_patch(&analysis.program, &result.endstate.patch));

        // 2. Deliberately drop `styl` from the shared leaf regex:
        // TypeScript types & syntax STILL compile cleanly, so Judge alone would accept it!
        // Our independent DFA product-automaton verifier MUST reject it with `.styl` as shortest counterexample.
        let broken_leaf = valid_leaf.replace("|styl|", "|");
        assert_ne!(broken_leaf, valid_leaf, "mutation must drop `styl`");
        let err =
            verify_regexp_language_equivalence(&analysis.program, group, &group.leaf_path, &group.export_name, &broken_leaf, &after_texts)
                .expect_err("dropping .styl must be rejected by DFA product oracle");
        assert!(
            matches!(
                err,
                RegExpProofError::LanguageMismatch {
                    ref counterexample,
                    original_accepts: true,
                    rewritten_accepts: false,
                    states_visited: 27,
                    ..
                } if counterexample == ".styl"
            ),
            "expected shortest counterexample `.styl` after 27 product states, got {err:?}"
        );

        // Mutated composed patch must also be rejected by `verify_composed_patch`.
        let mut broken_patch = result.endstate.patch.clone();
        for change in &mut broken_patch.files {
            if change.path == group.leaf_path {
                change.after = Some(Arc::from(broken_leaf.as_str()));
            }
        }
        assert!(!verify_composed_patch(&analysis.program, &broken_patch), "composed patch verifier must reject dropped .styl");

        // 3. Deliberately export `42` instead of a regex: must be rejected as UnsupportedLeafPattern.
        let non_regex_leaf = format!("export const {} = 42;\n", group.export_name);
        let err_type = verify_regexp_language_equivalence(
            &analysis.program,
            group,
            &group.leaf_path,
            &group.export_name,
            &non_regex_leaf,
            &after_texts,
        )
        .expect_err("exporting 42 must be rejected");
        assert!(matches!(err_type, RegExpProofError::UnsupportedLeafPattern { .. }), "expected UnsupportedLeafPattern, got {err_type:?}");
    }
}
