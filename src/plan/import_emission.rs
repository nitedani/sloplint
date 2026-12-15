//! Planner solver (`ConsolidateImportEmission`) for `scattered-import-emission`.
//!
//! Refuses consolidation whenever any candidate slot fails the Oxc ESM module-mode round-trip
//! contract (`raw_failures > 0`). When all slots pass (`0` failures), synthesizes a zero-import
//! private internal leaf helper (`moduleSyntax.ts`), rewires eligible callers while preserving
//! exact prefixes, suffixes, newlines, semicolons, and evaluation order (inlining safe adjacent
//! single-use immutable temporaries to avoid `god-module` regressions), proves byte-for-byte
//! equivalence with the independent symbolic emitter oracle, and submits the atomic multi-file
//! move to `Judge::judge`.

use super::{Edit, Generator, Move, MoveKind, PlanCx, Proof, Step, syntax};
use crate::front::rewrite::import_emission::synthesize_import_emission_plan;
use crate::model::FileId;
use crate::rules::import_emission::{RULE, detect};
use std::collections::BTreeMap;

pub struct ConsolidateImportEmission;

impl Generator for ConsolidateImportEmission {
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
            // Refuse consolidation until every slot passes the Oxc ESM round-trip contract.
            if group.total_failures > 0 {
                continue;
            }
            let primary = &group.members[0];
            let site = &program.files[primary.file].import_emission.sites[primary.site_index];
            let key = (primary.file, site.span.start, site.span.end);
            let Some(aims) = by_primary.remove(&key) else { continue };

            // Prefer inlining safe adjacent single-use immutable temporaries (avoids `god-module`
            // net line-count regressions); fall back to keeping temporaries only if inlining fails.
            let plan =
                synthesize_import_emission_plan(program, &group, true).or_else(|| synthesize_import_emission_plan(program, &group, false));
            let Some(plan) = plan else {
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
    use crate::front::rewrite::import_emission::{
        ImportProofError, synthesize_import_emission_plan, verify_composed_patch, verify_import_emission_equivalence,
    };
    use crate::model::{FileId, RepoPath};
    use crate::output::Sort;
    use crate::rules::import_emission::detect;
    use crate::snapshot::Snapshot;
    use crate::targets::Extents;
    use crate::{diff, impact, plan, program, targets, view};
    use std::collections::BTreeMap;
    use std::sync::Arc;

    const VITE_PKG_JSON: &str = r#"{
  "name": "vite-shape",
  "private": true,
  "type": "module",
  "exports": {
    ".": "./src/node/index.ts"
  }
}"#;

    // 6 sites in html.ts: 3 raw-quoted with proxy suffix + 3 safe JSON.stringify (matching Vite parent)
    const HTML_PARENT_TS: &str = r#"export function injectHtmlProxies(id: string, url: string, index: number, js: string): string {
  let out = js
  out += `\nimport "${id}?html-proxy&index=${index}.js"`
  out += `\nimport "${id}?html-proxy&inline-css&index=${index}.css"`
  out += `\nimport "${id}?html-proxy&direct&index=${index}.js"`
  out += `\nimport ${JSON.stringify(url)}`
  out += `\nimport ${JSON.stringify(`${id}?inline-module&index=${index}.js`)}`
  const removalKey = `\nimport ${JSON.stringify(url)}`
  out = out.replace(removalKey, '')
  return out
}
"#;

    // 3 raw-quoted sites in importAnalysis.ts: dynamic import, side-effect import, default import
    const IMPORT_ANALYSIS_PARENT_TS: &str = r#"export function emitInterop(url: string, binding: string): string {
  const dyn = `import("${url}").then((m) => m.default)`
  const side = `import "${url}";\n`
  const def = `import ${binding} from "${url}";\n`
  return `${dyn}\n${side}${def}`
}
"#;

    // 1 raw-quoted shared specifier in rolldownDepPlugin.ts (with prefix constant + import/re-export consumers)
    const ROLLDOWN_PARENT_TS: &str = r#"const FS_PREFIX = '/@fs/'

export function emitDepWrapper(id: string, isCss: boolean): string {
  const imported = `"${FS_PREFIX}${id}"`
  if (isCss) {
    return `import ${imported}`
  }
  return `export * from ${imported}`
}
"#;

    // Safe JSON.stringify versions of all 10 sites across the 3 files
    const HTML_SAFE_TS: &str = r#"export function injectHtmlProxies(id: string, url: string, index: number, js: string): string {
  let out = js
  out += `\nimport ${JSON.stringify(`${id}?html-proxy&index=${index}.js`)}`
  out += `\nimport ${JSON.stringify(`${id}?html-proxy&inline-css&index=${index}.css`)}`
  out += `\nimport ${JSON.stringify(`${id}?html-proxy&direct&index=${index}.js`)}`
  out += `\nimport ${JSON.stringify(url)}`
  out += `\nimport ${JSON.stringify(`${id}?inline-module&index=${index}.js`)}`
  const removalKey = `\nimport ${JSON.stringify(url)}`
  out = out.replace(removalKey, '')
  return out
}
"#;

    const IMPORT_ANALYSIS_SAFE_TS: &str = r#"export function emitInterop(url: string, binding: string): string {
  const dyn = `import(${JSON.stringify(url)}).then((m) => m.default)`
  const side = `import ${JSON.stringify(url)};\n`
  const def = `import ${binding} from ${JSON.stringify(url)};\n`
  return `${dyn}\n${side}${def}`
}
"#;

    const ROLLDOWN_SAFE_TS: &str = r#"const FS_PREFIX = '/@fs/'

export function emitDepWrapper(id: string, isCss: boolean): string {
  const imported = JSON.stringify(`${FS_PREFIX}${id}`)
  if (isCss) {
    return `import ${imported}`
  }
  return `export * from ${imported}`
}
"#;

    const INDEX_TS: &str = r#"export { injectHtmlProxies } from './plugins/html'
export { emitInterop } from './plugins/importAnalysis'
export { emitDepWrapper } from './optimizer/rolldownDepPlugin'
"#;

    fn run_planner(files: &[(&str, &str)], only_rules: &[&str]) -> (crate::program::Analysis, crate::plan::Plan) {
        let snapshot = Snapshot::from_texts(files);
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

    #[test]
    fn raw_quote_parent_proves_exact_3003_of_5850_failures_and_refuses_consolidation() {
        let files = [
            ("package.json", VITE_PKG_JSON),
            ("src/node/plugins/html.ts", HTML_PARENT_TS),
            ("src/node/plugins/importAnalysis.ts", IMPORT_ANALYSIS_PARENT_TS),
            ("src/node/optimizer/rolldownDepPlugin.ts", ROLLDOWN_PARENT_TS),
            ("src/node/index.ts", INDEX_TS),
        ];

        let (analysis, result) = run_planner(&files, &["scattered-import-emission"]);
        let groups = detect(&analysis.program);
        assert_eq!(groups.len(), 1);
        let g = &groups[0];
        assert_eq!(g.members.len(), 10);
        assert_eq!(g.total_checked, 5_850);
        assert_eq!(g.total_invalid_or_wrong_shape, 2_270);
        assert_eq!(g.total_different_decoded, 733);
        assert_eq!(g.total_failures, 3_003);
        assert_eq!(g.shortest_counterexample.as_deref(), Some("\""));

        // Must refuse consolidation while raw-quote corruption remains.
        assert!(synthesize_import_emission_plan(&analysis.program, g, true).is_none());
        assert_eq!(result.endstate.findings_cured, 0);
        assert!(result.endstate.patch.files.is_empty());
    }

    #[test]
    fn safe_json_stringify_consolidates_4_files_and_independent_oracle_rejects_raw_quote_429_of_585() {
        let files = [
            ("package.json", VITE_PKG_JSON),
            ("src/node/plugins/html.ts", HTML_SAFE_TS),
            ("src/node/plugins/importAnalysis.ts", IMPORT_ANALYSIS_SAFE_TS),
            ("src/node/optimizer/rolldownDepPlugin.ts", ROLLDOWN_SAFE_TS),
            ("src/node/index.ts", INDEX_TS),
        ];

        let (analysis, result) = run_planner(&files, &["scattered-import-emission"]);
        let groups = detect(&analysis.program);
        assert_eq!(groups.len(), 1);
        let g = &groups[0];
        assert_eq!(g.members.len(), 10);
        assert_eq!(g.total_checked, 5_850);
        assert_eq!(g.total_failures, 0);
        let leaf_path = g.leaf_path.clone().expect("private leaf path must be selected");
        assert_eq!(leaf_path.as_str(), "src/node/moduleSyntax.ts");

        // Full Judge accepts atomic 4-file patch with 0 regressions.
        assert_eq!(result.endstate.findings_cured, 1);
        assert!(result.endstate.verified_zero_regressions);
        assert_eq!(result.endstate.patch.files.len(), 4);

        let mut after_texts: BTreeMap<FileId, Arc<str>> = BTreeMap::new();
        let mut valid_leaf = None;
        for change in &result.endstate.patch.files {
            if change.path == leaf_path {
                valid_leaf = change.after.as_deref().map(str::to_owned);
            } else if let Some(fid) = analysis.program.file(&change.path) {
                after_texts.insert(fid, Arc::clone(change.after.as_ref().unwrap()));
            }
        }
        let valid_leaf = valid_leaf.expect("created leaf helper must be in patch");

        // Single-use removal temporary in html.ts must be inlined cleanly.
        let html_id = analysis.program.file(&RepoPath::new("src/node/plugins/html.ts")).unwrap();
        let html_after = after_texts.get(&html_id).unwrap();
        assert!(!html_after.contains("const removalKey"), "single-use temp should be inlined:\n{html_after}");
        assert!(html_after.contains("out.replace(`\\n${emitSideEffectImport(url)}`, '')"), "inlined replace expected:\n{html_after}");

        // 1. Clean 4-file patch proves all 10 slots symbolically equivalent.
        assert_eq!(verify_import_emission_equivalence(&analysis.program, &leaf_path, &valid_leaf, &after_texts), Ok(10));
        assert!(verify_composed_patch(&analysis.program, &result.endstate.patch));

        // 2. Deliberately broken same-type raw-quote writer (`"${specifier}"` instead of `JSON.stringify(specifier)`):
        // TypeScript types (`string -> string`) STILL match, yet the independent symbolic oracle MUST reject it
        // on shortest counterexample `"` with exact `429/585` failing writer inputs!
        let broken_raw_leaf = valid_leaf.replace("return JSON.stringify(specifier)", "return `\"${specifier}\"`");
        assert_ne!(broken_raw_leaf, valid_leaf);
        let err = verify_import_emission_equivalence(&analysis.program, &leaf_path, &broken_raw_leaf, &after_texts)
            .expect_err("raw-quote writer mutation must be rejected by independent symbolic oracle");
        assert!(
            matches!(
                err,
                ImportProofError::BehaviorMismatch {
                    ref counterexample,
                    failing_inputs: 429,
                    total_inputs: 585,
                    ..
                } if counterexample == "\""
            ),
            "expected BehaviorMismatch on `\"` with 429/585 failing inputs, got {err:?}"
        );

        let mut broken_patch = result.endstate.patch.clone();
        for change in &mut broken_patch.files {
            if change.path == leaf_path {
                change.after = Some(Arc::from(broken_raw_leaf.as_str()));
            }
        }
        assert!(!verify_composed_patch(&analysis.program, &broken_patch), "composed patch verifier must reject raw-quote writer");

        // 3. Outside-grammar mutation (`return specifier.length`) must be rejected as OutsideHelperGrammar.
        let bad_grammar_leaf = valid_leaf.replace("return JSON.stringify(specifier)", "return specifier.length");
        let err_grammar = verify_import_emission_equivalence(&analysis.program, &leaf_path, &bad_grammar_leaf, &after_texts)
            .expect_err("non-string length return must fail helper grammar check");
        assert!(matches!(err_grammar, ImportProofError::OutsideHelperGrammar { .. }), "got {err_grammar:?}");

        // 4. Renamed leaf module and renamed helper functions still pass independent verification!
        let renamed_leaf_path = RepoPath::new("src/node/customEmitter.ts");
        let renamed_leaf = valid_leaf
            .replace("formatModuleSpecifier", "quoteSpec")
            .replace("emitSideEffectImport", "makeBareImport")
            .replace("emitDefaultImport", "makeDefaultImport")
            .replace("emitDynamicImport", "makeLazyImport");
        let renamed_callers: BTreeMap<FileId, Arc<str>> = after_texts
            .iter()
            .map(|(&fid, txt)| {
                let updated = txt
                    .replace("moduleSyntax", "customEmitter")
                    .replace("formatModuleSpecifier", "quoteSpec")
                    .replace("emitSideEffectImport", "makeBareImport")
                    .replace("emitDefaultImport", "makeDefaultImport")
                    .replace("emitDynamicImport", "makeLazyImport");
                (fid, Arc::from(updated))
            })
            .collect();
        assert_eq!(verify_import_emission_equivalence(&analysis.program, &renamed_leaf_path, &renamed_leaf, &renamed_callers), Ok(10));
    }
}
