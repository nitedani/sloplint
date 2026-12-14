//! Planner solver (`ConsolidateConstructorProjection`) for `duplicate-constructor-projection`.
//!
//! Synthesizes one shared factory helper beside the resolved class, adds direct named re-exports
//! in internal barrels, preserves every caller's own default expressions at call sites, verifies
//! ordered argument-to-slot destination equivalence on the final rewritten bytes, and submits the
//! atomic multi-file move to `Judge::judge`.

use super::{Generator, Move, MoveKind, PlanCx, semantic_move};
use crate::front::rewrite::constructor_projection::synthesize_constructor_projection;
use crate::model::FileId;
use crate::rules::constructor_projection::{RULE, detect};
use std::collections::BTreeMap;

pub struct ConsolidateConstructorProjection;

impl Generator for ConsolidateConstructorProjection {
    fn seeds(&self, cx: &PlanCx) -> Vec<Move> {
        let mut by_primary: BTreeMap<(FileId, u32, u32), Vec<usize>> = BTreeMap::new();
        for (aim, rep) in cx.reported.iter().enumerate() {
            if rep.finding.rule.name() != RULE.id {
                continue;
            }
            let Some(file) = cx.program.file(&rep.finding.path) else { continue };
            by_primary.entry((file, rep.finding.span.start, rep.finding.span.end)).or_default().push(aim);
        }
        if by_primary.is_empty() {
            return Vec::new();
        }

        let mut moves = Vec::new();
        for family in detect(cx.program) {
            if cx.budget.expired() {
                break;
            }
            let primary = &family.members[0];
            let site = &cx.program.files[primary.file].constructor_projection.sites[primary.site_index];
            let key = (primary.file, site.span.start, site.span.end);
            let Some(aims) = by_primary.remove(&key) else { continue };
            if let Some(cand) = synthesize_constructor_projection(cx.program, &family)
                && let Some(mv) = semantic_move(cx.program, MoveKind::CleanArchitecture, aims, cand)
            {
                moves.push(mv);
            }
        }
        moves
    }
}

#[cfg(test)]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::front::rewrite::constructor_projection::{SlotProofError, verify_slot_destination_equivalence};
    use crate::model::{FileId, RepoPath};
    use crate::output::Sort;
    use crate::rules::constructor_projection::detect;
    use crate::snapshot::Snapshot;
    use crate::targets::Extents;
    use crate::{diff, impact, plan, program, targets, view};
    use std::collections::BTreeMap;
    use std::sync::Arc;

    #[test]
    fn symbolic_slot_verifier_rejects_swapped_same_typed_string_parameters() {
        let files = [
            ("package.json", r#"{ "name": "ai-sdk", "private": true, "type": "module", "main": "src/index.ts" }"#),
            (
                "tsconfig.json",
                r#"{ "compilerOptions": { "strict": true, "module": "nodenext", "moduleResolution": "nodenext", "target": "es2022" } }"#,
            ),
            (
                "src/providers/openai/chat.ts",
                "export interface OpenAIAdapterConfig {\n  apiKey: string;\n  baseUrl?: string;\n}\n\n\
                 export class OpenAIAdapter {\n  constructor(public readonly config: OpenAIAdapterConfig, public readonly model: string) {}\n}\n",
            ),
            ("src/providers/openai.ts", "export { OpenAIAdapter } from './openai/chat.js';\n"),
            (
                "src/providers/groq.ts",
                "import { OpenAIAdapter } from './openai.js';\n\
                 export class GroqProvider {\n  constructor(private readonly config: { apiKey: string; baseUrl?: string }) {}\n  \
                 chat(model: string) {\n    return new OpenAIAdapter({ apiKey: this.config.apiKey, baseUrl: this.config.baseUrl ?? 'https://api.groq.com/v1' }, model);\n  }\n}\n",
            ),
            (
                "src/providers/azure.ts",
                "import { OpenAIAdapter } from './openai.js';\n\
                 export class AzureProvider {\n  constructor(private readonly config: { apiKey: string; baseUrl?: string }) {}\n  \
                 chat(model: string) {\n    return new OpenAIAdapter({ apiKey: this.config.apiKey, baseUrl: this.config.baseUrl }, model);\n  }\n}\n",
            ),
            (
                "src/providers/ollama.ts",
                "import { OpenAIAdapter } from './openai.js';\n\
                 export class OllamaProvider {\n  constructor(private readonly config: { baseUrl?: string }) {}\n  \
                 chat(model: string) {\n    return new OpenAIAdapter({ apiKey: 'ollama', baseUrl: this.config.baseUrl ?? 'http://localhost:11434/v1' }, model);\n  }\n}\n",
            ),
            (
                "src/index.ts",
                "export { OpenAIAdapter } from './providers/openai.js';\n\
                 export { GroqProvider } from './providers/groq.js';\n\
                 export { AzureProvider } from './providers/azure.js';\n\
                 export { OllamaProvider } from './providers/ollama.js';\n",
            ),
        ];

        let snapshot = Snapshot::from_texts(&files);
        let only = vec!["duplicate-constructor-projection".to_string()];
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

        let families = detect(&analysis.program);
        assert_eq!(families.len(), 1);
        let family = &families[0];

        let mut after_texts: BTreeMap<FileId, Arc<str>> = BTreeMap::new();
        for change in &result.endstate.patch.files {
            let fid = analysis.program.file(&change.path).unwrap();
            after_texts.insert(fid, Arc::clone(change.after.as_ref().unwrap()));
        }

        // Valid synthesized patch passes the independent symbolic slot-destination verifier.
        assert_eq!(verify_slot_destination_equivalence(&analysis.program, family, "createOpenAIAdapter", &after_texts), Ok(()));

        // Deliberately swap the two `string` parameters (`apiKey` <-> `model`) inside the helper:
        // TypeScript types STILL match (`string` and `string`), so Judge alone would accept it!
        let decl_fid = analysis.program.file(&RepoPath::new("src/providers/openai/chat.ts")).unwrap();
        let valid_decl = after_texts.get(&decl_fid).unwrap().to_string();
        let swapped_decl = valid_decl.replace(
            "return new OpenAIAdapter({ apiKey, baseUrl }, model);",
            "return new OpenAIAdapter({ apiKey: model, baseUrl }, apiKey);",
        );
        assert_ne!(valid_decl, swapped_decl, "swap replacement must mutate helper body");
        after_texts.insert(decl_fid, Arc::from(swapped_decl));

        let err = verify_slot_destination_equivalence(&analysis.program, family, "createOpenAIAdapter", &after_texts).unwrap_err();
        assert_eq!(
            err,
            SlotProofError::SlotDestinationMismatch { slot: "apiKey".to_string(), expected_arg_index: 0, actual_arg_index: 2 },
            "swapped same-typed string slots must be rejected by symbolic slot verifier: {err:?}"
        );

        // Restore valid helper, then drop Groq's `??` default expression at the call site:
        // must be rejected as CallerArgumentMismatch even though types still match.
        after_texts.insert(decl_fid, Arc::from(valid_decl));
        let groq_fid = analysis.program.file(&RepoPath::new("src/providers/groq.ts")).unwrap();
        let valid_groq = after_texts.get(&groq_fid).unwrap().to_string();
        let dropped_default = valid_groq.replace("this.config.baseUrl ?? 'https://api.groq.com/v1'", "this.config.baseUrl");
        assert_ne!(valid_groq, dropped_default);
        after_texts.insert(groq_fid, Arc::from(dropped_default));

        let err2 = verify_slot_destination_equivalence(&analysis.program, family, "createOpenAIAdapter", &after_texts).unwrap_err();
        assert_eq!(
            err2,
            SlotProofError::CallerArgumentMismatch { file: "src/providers/groq.ts".to_string(), site: 0, arg_index: 1 },
            "dropped caller default expression must be rejected: {err2:?}"
        );
    }
}
