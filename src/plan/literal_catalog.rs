//! Planner solver (`DeriveLiteralCatalog`) for `duplicate-literal-catalog`.
//!
//! Groups connected `(catalog, alias)` matches into one atomic multi-file type-only edit and
//! verifies it on the Board through `Judge::judge` (TS 7.1 Oracle + full rule suite).

use super::{Generator, Move, MoveKind, PlanCx, semantic_move};
use crate::front::rewrite::literal_catalog::synthesize_literal_catalog_group;
use crate::model::FileId;
use crate::rules::literal_catalog::{LiteralCatalogMatch, RULE, detect};
use std::collections::{BTreeMap, BTreeSet};

pub struct DeriveLiteralCatalog;

impl Generator for DeriveLiteralCatalog {
    fn seeds(&self, cx: &PlanCx) -> Vec<Move> {
        let mut by_site: BTreeMap<(FileId, u32, u32), Vec<usize>> = BTreeMap::new();
        for (aim, rep) in cx.reported.iter().enumerate() {
            if rep.finding.rule.name() != RULE.id {
                continue;
            }
            let Some(file) = cx.program.file(&rep.finding.path) else { continue };
            by_site.entry((file, rep.finding.span.start, rep.finding.span.end)).or_default().push(aim);
        }
        if by_site.is_empty() {
            return Vec::new();
        }

        let detected = detect(cx.program);
        if detected.is_empty() {
            return Vec::new();
        }

        // Partition matches into connected components by touched files so independent moves never
        // collide on file offsets while a single catalog + all its option aliases stay atomic.
        let components = connected_components(&detected);
        let mut moves = Vec::new();
        for comp in components {
            if cx.budget.expired() {
                break;
            }
            let group_matches: Vec<LiteralCatalogMatch> = comp.iter().map(|&i| detected[i].clone()).collect();
            let mut aims = Vec::new();
            for m in &group_matches {
                let alias = &cx.program.files[m.alias_file].literal_catalog.aliases[m.alias_index];
                let key = (m.alias_file, alias.span.start, alias.span.end);
                if let Some(indices) = by_site.get(&key) {
                    aims.extend_from_slice(indices);
                }
            }
            if aims.is_empty() {
                continue;
            }
            aims.sort_unstable();
            aims.dedup();

            if let Some(cand) = synthesize_literal_catalog_group(cx.program, &group_matches)
                && let Some(mv) = semantic_move(cx.program, MoveKind::CleanArchitecture, aims, cand)
            {
                moves.push(mv);
            } else if group_matches.len() > 1 {
                // Fall back to individual per-catalog attempts if a multi-alias batch failed verification.
                let mut by_cat: BTreeMap<(FileId, usize), Vec<LiteralCatalogMatch>> = BTreeMap::new();
                for m in group_matches {
                    by_cat.entry((m.catalog_file, m.catalog_index)).or_default().push(m);
                }
                for sub in by_cat.into_values() {
                    if cx.budget.expired() {
                        break;
                    }
                    let mut sub_aims = Vec::new();
                    for m in &sub {
                        let alias = &cx.program.files[m.alias_file].literal_catalog.aliases[m.alias_index];
                        if let Some(indices) = by_site.get(&(m.alias_file, alias.span.start, alias.span.end)) {
                            sub_aims.extend_from_slice(indices);
                        }
                    }
                    sub_aims.sort_unstable();
                    sub_aims.dedup();
                    if sub_aims.is_empty() {
                        continue;
                    }
                    if let Some(cand) = synthesize_literal_catalog_group(cx.program, &sub)
                        && let Some(mv) = semantic_move(cx.program, MoveKind::CleanArchitecture, sub_aims, cand)
                    {
                        moves.push(mv);
                    }
                }
            }
        }
        moves
    }
}

fn connected_components(matches: &[LiteralCatalogMatch]) -> Vec<Vec<usize>> {
    let mut by_file: BTreeMap<FileId, Vec<usize>> = BTreeMap::new();
    for (idx, m) in matches.iter().enumerate() {
        by_file.entry(m.catalog_file).or_default().push(idx);
        if m.alias_file != m.catalog_file {
            by_file.entry(m.alias_file).or_default().push(idx);
        }
    }

    let mut visited = vec![false; matches.len()];
    let mut components = Vec::new();
    for start in 0..matches.len() {
        if visited[start] {
            continue;
        }
        let mut comp = Vec::new();
        let mut stack = vec![start];
        visited[start] = true;
        while let Some(cur) = stack.pop() {
            comp.push(cur);
            let m = &matches[cur];
            let mut touched_files = BTreeSet::new();
            touched_files.insert(m.catalog_file);
            touched_files.insert(m.alias_file);
            for file in touched_files {
                if let Some(neighbors) = by_file.get(&file) {
                    for &next in neighbors {
                        if !visited[next] {
                            visited[next] = true;
                            stack.push(next);
                        }
                    }
                }
            }
        }
        comp.sort_unstable();
        components.push(comp);
    }
    components
}

#[cfg(test)]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::model::RepoPath;
    use crate::output::Sort;
    use crate::snapshot::Snapshot;
    use crate::targets::Extents;
    use crate::{diff, impact, plan, program, targets, view};

    #[test]
    fn derived_catalog_accepts_custom_rejects_number_and_tracks_catalog_edits_in_tsrs() {
        let files = [
            ("package.json", r#"{ "name": "sdk", "private": true, "type": "module", "main": "src/index.ts" }"#),
            (
                "tsconfig.json",
                r#"{ "compilerOptions": { "strict": true, "verbatimModuleSyntax": true, "module": "esnext", "moduleResolution": "bundler", "target": "es2022" } }"#,
            ),
            (
                "src/catalog.ts",
                "const chatModelIds = ['qwen-plus', 'qwen-turbo'] as const;\n\
                 export function hasChatModel(id: string): boolean { return chatModelIds.some((m) => m === id); }\n",
            ),
            ("src/chat-options.ts", "export type ChatModelId = 'qwen-plus' | 'qwen-turbo' | (string & {});\n"),
            (
                "src/provider.ts",
                "import { hasChatModel } from './catalog';\n\
                 import type { ChatModelId } from './chat-options';\n\
                 export function createChat(id: ChatModelId): boolean { return hasChatModel(id); }\n",
            ),
            ("src/index.ts", "export { createChat } from './provider';\nexport type { ChatModelId } from './chat-options';\n"),
        ];

        let snapshot = Snapshot::from_texts(&files);
        let only = vec!["duplicate-literal-catalog".to_string()];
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
        let patched_snapshot = result.endstate.patch.apply(&snapshot).unwrap();
        let catalog_after = patched_snapshot.text(&RepoPath::new("src/catalog.ts")).unwrap().to_string();
        let options_after = patched_snapshot.text(&RepoPath::new("src/chat-options.ts")).unwrap().to_string();

        // Check custom string accepted + numeric rejected + catalog edit automatically updates known set!
        let check_ts = |catalog_src: &str, probe_src: &str| {
            let snap = Snapshot::from_texts(&[
                files[0],
                files[1],
                ("src/catalog.ts", catalog_src),
                ("src/chat-options.ts", &options_after),
                files[4],
                files[5],
                ("src/probe.ts", probe_src),
            ]);
            let pol = Policy::load(&snap, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
            let (prog, _) = program::build(&snap, &pol).unwrap();
            prog.checker.type_errors_for(&RepoPath::new("src/probe.ts"))
        };

        // 1. Custom string & known literal both compile with 0 TS errors.
        let clean = check_ts(
            &catalog_after,
            "import { createChat } from './provider';\n\
             import type { ChatModelIdKnown } from './catalog';\n\
             export const known: ChatModelIdKnown = 'qwen-plus';\n\
             export const custom = createChat('my-custom-string');\n",
        );
        assert!(clean.is_empty(), "expected 0 TS errors on valid custom & known usage: {clean:?}");

        // 2. Numeric argument is rejected by TS 7.1 (TS2345).
        let numeric = check_ts(
            &catalog_after,
            "import { createChat } from './provider';\n\
             export const bad = createChat(42);\n",
        );
        assert!(numeric.contains_key(&2345), "expected TS2345 on numeric model id: {numeric:?}");

        // 3. Updating only `src/catalog.ts` (remove 'qwen-plus', add 'qwen-next') automatically
        //    updates `ChatModelIdKnown`: 'qwen-next' compiles cleanly, 'qwen-plus' fails TS2322!
        let mutated_catalog = catalog_after.replace("'qwen-plus'", "'qwen-next'");
        let added_ok = check_ts(
            &mutated_catalog,
            "import { createChat } from './provider';\n\
             import type { ChatModelIdKnown } from './catalog';\n\
             export const added: ChatModelIdKnown = 'qwen-next';\n\
             export const custom = createChat('still-custom');\n",
        );
        assert!(added_ok.is_empty(), "new catalog entry must be accepted automatically: {added_ok:?}");

        let removed_err = check_ts(
            &mutated_catalog,
            "import type { ChatModelIdKnown } from './catalog';\n\
             export const stale: ChatModelIdKnown = 'qwen-plus';\n",
        );
        assert!(removed_err.contains_key(&2322), "removed catalog entry must fail TS2322 automatically: {removed_err:?}");
    }
}
