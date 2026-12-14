//! `unpaired-registry-contract` program rule and `RegistryContract` multi-file contract solver.

use super::{Generator, Move, MoveKind, PlanCx, semantic_move};
use crate::finding::{Finding, Witness};
use crate::front::rewrite::registry_contract::{detect_registry_contracts, synthesize_registry_contract};
use crate::model::{FileId, Program};
use crate::rules::{Category, Lane, Priority, Rule, Run};
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "unpaired-registry-contract",
    summary: "Paired handler registries whose tag or prefix property widens to `string` without compile-time tuple verification",
    help: "pin each handler's literal tag type in a shared contract and verify each registry's exact order with `satisfies`",
    profile: None,
    priority: Priority::P3,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(program: &Program, out: &mut Vec<Finding>) {
    for report in detect_registry_contracts(program) {
        let primary_path = &program.files[report.primary_registry_file].path;
        let message = format!(
            "{} paired handlers across {} registries widen `{}` to `string` without a compile-time `satisfies` contract",
            report.total_pairs,
            report.registries.len(),
            report.tag_prop
        );
        let mut finding = Finding::new(&RULE, primary_path, report.primary_span, &report.primary_anchor, &report.tag_prop, message);
        finding.measure = report.total_pairs as u32;
        for w in &report.registries {
            if w.file == report.primary_registry_file && w.span == report.primary_span {
                continue;
            }
            finding.witness.push(Witness {
                path: program.files[w.file].path.clone(),
                span: w.span,
                note: format!("{} `{}` ({} handlers, `{}`)", w.role, w.var_name, w.pair_count, w.direction),
            });
        }
        out.push(finding);
    }
}

pub struct RegistryContract;

impl Generator for RegistryContract {
    fn seeds(&self, cx: &PlanCx) -> Vec<Move> {
        let program = cx.program;
        let mut aims_by_loc: BTreeMap<(FileId, u32, u32), Vec<usize>> = BTreeMap::new();
        for (idx, reported) in cx.reported.iter().enumerate() {
            if reported.finding.rule.name() != RULE.id {
                continue;
            }
            let Some(file) = program.file(&reported.finding.path) else { continue };
            aims_by_loc.entry((file, reported.finding.span.start, reported.finding.span.end)).or_default().push(idx);
        }
        if aims_by_loc.is_empty() {
            return Vec::new();
        }

        let mut moves = Vec::new();
        for report in detect_registry_contracts(program) {
            if cx.budget.expired() {
                break;
            }
            let key = (report.primary_registry_file, report.primary_span.start, report.primary_span.end);
            let Some(aims) = aims_by_loc.remove(&key) else { continue };
            let Some(cand) = synthesize_registry_contract(program, report.types_file) else { continue };
            if let Some(mv) = semantic_move(program, MoveKind::CleanArchitecture, aims, cand) {
                moves.push(mv);
            }
        }
        moves
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{Filters, Policy};
    use crate::front::rewrite::registry_contract::unique_perfect_matching;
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
    fn unique_perfect_matching_accepts_bijection_and_rejects_ambiguous_edges() {
        // Unique bijection with permuted order (0->2, 1->0, 2->1).
        let unique = vec![vec![false, false, true], vec![true, false, false], vec![false, true, false]];
        assert_eq!(unique_perfect_matching(&unique), Some(vec![2, 0, 1]));

        // Ambiguous 2x2 block: two alternate perfect matchings exist -> must reject.
        let ambiguous = vec![vec![true, true, false], vec![true, true, false], vec![false, false, true]];
        assert_eq!(unique_perfect_matching(&ambiguous), None);

        // Missing edge: no perfect matching exists.
        let incomplete = vec![vec![true, false, false], vec![true, false, false], vec![false, false, true]];
        assert_eq!(unique_perfect_matching(&incomplete), None);
    }

    #[test]
    fn single_direction_paired_registry_synthesizes_and_clears() {
        let files = [
            ("package.json", r#"{ "name": "codec", "private": true, "type": "module", "main": "src/index.ts" }"#),
            (
                "tsconfig.json",
                r#"{ "compilerOptions": { "strict": true, "verbatimModuleSyntax": true, "module": "esnext", "target": "es2022" } }"#,
            ),
            ("src/constants.ts", "export const TAG_A = '!A:'\nexport const TAG_B = '!B:'\nexport const TAG_C = '!C:'\n"),
            (
                "src/types.ts",
                "export type Contract<V = unknown> = { value: V }\n\
                 export type Encoder<C extends Contract = Contract> = { prefix: string; encode(v: C['value']): string }\n\
                 export type Decoder<C extends Contract = Contract> = { prefix: string; decode(raw: string): C['value'] }\n\
                 export type AContract = Contract<number>\n\
                 export type BContract = Contract<string>\n\
                 export type CContract = Contract<boolean>\n",
            ),
            (
                "src/send/a.ts",
                "import type { AContract, Encoder } from '../types.js'\n\
                 import { TAG_A } from '../constants.js'\n\
                 export const aEncoder: Encoder<AContract> = { prefix: TAG_A, encode: (v) => String(v) }\n",
            ),
            (
                "src/send/b.ts",
                "import type { BContract, Encoder } from '../types.js'\n\
                 import { TAG_B } from '../constants.js'\n\
                 export const bEncoder: Encoder<BContract> = { prefix: TAG_B, encode: (v) => v }\n",
            ),
            (
                "src/send/c.ts",
                "import type { CContract, Encoder } from '../types.js'\n\
                 import { TAG_C } from '../constants.js'\n\
                 export const cEncoder: Encoder<CContract> = { prefix: TAG_C, encode: (v) => (v ? '1' : '0') }\n",
            ),
            (
                "src/read/a.ts",
                "import type { AContract, Decoder } from '../types.js'\n\
                 import { TAG_A } from '../constants.js'\n\
                 export const aDecoder: Decoder<AContract> = { prefix: TAG_A, decode: (raw) => Number(raw) }\n",
            ),
            (
                "src/read/b.ts",
                "import type { BContract, Decoder } from '../types.js'\n\
                 import { TAG_B } from '../constants.js'\n\
                 export const bDecoder: Decoder<BContract> = { prefix: TAG_B, decode: (raw) => raw }\n",
            ),
            (
                "src/read/c.ts",
                "import type { CContract, Decoder } from '../types.js'\n\
                 import { TAG_C } from '../constants.js'\n\
                 export const cDecoder: Decoder<CContract> = { prefix: TAG_C, decode: (raw) => raw === '1' }\n",
            ),
            (
                "src/send/registry.ts",
                "import { aEncoder } from './a.js'\n\
                 import { bEncoder } from './b.js'\n\
                 import { cEncoder } from './c.js'\n\
                 export const encoders = [bEncoder, aEncoder, cEncoder]\n",
            ),
            (
                "src/read/registry.ts",
                "import { aDecoder } from './a.js'\n\
                 import { bDecoder } from './b.js'\n\
                 import { cDecoder } from './c.js'\n\
                 export const decoders = [aDecoder, cDecoder, bDecoder]\n",
            ),
            (
                "src/index.ts",
                "import { encoders } from './send/registry.js'\n\
                 import { decoders } from './read/registry.js'\n\
                 export const count = encoders.length + decoders.length\n",
            ),
        ];

        let (_, reported, result) = run_plan(&files, &["unpaired-registry-contract"]);
        assert_eq!(reported.len(), 1, "expected 1 unpaired-registry-contract finding");
        assert_eq!(result.moves.len(), 1, "expected 1 verified RegistryContract move, advice={:?}", result.advice);
        assert_eq!(result.moves[0].mv.kind, MoveKind::CleanArchitecture);
        assert_eq!(result.endstate.findings_cured, 1);

        let send_reg = result.endstate.patch.files.iter().find(|f| f.path.as_str() == "src/send/registry.ts").unwrap();
        let read_reg = result.endstate.patch.files.iter().find(|f| f.path.as_str() == "src/read/registry.ts").unwrap();
        assert!(send_reg.after.as_deref().unwrap().contains("[bEncoder, aEncoder, cEncoder] satisfies Sequences['encoders']"));
        assert!(read_reg.after.as_deref().unwrap().contains("[aDecoder, cDecoder, bDecoder] satisfies Sequences['decoders']"));
    }
}
