//! Planner solver (`ConsolidateListenerDispatch`) for `duplicate-listener-dispatch`.
//!
//! Synthesizes cycle-free shared synchronous `visit` (and `deliver`) helpers and verifies the
//! atomic multi-file refactor through `Judge::judge` (TS 7.1 diagnostics + full rule suite).

use super::{Edit, Generator, Move, MoveKind, PlanCx, Proof, Step, syntax};
use crate::front::rewrite::listener_dispatch::synthesize_cluster;
use crate::model::FileId;
use crate::rules::listener_dispatch::{RULE, detect};
use std::collections::BTreeMap;

pub struct ConsolidateListenerDispatch;

impl Generator for ConsolidateListenerDispatch {
    fn seeds(&self, cx: &PlanCx) -> Vec<Move> {
        let program = cx.program;
        let mut aims_by_primary: BTreeMap<(FileId, u32, u32), Vec<usize>> = BTreeMap::new();
        for (idx, reported) in cx.reported.iter().enumerate() {
            if reported.finding.rule.name() != RULE.id {
                continue;
            }
            let Some(file) = program.file(&reported.finding.path) else { continue };
            aims_by_primary.entry((file, reported.finding.span.start, reported.finding.span.end)).or_default().push(idx);
        }
        if aims_by_primary.is_empty() {
            return Vec::new();
        }

        let mut moves = Vec::new();
        for cluster in detect(program) {
            if cx.budget.expired() {
                break;
            }
            let primary_loop = &program.files[cluster.primary.file].listener_dispatch.loops[cluster.primary.loop_index];
            let key = (cluster.primary.file, primary_loop.span.start, primary_loop.span.end);
            let Some(aims) = aims_by_primary.remove(&key) else { continue };
            let Some(plan) = synthesize_cluster(program, &cluster) else { continue };

            let mut edits = Vec::with_capacity(plan.candidate.edits.len() + usize::from(plan.created_file.is_some()));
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
            if let Some((path, text)) = plan.created_file {
                edits.push(Edit::Create { path, text });
            }
            if edits.is_empty() {
                continue;
            }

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
