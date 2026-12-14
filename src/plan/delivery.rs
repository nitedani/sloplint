//! Structural planner solver (`RepairDeliverySnapshot`) for `stale-snapshot-before-mutation`.

use super::{Generator, Move, MoveKind, PlanCx, semantic_move};
use crate::front::rewrite::FileRewriteCx;
use crate::front::rewrite::delivery::{DeliveryTarget, synthesize_file};
use crate::model::FileId;
use std::collections::BTreeMap;

pub const RULE_ID: &str = "stale-snapshot-before-mutation";

pub struct RepairDeliverySnapshot;

impl Generator for RepairDeliverySnapshot {
    fn seeds(&self, cx: &PlanCx) -> Vec<Move> {
        let program = cx.program;
        let mut by_file: BTreeMap<FileId, Vec<usize>> = BTreeMap::new();
        for (aim, reported) in cx.reported.iter().enumerate() {
            if reported.finding.rule.name() == RULE_ID
                && let Some(file) = program.file(&reported.finding.path)
            {
                by_file.entry(file).or_default().push(aim);
            }
        }
        if by_file.is_empty() {
            return Vec::new();
        }
        let mut moves = Vec::new();
        for (file, aims) in by_file {
            let facts = &program.files[file];
            let Some(text) = program.snapshot.text(&facts.path) else { continue };
            let targets: Vec<DeliveryTarget> = aims
                .iter()
                .map(|&aim| {
                    let span = cx.reported[aim].finding.span;
                    DeliveryTarget { start: span.start, end: span.end }
                })
                .collect();
            let file_cx = FileRewriteCx { file, path: &facts.path, text, facts };
            let candidates = synthesize_file(&file_cx, &targets);
            for (aim, cand_opt) in aims.into_iter().zip(candidates) {
                if let Some(cand) = cand_opt
                    && let Some(mv) = semantic_move(program, MoveKind::RepairSafety, vec![aim], cand)
                {
                    moves.push(mv);
                }
            }
        }
        moves
    }
}
