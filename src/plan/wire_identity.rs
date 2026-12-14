//! Planner solver (`WireIdentityGuard`) for `wire-identity-truncation-collision`.
//!
//! Synthesizes maximal lossless-prefix upper-bound guards (`<= 0xffff` / `> 0xffff` for 16-bit,
//! `<= 0xff` / `> 0xff` for 8-bit) and verifies them on the Board through `Judge::judge`.

use super::{Generator, Move, MoveKind, PlanCx, semantic_move};
use crate::front::rewrite::wire_identity::synthesize_guard;
use crate::model::FileId;
use crate::rules::wire_identity::{RULE, detect};
use std::collections::BTreeMap;

pub struct WireIdentityGuard;

impl Generator for WireIdentityGuard {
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

        let mut moves = Vec::new();
        for col in detect(cx.program) {
            if cx.budget.expired() {
                break;
            }
            let Some(site) = &col.rewrite else { continue };
            let key = (col.admission_file, col.admission_span.start, col.admission_span.end);
            let Some(aims) = by_site.remove(&key) else { continue };
            let Some(cand) = synthesize_guard(cx.program, col.admission_file, site, col.width_bits) else {
                continue;
            };
            if let Some(mv) = semantic_move(cx.program, MoveKind::RepairSafety, aims, cand) {
                moves.push(mv);
            }
        }
        moves
    }
}
