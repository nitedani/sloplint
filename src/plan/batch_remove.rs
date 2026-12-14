//! Program rule (`repeated-immutable-map-rebuild`) and structural planner solver (`BatchRemove`)
//! for batched immutable record/map deletion that preserves exact no-op reference identity.

use super::{Generator, Move, MoveKind, PlanCx, semantic_move};
use crate::finding::{Finding, Witness};
use crate::front::rewrite::batch_remove::{find_opportunities, synthesize_batch_remove};
use crate::model::Program;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "repeated-immutable-map-rebuild",
    summary: "An immutable record-deletion helper is called repeatedly in `.reduce()` or a loop, rebuilding object maps on every iteration",
    help: "add a single-pass batched helper taking an `Iterable<string>` converted once to a `Set`, copying each map only when a key is removed and returning the original state reference on a miss",
    profile: None,
    priority: Priority::P3,
    category: Category::Correctness,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(program: &Program, out: &mut Vec<Finding>) {
    for opp in find_opportunities(program) {
        let helper_path = &program.files[opp.helper_file].path;
        let map_noun = if opp.field_count == 1 { "map" } else { "maps" };
        for site in &opp.sites {
            let site_path = &program.files[site.file].path;
            let snippet = program
                .snapshot
                .text(site_path)
                .and_then(|t| t.get(site.span.start as usize..site.span.end as usize))
                .unwrap_or(&site.callee_name);
            let subject = format!("{helper_path}::{}::{snippet}", opp.helper_name);
            let message = format!(
                "`{}` rebuilds {} immutable {map_noun} per iteration of this {}; batch deletions in one pass with `{}`",
                opp.helper_name, opp.field_count, site.loop_kind, opp.batch_name
            );
            let mut finding = Finding::new(&RULE, site_path, site.span, &site.anchor, &subject, message);
            finding.measure = opp.field_count as u32;
            finding.witness.push(Witness {
                path: helper_path.clone(),
                span: opp.helper_span,
                note: format!("immutable removal helper `{}` defined here", opp.helper_name),
            });
            out.push(finding);
        }
    }
}

pub struct BatchRemove;

impl Generator for BatchRemove {
    fn seeds(&self, cx: &PlanCx) -> Vec<Move> {
        let mut by_site: BTreeMap<(usize, u32, u32), Vec<usize>> = BTreeMap::new();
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
        for opp in find_opportunities(cx.program) {
            let mut aims = Vec::new();
            for site in &opp.sites {
                if let Some(indices) = by_site.get(&(site.file, site.span.start, site.span.end)) {
                    aims.extend_from_slice(indices);
                }
            }
            if aims.is_empty() {
                continue;
            }
            aims.sort_unstable();
            aims.dedup();
            if let Some(cand) = synthesize_batch_remove(cx.program, &opp)
                && let Some(mv) = semantic_move(cx.program, MoveKind::CleanArchitecture, aims, cand)
            {
                moves.push(mv);
            }
        }
        moves
    }
}
