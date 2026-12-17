//! Explore distinct interacting positions. Commuting source edits compose in the DAG.

use super::recheck::{self, Verdict};
use super::{
    Advice, Blunder, Board, Cluster, Cost, Edit, Generator, Line, Link, ModuleId, Move, Payoff, Plan, PlanCx, Proof, Scored, Unproven,
    blunder, dag,
};
use crate::impact::{self, CauseSet, Effects, Score};
use crate::model::{DeclId, FileId};
use rayon::prelude::*;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, OnceLock};
use std::time::Instant;

/// Maximum multi-ply positions explored under a finite time budget.
const MAX_MULTI_PLY_POSITIONS: u32 = 256;

/// Hard ceiling on multi-ply positions even when `--budget none` is set.
const MAX_MULTI_PLY_POSITIONS_HARD: u32 = 1_024;

/// Maximum causal continuation depth (plies) explored regardless of budget.
const MAX_MULTI_PLY_DEPTH: usize = 6;

/// A Board and its runtime cycles, computed once.
#[derive(Clone)]
pub struct Position<'p> {
    pub board: Board<'p>,
    pub(super) impacts: Arc<Vec<u64>>,
    by_file: Arc<Vec<Vec<usize>>>,
    baseline_rechecks: Arc<Vec<OnceLock<Option<Verdict>>>>,
    /// The Board's `components`.
    pub cycles: Vec<Vec<ModuleId>>,
}

impl<'p> Position<'p> {
    pub fn new(board: Board<'p>) -> Self {
        let cycles = board.components();
        Position { board, cycles, impacts: Default::default(), by_file: Default::default(), baseline_rechecks: Default::default() }
    }

    pub(super) fn with_impacts(mut self, cx: &PlanCx, impacts: Vec<u64>) -> Self {
        let mut files = vec![Vec::new(); cx.program.files.len()];
        for (i, r) in cx.reported.iter().enumerate() {
            if let Some(f) = cx.program.file(&r.finding.path) {
                files[f].push(i);
            }
        }
        self.by_file = Arc::new(files);
        self.impacts = Arc::new(impacts);
        self.baseline_rechecks = Arc::new((0..cx.reported.len()).map(|_| OnceLock::new()).collect());
        self
    }

    /// The position after `mv`'s edits.
    pub fn after(&self, mv: &Move) -> Position<'p> {
        let mut board = self.board.clone();
        for edit in &mv.edits {
            board.apply(edit.clone());
        }
        let syntax_only = mv.edits.iter().all(|e| matches!(e, Edit::Rewrite { .. } | Edit::Unite { .. } | Edit::Create { .. }));
        let cycles = if syntax_only { self.cycles.clone() } else { board.components() };
        Position { impacts: self.impacts.clone(), by_file: self.by_file.clone(), baseline_rechecks: Default::default(), board, cycles }
    }

    /// Modules inside a runtime cycle.
    pub fn cyclic_files(&self) -> u32 {
        self.cycles.iter().map(|c| c.len() as u32).sum()
    }
}

/// What a position proves against an earlier one.
#[derive(Clone, Debug, Default)]
pub struct Outcome {
    pub payoff: Payoff,
    /// By index into the reported findings, sorted.
    pub clears: Vec<usize>,
    pub carries: Vec<usize>,
    pub touches: Vec<usize>,
    /// The first rule whose rechecked measure grew.
    pub worse: Option<&'static str>,
}

impl Outcome {
    /// A finding cleared, a file out of a cycle or a state cut.
    pub fn gains(&self) -> bool {
        !self.clears.is_empty() || self.payoff.cyclic_files < 0 || !self.payoff.states_cut.is_zero()
    }
}

/// The effect of `moves`, played in order from `before`, on the position `after` they leave.
pub fn outcome(before: &Position, after: &Position, moves: &[&Move], cx: &PlanCx, links: &[Link]) -> Outcome {
    let program = cx.program;
    let symbols = &program.symbols;
    let edits = || moves.iter().flat_map(|m| &m.edits);
    let moved: BTreeSet<DeclId> =
        edits().filter_map(|e| if let Edit::Move { decls, .. } = e { Some(decls) } else { None }).flatten().copied().collect();
    let present = |d: &DeclId| before.board.members(before.board.home(*d)).binary_search(d).is_ok();
    let deleted: BTreeSet<DeclId> = edits()
        .filter_map(|e| if let Edit::Delete { decls } = e { Some(decls) } else { None })
        .flatten()
        .copied()
        .filter(present)
        .collect();
    let mut edited = edited_modules(&before.board, moves);
    edited.extend(edited_modules(&after.board, moves));
    let mut affected = edited.clone();
    for cycle in before.cycles.iter().chain(&after.cycles).filter(|c| c.iter().any(|m| edited.contains(m))) {
        affected.extend(cycle);
    }
    let aims: BTreeSet<usize> = moves.iter().flat_map(|m| m.aims.iter().copied()).collect();
    let syntax_only = edits().all(|e| matches!(e, Edit::Rewrite { .. } | Edit::Create { .. }));
    let inside = |decls: &BTreeSet<DeclId>, i: usize| {
        let finding = &cx.reported[i].finding;
        decls.iter().any(|&d| {
            let (file, index) = symbols.decls[d];
            program.files[file].path == finding.path && program.files[file].decls[index].span.contains(finding.span)
        })
    };

    let mut clears = BTreeSet::new();
    let mut worse = None;
    let pure_semantic = syntax_only && !moves.is_empty() && moves.iter().all(|mv| matches!(mv.proof, Proof::Semantic { .. }));
    if pure_semantic {
        // Pure syntax-rewrite semantic moves are verified whole-program by `Judge::judge`
        // (all rules + TS compiler diagnostics); skip the quadratic per-file `recheck` loop.
        clears.extend(aims);
    } else {
        let mut nearby = aims.clone();
        if before.by_file.is_empty() {
            nearby.extend(
                cx.reported
                    .iter()
                    .enumerate()
                    .filter_map(|(i, r)| program.file(&r.finding.path).is_some_and(|f| affected.contains(&f)).then_some(i)),
            );
        } else {
            for &f in &affected {
                if let Some(ids) = before.by_file.get(f) {
                    nearby.extend(ids);
                }
            }
        }
        for i in nearby {
            let r = &cx.reported[i];
            if aims.contains(&i)
                && syntax_only
                && moves.iter().any(|mv| matches!(mv.proof, Proof::Demand { .. } | Proof::Semantic { .. }) && mv.aims.contains(&i))
            {
                clears.insert(i);
                continue;
            }
            if inside(&deleted, i) {
                clears.insert(i);
                continue;
            }
            let before_verdict = match before.baseline_rechecks.get(i).filter(|_| before.baseline_rechecks.len() == cx.reported.len()) {
                Some(cell) => *cell.get_or_init(|| recheck::recheck(&before.board, &r.finding, cx.policy)),
                None => recheck::recheck(&before.board, &r.finding, cx.policy),
            };
            match (before_verdict, recheck::recheck(&after.board, &r.finding, cx.policy)) {
                (Some(was), Some(Verdict::Cleared)) if was != Verdict::Cleared => {
                    clears.insert(i);
                }
                (Some(was), Some(Verdict::Worse(now))) if worse.is_none() && measure(was) < now => worse = Some(r.finding.rule.name()),
                _ => {}
            }
        }
    }
    let carries: BTreeSet<usize> = match moved.is_empty() {
        true => BTreeSet::new(),
        false => (0..cx.reported.len()).filter(|&i| !clears.contains(&i) && inside(&moved, i)).collect(),
    };
    let edited_decls: BTreeSet<DeclId> = edits()
        .flat_map(|e| match e {
            Edit::Move { decls, .. } | Edit::Retarget { decls, .. } | Edit::Delete { decls } => decls.clone(),
            Edit::Invert { user, target } => vec![*user, *target],
            Edit::CutImport { .. } | Edit::Unite { .. } | Edit::Rewrite { .. } | Edit::Create { .. } => Vec::new(),
        })
        .collect();
    let touches: BTreeSet<usize> = links
        .iter()
        .filter(|l| edited_decls.contains(&l.root) && !clears.contains(&l.finding) && !carries.contains(&l.finding))
        .map(|l| l.finding)
        .collect();

    let mut cleared = [0; 4];
    for &i in &clears {
        cleared[cx.reported[i].priority as usize] += 1;
    }
    let targets_cleared = cx.targets.list.iter().filter(|t| t.causes.iter().all(|i| clears.contains(i))).count() as u32;
    let states_cut = moves
        .iter()
        .map(|m| match &m.proof {
            Proof::States { raw, reachable, .. } => raw.difference(reachable),
            _ => Default::default(),
        })
        .sum();
    let causes = if before.impacts.is_empty() {
        let model = impact::Model::new(cx.program);
        CauseSet::from_ids(cx.reported, &cx.reported.iter().map(|r| model.impact(r)).collect::<Vec<_>>(), clears.iter().copied())
    } else {
        CauseSet::from_ids(cx.reported, &before.impacts, clears.iter().copied())
    };
    let payoff = Payoff {
        causes,
        cleared,
        targets_cleared,
        cyclic_files: after.cyclic_files() as i32 - before.cyclic_files() as i32,
        states_cut,
        carried: carries.len() as u32,
        touched: touches.len() as u32,
        cost: cost(before, after, moves, (&moved, &deleted), edited),
    };
    let sorted = |set: BTreeSet<usize>| set.into_iter().collect();
    Outcome { payoff, clears: sorted(clears), carries: sorted(carries), touches: sorted(touches), worse }
}

fn measure(verdict: Verdict) -> u32 {
    match verdict {
        Verdict::Cleared => 0,
        Verdict::Stays(m) | Verdict::Worse(m) => m,
    }
}

/// The modules the moves' edits change, by their homes on `board`.
pub fn edited_modules(board: &Board, moves: &[&Move]) -> BTreeSet<ModuleId> {
    let mut modules = BTreeSet::new();
    for edit in moves.iter().flat_map(|m| &m.edits) {
        match edit {
            Edit::Move { from, to, .. } => modules.extend([*from, *to]),
            Edit::Retarget { importer, via, .. } => modules.extend([*importer, *via]),
            Edit::Invert { user, target } => modules.extend([board.home(*user), board.home(*target)]),
            Edit::Delete { decls } => modules.extend(decls.iter().map(|d| board.home(*d))),
            Edit::CutImport { file, .. } | Edit::Unite { file, .. } | Edit::Rewrite { file, .. } => {
                modules.insert(*file);
            }
            Edit::Create { .. } => {}
        }
    }
    modules
}

/// What a person edits to make the moves: `gone` holds the declarations they move and delete.
fn cost(
    before: &Position,
    after: &Position,
    moves: &[&Move],
    gone: (&BTreeSet<DeclId>, &BTreeSet<DeclId>),
    mut files: BTreeSet<ModuleId>,
) -> Cost {
    let (moved, deleted) = gone;
    let program = before.board.program();
    let symbols = &program.symbols;
    let (was, now) = (&before.board, &after.board);
    let local_targets = moved.iter().flat_map(|&d| symbols.uses[d].iter().filter(|u| u.import.is_none()).filter_map(|u| u.target));
    let exposed: BTreeSet<DeclId> = moved.iter().copied().chain(local_targets).collect();
    let newly_exported = exposed
        .iter()
        .filter(|&&d| {
            let (file, index) = symbols.decls[d];
            program.files[file].decls[index].exports.is_empty() && symbols.users[d].iter().any(|&u| now.home(u) != now.home(d))
        })
        .count() as u32;
    let mut callers: BTreeSet<DeclId> = BTreeSet::new();
    for &d in moved.iter().chain(deleted) {
        let rehomed = |u: DeclId| was.home(u) != was.home(d) || now.home(u) != now.home(d);
        callers.extend(symbols.users[d].iter().copied().filter(|&u| !moved.contains(&u) && !deleted.contains(&u) && rehomed(u)));
    }
    let mut inverted = 0;
    for edit in moves.iter().flat_map(|m| &m.edits) {
        if let Edit::Invert { user, .. } = edit {
            inverted += 1;
            callers.extend(&symbols.users[*user]);
        }
    }
    files.extend(callers.iter().map(|&u| now.home(u)));
    let lines_moved = moved
        .iter()
        .map(|&d| {
            let (file, index) = symbols.decls[d];
            let span = program.files[file].decls[index].span;
            let text = program.snapshot.text(&program.files[file].path).map_or("", |t| t);
            text.get(span.start as usize..span.end as usize).map_or(1, |body| body.matches('\n').count() as u32 + 1)
        })
        .sum();
    Cost {
        inverted,
        newly_exported,
        callers: callers.len() as u32,
        files_edited: files.len() as u32,
        decls_moved: moved.len() as u32,
        lines_moved,
    }
}

pub fn score(p: &Payoff) -> Score {
    let mut causes = p.causes.clone();
    if causes.count == 0 {
        for (n, band) in p.cleared.iter().zip([1000, 100, 10, 1]) {
            if *n > 0 {
                causes.band = causes.band.max(band);
                causes.value += u64::from(*n) * band;
            }
        }
    }
    let effects = Effects { cycles: p.cyclic_files.min(0).unsigned_abs(), states: p.states_cut.clone(), leverage: 0 };
    impact::score(&causes, &effects, &p.cost)
}

pub fn compare(a: &Payoff, b: &Payoff) -> Ordering {
    score(b).cmp(&score(a))
}

pub fn beats_on(a: &Payoff, b: &Payoff) -> Option<&'static str> {
    if !compare(a, b).is_lt() {
        return None;
    }
    if score(a).band > score(b).band {
        return Some(match score(a).band {
            1000 => "findings cleared at P1",
            100 => "findings cleared at P2",
            10 => "findings cleared at P3",
            _ => "findings cleared at P4",
        });
    }
    Some(if a.cost.callers < b.cost.callers { "callers edited" } else { "impact per edit" })
}

/// `a` clears every finding `b` clears, cuts as much and costs no more in any dimension.
fn dominates(a: &Outcome, b: &Outcome) -> bool {
    let (pa, pb) = (&a.payoff, &b.payoff);
    let (ca, cb) = (&pa.cost, &pb.cost);
    let costs: [(u32, u32); 6] = [
        (ca.inverted, cb.inverted),
        (ca.newly_exported, cb.newly_exported),
        (ca.callers, cb.callers),
        (ca.files_edited, cb.files_edited),
        (ca.decls_moved, cb.decls_moved),
        (ca.lines_moved, cb.lines_moved),
    ];
    b.clears.iter().all(|i| a.clears.binary_search(i).is_ok())
        && pa.cyclic_files <= pb.cyclic_files
        && pa.states_cut >= pb.states_cut
        && costs.iter().all(|(x, y)| x <= y)
}

/// A line of moves and the position it leaves.
struct Node<'p> {
    moves: Vec<Move>,
    /// Each move's outcome on the position before it.
    steps: Vec<Outcome>,
    position: Position<'p>,
    /// Against the start.
    total: Outcome,
    /// Every edit of the line, sorted: positions reached in another order are the same.
    key: Vec<Edit>,
    /// The seeds the line plays, by index.
    seeds: BTreeSet<usize>,
}

/// Every candidate the generators offer, checked and scored; the best move per target; the best
/// line per root problem, offering every seed and the candidates of each
/// position a line reaches. Keep the start for composition after verification
/// projects the DAG onto the moves with materialized patches.
pub fn search<'p>(
    board: Board<'p>,
    cx: &PlanCx,
    generators: &[&dyn Generator],
    links: Vec<Link>,
    clusters: Vec<Cluster>,
) -> (Plan, Position<'p>) {
    let mut start = Position::new(board);
    let model = impact::Model::new(cx.program);
    start = start.with_impacts(cx, cx.reported.iter().map(|r| model.impact(r)).collect());
    let targets = cx.targets.list.len();
    let mut plan = Plan { best: vec![None; targets], blocked: vec![None; targets], ..Plan::default() };
    let cluster_of = cluster_index(&clusters);
    #[cfg(feature = "profiling")]
    let t_seeds = Instant::now();
    let (seeds, fresh) = rayon::join(
        || {
            generators
                .par_iter()
                .flat_map_iter(|g| {
                    #[cfg(feature = "profiling")]
                    let tg = Instant::now();
                    let out = g.seeds(cx);
                    #[cfg(feature = "profiling")]
                    if tg.elapsed().as_millis() >= 200 {
                        eprintln!(
                            "{{\"stage\":\"gen-seeds\",\"ms\":{},\"count\":{},\"kind\":\"{}\"}}",
                            tg.elapsed().as_millis(),
                            out.len(),
                            out.first().map_or("empty", |m| m.kind.as_str())
                        );
                    }
                    out
                })
                .collect::<Vec<Move>>()
        },
        || {
            generators
                .par_iter()
                .flat_map_iter(|g| {
                    #[cfg(feature = "profiling")]
                    let tg = Instant::now();
                    let out = g.on(&start.board, cx);
                    #[cfg(feature = "profiling")]
                    if tg.elapsed().as_millis() >= 200 {
                        eprintln!(
                            "{{\"stage\":\"gen-on\",\"ms\":{},\"count\":{},\"kind\":\"{}\"}}",
                            tg.elapsed().as_millis(),
                            out.len(),
                            out.first().map_or("empty", |m| m.kind.as_str())
                        );
                    }
                    out
                })
                .collect::<Vec<Move>>()
        },
    );
    #[cfg(feature = "profiling")]
    eprintln!(
        "{{\"stage\":\"search-seeds\",\"ms\":{},\"seeds\":{},\"fresh\":{}}}",
        t_seeds.elapsed().as_millis(),
        seeds.len(),
        fresh.len()
    );
    #[cfg(feature = "profiling")]
    let t_play = Instant::now();
    let mut seen: BTreeSet<Vec<Edit>> = BTreeSet::new();
    let mut rejected: Vec<(usize, Blunder, &Move)> = Vec::new();
    let mut first: Vec<Node> = Vec::new();
    let mut enablers = Vec::new();
    let offered: Vec<(Option<usize>, &Move)> =
        seeds.iter().enumerate().map(|(i, m)| (Some(i), m)).chain(fresh.iter().map(|m| (None, m))).collect();
    let played: Vec<Option<Result<Node, Blunder>>> = offered
        .par_iter()
        .map(|&(_, candidate)| (!candidate.edits.is_empty()).then(|| play(&start, &start, &[], candidate, cx, &links)))
        .collect();
    for (i, ((seed, candidate), result)) in offered.into_iter().zip(played).enumerate() {
        let Some(result) = result else {
            let mut item = advice(candidate, Unproven::NoEdits);
            if let Some(f) = candidate.aims.first().map(|&i| &cx.reported[i].finding) {
                let reason = match f.rule.name() {
                    "speculative-option" | "constant-parameter" => "could not bind the same parameter and default at every closed call",
                    "dead-default" => "cannot remove the default with the same parameter type and ordering",
                    "unpassed-prop" | "phantom-option-member" => "cannot separate this member from its other type or destructuring uses",
                    "write-only-field" => "not every writer resolves to this closed receiver",
                    "duplicate-type-shape" | "duplicate-union" => {
                        "the type declarations do not have a common, non-nominal shape with resolved bindings"
                    }
                    "duplicate-code" => "the clone sites do not resolve to interchangeable functions with identical bodies and captures",
                    "unused-export" | "unnecessary-export-hop" => "the export cannot be isolated in its declaration list",
                    _ => "the generator could not map every affected binding",
                };
                item.reason = format!("{reason} at {}:{}", f.path, f.span.line);
            }
            plan.advice.push(item);
            continue;
        };
        plan.stats.positions += 1;
        match result {
            Ok(node) if !node.steps[0].gains() => {
                plan.advice.push(advice(candidate, Unproven::NoGain));
                if !candidate.aims.is_empty() && seen.insert(node.key.clone()) {
                    enablers.push(Node { seeds: seed.into_iter().collect(), ..node });
                }
            }
            Ok(node) if seen.insert(node.key.clone()) => first.push(Node { seeds: seed.into_iter().collect(), ..node }),
            Ok(_) => {}
            Err(blunder) => rejected.push((i, blunder, candidate)),
        }
    }
    first.sort_by(|a, b| order(a, b, cx));
    let mut survivors = undominated(first, cx);
    for node in &survivors {
        let index = plan.moves.len();
        plan.moves.push(scored(&node.moves[0], &node.steps[0]));
        for t in targets_of(&node.moves[0], cx) {
            plan.best[t].get_or_insert(index);
        }
    }
    for (_, blunder, candidate) in &rejected {
        if !candidate.aims.is_empty() {
            let mut item = advice(candidate, Unproven::NoGain);
            item.classification = match blunder {
                Blunder::Widens { .. } => "open_api",
                Blunder::CycleGrows { .. } | Blunder::RuleWorsens { .. } | Blunder::BehaviorChanged { .. } => "real_regression",
                Blunder::OnlyMoves | Blunder::Satellite => "no_benefit",
                _ => "unresolved_impl",
            };
            item.reason = blunder.reason();
            plan.advice.push(item);
        }
        for t in targets_of(candidate, cx).into_iter().filter(|&t| plan.best[t].is_none()) {
            plan.blocked[t].get_or_insert_with(|| blunder.clone());
        }
    }
    plan.stats.blunders = rejected.into_iter().map(|(i, blunder, _)| (i, blunder)).collect();
    #[cfg(feature = "profiling")]
    eprintln!(
        "{{\"stage\":\"search-play\",\"ms\":{},\"survivors\":{},\"blunders\":{}}}",
        t_play.elapsed().as_millis(),
        survivors.len(),
        plan.stats.blunders.len()
    );

    // Cap multi-ply lookahead so ply-1 verification gets the bulk of any limited budget.
    let limited = cx.budget.is_limited();
    let multi_ply_deadline = cx.budget.left().and_then(|left| Instant::now().checked_add(left.min(std::time::Duration::from_secs(2)) / 2));
    let mut multi_ply_positions: u32 = 0;
    let stop_multi_ply = |positions: u32| {
        cx.budget.expired()
            || multi_ply_deadline.is_some_and(|d| Instant::now() >= d)
            || positions >= if limited { MAX_MULTI_PLY_POSITIONS } else { MAX_MULTI_PLY_POSITIONS_HARD }
    };

    #[cfg(feature = "profiling")]
    let t_mp = Instant::now();
    // Pre-filter seeds that can participate in multi-ply continuations (skipping ~95% pure
    // syntax-rewrite seeds once instead of scanning all 1,400+ seeds on every ply node).
    let structural_seeds: Vec<(usize, &Move)> = seeds
        .iter()
        .enumerate()
        .filter(|(_, candidate)| {
            !candidate.edits.is_empty()
                && !(candidate.edits.iter().all(|e| matches!(e, Edit::Rewrite { .. } | Edit::Unite { .. } | Edit::Create { .. }))
                    && !candidate.aims.is_empty())
        })
        .collect();
    survivors.extend(enablers);
    let mut plies: Vec<Vec<Node>> = vec![survivors];
    let mut capped = false;
    while plies.len() < MAX_MULTI_PLY_DEPTH && plies.last().is_some_and(|p| !p.is_empty()) {
        let mut next: Vec<Node> = Vec::new();
        let last_ply = plies.last().expect("non-empty ply");
        let eligible: Vec<usize> = (0..last_ply.len())
            .filter(|&i| !last_ply[i].key.iter().all(|e| matches!(e, Edit::Rewrite { .. } | Edit::Unite { .. } | Edit::Create { .. })))
            .collect();
        for node_chunk in eligible.chunks(32) {
            if stop_multi_ply(multi_ply_positions) {
                capped = true;
                break;
            }
            let generated: Vec<(usize, Continuation<'_>, Vec<Move>)> = node_chunk
                .par_iter()
                .map(|&idx| {
                    let node = &last_ply[idx];
                    let line = Continuation::new(node, &cluster_of);
                    let fresh: Vec<Move> = generators.iter().flat_map(|g| g.on_line(&node.position.board, cx, &line)).collect();
                    (idx, line, fresh)
                })
                .collect();
            let mut work: Vec<(usize, Option<usize>, Move, Vec<Edit>)> = Vec::new();
            let mut queued: BTreeSet<Vec<Edit>> = BTreeSet::new();
            for (idx, line, fresh) in generated {
                if stop_multi_ply(multi_ply_positions) {
                    capped = true;
                    break;
                }
                let node = &last_ply[idx];
                let unplayed = structural_seeds.iter().filter(|(i, _)| !node.seeds.contains(i)).map(|&(i, m)| (Some(i), m));
                for (seed, candidate) in unplayed.chain(fresh.iter().map(|m| (None, m))) {
                    if candidate.edits.iter().all(|e| matches!(e, Edit::Rewrite { .. } | Edit::Unite { .. } | Edit::Create { .. }))
                        && !candidate.aims.is_empty()
                    {
                        continue;
                    }
                    if candidate.edits.iter().any(|e| node.key.contains(e)) {
                        continue;
                    }
                    if !candidate.aims.is_empty() && candidate.aims.iter().all(|i| node.total.clears.contains(i)) {
                        continue;
                    }
                    if candidate.edits.is_empty() || !line.interacts(&node.position.board, candidate) {
                        continue;
                    }
                    let mut key = node.key.clone();
                    key.extend(candidate.edits.iter().cloned());
                    key.sort();
                    if seen.contains(&key) || !queued.insert(key.clone()) {
                        continue;
                    }
                    if stop_multi_ply(multi_ply_positions) {
                        capped = true;
                        break;
                    }
                    plan.stats.positions += 1;
                    multi_ply_positions += 1;
                    work.push((idx, seed, candidate.clone(), key));
                }
                if capped {
                    break;
                }
            }
            let played: Vec<_> = work
                .into_par_iter()
                .map(|(idx, seed, candidate, key)| {
                    let node = &last_ply[idx];
                    let res = play(&start, &node.position, &node.moves, &candidate, cx, &links);
                    (idx, seed, key, res)
                })
                .collect();
            for (idx, seed, key, res) in played {
                if let Ok(child) = res
                    && seen.insert(key)
                {
                    let node = &last_ply[idx];
                    let seeds = node.seeds.iter().copied().chain(seed).collect();
                    next.push(Node { steps: [node.steps.clone(), child.steps].concat(), seeds, ..child });
                }
            }
            if capped {
                break;
            }
        }
        next.sort_by(|a, b| order(a, b, cx));
        plies.push(next);
        if capped {
            plan.stats.capped = true;
            break;
        }
    }
    let mut lines: Vec<Node> =
        plies.into_iter().flatten().filter(|n| n.total.gains() && n.steps.last().is_some_and(Outcome::gains)).collect();
    let mut terms = BTreeMap::<usize, Vec<Vec<usize>>>::new();
    let roots = plan.moves.len();
    for node in &lines {
        let mut path = Vec::new();
        for (mv, step) in node.moves.iter().zip(&node.steps) {
            let id = index_of(&mut plan.moves, mv, step);
            if id >= roots && !path.is_empty() {
                terms.entry(id).or_default().push(path.clone());
            }
            path.push(id);
        }
    }
    lines.sort_by(|a, b| order(a, b, cx));

    // One line per root problem, a move's first aim: a line on a solved problem is an alternative.
    lines.sort_by_key(|n| std::cmp::Reverse(n.total.clears.len()));
    let mut chosen: Vec<&Node> = Vec::new();
    let mut problems: BTreeSet<usize> = BTreeSet::new();
    for node in &lines {
        let within = |c: &&Node| node.key.iter().all(|e| c.key.contains(e));
        let solves: BTreeSet<usize> = node.moves.iter().filter_map(|m| m.aims.iter().min().copied()).collect();
        if solves.is_disjoint(&problems) && !chosen.iter().any(within) {
            problems.extend(solves);
            chosen.push(node);
        }
    }
    for (n, node) in chosen.iter().enumerate() {
        let moves = node.moves.iter().zip(&node.steps).map(|(mv, step)| index_of(&mut plan.moves, mv, step)).collect();
        let beats_next_on = chosen.get(n + 1).and_then(|next| beats_on(&node.total.payoff, &next.total.payoff));
        plan.lines.push(Line { moves, payoff: node.total.payoff.clone(), beats_next_on });
    }
    // A candidate that gains nothing on the start but does on a line is a move of that line.
    plan.advice.retain(|a| {
        !plan.moves.iter().any(|m| m.mv.kind == a.kind && m.mv.edits == a.edits && a.aims.iter().all(|i| m.mv.aims.contains(i)))
    });
    #[cfg(feature = "profiling")]
    eprintln!("{{\"stage\":\"search-multi-ply\",\"ms\":{},\"lines\":{}}}", t_mp.elapsed().as_millis(), lines.len());
    #[cfg(feature = "profiling")]
    let t_dag = Instant::now();
    plan.dag = dag::build(&start, &plan.moves, cx, &links, &cluster_of);
    #[cfg(feature = "profiling")]
    eprintln!("{{\"stage\":\"search-dag\",\"ms\":{},\"moves\":{}}}", t_dag.elapsed().as_millis(), plan.moves.len());
    plan.dag.record(terms);
    plan.links = links;
    plan.clusters = clusters;
    (plan, start)
}

fn step_eval<'p>(at: &Position<'p>, mv: &Move, cx: &PlanCx, links: &[Link]) -> (Position<'p>, Outcome, Option<Blunder>) {
    let position = at.after(mv);
    let out = outcome(at, &position, &[mv], cx, links);
    let blunder = blunder::check(at, &position, mv, &out, cx);
    (position, out, blunder)
}

/// `mv` played on `at`: the position it leaves and its outcome there, or the blunder it is there.
pub fn step<'p>(at: &Position<'p>, mv: &Move, cx: &PlanCx, links: &[Link]) -> Result<(Position<'p>, Outcome), Blunder> {
    let (position, out, blunder) = step_eval(at, mv, cx, links);
    match blunder {
        Some(blunder) => Err(blunder),
        None => Ok((position, out)),
    }
}

/// `mv`, generated on another position, as made on `board`: each module it creates that `board`
/// already has gets a fresh id. `None` when a declaration it moves no longer lives where it takes it from.
pub fn rebased(board: &Board, mv: &Move) -> Option<Move> {
    let files = board.program().files.len();
    let mut taken: BTreeSet<ModuleId> = BTreeSet::new();
    let mut created: BTreeSet<ModuleId> = BTreeSet::new();
    for edit in &mv.edits {
        if let Edit::Move { decls, from, to } = edit {
            if decls.iter().any(|d| board.home(*d) != *from) {
                return None;
            }
            taken.insert(*from);
            created.extend((*to >= files).then_some(*to));
        }
    }
    let clashing: Vec<ModuleId> = created.difference(&taken).copied().filter(|&m| m < board.modules()).collect();
    let next = created.iter().map(|m| m + 1).max().map_or(0, |m| m.max(board.modules()));
    let fresh: BTreeMap<ModuleId, ModuleId> = clashing.iter().enumerate().map(|(n, &m)| (m, next + n)).collect();
    let mut mv = mv.clone();
    for edit in &mut mv.edits {
        if let Edit::Move { to, .. } = edit {
            *to = fresh.get(to).copied().unwrap_or(*to);
        }
    }
    Some(mv)
}

/// The line `prior` then `candidate`, or the blunder `candidate` is on `at`.
fn play<'p>(
    start: &Position<'p>,
    at: &Position<'p>,
    prior: &[Move],
    candidate: &Move,
    cx: &PlanCx,
    links: &[Link],
) -> Result<Node<'p>, Blunder> {
    let (position, step) = match step_eval(at, candidate, cx, links) {
        (position, out, None) => (position, out),
        (position, out, Some(Blunder::OnlyMoves)) if !candidate.aims.is_empty() => (position, out),
        (_, _, Some(blunder)) => return Err(blunder),
    };
    let mut moves = prior.to_vec();
    moves.push(candidate.clone());
    let total = match prior.is_empty() {
        true => step.clone(),
        false => outcome(start, &position, &moves.iter().collect::<Vec<_>>(), cx, links),
    };
    let mut key: Vec<Edit> = moves.iter().flat_map(|m| m.edits.iter().cloned()).collect();
    key.sort();
    Ok(Node { moves, steps: vec![step], position, total, key, seeds: BTreeSet::new() })
}

pub(super) fn advice(candidate: &Move, unproven: Unproven) -> Advice {
    Advice {
        classification: match unproven {
            Unproven::NoEdits => "unresolved_impl",
            Unproven::NoGain => "no_benefit",
        },
        reason: match unproven {
            Unproven::NoEdits => "the affected bindings could not be mapped",
            Unproven::NoGain => "no observed change",
        }
        .into(),
        kind: candidate.kind,
        edits: candidate.edits.clone(),
        aims: candidate.aims.clone(),
        steps: candidate.steps.clone(),
        text: candidate.text.clone(),
        unproven,
    }
}

/// Lines by payoff, then by where their first move starts, then by their edits.
fn order(a: &Node, b: &Node, cx: &PlanCx) -> Ordering {
    let by_anchor = || anchor(&a.moves[0], cx).cmp(&anchor(&b.moves[0], cx));
    compare(&a.total.payoff, &b.total.payoff).then_with(by_anchor).then_with(|| a.key.cmp(&b.key))
}

/// The path of the move's first target, else of its first aim, and where its first step starts.
fn anchor<'a>(mv: &Move, cx: &'a PlanCx) -> (Option<&'a str>, Option<(FileId, u32)>) {
    let path = mv.aims.first().map(|&i| match cx.targets.of.get(i).copied().flatten() {
        Some(t) => cx.targets.list[t].path.as_str(),
        None => cx.reported[i].finding.path.as_str(),
    });
    (path, mv.steps.iter().find_map(|s| s.at).map(|(file, span)| (file, span.start)))
}

/// Drops each move that a better-ordered move for a common target dominates.
fn undominated<'p>(ranked: Vec<Node<'p>>, cx: &PlanCx) -> Vec<Node<'p>> {
    let targets: Vec<BTreeSet<usize>> = ranked.iter().map(|n| targets_of(&n.moves[0], cx)).collect();
    let dominated: Vec<bool> = (0..ranked.len())
        .map(|b| {
            (0..b).any(|a| {
                !targets[a].is_disjoint(&targets[b])
                    && ranked[a].key.iter().all(|edit| {
                        ranked[b].key.iter().any(|e| match (edit, e) {
                            (Edit::Delete { decls: a }, Edit::Delete { decls: b }) => a.iter().all(|d| b.contains(d)),
                            _ => edit == e,
                        })
                    })
                    && dominates(&ranked[a].total, &ranked[b].total)
            })
        })
        .collect();
    ranked.into_iter().zip(dominated).filter(|(_, d)| !d).map(|(n, _)| n).collect()
}

/// The refactor targets the move's aims cause or sit inside.
pub fn targets_of(mv: &Move, cx: &PlanCx) -> BTreeSet<usize> {
    mv.aims.iter().filter_map(|&i| cx.targets.of.get(i).copied().flatten()).collect()
}

/// Per finding, the clusters it is in.
pub(super) fn cluster_index(clusters: &[Cluster]) -> BTreeMap<usize, Vec<usize>> {
    let mut of: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (c, cluster) in clusters.iter().enumerate() {
        for &f in &cluster.findings {
            of.entry(f).or_default().push(c);
        }
    }
    of
}

/// Compute the line's interaction frame once, before expanding a position.
/// Generators may rule out whole families only when every possible member
/// would fail the same interaction test as an already generated candidate.
pub struct Continuation<'a> {
    pub modules: BTreeSet<ModuleId>,
    pub solved: &'a [usize],
    pub cycles: &'a [Vec<ModuleId>],
    cluster_of: &'a BTreeMap<usize, Vec<usize>>,
    clusters: BTreeSet<usize>,
}

impl<'a> Continuation<'a> {
    fn new(node: &'a Node, cluster_of: &'a BTreeMap<usize, Vec<usize>>) -> Self {
        let moves = node.moves.iter().collect::<Vec<_>>();
        let modules = edited_modules(&node.position.board, &moves);
        let clusters = moves.iter().flat_map(|m| &m.aims).filter_map(|i| cluster_of.get(i)).flatten().copied().collect();
        Self { modules, solved: &node.total.clears, cycles: &node.position.cycles, cluster_of, clusters }
    }

    pub fn related(&self, aim: usize) -> bool {
        self.cluster_of.get(&aim).is_some_and(|ids| ids.iter().any(|id| self.clusters.contains(id)))
    }

    fn interacts(&self, board: &Board, candidate: &Move) -> bool {
        candidate.aims.iter().any(|&i| self.related(i)) || !edited_modules(board, &[candidate]).is_disjoint(&self.modules)
    }
}

fn scored(mv: &Move, step: &Outcome) -> Scored {
    Scored {
        explanation: String::new(),
        mv: mv.clone(),
        payoff: step.payoff.clone(),
        clears: step.clears.clone(),
        carries: step.carries.clone(),
        touches: step.touches.clone(),
    }
}

/// The index of `mv` among the plan's moves, added when only a line plays it.
fn index_of(moves: &mut Vec<Scored>, mv: &Move, step: &Outcome) -> usize {
    match moves.iter().position(|s| s.mv.kind == mv.kind && s.mv.edits == mv.edits) {
        Some(i) => i,
        None => {
            moves.push(scored(mv, step));
            moves.len() - 1
        }
    }
}
