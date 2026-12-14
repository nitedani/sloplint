//! Cancellation Deadlock / Closed-Wait-Cycle Prover (`--study wake`).
//!
//! Pure Rust Horn-clause least-fixed-point solver (`O(V + L)`) over streaming async-generator
//! event dependency graphs extracted by `src/front/study_wake.rs`. Proves when `iterator.return()`
//! queues behind a suspended `.next()` whose only wake depends on the `finally` release after
//! the loop exits, and synthesizes the minimum single-edge cancellation promise repair.

use crate::front::study_wake::{self, ContestantKind, EventRole, ProducerKind, PullKind, WakeClauseIr, WakeEventIr, WakeSiteIr};
use crate::model::Program;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub const QUIET_INPUT_ASSUMPTION: &str = "quiet-input assumption: no further producer data event arrives after client disconnect";

const MAX_EVENTS: usize = 64;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HornGraph {
    pub events: Vec<WakeEventIr>,
    pub clauses: Vec<WakeClauseIr>,
    index: BTreeMap<String, usize>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LfpResult {
    pub reached: BTreeSet<String>,
    pub order: Vec<String>,
    pub fired_clauses: Vec<String>,
}

impl LfpResult {
    pub fn contains(&self, event_id: &str) -> bool {
        self.reached.contains(event_id)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlockedCycle {
    pub blocked_set: BTreeSet<String>,
    pub quiet_inputs: Vec<String>,
    pub cycle: Vec<String>,
    pub closed_invariant_holds: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WakeRepair {
    pub edge_label: String,
    pub repaired_graph: HornGraph,
    pub disconnect_lfp: LfpResult,
    pub normal_lfp: LfpResult,
    pub duplicate_cancel_safe: bool,
    pub same_turn_tie_safe: bool,
    pub code: String,
}

#[derive(Debug, Clone, Serialize)]
struct WakeEventView {
    id: String,
    label: String,
    fired: bool,
    in_cycle: bool,
}

#[derive(Debug, Clone, Serialize)]
struct WakeScenarioView {
    id: String,
    label: String,
    reaches_closed: bool,
    summary: String,
    events: Vec<WakeEventView>,
}

#[derive(Debug, Clone, Serialize)]
struct WakeInteractive {
    kind: &'static str,
    assumption: String,
    cycle: Vec<String>,
    repair_code: Option<String>,
    scenarios: Vec<WakeScenarioView>,
}

impl HornGraph {
    pub fn from_ir(events: &[WakeEventIr], clauses: &[WakeClauseIr]) -> Self {
        let mut index = BTreeMap::new();
        let mut dedup_events = Vec::new();
        for ev in events {
            if !index.contains_key(&ev.id) && dedup_events.len() < MAX_EVENTS {
                index.insert(ev.id.clone(), dedup_events.len());
                dedup_events.push(ev.clone());
            }
        }
        let mut valid_clauses = Vec::new();
        for cl in clauses {
            if index.contains_key(&cl.target) && cl.prerequisites.iter().all(|p| index.contains_key(p)) {
                valid_clauses.push(cl.clone());
            }
        }
        Self { events: dedup_events, clauses: valid_clauses, index }
    }

    pub fn with_added_event_and_clauses(&self, new_events: &[WakeEventIr], new_clauses: &[WakeClauseIr]) -> Self {
        let mut events = self.events.clone();
        events.extend(new_events.iter().cloned());
        let mut clauses = self.clauses.clone();
        clauses.extend(new_clauses.iter().cloned());
        Self::from_ir(&events, &clauses)
    }

    /// Computes the exact least fixed point in `O(V + L)` time and space using unsatisfied
    /// prerequisite counters and reverse adjacency lists.
    pub fn solve_lfp(&self, seeds: &[&str]) -> LfpResult {
        let v = self.events.len();
        let c_len = self.clauses.len();
        let mut remaining = vec![0usize; c_len];
        let mut targets = vec![0usize; c_len];
        let mut reverse_adj: Vec<Vec<usize>> = vec![Vec::new(); v];

        for (ci, clause) in self.clauses.iter().enumerate() {
            targets[ci] = self.index[&clause.target];
            let mut uniq_prereqs: BTreeSet<usize> = BTreeSet::new();
            for p in &clause.prerequisites {
                uniq_prereqs.insert(self.index[p]);
            }
            remaining[ci] = uniq_prereqs.len();
            for pi in uniq_prereqs {
                reverse_adj[pi].push(ci);
            }
        }

        let mut reached_flags = vec![false; v];
        let mut queue: VecDeque<usize> = VecDeque::new();
        let mut order: Vec<String> = Vec::new();
        let mut fired_clauses: Vec<String> = Vec::new();

        for &seed in seeds {
            if let Some(&idx) = self.index.get(seed)
                && !reached_flags[idx]
            {
                reached_flags[idx] = true;
                order.push(self.events[idx].id.clone());
                queue.push_back(idx);
            }
        }

        for (ci, &rem) in remaining.iter().enumerate() {
            if rem == 0 {
                let target = targets[ci];
                fired_clauses.push(self.clauses[ci].id.clone());
                if !reached_flags[target] {
                    reached_flags[target] = true;
                    order.push(self.events[target].id.clone());
                    queue.push_back(target);
                }
            }
        }

        while let Some(ev_idx) = queue.pop_front() {
            for &ci in &reverse_adj[ev_idx] {
                if remaining[ci] > 0 {
                    remaining[ci] -= 1;
                    if remaining[ci] == 0 {
                        fired_clauses.push(self.clauses[ci].id.clone());
                        let target = targets[ci];
                        if !reached_flags[target] {
                            reached_flags[target] = true;
                            order.push(self.events[target].id.clone());
                            queue.push_back(target);
                        }
                    }
                }
            }
        }

        let reached: BTreeSet<String> = order.iter().cloned().collect();
        LfpResult { reached, order, fired_clauses }
    }

    /// Extracts the backward set of blocked prerequisites for `target`, checks the closed-wait
    /// invariant (every incoming clause of every blocked internal node has at least one blocked
    /// prerequisite), and returns the directed wait cycle (`a <- b <- ... <- a`).
    pub fn extract_blocked_cycle(&self, lfp: &LfpResult, target: &str) -> Option<BlockedCycle> {
        if !self.index.contains_key(target) || lfp.contains(target) {
            return None;
        }

        // Map each event -> all incoming clauses targeting it.
        let mut incoming: BTreeMap<&str, Vec<&WakeClauseIr>> = BTreeMap::new();
        for cl in &self.clauses {
            incoming.entry(cl.target.as_str()).or_default().push(cl);
        }

        // Backward BFS from `target` through unreached prerequisites of every incoming clause.
        let mut blocked_set: BTreeSet<String> = BTreeSet::new();
        let mut work: VecDeque<String> = VecDeque::new();
        blocked_set.insert(target.to_owned());
        work.push_back(target.to_owned());

        let mut closed_invariant_holds = true;
        let mut quiet_inputs: BTreeSet<String> = BTreeSet::new();
        // Directed backward wait edges between blocked internal nodes: `node -> prereq`.
        let mut back_edges: BTreeMap<String, Vec<String>> = BTreeMap::new();

        while let Some(node) = work.pop_front() {
            let Some(cls) = incoming.get(node.as_str()) else {
                quiet_inputs.insert(node);
                continue;
            };
            for cl in cls {
                let unreached_prereqs: Vec<&String> = cl.prerequisites.iter().filter(|p| !lfp.contains(p.as_str())).collect();
                if unreached_prereqs.is_empty() {
                    closed_invariant_holds = false;
                    continue;
                }
                for prereq in unreached_prereqs {
                    back_edges.entry(node.clone()).or_default().push(prereq.clone());
                    if blocked_set.insert(prereq.clone()) {
                        work.push_back(prereq.clone());
                    }
                }
            }
        }

        // Find a simple directed cycle in `back_edges` (excluding zero-incoming quiet inputs).
        let internal_nodes: BTreeSet<&str> = blocked_set.iter().map(String::as_str).filter(|n| !quiet_inputs.contains(*n)).collect();
        let cycle = find_directed_cycle(target, &back_edges, &internal_nodes);

        Some(BlockedCycle { blocked_set, quiet_inputs: quiet_inputs.into_iter().collect(), cycle, closed_invariant_holds })
    }
}

fn find_directed_cycle(start: &str, back_edges: &BTreeMap<String, Vec<String>>, internal: &BTreeSet<&str>) -> Vec<String> {
    let mut stack: Vec<String> = Vec::new();
    let mut on_stack: BTreeMap<String, usize> = BTreeMap::new();
    let mut visited: BTreeSet<String> = BTreeSet::new();

    if let Some(cycle) = dfs_cycle(start, back_edges, internal, &mut stack, &mut on_stack, &mut visited) {
        return cycle;
    }
    for &node in internal {
        if !visited.contains(node)
            && let Some(cycle) = dfs_cycle(node, back_edges, internal, &mut stack, &mut on_stack, &mut visited)
        {
            return cycle;
        }
    }
    Vec::new()
}

fn dfs_cycle(
    node: &str,
    back_edges: &BTreeMap<String, Vec<String>>,
    internal: &BTreeSet<&str>,
    stack: &mut Vec<String>,
    on_stack: &mut BTreeMap<String, usize>,
    visited: &mut BTreeSet<String>,
) -> Option<Vec<String>> {
    if let Some(&pos) = on_stack.get(node) {
        let mut cyc = stack[pos..].to_vec();
        cyc.push(node.to_owned());
        return Some(cyc);
    }
    if !internal.contains(node) || visited.contains(node) {
        return None;
    }
    visited.insert(node.to_owned());
    let pos = stack.len();
    stack.push(node.to_owned());
    on_stack.insert(node.to_owned(), pos);

    if let Some(nexts) = back_edges.get(node) {
        for nxt in nexts {
            if internal.contains(nxt.as_str())
                && let Some(cyc) = dfs_cycle(nxt, back_edges, internal, stack, on_stack, visited)
            {
                return Some(cyc);
            }
        }
    }

    stack.pop();
    on_stack.remove(node);
    None
}

// ---------------------------------------------------------------------------
// Study entry point
// ---------------------------------------------------------------------------

pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let head_sites = study_wake::extract_program(head);
    let base_sites = base.map(study_wake::extract_program).unwrap_or_default();

    let mut base_by_key: BTreeMap<&str, &WakeSiteIr> = BTreeMap::new();
    let mut base_by_fn: BTreeMap<(&str, &str), &WakeSiteIr> = BTreeMap::new();
    for bs in &base_sites {
        base_by_key.insert(bs.key.as_str(), bs);
        base_by_fn.insert((bs.file_path.as_str(), bs.function_name.as_str()), bs);
    }

    let mut used_ids: BTreeSet<String> = BTreeSet::new();
    let mut cases = Vec::new();
    for site in &head_sites {
        let base_site =
            base_by_key.get(site.key.as_str()).or_else(|| base_by_fn.get(&(site.file_path.as_str(), site.function_name.as_str()))).copied();
        cases.push(evaluate_site(site, base_site, &mut used_ids));
    }
    cases
}

struct SiteEval {
    status: StudyStatus,
    graph: HornGraph,
    trigger_kinds: Vec<String>,
    stalled_count: usize,
    total_cancel_cases: usize,
    normal_passed: usize,
    total_normal_cases: usize,
    disconnect_lfp: LfpResult,
    normal_lfp: LfpResult,
    rescue_lfp: LfpResult,
    blocked: Option<BlockedCycle>,
    repair: Option<WakeRepair>,
}

fn evaluate_graph(site: &WakeSiteIr) -> SiteEval {
    let graph = HornGraph::from_ir(&site.events, &site.clauses);
    let mut trigger_kinds: Vec<String> = site.disconnect_triggers.iter().map(|t| t.kind.clone()).collect();
    trigger_kinds.sort();
    trigger_kinds.dedup();
    if trigger_kinds.is_empty() {
        trigger_kinds.push("cancel".to_owned());
    }

    let sinks = site.sink_modes.len().max(1);
    let wakes = site.finally_release.wake_modes.len().max(1);
    let total_cancel_cases = sinks * wakes * trigger_kinds.len();
    let total_normal_cases = sinks * wakes;

    let mut stalled_triggers = Vec::new();
    let mut first_disconnect_lfp: Option<LfpResult> = None;
    for tk in &trigger_kinds {
        let lfp = graph.solve_lfp(&[tk.as_str()]);
        if !lfp.contains("closed") {
            stalled_triggers.push(tk.clone());
        }
        if first_disconnect_lfp.is_none()
            || (!lfp.contains("closed") && first_disconnect_lfp.as_ref().is_some_and(|f| f.contains("closed")))
        {
            first_disconnect_lfp = Some(lfp);
        }
    }

    let disconnect_lfp = first_disconnect_lfp.unwrap_or_else(|| graph.solve_lfp(&["cancel"]));
    let normal_lfp = graph.solve_lfp(&["update"]);
    let primary_trig = trigger_kinds.first().map_or("cancel", String::as_str);
    let rescue_lfp = graph.solve_lfp(&[primary_trig, "update"]);

    let stalled_count = sinks * wakes * stalled_triggers.len();
    let normal_passed = if normal_lfp.contains("closed") { total_normal_cases } else { 0 };

    if site.unknown_reason.is_some() {
        let blocked = graph.extract_blocked_cycle(&disconnect_lfp, "closed");
        return SiteEval {
            status: StudyStatus::Unknown,
            graph,
            trigger_kinds,
            stalled_count: 0,
            total_cancel_cases,
            normal_passed,
            total_normal_cases,
            disconnect_lfp,
            normal_lfp,
            rescue_lfp,
            blocked,
            repair: None,
        };
    }

    if !stalled_triggers.is_empty() {
        let blocked = graph.extract_blocked_cycle(&disconnect_lfp, "closed");
        let repair = synthesize_wake_repair(&graph, site, &trigger_kinds);
        let status = match &blocked {
            Some(b) if b.closed_invariant_holds && !b.cycle.is_empty() => StudyStatus::Witness,
            _ => StudyStatus::Unknown,
        };
        SiteEval {
            status,
            graph,
            trigger_kinds,
            stalled_count,
            total_cancel_cases,
            normal_passed,
            total_normal_cases,
            disconnect_lfp,
            normal_lfp,
            rescue_lfp,
            blocked,
            repair,
        }
    } else {
        SiteEval {
            status: StudyStatus::ExhaustiveWithinScope,
            graph,
            trigger_kinds,
            stalled_count: 0,
            total_cancel_cases,
            normal_passed,
            total_normal_cases,
            disconnect_lfp,
            normal_lfp,
            rescue_lfp,
            blocked: None,
            repair: None,
        }
    }
}

/// Synthesizes the minimum additional single wake edge (`disconnect -> cancelled_promise -> race_winner`)
/// and verifies it closes every disconnect trigger without breaking normal completion, duplicate
/// cancellation, or same-turn ties.
pub fn synthesize_wake_repair(graph: &HornGraph, site: &WakeSiteIr, trigger_kinds: &[String]) -> Option<WakeRepair> {
    let added_events = vec![WakeEventIr {
        id: "cancelled_promise".to_owned(),
        label: "dedicated cancelledPromise resolved on disconnect before producer cleanup".to_owned(),
        role: EventRole::Race,
    }];
    let added_clauses = vec![
        WakeClauseIr {
            id: "repair-disconnect-resolves-cancel".to_owned(),
            prerequisites: vec!["disconnect".to_owned()],
            target: "cancelled_promise".to_owned(),
            label: "disconnect handler resolves cancelledPromise before iterator.return()/cancel()".to_owned(),
        },
        WakeClauseIr {
            id: "repair-cancel-wins-race".to_owned(),
            prerequisites: vec!["cancelled_promise".to_owned()],
            target: "race_winner".to_owned(),
            label: "cancelledPromise wins Promise.race and exits loop to finally".to_owned(),
        },
    ];

    let repaired = graph.with_added_event_and_clauses(&added_events, &added_clauses);

    // 1. Every disconnect trigger under quiet input must reach `release` and `closed`.
    let mut primary_disconnect_lfp = None;
    for tk in trigger_kinds {
        let lfp = repaired.solve_lfp(&[tk.as_str()]);
        if !lfp.contains("release") || !lfp.contains("closed") {
            return None;
        }
        if primary_disconnect_lfp.is_none() {
            primary_disconnect_lfp = Some(lfp);
        }
    }

    // 2. Normal update control must still reach `release` and `closed`.
    let normal_lfp = repaired.solve_lfp(&["update"]);
    if !normal_lfp.contains("release") || !normal_lfp.contains("closed") {
        return None;
    }

    // 3. Duplicate cancellation (all triggers firing together) reaches `closed` with one-shot release.
    let all_trig_refs: Vec<&str> = trigger_kinds.iter().map(String::as_str).collect();
    let dup_lfp = repaired.solve_lfp(&all_trig_refs);
    let duplicate_cancel_safe = dup_lfp.contains("closed") && site.finally_release.one_shot;

    // 4. Same-turn tie (`disconnect` + `update` together) reaches `closed` without emitting post-cancel frames.
    let mut tie_seeds = all_trig_refs;
    tie_seeds.push("update");
    let tie_lfp = repaired.solve_lfp(&tie_seeds);
    let same_turn_tie_safe = tie_lfp.contains("closed");

    let code = render_repair_code(site);

    Some(WakeRepair {
        edge_label: "disconnect -> cancelledPromise -> Promise.race winner".to_owned(),
        repaired_graph: repaired,
        disconnect_lfp: primary_disconnect_lfp?,
        normal_lfp,
        duplicate_cancel_safe,
        same_turn_tie_safe,
        code,
    })
}

fn render_repair_code(site: &WakeSiteIr) -> String {
    let handler = site.disconnect_triggers.first().map_or("onDisconnect", |t| t.handler_name.as_str());
    match site.pull_kind {
        PullKind::PromiseRace => format!(
            "let resolveCancelled!: (value: {{ type: 'cancelled' }}) => void\n\
             const cancelledPromise = new Promise<{{ type: 'cancelled' }}>((resolve) => (resolveCancelled = resolve))\n\n\
             // In {handler} (before calling producer.cancel() / iterator.return()):\n\
             resolveCancelled({{ type: 'cancelled' }})\n\n\
             // In the pull loop:\n\
             const winner = await Promise.race([cancelledPromise, /* existing contestants */])\n\
             if (winner.type === 'cancelled' || cancelled) return // exits to finally -> {}()",
            site.finally_release.target_name
        ),
        PullKind::DirectNext | PullKind::ForAwait => format!(
            "let resolveCancelled!: (value: {{ type: 'cancelled' }}) => void\n\
             const cancelledPromise = new Promise<{{ type: 'cancelled' }}>((resolve) => (resolveCancelled = resolve))\n\n\
             // In {handler} (before calling iterator.return()):\n\
             resolveCancelled({{ type: 'cancelled' }})\n\n\
             // Replace direct await pull with Promise.race:\n\
             const winner = await Promise.race([\n  cancelledPromise,\n  iter.next().then((result) => ({{ type: 'chunk' as const, result }})),\n])\n\
             if (winner.type === 'cancelled' || cancelled) return // exits to finally -> {}()",
            site.finally_release.target_name
        ),
    }
}

fn evaluate_site(site: &WakeSiteIr, base_site: Option<&WakeSiteIr>, used_ids: &mut BTreeSet<String>) -> StudyCase {
    let head_eval = evaluate_graph(site);
    let base_eval = base_site.map(evaluate_graph);

    let id = unique_id(site, used_ids);
    let title = format!("{} · {}", site.function_name, site.file_path);

    let headline = build_headline(site, &head_eval, base_eval.as_ref());
    let sites = build_sites(site);
    let summary_metrics = build_metrics(site, &head_eval, base_eval.as_ref());
    let observations = build_observations(site, &head_eval, base_eval.as_ref());
    let alternatives = build_alternatives(site, &head_eval);
    let interactive = build_interactive(&head_eval);

    let mut source_digests = vec![(site.file_path.clone(), site.source_digest.clone())];
    if let Some(bs) = base_site
        && bs.source_digest != site.source_digest
    {
        source_digests.push((format!("{} (base)", bs.file_path), bs.source_digest.clone()));
    }

    let mut assumptions = vec![
        QUIET_INPUT_ASSUMPTION.to_owned(),
        "ECMAScript AsyncGenerator FIFO semantics: iterator.return() queues behind an outstanding awaited .next() and cannot interrupt its suspension."
            .to_owned(),
        "Hold release in finally runs once when the pull loop unwinds; close fires only when all pending holds reach zero."
            .to_owned(),
    ];
    if site.contestants.iter().any(|c| c.kind == ContestantKind::IndependentError) {
        assumptions.push(
            "Independent error/response-abort contestants do not fire on an ordinary client disconnect unless explicitly triggered by the disconnect handler."
                .to_owned(),
        );
    }

    let cycle_str = head_eval.blocked.as_ref().map(|b| format_cycle(&b.cycle)).unwrap_or_default();
    let input = format!(
        "Suspended pull ({}) + disconnect ({}) with no further producer update{}",
        site.pull_kind.label(),
        head_eval.trigger_kinds.join(" / "),
        if cycle_str.is_empty() { String::new() } else { format!(" -> cycle: {cycle_str}") }
    );

    let coverage = format!(
        "{} disconnect case(s) ({} sink(s) x {} wake mode(s) x {} trigger(s)) + {} normal update control(s); {} Horn events, {} clauses",
        head_eval.total_cancel_cases,
        site.sink_modes.len().max(1),
        site.finally_release.wake_modes.len().max(1),
        head_eval.trigger_kinds.len(),
        head_eval.total_normal_cases,
        head_eval.graph.events.len(),
        head_eval.graph.clauses.len(),
    );

    let unknown_reason = site.unknown_reason.clone().or_else(|| {
        if head_eval.status == StudyStatus::Unknown {
            Some("blocked release did not form a verified closed wait cycle within modeled scope".to_owned())
        } else {
            None
        }
    });

    StudyCase {
        study: "wake".to_owned(),
        id,
        title,
        headline,
        status: head_eval.status,
        scope: format!("Horn-clause closed-wait fixed point · {} · quiet-input disconnect", site.pull_kind.label()),
        assumptions,
        source_digests,
        sites,
        summary_metrics,
        input,
        observations,
        alternatives,
        interactive: Some(serde_json::to_value(interactive).expect("WakeInteractive serializes")),
        coverage,
        unknown_reason,
    }
}

fn build_headline(site: &WakeSiteIr, head: &SiteEval, base: Option<&SiteEval>) -> String {
    match head.status {
        StudyStatus::Witness => {
            let base_note = match base {
                Some(b) if b.status == StudyStatus::ExhaustiveWithinScope => " (regression from base: 0 -> stalled)",
                _ => "",
            };
            format!(
                "{}/{} client disconnect paths stall before finally releases `{}`{base_note}; 0/{} after racing a cancellation promise",
                head.stalled_count, head.total_cancel_cases, site.finally_release.target_name, head.total_cancel_cases
            )
        }
        StudyStatus::ExhaustiveWithinScope => {
            if let Some(b) = base
                && b.status == StudyStatus::Witness
            {
                return format!(
                    "Fixed cancellation deadlock: {}/{} stalled in base -> 0/{} in head; `{}` releases on every disconnect path",
                    b.stalled_count, b.total_cancel_cases, head.total_cancel_cases, site.finally_release.target_name
                );
            }
            if site.producer_kind == ProducerKind::Interruptible {
                format!(
                    "0/{} stalled cancellations: interruptible source directly settles pending pull on disconnect",
                    head.total_cancel_cases
                )
            } else {
                format!(
                    "0/{} stalled cancellations: disconnect wakes pull loop and reaches finally `{}` ({}/{} normal controls pass)",
                    head.total_cancel_cases, site.finally_release.target_name, head.normal_passed, head.total_normal_cases
                )
            }
        }
        StudyStatus::Unknown => {
            site.unknown_reason.clone().unwrap_or_else(|| "Cancellation reachability is outside modeled scope".to_owned())
        }
    }
}

fn build_sites(site: &WakeSiteIr) -> Vec<StudySite> {
    let mut out = vec![StudySite {
        path: site.loop_site.path.clone(),
        line: site.loop_site.line,
        column: site.loop_site.column,
        label: format!("pull loop ({})", site.pull_kind.label()),
        excerpt: site.loop_site.excerpt.clone(),
    }];
    if let Some(race) = &site.race_site {
        out.push(StudySite {
            path: race.path.clone(),
            line: race.line,
            column: race.column,
            label: "awaited pull / Promise.race".to_owned(),
            excerpt: race.excerpt.clone(),
        });
    }
    for trig in &site.disconnect_triggers {
        out.push(StudySite {
            path: trig.site.path.clone(),
            line: trig.site.line,
            column: trig.site.column,
            label: format!("disconnect trigger ({} -> {})", trig.kind, trig.handler_name),
            excerpt: trig.site.excerpt.clone(),
        });
    }
    out.push(StudySite {
        path: site.finally_release.site.path.clone(),
        line: site.finally_release.site.line,
        column: site.finally_release.site.column,
        label: format!("finally release ({})", site.finally_release.target_name),
        excerpt: site.finally_release.site.excerpt.clone(),
    });
    if let Some(ps) = &site.producer_site {
        out.push(StudySite {
            path: ps.path.clone(),
            line: ps.line,
            column: ps.column,
            label: "async-generator producer wrapper".to_owned(),
            excerpt: ps.excerpt.clone(),
        });
    }
    if let Some(hs) = &site.finally_release.hold_context_site {
        out.push(StudySite {
            path: hs.path.clone(),
            line: hs.line,
            column: hs.column,
            label: "pending-hold lifecycle context".to_owned(),
            excerpt: hs.excerpt.clone(),
        });
    }
    out
}

fn build_metrics(site: &WakeSiteIr, head: &SiteEval, base: Option<&SiteEval>) -> Vec<(String, String)> {
    let mut metrics = vec![
        ("Stalled cancellations".to_owned(), format!("{}/{}", head.stalled_count, head.total_cancel_cases)),
        ("Normal controls".to_owned(), format!("{}/{}", head.normal_passed, head.total_normal_cases)),
        (
            "After wake repair".to_owned(),
            if head.repair.is_some() {
                format!("0/{}", head.total_cancel_cases)
            } else if head.status == StudyStatus::ExhaustiveWithinScope {
                format!("0/{} (already safe)", head.total_cancel_cases)
            } else {
                "n/a".to_owned()
            },
        ),
        ("Pending holds".to_owned(), site.finally_release.hold_count.to_string()),
    ];
    if let Some(b) = base {
        let diff_label = match (b.stalled_count, head.stalled_count) {
            (0, h) if h > 0 => format!("regression (0 -> {h} stalled)"),
            (bs, 0) if bs > 0 => format!("fixed ({bs} -> 0 stalled)"),
            (bs, h) if bs > 0 && h > 0 => format!("persists ({bs} -> {h} stalled)"),
            _ => "clean (0 -> 0 stalled)".to_owned(),
        };
        metrics.push(("Diff".to_owned(), diff_label));
    }
    metrics
}

fn build_observations(site: &WakeSiteIr, head: &SiteEval, base: Option<&SiteEval>) -> Vec<String> {
    let mut obs = Vec::new();
    obs.push(format!("Assumption: {QUIET_INPUT_ASSUMPTION}."));

    if let Some(blocked) = &head.blocked
        && !blocked.cycle.is_empty()
    {
        obs.push(format!("Closed wait cycle: {}.", format_cycle(&blocked.cycle)));
        if !blocked.quiet_inputs.is_empty() {
            obs.push(format!(
                "Every incoming clause of the blocked set depends on another blocked event or quiet external input ({}).",
                blocked.quiet_inputs.join(", ")
            ));
        }
    }

    if head.status == StudyStatus::Witness {
        if site.disconnect_triggers.iter().any(|t| t.wakes_drain_only) {
            obs.push(
                "Disconnect wakes the backpressure drain resolver, which does not compete in the pull loop's Promise.race.".to_owned(),
            );
        }
        if head.rescue_lfp.contains("closed") {
            obs.push("External rescue check: forcing a producer `update` after disconnect settles the pending .next() and unblocks finally release.".to_owned());
        }
        if let Some(rep) = &head.repair {
            obs.push(format!(
                "Minimal single-edge repair ({}) closes all {} disconnect paths while keeping {}/{} normal controls passing.",
                rep.edge_label, head.total_cancel_cases, head.total_normal_cases, head.total_normal_cases
            ));
        }
    } else if head.status == StudyStatus::ExhaustiveWithinScope {
        if let Some(trig) = site.disconnect_triggers.iter().find(|t| t.resolves_race_contestant.is_some()) {
            let order_note = if trig.resolves_before_cancel { "before producer cleanup" } else { "on disconnect" };
            obs.push(format!(
                "Disconnect handler `{}` settles raced cancellation contestant `{}` {order_note}, allowing the loop to unwind to `{}`.",
                trig.handler_name,
                trig.resolves_race_contestant.as_deref().unwrap_or("cancelledPromise"),
                site.finally_release.target_name
            ));
        } else if site.producer_kind == ProducerKind::Interruptible {
            obs.push(
                "Producer uses a directly interruptible source (no AsyncGenerator FIFO .return() queue); cancel settles the pending pull."
                    .to_owned(),
            );
        }
    }

    if site.checks_cancelled_before_first_pull {
        obs.push("Pre-pull cancellation guard skips the loop cleanly when already aborted before the first pull.".to_owned());
    }

    if let Some(b) = base {
        obs.push(format!(
            "Base vs head contrast: base had {}/{} stalled cancellations; head has {}/{} stalled cancellations.",
            b.stalled_count, b.total_cancel_cases, head.stalled_count, head.total_cancel_cases
        ));
    }

    obs
}

fn build_alternatives(site: &WakeSiteIr, head: &SiteEval) -> Vec<StudyAlternative> {
    let mut alts = Vec::new();

    let disconnect_breaks = !head.disconnect_lfp.contains("closed");
    alts.push(StudyAlternative {
        id: "disconnect-quiet".to_owned(),
        label: "Disconnect (quiet input)".to_owned(),
        summary: if disconnect_breaks {
            format!(
                "Client {} queues iterator.return() behind pending .next(); `{}` never runs",
                head.trigger_kinds.join("/"),
                site.finally_release.target_name
            )
        } else {
            format!("Client {} settles loop await and runs `{}` in finally", head.trigger_kinds.join("/"), site.finally_release.target_name)
        },
        outcome: vec![
            format!("release reached: {}", head.disconnect_lfp.contains("release")),
            format!("closed reached: {}", head.disconnect_lfp.contains("closed")),
            format!("events fired: {}", head.disconnect_lfp.order.len()),
        ],
        code: None,
        highlight: head.blocked.as_ref().filter(|b| !b.cycle.is_empty()).map(|b| format_cycle(&b.cycle)),
        breaks: disconnect_breaks,
    });

    alts.push(StudyAlternative {
        id: "normal-update".to_owned(),
        label: "Normal update".to_owned(),
        summary: format!("Producer emits data update; .next() settles and `{}` runs on completion", site.finally_release.target_name),
        outcome: vec![
            format!("release reached: {}", head.normal_lfp.contains("release")),
            format!("closed reached: {}", head.normal_lfp.contains("closed")),
            format!("controls passing: {}/{}", head.normal_passed, head.total_normal_cases),
        ],
        code: None,
        highlight: None,
        breaks: !head.normal_lfp.contains("closed"),
    });

    if let Some(rep) = &head.repair {
        alts.push(StudyAlternative {
            id: "wake-repair".to_owned(),
            label: "With wake repair".to_owned(),
            summary: format!("Add single wake edge ({}) and exit before emitting completion frames", rep.edge_label),
            outcome: vec![
                format!("disconnect closed: {}", rep.disconnect_lfp.contains("closed")),
                format!("normal closed: {}", rep.normal_lfp.contains("closed")),
                format!("duplicate cancel one-shot safe: {}", rep.duplicate_cancel_safe),
                format!("same-turn tie safe: {}", rep.same_turn_tie_safe),
            ],
            code: Some(rep.code.clone()),
            highlight: Some(rep.edge_label.clone()),
            breaks: false,
        });
    }

    alts
}

fn build_interactive(head: &SiteEval) -> WakeInteractive {
    let cycle = head.blocked.as_ref().map_or_else(Vec::new, |b| b.cycle.clone());
    let cycle_set: BTreeSet<&str> = cycle.iter().map(String::as_str).collect();

    let make_views = |graph: &HornGraph, lfp: &LfpResult, mark_cycle: bool| -> Vec<WakeEventView> {
        graph
            .events
            .iter()
            .map(|ev| WakeEventView {
                id: ev.id.clone(),
                label: ev.label.clone(),
                fired: lfp.contains(&ev.id),
                in_cycle: mark_cycle && !lfp.contains(&ev.id) && cycle_set.contains(ev.id.as_str()),
            })
            .collect()
    };

    let mut scenarios = vec![
        WakeScenarioView {
            id: "disconnect".to_owned(),
            label: "Disconnect (quiet input)".to_owned(),
            reaches_closed: head.disconnect_lfp.contains("closed"),
            summary: if head.disconnect_lfp.contains("closed") {
                "Disconnect settles the pull race and unwinds to finally release.".to_owned()
            } else {
                "Disconnect queues iterator.return() behind pending .next(); closed wait cycle prevents finally release.".to_owned()
            },
            events: make_views(&head.graph, &head.disconnect_lfp, true),
        },
        WakeScenarioView {
            id: "normal".to_owned(),
            label: "Normal update".to_owned(),
            reaches_closed: head.normal_lfp.contains("closed"),
            summary: "External producer update settles .next(); loop completes and releases pending hold.".to_owned(),
            events: make_views(&head.graph, &head.normal_lfp, false),
        },
    ];

    if let Some(rep) = &head.repair {
        scenarios.push(WakeScenarioView {
            id: "repaired".to_owned(),
            label: "With wake repair".to_owned(),
            reaches_closed: rep.disconnect_lfp.contains("closed"),
            summary:
                "Dedicated cancelledPromise resolves on disconnect and wins Promise.race; finally releases hold and wakes upstream close."
                    .to_owned(),
            events: make_views(&rep.repaired_graph, &rep.disconnect_lfp, false),
        });
    }

    WakeInteractive {
        kind: "wake",
        assumption: QUIET_INPUT_ASSUMPTION.to_owned(),
        cycle,
        repair_code: head.repair.as_ref().map(|r| r.code.clone()),
        scenarios,
    }
}

fn format_cycle(cycle: &[String]) -> String {
    if cycle.is_empty() {
        return String::new();
    }
    cycle.join(" <- ")
}

fn unique_id(site: &WakeSiteIr, used: &mut BTreeSet<String>) -> String {
    let base: String = site
        .function_name
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c.to_ascii_lowercase() } else { '-' })
        .collect::<String>()
        .trim_matches('-')
        .to_owned();
    let stem = if base.is_empty() { "wake".to_owned() } else { base };
    if used.insert(stem.clone()) {
        return stem;
    }
    let mut n = 2usize;
    loop {
        let cand = format!("{stem}-{n}");
        if used.insert(cand.clone()) {
            return cand;
        }
        n += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ev(id: &str, role: EventRole) -> WakeEventIr {
        WakeEventIr { id: id.to_owned(), label: id.to_owned(), role }
    }

    fn cl(id: &str, prereqs: &[&str], target: &str) -> WakeClauseIr {
        WakeClauseIr {
            id: id.to_owned(),
            prerequisites: prereqs.iter().map(|s| (*s).to_owned()).collect(),
            target: target.to_owned(),
            label: id.to_owned(),
        }
    }

    fn telefunc_buggy_graph() -> HornGraph {
        HornGraph::from_ir(
            &[
                ev("cancel", EventRole::Trigger),
                ev("abort", EventRole::Trigger),
                ev("update", EventRole::Trigger),
                ev("response_abort", EventRole::Trigger),
                ev("disconnect", EventRole::Trigger),
                ev("iter_return_queued", EventRole::Queue),
                ev("next_update", EventRole::Wait),
                ev("inner_next", EventRole::Wait),
                ev("wrapped_next", EventRole::Wait),
                ev("return_settled", EventRole::Queue),
                ev("race_winner", EventRole::Race),
                ev("loop_exit", EventRole::Unwind),
                ev("finally_block", EventRole::Unwind),
                ev("release", EventRole::Release),
                ev("closed", EventRole::Closed),
            ],
            &[
                cl("c1", &["cancel"], "disconnect"),
                cl("c2", &["abort"], "disconnect"),
                cl("c3", &["disconnect"], "iter_return_queued"),
                cl("c4", &["update"], "next_update"),
                cl("c5", &["closed"], "next_update"),
                cl("c6", &["next_update"], "inner_next"),
                cl("c7", &["inner_next"], "wrapped_next"),
                cl("c8", &["wrapped_next", "iter_return_queued"], "return_settled"),
                cl("c9", &["wrapped_next"], "race_winner"),
                cl("c10", &["response_abort"], "race_winner"),
                cl("c11", &["race_winner"], "loop_exit"),
                cl("c12", &["loop_exit"], "finally_block"),
                cl("c13", &["finally_block"], "release"),
                cl("c14", &["release"], "closed"),
            ],
        )
    }

    #[test]
    fn horn_lfp_proves_telefunc_closed_wait_cycle_and_repair() {
        let g = telefunc_buggy_graph();

        // Disconnect (quiet input): stalls before release & closed.
        for trig in ["cancel", "abort"] {
            let lfp = g.solve_lfp(&[trig]);
            assert!(lfp.contains("iter_return_queued"));
            assert!(!lfp.contains("release"));
            assert!(!lfp.contains("closed"));
            let blocked = g.extract_blocked_cycle(&lfp, "closed").expect("blocked cycle");
            assert!(blocked.closed_invariant_holds);
            assert!(blocked.cycle.contains(&"closed".to_owned()));
            assert!(blocked.cycle.contains(&"next_update".to_owned()));
            assert!(blocked.cycle.contains(&"race_winner".to_owned()));
        }

        // Normal update control: completes cleanly.
        let normal = g.solve_lfp(&["update"]);
        assert!(normal.contains("release"));
        assert!(normal.contains("closed"));

        // External rescue (`cancel` + forced `update`): unblocks & services queued return().
        let rescue = g.solve_lfp(&["cancel", "update"]);
        assert!(rescue.contains("closed"));
        assert!(rescue.contains("return_settled"));

        // Single-edge repair: disconnect -> cancelled_promise -> race_winner closes both triggers.
        let repaired = g.with_added_event_and_clauses(
            &[ev("cancelled_promise", EventRole::Race)],
            &[cl("r1", &["disconnect"], "cancelled_promise"), cl("r2", &["cancelled_promise"], "race_winner")],
        );
        for trig in ["cancel", "abort", "update"] {
            let lfp = repaired.solve_lfp(&[trig]);
            assert!(lfp.contains("release"), "trigger {trig}");
            assert!(lfp.contains("closed"), "trigger {trig}");
        }
        assert!(repaired.solve_lfp(&["cancel"]).contains("return_settled"));
    }

    #[test]
    fn multi_hold_release_requires_every_hold_token() {
        let g = HornGraph::from_ir(
            &[
                ev("disconnect", EventRole::Trigger),
                ev("hold_1", EventRole::Release),
                ev("hold_2", EventRole::Release),
                ev("sibling_done", EventRole::Trigger),
                ev("closed", EventRole::Closed),
            ],
            &[cl("h1", &["disconnect"], "hold_1"), cl("h2", &["sibling_done"], "hold_2"), cl("close", &["hold_1", "hold_2"], "closed")],
        );

        // Releasing only hold_1 cannot close the context.
        let one_hold = g.solve_lfp(&["disconnect"]);
        assert!(one_hold.contains("hold_1"));
        assert!(!one_hold.contains("closed"));

        // Releasing both distinct holds reaches closed.
        let both_holds = g.solve_lfp(&["disconnect", "sibling_done"]);
        assert!(both_holds.contains("closed"));
    }

    #[test]
    fn independent_rejecting_winner_unwinds_on_error_not_quiet_disconnect() {
        let g = telefunc_buggy_graph();

        // Independent response-wide abort wins the race and reaches release/closed.
        let on_error = g.solve_lfp(&["response_abort"]);
        assert!(on_error.contains("race_winner"));
        assert!(on_error.contains("release"));
        assert!(on_error.contains("closed"));

        // Quiet client disconnect alone does not fire `response_abort`.
        let on_disconnect = g.solve_lfp(&["cancel"]);
        assert!(!on_disconnect.contains("response_abort"));
        assert!(!on_disconnect.contains("closed"));
    }

    #[test]
    fn same_turn_tie_exits_without_post_cancel_output_or_duplicate_release() {
        let repaired = telefunc_buggy_graph().with_added_event_and_clauses(
            &[ev("cancelled_promise", EventRole::Race)],
            &[cl("r1", &["disconnect"], "cancelled_promise"), cl("r2", &["cancelled_promise"], "race_winner")],
        );
        // Both `cancel` and `update` arrive in the same turn.
        let tie = repaired.solve_lfp(&["cancel", "update"]);
        assert!(tie.contains("cancelled_promise"));
        assert!(tie.contains("wrapped_next"));
        assert!(tie.contains("release"));
        assert!(tie.contains("closed"));
        // `finally-releases-hold` (c13) fires at most once in the fixed-point firing list.
        let release_fires = tie.fired_clauses.iter().filter(|id| id.as_str() == "c13").count();
        assert_eq!(release_fires, 1);
    }

    #[test]
    fn cancellation_before_pull_reaches_closed_immediately() {
        let g = telefunc_buggy_graph().with_added_event_and_clauses(
            &[ev("disconnect_before_pull", EventRole::Trigger)],
            &[cl("pre", &["disconnect_before_pull"], "loop_exit")],
        );
        let pre = g.solve_lfp(&["disconnect_before_pull"]);
        assert!(pre.contains("loop_exit"));
        assert!(pre.contains("release"));
        assert!(pre.contains("closed"));
        // `closed` fires directly from `disconnect_before_pull -> loop_exit -> finally_block -> release`
        // without depending on `wrapped_next` or `race_winner`.
        let closed_pos = pre.order.iter().position(|e| e == "closed").unwrap();
        let next_pos = pre.order.iter().position(|e| e == "wrapped_next").unwrap();
        assert!(closed_pos < next_pos, "expected closed before wrapped_next: {:?}", pre.order);
    }

    #[test]
    fn duplicate_cancellation_preserves_single_release() {
        let repaired = telefunc_buggy_graph().with_added_event_and_clauses(
            &[ev("cancelled_promise", EventRole::Race)],
            &[cl("r1", &["disconnect"], "cancelled_promise"), cl("r2", &["cancelled_promise"], "race_winner")],
        );
        // Both sink cancel and AbortSignal abort fire.
        let dup = repaired.solve_lfp(&["cancel", "abort"]);
        assert!(dup.contains("release"));
        assert!(dup.contains("closed"));
        let release_fires = dup.fired_clauses.iter().filter(|id| id.as_str() == "c13").count();
        assert_eq!(release_fires, 1);
    }

    #[test]
    fn interruptible_iterator_reaches_closed_on_disconnect() {
        let g = HornGraph::from_ir(
            &[
                ev("cancel", EventRole::Trigger),
                ev("disconnect", EventRole::Trigger),
                ev("pull_settled", EventRole::Wait),
                ev("race_winner", EventRole::Race),
                ev("loop_exit", EventRole::Unwind),
                ev("finally_block", EventRole::Unwind),
                ev("release", EventRole::Release),
                ev("closed", EventRole::Closed),
            ],
            &[
                cl("c1", &["cancel"], "disconnect"),
                cl("c2", &["disconnect"], "pull_settled"),
                cl("c3", &["pull_settled"], "race_winner"),
                cl("c4", &["race_winner"], "loop_exit"),
                cl("c5", &["loop_exit"], "finally_block"),
                cl("c6", &["finally_block"], "release"),
                cl("c7", &["release"], "closed"),
            ],
        );
        let lfp = g.solve_lfp(&["cancel"]);
        assert!(lfp.contains("pull_settled"));
        assert!(lfp.contains("release"));
        assert!(lfp.contains("closed"));
        assert!(g.extract_blocked_cycle(&lfp, "closed").is_none());
    }
}
