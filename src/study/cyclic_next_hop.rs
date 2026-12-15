//! Pure-Rust Exact IEEE-754 Binary64 Floyd-Warshall + Reconstruction Prover
//! (`cyclic-next-hop-reconstruction`).
//!
//! Operates 100% on the parser-free `CyclicNextHopProgramIr` produced by
//! `src/front/study_cyclic_next_hop.rs`.
//!
//! Exhaustively enumerates the deduplicated 1,105-graph domain (`1` 0-edge + `96` 1-edge +
//! `624` 2-edge + `384` 3-edge subsets of `{a->b: x, b->a: -x, a->z: y}` over all 6 permutations
//! of 3 nodes and `x, y ∈ {0.1, 0.01, 0.2, 0.3, 1.0, 16.0, 2^53, 2^54}`), simulates exact IEEE-754
//! `f64` Floyd-Warshall relaxation in source order, checks the negative-diagonal guard, and
//! verifies both projected termination (cycle recurrence detection without any timeout) and route
//! edge continuity on every reachable distinct `(u, v)` pair (`<= 128` expanded witness nodes).
//!
//! Emits `StudyStatus::Witness` ONLY on mathematically proved failing graphs,
//! `StudyStatus::ExhaustiveWithinScope` on `0 / 1,105` defects, and `StudyStatus::Unknown` on
//! soundness blockers (bounded/visited walkers, callbacks, non-binary64 domains, or non-all-pairs
//! algorithms).

use crate::front::study_cyclic_next_hop::{
    self, AdditionOrder, CyclicNextHopSite, CyclicNextHopSolverIr, NumericDomain, ReconstructionMode, TiePolicy,
};
use crate::model::Program;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use std::collections::{BTreeMap, BTreeSet};

pub const VERTEX_COUNT: usize = 3;
pub const MAX_EDGE_COUNT: usize = 3;
pub const TOTAL_DOMAIN_GRAPHS: u64 = 1_105;
pub const MAX_WITNESS_NODES: usize = 128;

pub const DOMAIN_WEIGHTS: [f64; 8] = [0.1, 0.01, 0.2, 0.3, 1.0, 16.0, 9_007_199_254_740_992.0, 18_014_398_509_481_984.0];

const PERMS: [(usize, usize, usize); 6] = [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)];
const MAX_CASES: usize = 64;

// ---------------------------------------------------------------------------
// Exact IEEE-754 Binary64 Floyd-Warshall & Path Reconstruction Simulation
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SimMode {
    StatelessNextHop,
    ImmutableTree { left_first: bool, prunes_cycles: bool },
}

#[derive(Debug, Clone)]
enum WalkNode {
    Edge(usize, usize),
    Join(usize, Box<WalkNode>, Box<WalkNode>),
}

impl WalkNode {
    fn target(&self) -> usize {
        match self {
            Self::Edge(_, t) | Self::Join(t, ..) => *t,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum RouteDefect {
    RecurrentCycle { source: usize, target: usize, path: Vec<usize>, cycle: Vec<usize>, dist_ij: f64 },
    DisconnectedEdge { source: usize, target: usize, path: Vec<usize>, edge_from: usize, edge_to: usize },
    TruncatedRoute { source: usize, target: usize, path: Vec<usize> },
    MissingHop { source: usize, target: usize, at: usize, path: Vec<usize> },
    ExpansionCapExceeded { source: usize, target: usize, expanded: usize },
}

impl RouteDefect {
    pub const fn kind_label(&self) -> &'static str {
        match self {
            Self::RecurrentCycle { .. } => "recurrent_cycle",
            Self::DisconnectedEdge { .. } => "disconnected_edge",
            Self::TruncatedRoute { .. } => "truncated_route",
            Self::MissingHop { .. } => "missing_hop",
            Self::ExpansionCapExceeded { .. } => "expansion_cap_exceeded",
        }
    }

    pub fn summary(&self) -> String {
        match self {
            Self::RecurrentCycle { source, target, cycle, dist_ij, .. } => {
                format!("route {source} -> {target} (dist={dist_ij}) repeats cycle {}", format_arrow_chain(cycle))
            }
            Self::DisconnectedEdge { source, target, path, edge_from, edge_to } => {
                format!(
                    "reconstructing {source} -> {target} from path {} hits disconnected edge {edge_from} -> {edge_to}",
                    format_arrow_chain(path)
                )
            }
            Self::TruncatedRoute { source, target, path } => {
                format!("reconstructing {source} -> {target} truncated at {}", format_arrow_chain(path))
            }
            Self::MissingHop { source, target, at, .. } => {
                format!("reconstructing {source} -> {target} hit missing hop at vertex {at}")
            }
            Self::ExpansionCapExceeded { source, target, expanded } => {
                format!("reconstructing {source} -> {target} exceeded witness expansion cap ({expanded} > {MAX_WITNESS_NODES})")
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct CyclicWitness {
    pub edge_count: usize,
    pub edges: Vec<(usize, usize, f64)>,
    pub defect: RouteDefect,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ProofResult {
    pub mode: SimMode,
    pub addition_order: AdditionOrder,
    pub total_graphs: u64,
    pub graphs_by_edge_count: [u64; 4],
    pub failing_graphs: u64,
    pub failing_by_edge_count: [u64; 4],
    pub cycle_defects: u64,
    pub disconnected_defects: u64,
    pub truncated_defects: u64,
    pub missing_hop_defects: u64,
    pub shortest_witness: Option<CyclicWitness>,
}

pub fn format_weight(w: f64) -> String {
    if w == 9_007_199_254_740_992.0 {
        "2^53".to_string()
    } else if w == -9_007_199_254_740_992.0 {
        "-2^53".to_string()
    } else if w == 18_014_398_509_481_984.0 {
        "2^54".to_string()
    } else if w == -18_014_398_509_481_984.0 {
        "-2^54".to_string()
    } else if w.fract() == 0.0 && w.abs() < 1e9 {
        format!("{}", w as i64)
    } else {
        format!("{w}")
    }
}

pub fn format_edges(edges: &[(usize, usize, f64)]) -> String {
    edges.iter().map(|&(u, v, w)| format!("{u}->{v}: {}", format_weight(w))).collect::<Vec<_>>().join(", ")
}

pub fn format_arrow_chain(nodes: &[usize]) -> String {
    nodes.iter().map(usize::to_string).collect::<Vec<_>>().join(" -> ")
}

/// Runs exact binary64 Floyd-Warshall relaxation + path reconstruction on one 3-vertex graph.
pub fn simulate_graph(
    mode: SimMode,
    addition_order: AdditionOrder,
    requires_next_ik: bool,
    edges: &[(usize, usize, f64)],
) -> Option<RouteDefect> {
    let mut dist = [[f64::INFINITY; VERTEX_COUNT]; VERTEX_COUNT];
    let mut hop = [[None; VERTEX_COUNT]; VERTEX_COUNT];
    let mut tree: [[Option<WalkNode>; VERTEX_COUNT]; VERTEX_COUNT] = Default::default();

    for (i, row) in dist.iter_mut().enumerate() {
        row[i] = 0.0;
    }
    for &(u, v, w) in edges {
        dist[u][v] = w;
        hop[u][v] = Some(v);
        tree[u][v] = Some(WalkNode::Edge(u, v));
    }

    for k in 0..VERTEX_COUNT {
        for i in 0..VERTEX_COUNT {
            let d_ik = dist[i][k];
            if !d_ik.is_finite() {
                continue;
            }
            let h_ik = hop[i][k];
            let left_ik = tree[i][k].clone();
            for j in 0..VERTEX_COUNT {
                let d_kj = dist[k][j];
                if !d_kj.is_finite() {
                    continue;
                }
                let candidate = match addition_order {
                    AdditionOrder::IKPlusKJ => d_ik + d_kj,
                    AdditionOrder::KJPlusIK => d_kj + d_ik,
                };
                let next_ok = match mode {
                    SimMode::StatelessNextHop => !requires_next_ik || h_ik.is_some(),
                    SimMode::ImmutableTree { .. } => true,
                };
                if candidate < dist[i][j] && next_ok {
                    dist[i][j] = candidate;
                    hop[i][j] = h_ik;
                    tree[i][j] = match (left_ik.clone(), tree[k][j].clone()) {
                        (Some(l), Some(r)) => Some(WalkNode::Join(j, Box::new(l), Box::new(r))),
                        (l, r) => l.or(r),
                    };
                }
            }
        }
    }

    // Negative-diagonal guard: graphs with a strictly negative diagonal are rejected by the solver.
    if (0..VERTEX_COUNT).any(|i| dist[i][i] < 0.0) {
        return None;
    }

    for i in 0..VERTEX_COUNT {
        for j in 0..VERTEX_COUNT {
            if i == j || !dist[i][j].is_finite() {
                continue;
            }
            let mut path = vec![i];
            match mode {
                SimMode::StatelessNextHop => {
                    let mut curr = i;
                    while curr != j {
                        let Some(nxt) = hop[curr][j] else {
                            return Some(RouteDefect::MissingHop { source: i, target: j, at: curr, path });
                        };
                        if let Some(first_pos) = path.iter().position(|&v| v == nxt) {
                            path.push(nxt);
                            let cycle = path[first_pos..].to_vec();
                            return Some(RouteDefect::RecurrentCycle { source: i, target: j, path, cycle, dist_ij: dist[i][j] });
                        }
                        path.push(nxt);
                        curr = nxt;
                    }
                }
                SimMode::ImmutableTree { left_first, prunes_cycles } => {
                    let Some(root) = tree[i][j].as_ref() else {
                        return Some(RouteDefect::MissingHop { source: i, target: j, at: i, path });
                    };
                    let mut stack = vec![root];
                    let mut expanded = 0usize;
                    while let Some(node) = stack.pop() {
                        expanded += 1;
                        if expanded > MAX_WITNESS_NODES {
                            return Some(RouteDefect::ExpansionCapExceeded { source: i, target: j, expanded });
                        }
                        let target = node.target();
                        if prunes_cycles && let Some(pos) = path.iter().position(|&v| v == target) {
                            path.truncate(pos + 1);
                            continue;
                        }
                        match node {
                            WalkNode::Edge(u, v) => {
                                if path.last() != Some(u) {
                                    return Some(RouteDefect::DisconnectedEdge { source: i, target: j, path, edge_from: *u, edge_to: *v });
                                }
                                path.push(*v);
                            }
                            WalkNode::Join(_, l, r) => {
                                if left_first {
                                    stack.push(r.as_ref());
                                    stack.push(l.as_ref());
                                } else {
                                    stack.push(l.as_ref());
                                    stack.push(r.as_ref());
                                }
                            }
                        }
                    }
                    if path.last() != Some(&j) {
                        return Some(RouteDefect::TruncatedRoute { source: i, target: j, path });
                    }
                }
            }
        }
    }

    None
}

/// Exhaustively proves termination and route edge continuity over all 1,105 deduplicated
/// 0..=3-edge graphs on 3 vertices.
pub fn prove_mode(mode: SimMode, addition_order: AdditionOrder, requires_next_ik: bool) -> ProofResult {
    let mut seen: BTreeSet<Vec<(usize, usize, u64)>> = BTreeSet::new();
    let mut total_graphs = 0u64;
    let mut graphs_by_edge_count = [0u64; 4];
    let mut failing_graphs = 0u64;
    let mut failing_by_edge_count = [0u64; 4];
    let mut cycle_defects = 0u64;
    let mut disconnected_defects = 0u64;
    let mut truncated_defects = 0u64;
    let mut missing_hop_defects = 0u64;
    let mut shortest_witness: Option<CyclicWitness> = None;

    for size in 0..=MAX_EDGE_COUNT {
        for &(a, b, z) in &PERMS {
            for &x in &DOMAIN_WEIGHTS {
                for &y in &DOMAIN_WEIGHTS {
                    for mask in 0u8..8 {
                        if mask.count_ones() as usize != size {
                            continue;
                        }
                        let candidates = [(a, b, x), (b, a, -x), (a, z, y)];
                        let mut ordered_edges = Vec::with_capacity(size);
                        for (bit, edge) in candidates.into_iter().enumerate() {
                            if mask & (1 << bit) != 0 {
                                ordered_edges.push(edge);
                            }
                        }
                        let mut key_edges = ordered_edges.clone();
                        key_edges.sort_by_key(|&(u, v, _)| (u, v));
                        let dedup_key: Vec<(usize, usize, u64)> = key_edges.iter().map(|&(u, v, w)| (u, v, w.to_bits())).collect();
                        if !seen.insert(dedup_key) {
                            continue;
                        }

                        total_graphs += 1;
                        graphs_by_edge_count[size] += 1;

                        if let Some(defect) = simulate_graph(mode, addition_order, requires_next_ik, &ordered_edges) {
                            failing_graphs += 1;
                            failing_by_edge_count[size] += 1;
                            match defect {
                                RouteDefect::RecurrentCycle { .. } => cycle_defects += 1,
                                RouteDefect::DisconnectedEdge { .. } => disconnected_defects += 1,
                                RouteDefect::TruncatedRoute { .. } => truncated_defects += 1,
                                RouteDefect::MissingHop { .. } => missing_hop_defects += 1,
                                RouteDefect::ExpansionCapExceeded { .. } => {}
                            }
                            if shortest_witness.is_none() {
                                shortest_witness = Some(CyclicWitness { edge_count: size, edges: ordered_edges, defect });
                            }
                        }
                    }
                }
            }
        }
    }

    ProofResult {
        mode,
        addition_order,
        total_graphs,
        graphs_by_edge_count,
        failing_graphs,
        failing_by_edge_count,
        cycle_defects,
        disconnected_defects,
        truncated_defects,
        missing_hop_defects,
        shortest_witness,
    }
}

pub fn prove_solver(solver: &CyclicNextHopSolverIr) -> Result<ProofResult, String> {
    if !solver.unknown_reasons.is_empty() {
        return Err(solver.unknown_reasons.join("; "));
    }
    if solver.numeric_domain != NumericDomain::Binary64 {
        return Err(format!("non-binary64 distance domain ({})", solver.numeric_domain.label()));
    }
    if solver.tie_policy != TiePolicy::StrictLess {
        return Err(format!("unsupported tie policy ({})", solver.tie_policy.label()));
    }
    if !solver.has_negative_diagonal_guard {
        return Err("missing negative-diagonal cycle check `dist[i][i] < 0`".to_string());
    }

    let mode = match solver.reconstruction {
        Some(ReconstructionMode::StatelessNextHopLoop) => SimMode::StatelessNextHop,
        Some(ReconstructionMode::ImmutablePathTreeStack { left_first, prunes_cycles }) => {
            SimMode::ImmutableTree { left_first, prunes_cycles }
        }
        Some(ReconstructionMode::BoundedOrVisitedNextHop { kind }) => {
            return Err(format!("reconstruction loop has {} preventing unbounded recurrence", kind.label()));
        }
        None => {
            return Err("no linked path-reconstruction loop found on the same next-hop/witness table".to_string());
        }
    };

    let result = prove_mode(mode, solver.addition_order, solver.requires_next_ik_defined);

    // Independently re-verify the shortest witness before returning a Witness verdict.
    if let Some(ref w) = result.shortest_witness {
        let recheck = simulate_graph(mode, solver.addition_order, solver.requires_next_ik_defined, &w.edges);
        if recheck.as_ref() != Some(&w.defect) {
            return Err("independent witness re-verification disagreed with enumeration".to_string());
        }
    }

    Ok(result)
}

// ---------------------------------------------------------------------------
// StudyCase Builder & Program Entry Point
// ---------------------------------------------------------------------------

fn to_study_site(site: &CyclicNextHopSite) -> StudySite {
    StudySite { path: site.path.clone(), line: site.line, column: site.column, label: site.label.clone(), excerpt: site.excerpt.clone() }
}

fn format_u64(n: u64) -> String {
    let s = n.to_string();
    let mut out = String::with_capacity(s.len() + s.len() / 3);
    for (idx, ch) in s.chars().rev().enumerate() {
        if idx > 0 && idx % 3 == 0 {
            out.push(',');
        }
        out.push(ch);
    }
    out.chars().rev().collect()
}

fn collect_sites(solver: &CyclicNextHopSolverIr) -> Vec<StudySite> {
    let mut sites = Vec::new();
    // Primary finding anchor: reconstruction loop when present, else relaxation update.
    if let Some(ref recon) = solver.recon_loop_site {
        sites.push(to_study_site(recon));
    } else {
        sites.push(to_study_site(&solver.relax_update_site));
    }
    sites.push(to_study_site(&solver.dist_init_site));
    sites.push(to_study_site(&solver.relax_loop_site));
    if solver.recon_loop_site.is_some() {
        sites.push(to_study_site(&solver.relax_update_site));
    }
    if let Some(ref neg) = solver.neg_diag_site {
        sites.push(to_study_site(neg));
    }
    sites
}

fn build_case(solver: &CyclicNextHopSolverIr, base_solver: Option<&CyclicNextHopSolverIr>, id: String) -> StudyCase {
    let sites = collect_sites(solver);
    let source_digests = vec![(solver.path.clone(), solver.source_digest.clone())];
    let scope = format!(
        "Exhaustive IEEE-754 binary64 Floyd-Warshall + path reconstruction over {} deduplicated 0..=3-edge graphs on 3 vertices (weights {{0.1, 0.01, 0.2, 0.3, 1, 16, 2^53, 2^54}}, <= {} expanded witness nodes)",
        format_u64(TOTAL_DOMAIN_GRAPHS),
        MAX_WITNESS_NODES
    );
    let assumptions = vec![
        format!("Matrix layout: {}; numeric domain: {}.", solver.layout.label(), solver.numeric_domain.label()),
        format!(
            "Relaxation order: k/i/j with {} and {} tie policy; diagonal zero init: {}; negative-diagonal check: {}.",
            solver.addition_order.label(),
            solver.tie_policy.label(),
            solver.has_diagonal_zero_init,
            solver.has_negative_diagonal_guard,
        ),
        format!("Reconstruction mode: {}.", solver.reconstruction.map_or("unresolved", ReconstructionMode::label)),
    ];

    match prove_solver(solver) {
        Err(reason) => {
            let interactive = serde_json::json!({
                "status": "unknown",
                "mode": solver.reconstruction.map(ReconstructionMode::label),
                "layout": solver.layout.label(),
                "numeric_domain": solver.numeric_domain.label(),
                "addition_order": solver.addition_order.label(),
                "unknown_reason": reason,
            });
            StudyCase {
                study: "cyclic-next-hop".to_string(),
                id,
                title: format!("{} ({})", solver.fn_name, solver.path),
                headline: format!("`{}` declined as Unknown: {reason}", solver.fn_name),
                status: StudyStatus::Unknown,
                scope,
                assumptions,
                source_digests,
                sites,
                summary_metrics: vec![("total_graphs".to_string(), "0".to_string())],
                input: String::new(),
                observations: vec![format!("Soundness blocker: {reason}.")],
                alternatives: Vec::new(),
                interactive: Some(interactive),
                coverage: "0 graphs proved (Unknown)".to_string(),
                unknown_reason: Some(reason),
            }
        }
        Ok(proof) => {
            let mut observations = vec![format!(
                "Exhausted all {} deduplicated 0..=3-edge graphs (0e={}, 1e={}, 2e={}, 3e={}) under exact IEEE-754 binary64 arithmetic: {} failing ({} 2-edge, {} 3-edge).",
                format_u64(proof.total_graphs),
                proof.graphs_by_edge_count[0],
                proof.graphs_by_edge_count[1],
                proof.graphs_by_edge_count[2],
                proof.graphs_by_edge_count[3],
                format_u64(proof.failing_graphs),
                proof.failing_by_edge_count[2],
                proof.failing_by_edge_count[3],
            )];

            let mut summary_metrics = vec![
                ("total_graphs".to_string(), proof.total_graphs.to_string()),
                ("failing_graphs".to_string(), proof.failing_graphs.to_string()),
                ("failing_0_edge".to_string(), proof.failing_by_edge_count[0].to_string()),
                ("failing_1_edge".to_string(), proof.failing_by_edge_count[1].to_string()),
                ("failing_2_edge".to_string(), proof.failing_by_edge_count[2].to_string()),
                ("failing_3_edge".to_string(), proof.failing_by_edge_count[3].to_string()),
                ("cycle_defects".to_string(), proof.cycle_defects.to_string()),
                ("disconnected_defects".to_string(), proof.disconnected_defects.to_string()),
                ("truncated_defects".to_string(), proof.truncated_defects.to_string()),
            ];

            let mut diff_json = serde_json::Value::Null;
            if let Some(base) = base_solver {
                match prove_solver(base) {
                    Ok(base_proof) => {
                        let delta = proof.failing_graphs as i64 - base_proof.failing_graphs as i64;
                        observations.push(format!(
                            "Base-to-head diff: {} -> {} failing graphs (delta {}).",
                            format_u64(base_proof.failing_graphs),
                            format_u64(proof.failing_graphs),
                            delta
                        ));
                        summary_metrics.push(("base_failing_graphs".to_string(), base_proof.failing_graphs.to_string()));
                        summary_metrics.push(("diff_delta".to_string(), delta.to_string()));
                        diff_json = serde_json::json!({
                            "base_failing_graphs": base_proof.failing_graphs,
                            "head_failing_graphs": proof.failing_graphs,
                            "base_cycle_defects": base_proof.cycle_defects,
                            "head_cycle_defects": proof.cycle_defects,
                            "base_disconnected_defects": base_proof.disconnected_defects,
                            "head_disconnected_defects": proof.disconnected_defects,
                            "delta": delta,
                        });
                    }
                    Err(err) => {
                        observations.push(format!("Base-to-head diff: base was Unknown ({err}); head is now within proved scope."));
                    }
                }
            }

            let by_edge_json = serde_json::json!({
                "0": proof.failing_by_edge_count[0],
                "1": proof.failing_by_edge_count[1],
                "2": proof.failing_by_edge_count[2],
                "3": proof.failing_by_edge_count[3],
            });

            if let Some(ref w) = proof.shortest_witness {
                let edges_str = format_edges(&w.edges);
                let input = format!("{edges_str} => {}", w.defect.summary());
                observations.push(format!("Shortest witness ({} edges): {input}.", w.edge_count));

                let headline = match w.defect {
                    RouteDefect::RecurrentCycle { .. } => format!(
                        "`{}` installs a cyclic binary64 next-hop table that passes `dist[i][i] < 0` and loops forever on {} / {} graphs",
                        solver.fn_name,
                        format_u64(proof.failing_graphs),
                        format_u64(proof.total_graphs),
                    ),
                    RouteDefect::DisconnectedEdge { .. } => format!(
                        "`{}` pushes path-tree children onto the stack in reversed order, producing disconnected routes on {} / {} graphs",
                        solver.fn_name,
                        format_u64(proof.failing_graphs),
                        format_u64(proof.total_graphs),
                    ),
                    _ => format!(
                        "`{}` fails path reconstruction on {} / {} graphs",
                        solver.fn_name,
                        format_u64(proof.failing_graphs),
                        format_u64(proof.total_graphs),
                    ),
                };

                let alternatives = vec![
                    StudyAlternative {
                        id: "current".to_string(),
                        label: format!("Current ({})", solver.reconstruction.map_or("unknown", ReconstructionMode::label)),
                        summary: format!(
                            "{} / {} failing graphs (2-edge: {}, 3-edge: {})",
                            format_u64(proof.failing_graphs),
                            format_u64(proof.total_graphs),
                            proof.failing_by_edge_count[2],
                            proof.failing_by_edge_count[3],
                        ),
                        outcome: vec![input.clone()],
                        code: None,
                        highlight: None,
                        breaks: true,
                    },
                    StudyAlternative {
                        id: "immutable-path-tree-left-first".to_string(),
                        label: "Immutable path-witness tree with left-first stack traversal and cycle pruning".to_string(),
                        summary: format!(
                            "0 / {} failing graphs: store immutable `{{ target: j, left, right }}` witnesses on relaxation, push `(right, left)` onto a LIFO stack so left expands first, and erase closed suffixes on repeated vertices",
                            format_u64(proof.total_graphs),
                        ),
                        outcome: vec!["terminates with connected simple paths across all 1,105 graphs".to_string()],
                        code: None,
                        highlight: None,
                        breaks: false,
                    },
                ];

                let witness_json = match &w.defect {
                    RouteDefect::RecurrentCycle { source, target, path, cycle, dist_ij } => serde_json::json!({
                        "kind": "recurrent_cycle",
                        "edge_count": w.edge_count,
                        "edges": edges_str,
                        "source": source,
                        "target": target,
                        "path": path,
                        "cycle": cycle,
                        "cycle_text": format_arrow_chain(cycle),
                        "dist_ij": dist_ij,
                    }),
                    RouteDefect::DisconnectedEdge { source, target, path, edge_from, edge_to } => serde_json::json!({
                        "kind": "disconnected_edge",
                        "edge_count": w.edge_count,
                        "edges": edges_str,
                        "source": source,
                        "target": target,
                        "path": path,
                        "edge_from": edge_from,
                        "edge_to": edge_to,
                    }),
                    RouteDefect::TruncatedRoute { source, target, path } => serde_json::json!({
                        "kind": "truncated_route",
                        "edge_count": w.edge_count,
                        "edges": edges_str,
                        "source": source,
                        "target": target,
                        "path": path,
                    }),
                    RouteDefect::MissingHop { source, target, at, path } => serde_json::json!({
                        "kind": "missing_hop",
                        "edge_count": w.edge_count,
                        "edges": edges_str,
                        "source": source,
                        "target": target,
                        "at": at,
                        "path": path,
                    }),
                    RouteDefect::ExpansionCapExceeded { source, target, expanded } => serde_json::json!({
                        "kind": "expansion_cap_exceeded",
                        "edge_count": w.edge_count,
                        "edges": edges_str,
                        "source": source,
                        "target": target,
                        "expanded": expanded,
                    }),
                };

                let interactive = serde_json::json!({
                    "status": "witness",
                    "mode": solver.reconstruction.map(ReconstructionMode::label),
                    "layout": solver.layout.label(),
                    "addition_order": solver.addition_order.label(),
                    "total_graphs": proof.total_graphs,
                    "failing_graphs": proof.failing_graphs,
                    "by_edge_count": by_edge_json,
                    "cycle_defects": proof.cycle_defects,
                    "disconnected_defects": proof.disconnected_defects,
                    "truncated_defects": proof.truncated_defects,
                    "witness": witness_json,
                    "diff": diff_json,
                });

                StudyCase {
                    study: "cyclic-next-hop".to_string(),
                    id,
                    title: format!("{} ({})", solver.fn_name, solver.path),
                    headline,
                    status: StudyStatus::Witness,
                    scope,
                    assumptions,
                    source_digests,
                    sites,
                    summary_metrics,
                    input,
                    observations,
                    alternatives,
                    interactive: Some(interactive),
                    coverage: format!(
                        "{} / {} graphs fail (2-edge: {}, 3-edge: {})",
                        format_u64(proof.failing_graphs),
                        format_u64(proof.total_graphs),
                        proof.failing_by_edge_count[2],
                        proof.failing_by_edge_count[3],
                    ),
                    unknown_reason: None,
                }
            } else {
                let interactive = serde_json::json!({
                    "status": "exhaustive_within_scope",
                    "mode": solver.reconstruction.map(ReconstructionMode::label),
                    "layout": solver.layout.label(),
                    "addition_order": solver.addition_order.label(),
                    "total_graphs": proof.total_graphs,
                    "failing_graphs": 0u64,
                    "by_edge_count": by_edge_json,
                    "cycle_defects": 0u64,
                    "disconnected_defects": 0u64,
                    "truncated_defects": 0u64,
                    "diff": diff_json,
                });

                StudyCase {
                    study: "cyclic-next-hop".to_string(),
                    id,
                    title: format!("{} ({})", solver.fn_name, solver.path),
                    headline: format!(
                        "`{}` terminates with connected routes across all {} binary64 graphs",
                        solver.fn_name,
                        format_u64(proof.total_graphs),
                    ),
                    status: StudyStatus::ExhaustiveWithinScope,
                    scope,
                    assumptions,
                    source_digests,
                    sites,
                    summary_metrics,
                    input: String::new(),
                    observations,
                    alternatives: Vec::new(),
                    interactive: Some(interactive),
                    coverage: format!("0 / {} graphs fail", format_u64(proof.total_graphs)),
                    unknown_reason: None,
                }
            }
        }
    }
}

/// Runs the exact binary64 Floyd-Warshall + path reconstruction proof engine over `program`
/// (with optional `before` program for `--diff` contrast).
pub fn run(program: &Program, before: Option<&Program>) -> Vec<StudyCase> {
    let head_ir = study_cyclic_next_hop::extract_program(program);
    let base_map: BTreeMap<(String, String), CyclicNextHopSolverIr> = before
        .map(study_cyclic_next_hop::extract_program)
        .map(|ir| ir.solvers.into_iter().map(|s| ((s.path.clone(), s.fn_name.clone()), s)).collect())
        .unwrap_or_default();

    let mut id_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut cases = Vec::new();
    for solver in head_ir.solvers.iter().take(MAX_CASES) {
        let base_id = format!("cyclic-next-hop:{}:{}", solver.path, solver.fn_name);
        let count = id_counts.entry(base_id.clone()).or_insert(0);
        *count += 1;
        let id = if *count == 1 { base_id } else { format!("{base_id}:L{}", solver.fn_site.line) };
        let base_solver = base_map.get(&(solver.path.clone(), solver.fn_name.clone()));
        cases.push(build_case(solver, base_solver, id));
    }
    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    cases
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_1105_domain_and_all_modes() {
        let parent = prove_mode(SimMode::StatelessNextHop, AdditionOrder::IKPlusKJ, true);
        assert_eq!(parent.total_graphs, 1_105);
        assert_eq!(parent.graphs_by_edge_count, [1, 96, 624, 384]);
        assert_eq!(parent.failing_graphs, 45);
        assert_eq!(parent.failing_by_edge_count, [0, 0, 0, 45]);
        assert_eq!(parent.cycle_defects, 45);
        assert_eq!(parent.disconnected_defects, 0);

        let w = parent.shortest_witness.as_ref().expect("shortest witness");
        assert_eq!(w.edge_count, 3);
        assert_eq!(format_edges(&w.edges), "0->1: 0.1, 1->0: -0.1, 0->2: 0.01");
        match &w.defect {
            RouteDefect::RecurrentCycle { source, target, cycle, dist_ij, .. } => {
                assert_eq!((*source, *target), (0, 2));
                assert_eq!(cycle, &[0, 1, 0]);
                assert!(*dist_ij < 0.01);
                assert_eq!(*dist_ij, 0.1_f64 + (-0.1_f64 + 0.01_f64));
            }
            other => panic!("expected RecurrentCycle, got {other:?}"),
        }

        // Commuted operand order on parent yields identical 45/1,105 failures.
        let parent_comm = prove_mode(SimMode::StatelessNextHop, AdditionOrder::KJPlusIK, true);
        assert_eq!(parent_comm.failing_graphs, 45);
        assert_eq!(parent_comm.shortest_witness, parent.shortest_witness);

        // Immutable left-first tree traversal with visited-vertex cycle pruning: 0/1,105.
        let fix = prove_mode(SimMode::ImmutableTree { left_first: true, prunes_cycles: true }, AdditionOrder::IKPlusKJ, false);
        assert_eq!(fix.total_graphs, 1_105);
        assert_eq!(fix.failing_graphs, 0);
        assert!(fix.shortest_witness.is_none());

        // Safe commuted-operand control on fix: 0/1,105.
        let fix_comm = prove_mode(SimMode::ImmutableTree { left_first: true, prunes_cycles: true }, AdditionOrder::KJPlusIK, false);
        assert_eq!(fix_comm.total_graphs, 1_105);
        assert_eq!(fix_comm.failing_graphs, 0);

        // Reversed stack push: 768/1,105 = 384 2-edge + 384 3-edge disconnected edges, first 1 -> 0 -> 2.
        let reversed = prove_mode(SimMode::ImmutableTree { left_first: false, prunes_cycles: true }, AdditionOrder::IKPlusKJ, false);
        assert_eq!(reversed.total_graphs, 1_105);
        assert_eq!(reversed.failing_graphs, 768);
        assert_eq!(reversed.failing_by_edge_count, [0, 0, 384, 384]);
        assert_eq!(reversed.disconnected_defects, 723);
        assert_eq!(reversed.truncated_defects, 45);
        assert_eq!(reversed.disconnected_defects + reversed.truncated_defects, 768);
        let rw = reversed.shortest_witness.as_ref().expect("reversed witness");
        assert_eq!(rw.edge_count, 2);
        match &rw.defect {
            RouteDefect::DisconnectedEdge { source, target, path, edge_from, edge_to } => {
                assert_eq!((*source, *target), (1, 2));
                assert_eq!(path, &[1]);
                assert_eq!((*edge_from, *edge_to), (0, 2));
            }
            other => panic!("expected DisconnectedEdge, got {other:?}"),
        }
    }
}
