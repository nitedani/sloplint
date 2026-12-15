//! Pure-Rust Exact IEEE-754 Binary64 Floyd-Warshall + Reconstruction Prover
//! (`cyclic-next-hop-reconstruction`).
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

use super::heap_flow::{self, Kind, Origin, Trace, UNKNOWN, Value, Write};
use crate::flow::observe::ResolvedTarget;
use crate::model::{AllocKind, BinOp, Key, Op, Program, UnOp};
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MatrixLayout {
    /// Flat 1D array of length `n * n`, indexed as `row * n + col` (or cached `rowOffset + col`).
    FlatRowMajor,
    /// Nested 2D array `mat[row][col]`.
    Nested2D,
}

impl MatrixLayout {
    pub const fn label(self) -> &'static str {
        match self {
            Self::FlatRowMajor => "flat row-major (i * n + j)",
            Self::Nested2D => "nested 2D (mat[i][j])",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NumericDomain {
    /// Standard ECMAScript `number` / `Float64Array` (IEEE-754 binary64).
    Binary64,
    /// Integer typed array (`Int32Array`, etc.) or explicit integer coercion (`| 0`, `Math.trunc`).
    Integer,
    /// `BigInt` / `BigInt64Array` / `BigUint64Array`.
    BigInt,
    /// Non-binary64 numeric domain (for example `Float32Array` or custom object arithmetic).
    Other,
}

impl NumericDomain {
    pub const fn label(self) -> &'static str {
        match self {
            Self::Binary64 => "IEEE-754 binary64",
            Self::Integer => "integer",
            Self::BigInt => "BigInt",
            Self::Other => "non-binary64",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum AdditionOrder {
    /// `dist[i][k] + dist[k][j]`
    IKPlusKJ,
    /// `dist[k][j] + dist[i][k]`
    KJPlusIK,
}

impl AdditionOrder {
    pub const fn label(self) -> &'static str {
        match self {
            Self::IKPlusKJ => "dist[i][k] + dist[k][j]",
            Self::KJPlusIK => "dist[k][j] + dist[i][k]",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TiePolicy {
    /// Strict `<` (`candidate < dist[i][j]` or `dist[i][j] > candidate`).
    StrictLess,
    /// Non-strict `<=` (`candidate <= dist[i][j]` or `dist[i][j] >= candidate`).
    LessOrEqual,
}

impl TiePolicy {
    pub const fn label(self) -> &'static str {
        match self {
            Self::StrictLess => "strict <",
            Self::LessOrEqual => "non-strict <=",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BoundedGuardKind {
    HopLimit,
    VisitedSet,
}

impl BoundedGuardKind {
    pub const fn label(self) -> &'static str {
        match self {
            Self::HopLimit => "explicit hop limit",
            Self::VisitedSet => "visited-vertex guard",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReconstructionMode {
    /// `while (curr !== dst) { curr = next[curr][dst]; ... }` without visited check or hop limit.
    StatelessNextHopLoop,
    /// Next-hop loop guarded by a visited tracker or explicit hop limit.
    BoundedOrVisitedNextHop { kind: BoundedGuardKind },
    /// Immutable intermediate-node tree stored during relaxation and expanded via an explicit LIFO stack.
    ImmutablePathTreeStack { left_first: bool, prunes_cycles: bool },
}

impl ReconstructionMode {
    pub const fn label(self) -> &'static str {
        match self {
            Self::StatelessNextHopLoop => "stateless-next-hop-loop",
            Self::BoundedOrVisitedNextHop { kind: BoundedGuardKind::HopLimit } => "hop-bounded-next-hop-loop",
            Self::BoundedOrVisitedNextHop { kind: BoundedGuardKind::VisitedSet } => "visited-guarded-next-hop-loop",
            Self::ImmutablePathTreeStack { left_first: true, prunes_cycles: true } => {
                "immutable-path-tree-stack (left-first, cycle-pruning)"
            }
            Self::ImmutablePathTreeStack { left_first: true, prunes_cycles: false } => "immutable-path-tree-stack (left-first)",
            Self::ImmutablePathTreeStack { left_first: false, .. } => "immutable-path-tree-stack (reversed right-first)",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CyclicNextHopSolverIr {
    pub path: String,
    pub source_digests: Vec<(String, String)>,
    pub fn_name: String,
    pub fn_site: StudySite,
    pub dist_init_site: StudySite,
    pub relax_loop_site: StudySite,
    pub relax_update_site: StudySite,
    pub neg_diag_site: Option<StudySite>,
    pub recon_loop_site: Option<StudySite>,
    pub layout: MatrixLayout,
    pub numeric_domain: NumericDomain,
    pub addition_order: AdditionOrder,
    pub tie_policy: TiePolicy,
    pub has_diagonal_zero_init: bool,
    pub has_negative_diagonal_guard: bool,
    pub requires_next_ik_defined: bool,
    pub reconstruction: Option<ReconstructionMode>,
    pub unknown_reasons: Vec<String>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Cell {
    table: Value,
    row: Value,
    col: Value,
    stride: Option<Value>,
}

fn cell(tr: &Trace, v: Value) -> Option<Cell> {
    let Kind::Index(base, index) = tr.values[v] else { return None };
    if let Kind::Index(table, row) = tr.values[base] {
        return Some(Cell { table, row, col: index, stride: None });
    }
    let Kind::Binary(BinOp::Add, a, b) = tr.values[index] else { return None };
    for (offset, col) in [(a, b), (b, a)] {
        if let Kind::Binary(BinOp::Mul, row, size) = tr.values[offset] {
            return Some(Cell { table: base, row, col, stride: Some(size) });
        }
    }
    None
}

fn domain(tr: &Trace, mut table: Value) -> NumericDomain {
    while let Kind::Call(i) = tr.values[table] {
        let c = &tr.calls[i];
        if let ResolvedTarget::Global { name, constructor: true } = c.target {
            return match name {
                "Float64Array" | "Array" => NumericDomain::Binary64,
                "Float32Array" | "Float16Array" => NumericDomain::Other,
                "BigInt64Array" | "BigUint64Array" => NumericDomain::BigInt,
                n if heap_flow::typed_array(n) => NumericDomain::Integer,
                _ => NumericDomain::Other,
            };
        }
        match c.name {
            "fill" => table = c.receiver,
            "from" if matches!(tr.values[c.receiver], Kind::Global("Array")) => table = c.callback_result.unwrap_or(UNKNOWN),
            _ => return NumericDomain::Other,
        }
    }
    if matches!(tr.values[table], Kind::Object(AllocKind::Array)) { NumericDomain::Binary64 } else { NumericDomain::Other }
}

struct Relaxation {
    distance: Cell,
    pivot: Value,
    addition: AdditionOrder,
    tie: TiePolicy,
    outer: Value,
}

fn relaxation(tr: &Trace, w: &Write) -> Option<Relaxation> {
    let distance = cell(tr, w.cell)?;
    let Kind::Binary(BinOp::Add, a, b) = tr.values[w.value] else { return None };
    let (a, b) = (cell(tr, a)?, cell(tr, b)?);
    let order = |x: Cell, y: Cell| x == Cell { col: y.row, ..distance } && y == Cell { row: x.col, ..distance };
    let (pivot, addition) = if order(a, b) {
        (a.col, AdditionOrder::IKPlusKJ)
    } else if order(b, a) {
        (b.col, AdditionOrder::KJPlusIK)
    } else {
        return None;
    };
    let terms = tr.terms(w.guard);
    let tie = terms.iter().find_map(|&g| {
        let (candidate, prior, tie) = match tr.values[g] {
            Kind::Binary(BinOp::Le, x, y) | Kind::Binary(BinOp::Ge, y, x) => (x, y, TiePolicy::LessOrEqual),
            _ => {
                let (x, y) = tr.ascending(g)?;
                (x, y, TiePolicy::StrictLess)
            }
        };
        (candidate == w.value && cell(tr, prior) == Some(distance)).then_some(tie)
    })?;
    let mut size = distance.stride;
    let mut loops = tr.loops.iter().copied().filter(|v| terms.contains(v));
    let mut outer = None;
    for index in [pivot, distance.row, distance.col] {
        let cond = loops.find(|&v| tr.ascending(v).is_some_and(|(x, _)| x == index))?;
        let (_, bound) = tr.ascending(cond)?;
        if *size.get_or_insert(bound) != bound
            || tr.integer(index) != Some(0)
            || !tr.updates.iter().any(|u| {
                u.cell == index && matches!(tr.values[u.value], Kind::Binary(BinOp::Add, x, y) if x == index && tr.integer(y) == Some(1))
            })
        {
            return None;
        }
        outer.get_or_insert(cond);
    }
    Some(Relaxation { distance, pivot, addition, tie, outer: outer? })
}

fn walker(tr: &Trace, table: Cell, after: usize) -> Option<(Origin, ReconstructionMode)> {
    for w in &tr.updates {
        let Some(read) = cell(tr, w.value) else { continue };
        if read.table != table.table || read.stride != table.stride || read.row != w.cell || w.value < after {
            continue;
        }
        let terms = tr.terms(w.guard);
        let Some(test) = terms.iter().find_map(|&v| {
            let Kind::Unary(UnOp::Not, g) = tr.values[v] else { return None };
            let Kind::Binary(BinOp::Eq | BinOp::StrictEq, x, y) = tr.values[g] else { return None };
            (tr.loops.contains(&g) && ((x, y) == (read.row, read.col) || (y, x) == (read.row, read.col))).then_some(g)
        }) else {
            continue;
        };
        let in_loop = |guard| tr.terms(guard).iter().any(|&v| matches!(tr.values[v], Kind::Unary(UnOp::Not, g) if g == test));
        let vertex = |v| v == w.value || v == w.cell;
        // An early return/break contributes the negation of its test to the continuing path.
        let mut checks = terms
            .into_iter()
            .map(|v| match tr.values[v] {
                Kind::Unary(UnOp::Not, g) => g,
                _ => v,
            })
            .filter(|&v| v > test);
        let visited = tr
            .calls
            .iter()
            .any(|c| matches!(c.name, "has" | "includes" | "indexOf") && in_loop(c.guard) && c.args.iter().any(|&a| vertex(a)))
            || checks.clone().any(|v| {
                tr.dependencies_without(v, w.value).into_iter().any(|x| matches!(tr.values[x], Kind::Index(_, index) if vertex(index)))
            });
        let bounded = checks.any(|v| matches!(tr.values[v], Kind::Binary(BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge, ..)));
        let mode = if visited {
            ReconstructionMode::BoundedOrVisitedNextHop { kind: BoundedGuardKind::VisitedSet }
        } else if bounded {
            ReconstructionMode::BoundedOrVisitedNextHop { kind: BoundedGuardKind::HopLimit }
        } else {
            ReconstructionMode::StatelessNextHopLoop
        };
        if tr.writes.iter().any(|w| cell(tr, w.cell).is_some_and(|c| c.table == table.table) && in_loop(w.guard)) {
            return None;
        }
        return Some((tr.origins[test], mode));
    }
    None
}

fn tree_walk(tr: &Trace, table: Cell, pivot: Value, object: Value) -> Option<(Origin, ReconstructionMode)> {
    let fields = tr.properties(object);
    let branch = |side| fields.iter().find_map(|(&k, &v)| (cell(tr, v) == Some(side)).then_some(k));
    let left = branch(Cell { col: pivot, ..table })?;
    let right = branch(Cell { row: pivot, ..table })?;
    let target = fields.iter().find_map(|(&k, &v)| (v == table.col).then_some(k));
    for pop in &tr.calls {
        if pop.name != "pop"
            || !tr.writes.iter().any(|w| {
                matches!(tr.values[w.cell], Kind::Index(base, _) if base == pop.receiver)
                    && cell(tr, w.value).is_some_and(|read| read.table == table.table && read.stride == table.stride)
            })
        {
            continue;
        }
        let header = tr
            .terms(pop.guard)
            .into_iter()
            .find(|&v| tr.loops.contains(&v) && tr.dependencies(v).iter().any(|&x| tr.field(x, pop.receiver) == Some("length")))?;
        let pushes: Vec<_> = tr
            .calls
            .iter()
            .filter(|c| c.name == "push" && c.receiver == pop.receiver && c.result > pop.result)
            .flat_map(|c| &c.args)
            .map(|&v| tr.field(v, pop.result))
            .collect();
        let left_first = if pushes == [Some(right), Some(left)] {
            true
        } else if pushes == [Some(left), Some(right)] {
            false
        } else {
            return None;
        };
        let prunes_cycles = tr.branches.iter().any(|&(v, _)| {
            matches!(tr.values[v], Kind::Binary(BinOp::StrictEq | BinOp::Eq, x, y)
            if tr.integer(y) == Some(-1) && matches!(tr.values[x], Kind::Index(_, idx) if target.is_some() && tr.field(idx, pop.result) == target))
        });
        return Some((tr.origins[header], ReconstructionMode::ImmutablePathTreeStack { left_first, prunes_cycles }));
    }
    None
}

fn solver(tr: &Trace, w: &Write, r: Relaxation) -> Option<CyclicNextHopSolverIr> {
    let p = tr.p;
    let d = r.distance;
    let (update, table) = tr.writes.iter().find_map(|other| {
        let dest = cell(tr, other.cell)?;
        (dest.table != d.table && dest == Cell { table: dest.table, ..d } && other.guard == w.guard).then_some((other, dest))
    })?;
    let leg = Cell { col: r.pivot, ..table };
    let walk = if cell(tr, update.value) == Some(leg) {
        walker(tr, table, update.position)
    } else {
        tr.alternatives(update.value).into_iter().find_map(|v| tree_walk(tr, table, r.pivot, v))
    };
    let requires_next_ik_defined = tr.terms(update.guard).iter().any(|&v| {
        matches!(tr.values[v], Kind::Unary(UnOp::Not, g)
        if matches!(tr.values[g], Kind::Binary(BinOp::StrictEq | BinOp::Eq, a, b) if cell(tr, a) == Some(leg) && tr.integer(b) == Some(-1)))
    });
    let diagonal = |v| cell(tr, v).is_some_and(|c| c.table == d.table && c.row == c.col && c.stride == d.stride);
    let has_diagonal_zero_init =
        tr.writes.iter().any(|init| init.position <= r.outer && diagonal(init.cell) && tr.integer(init.value) == Some(0));
    let guard = tr.branches.iter().find_map(|&(v, at)| {
        let (x, y) = tr.ascending(v)?;
        (v > update.position && diagonal(x) && tr.integer(y) == Some(0) && tr.exits.iter().any(|&g| tr.terms(g).contains(&v))).then_some(at)
    });
    let mut unknown_reasons = vec![];
    if !has_diagonal_zero_init {
        unknown_reasons.push("Missing zero diagonal initialization".into());
    }
    let excludes_negative = tr.writes.iter().any(|init| {
        init.position <= r.outer
            && cell(tr, init.cell).is_some_and(|c| c.table == d.table)
            && tr.terms(init.guard).into_iter().any(|term| {
                let test = match tr.values[term] {
                    Kind::Unary(UnOp::Not, g) => g,
                    _ => term,
                };
                matches!(tr.values[test],
                    Kind::Binary(BinOp::Lt | BinOp::Ge, x, y) | Kind::Binary(BinOp::Gt | BinOp::Le, y, x)
                        if x == init.value && tr.integer(y) == Some(0))
            })
    });
    if excludes_negative {
        unknown_reasons.push("Negative edges excluded by the weighting contract".into());
    }
    if tr.incomplete || tr.calls.iter().any(|c| c.result > r.outer && matches!(tr.values[c.callee], Kind::Input(_))) {
        unknown_reasons.push("Opaque callback or incomplete solver trace".into());
    }
    let fn_site = Origin::function(p, tr.root).site(p, "all-pairs shortest-path solver");
    let mut solver = CyclicNextHopSolverIr {
        path: fn_site.path.clone(),
        fn_name: heap_flow::name(p, tr.root).into(),
        source_digests: vec![],
        fn_site,
        dist_init_site: tr.site(d.table, "distance matrix initialization"),
        relax_loop_site: tr.site(r.outer, "Floyd-Warshall triple k/i/j relaxation loop"),
        relax_update_site: w.at.site(p, "binary64 relaxation update"),
        neg_diag_site: guard.map(|at| at.site(p, "negative-diagonal cycle check")),
        recon_loop_site: walk.map(|(at, _)| at.site(p, "path reconstruction loop")),
        layout: if d.stride.is_some() { MatrixLayout::FlatRowMajor } else { MatrixLayout::Nested2D },
        numeric_domain: domain(tr, d.table),
        addition_order: r.addition,
        tie_policy: r.tie,
        has_diagonal_zero_init,
        has_negative_diagonal_guard: guard.is_some(),
        requires_next_ik_defined,
        reconstruction: walk.map(|(_, mode)| mode),
        unknown_reasons,
    };
    solver.source_digests = heap_flow::digests(p, &collect_sites(&solver));
    Some(solver)
}

fn single_source(tr: &Trace) -> Option<CyclicNextHopSolverIr> {
    let fill = tr
        .calls
        .iter()
        .find(|c| c.name == "fill" && c.args.first().is_some_and(|&a| matches!(tr.values[a], Kind::Number(n) if n == f64::INFINITY)))?;
    let write = tr.writes.iter().find(|w| {
        matches!(tr.values[w.cell], Kind::Index(t, _) if t == fill.receiver || t == fill.result)
            && matches!(tr.values[w.value], Kind::Binary(BinOp::Add, ..))
            && tr.terms(w.guard).iter().any(|&g| tr.ascending(g).is_some())
    })?;
    let walk = tr.updates.iter().find(|u| u.position > write.position && matches!(tr.values[u.value], Kind::Index(_, i) if i == u.cell))?;
    let p = tr.p;
    let fn_site = Origin::function(p, tr.root).site(p, "shortest-path walker");
    let site = write.at.site(p, "non-all-pairs relaxation");
    Some(CyclicNextHopSolverIr {
        path: fn_site.path.clone(),
        fn_name: heap_flow::name(p, tr.root).into(),
        source_digests: heap_flow::digests(p, std::slice::from_ref(&fn_site)),
        fn_site,
        dist_init_site: fill.at.site(p, "distance array initialization"),
        relax_loop_site: site.clone(),
        relax_update_site: site,
        neg_diag_site: None,
        recon_loop_site: Some(walk.at.site(p, "path reconstruction loop")),
        layout: MatrixLayout::FlatRowMajor,
        numeric_domain: domain(tr, fill.receiver),
        addition_order: AdditionOrder::IKPlusKJ,
        tie_policy: TiePolicy::StrictLess,
        has_diagonal_zero_init: false,
        has_negative_diagonal_guard: false,
        requires_next_ik_defined: false,
        reconstruction: None,
        unknown_reasons: vec!["Non-all-pairs shortest-path walker".into()],
    })
}

fn extract_program(p: &Program) -> Vec<CyclicNextHopSolverIr> {
    let mut solvers = BTreeMap::new();
    for id in heap_flow::callers(p, |_, b| b.ops.iter().any(|op| matches!(op, Op::Store { key: Key::Dynamic(_), .. }))) {
        let Some(body) = p.files[p.calls.functions[id].0].flows[p.calls.functions[id].1].as_ref() else { continue };
        if !body.order.iter().any(|&(_, head)| head) {
            continue;
        }
        let mut tr = Trace::new(p, id);
        if tr.loops.len() < 2 {
            continue;
        }
        tr.returned_closures();
        let mut found = false;
        for w in &tr.writes {
            if let Some(r) = relaxation(&tr, w)
                && let Some(s) = solver(&tr, w, r)
            {
                let key = (s.dist_init_site.path.clone(), s.dist_init_site.line, s.dist_init_site.column, w.at.id, w.at.span.start);
                solvers.entry(key).or_insert(s);
                found = true;
            }
        }
        if !found && let Some(s) = single_source(&tr) {
            solvers.insert((s.path.clone(), s.fn_site.line, s.fn_site.column, id, 0), s);
        }
    }
    solvers.into_values().collect()
}

pub const VERTEX_COUNT: usize = 3;
pub const MAX_EDGE_COUNT: usize = 3;
pub const TOTAL_DOMAIN_GRAPHS: u64 = 1_105;
pub const MAX_WITNESS_NODES: usize = 128;

pub const DOMAIN_WEIGHTS: [f64; 8] = [0.1, 0.01, 0.2, 0.3, 1.0, 16.0, 9_007_199_254_740_992.0, 18_014_398_509_481_984.0];

const PERMS: [(usize, usize, usize); 6] = [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)];

// ---------------------------------------------------------------------------
// Exact IEEE-754 Binary64 Floyd-Warshall & Path Reconstruction Simulation
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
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

type Proofs = BTreeMap<(SimMode, AdditionOrder, bool), ProofResult>;

fn prove_solver(solver: &CyclicNextHopSolverIr, proofs: &mut Proofs) -> Result<ProofResult, String> {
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

    let result = proofs
        .entry((mode, solver.addition_order, solver.requires_next_ik_defined))
        .or_insert_with(|| prove_mode(mode, solver.addition_order, solver.requires_next_ik_defined));

    // Independently re-verify the shortest witness before returning a Witness verdict.
    if let Some(ref w) = result.shortest_witness {
        let recheck = simulate_graph(mode, solver.addition_order, solver.requires_next_ik_defined, &w.edges);
        if recheck.as_ref() != Some(&w.defect) {
            return Err("independent witness re-verification disagreed with enumeration".to_string());
        }
    }

    Ok(result.clone())
}

// ---------------------------------------------------------------------------
// StudyCase Builder & Program Entry Point
// ---------------------------------------------------------------------------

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
        sites.push(recon.clone());
    } else {
        sites.push(solver.relax_update_site.clone());
    }
    sites.push(solver.dist_init_site.clone());
    sites.push(solver.relax_loop_site.clone());
    if solver.recon_loop_site.is_some() {
        sites.push(solver.relax_update_site.clone());
    }
    if let Some(ref neg) = solver.neg_diag_site {
        sites.push(neg.clone());
    }
    sites
}

fn build_case(solver: &CyclicNextHopSolverIr, base_solver: Option<&CyclicNextHopSolverIr>, id: String, proofs: &mut Proofs) -> StudyCase {
    let sites = collect_sites(solver);
    let source_digests = solver.source_digests.clone();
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

    match prove_solver(solver, proofs) {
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
                match prove_solver(base, proofs) {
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
    let head_ir = extract_program(program);
    let base_map: BTreeMap<(String, String), CyclicNextHopSolverIr> = before
        .map(extract_program)
        .map(|ir| ir.into_iter().map(|s| ((s.path.clone(), s.fn_name.clone()), s)).collect())
        .unwrap_or_default();

    let mut proofs = Proofs::new();
    let mut id_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut cases = Vec::new();
    for solver in &head_ir {
        let base_id = format!("cyclic-next-hop:{}:{}", solver.path, solver.fn_name);
        let count = id_counts.entry(base_id.clone()).or_insert(0);
        *count += 1;
        let id = if *count == 1 { base_id } else { format!("{base_id}:L{}", solver.fn_site.line) };
        let base_solver = base_map.get(&(solver.path.clone(), solver.fn_name.clone()));
        cases.push(build_case(solver, base_solver, id, &mut proofs));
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
