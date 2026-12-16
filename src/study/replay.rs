//! React Strict Mode Effect Replay Destination Prover (`--study replay`).
//!
//! Simulates React 18 development Strict Mode (`setup -> cleanup -> setup`) against an
//! immutable render closure and mutable router location/match chain across the 48-mount
//! matrix (3 base prefixes x 2 relative children x 2 modes x {relative, absolute} x {Strict, Plain}).

use super::order_flow::{self, Action, Call, Kind, Run, Trace, Value as Id};
use crate::flow::observe::ResolvedTarget;
use crate::model::{BinOp, FunctionId, Program};
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

const BASE_PREFIXES: [&str; 3] = ["/", "/a", "/a/c"];
const RELATIVE_CHILDREN: [&str; 2] = ["b", "d"];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResolutionMode {
    Route,
    Path,
}

impl ResolutionMode {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Route => "route",
            Self::Path => "path",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RouteMatch {
    pub route_id: String,
    pub pathname_base: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RouterState {
    pub location_pathname: String,
    pub matches: Vec<RouteMatch>,
    pub published_locations: Vec<String>,
}

impl RouterState {
    pub fn at_index_route(base_pathname: &str) -> (Self, String) {
        let mut matches = build_segment_matches(base_pathname);
        let index_id = format!("idx:{base_pathname}");
        matches.push(RouteMatch { route_id: index_id.clone(), pathname_base: base_pathname.to_string() });
        let state = Self { location_pathname: base_pathname.to_string(), matches, published_locations: Vec::new() };
        (state, index_id)
    }

    /// Executes `navigate(to, { relative })` against the current mutable router state.
    pub fn navigate(&mut self, to: &str, mode: ResolutionMode, render_index_route_id: &str) -> String {
        let resolved = if to.starts_with('/') {
            normalize_absolute(to)
        } else {
            let base = match mode {
                ResolutionMode::Path => self.location_pathname.as_str(),
                ResolutionMode::Route => {
                    // Contextual lookup: search current matches for the component's render-time route ID.
                    // After Mount 1 navigates away from the index route, the ID is absent and React Router
                    // falls back to the deepest active match (whose pathname_base is Mount 1's destination).
                    self.matches
                        .iter()
                        .find(|m| m.route_id == render_index_route_id)
                        .or_else(|| self.matches.last())
                        .map_or("/", |m| m.pathname_base.as_str())
                }
            };
            resolve_destination(to, base)
        };
        self.location_pathname = resolved.clone();
        self.matches = build_segment_matches(&resolved);
        self.published_locations.push(resolved.clone());
        resolved
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RenderClosure {
    pub render_pathname: String,
    pub render_index_route_id: String,
    pub target: String,
    pub resolved_at_render: Option<String>,
    pub mode: ResolutionMode,
}

impl RenderClosure {
    pub fn invoke_setup(&self, router: &mut RouterState) -> String {
        let arg = self.resolved_at_render.as_deref().unwrap_or(self.target.as_str());
        router.navigate(arg, self.mode, &self.render_index_route_id)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MountRun {
    pub base: String,
    pub target: String,
    pub mode: ResolutionMode,
    pub is_relative: bool,
    pub is_strict: bool,
    pub expected_path: String,
    pub first_path: String,
    pub second_path: Option<String>,
    pub nav_count: usize,
    pub drifted: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayProof {
    pub total_mounts: usize,
    pub strict_relative_total: usize,
    pub strict_relative_drifted: usize,
    pub strict_route_drifted: usize,
    pub strict_path_drifted: usize,
    pub controls_total: usize,
    pub controls_passed: usize,
    pub strict_published_total: usize,
    pub plain_published_total: usize,
    pub runs: Vec<MountRun>,
    pub canonical_witness: Option<MountRun>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum TargetKind {
    /// Absolute path literal (e.g. `"/dashboard"` or `` `/users/${id}` ``) — invariant under replay.
    AbsoluteLiteral(String),
    /// Derived in render body via `useResolvedPath` / `resolvePath` / `resolveTo` / `createPath` / `useHref`.
    ResolvedAtRender { resolver: String, serialized_with_create_path: bool },
    /// Relative string literal (e.g. `"b"`, `"./child"`, `"../next"`) passed raw into the effect.
    RelativeLiteral(String),
    /// Dynamic prop, parameter, or unresolved local value (e.g. `to` in `<Navigate to={to} />`).
    UnresolvedDynamic(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum RelativeOption {
    DefaultRoute,
    Route,
    Path,
    Dynamic(String),
}

impl RelativeOption {
    pub fn as_str(&self) -> &str {
        match self {
            Self::DefaultRoute => "route (default)",
            Self::Route => "route",
            Self::Path => "path",
            Self::Dynamic(expr) => expr.as_str(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ReplaceOption {
    Absent,
    True,
    False,
    Dynamic(String),
}

struct ReplayEffectIr {
    component_name: String,
    path: String,
    source_digests: Vec<(String, String)>,
    effect_hook: String,
    nav_source: &'static str,
    nav_callee: String,
    target_expr: String,
    target_kind: TargetKind,
    relative: RelativeOption,
    replace: ReplaceOption,
    state_expr: Option<String>,
    cleanup_has_rollback: bool,
    ref_guard: Option<String>,
    is_async_deferred: bool,
    sites: Vec<StudySite>,
}

fn hook(name: &str) -> bool {
    matches!(name, "useEffect" | "useLayoutEffect" | "useIsomorphicLayoutEffect")
}

fn react(t: &Trace, call: &Call) -> bool {
    matches!(call.binding, ResolvedTarget::Imported { module: "react", .. } | ResolvedTarget::Global { .. })
        || call.receiver.is_some_and(|v| matches!(t.kind(v), Kind::Global("React")))
        || call.api() == Some("useIsomorphicLayoutEffect")
}

fn router_api<'p>(t: &Trace<'p>, call: &Call<'p>) -> Option<&'p str> {
    match call.binding {
        ResolvedTarget::Imported { module, .. }
            if !matches!(module, "react-router-dom" | "react-router" | "@remix-run/react" | "@tanstack/react-router") =>
        {
            None
        }
        ResolvedTarget::Method { .. } => None,
        ResolvedTarget::Unknown(_) if call.callee.is_some_and(|v| t.module_binding(t.cell(v)).is_some()) => Some(call.name),
        _ => call.api(),
    }
}

fn navigation(t: &Trace, call: &Call) -> Option<&'static str> {
    let (source, method) = match (call.receiver, call.callee) {
        (Some(base), _) if call.name == "navigate" => (base, true),
        (None, Some(v)) => match t.kind(v) {
            Kind::Field(base, "navigate") => (base, true),
            _ => (v, false),
        },
        _ => return None,
    };
    if let Some((_, origin)) = t.origin(source) {
        return match router_api(t, origin) {
            Some("useNavigate") if !method => Some("useNavigate()"),
            Some("useRouter") if method => Some("useNavigate()"),
            _ if method && react(t, origin) && origin.api() == Some("useContext") => Some("context"),
            _ => None,
        };
    }
    match t.kind(source) {
        Kind::Binding(id, local)
            if (local as usize) < t.p.function(id).params.len() && (method || t.label(t.resolve(source)) == "navigate") =>
        {
            Some("prop/param")
        }
        Kind::Field(_, "router" | "navigator") if method => Some("prop/param"),
        _ => None,
    }
}

fn expression(t: &Trace, v: Id) -> String {
    match t.kind(v) {
        Kind::Text(s) => format!("{s:?}"),
        Kind::Bool(b) => b.to_string(),
        _ => t.label(v).into(),
    }
}

fn destination(t: &Trace, mut v: Id, render_end: usize, memo: &BTreeMap<Id, Id>) -> (TargetKind, Option<StudySite>) {
    let mut serialized = false;
    let mut seen = BTreeSet::new();
    while seen.insert(t.resolve(v)) {
        match t.kind(v) {
            Kind::Text(path) if path.starts_with('/') => return (TargetKind::AbsoluteLiteral(path.into()), None),
            Kind::Text(path) => return (TargetKind::RelativeLiteral(path.into()), None),
            Kind::Binary(BinOp::Add, mut left, _) => {
                while let Kind::Binary(BinOp::Add, prefix, _) = t.kind(left) {
                    left = prefix;
                }
                if let Kind::Text(prefix) = t.kind(left)
                    && prefix.starts_with('/')
                {
                    return (TargetKind::AbsoluteLiteral(format!("{prefix}…")), None);
                }
                break;
            }
            Kind::Object if let Some(value) = t.property(v, "pathname") => v = value,
            Kind::Field(base, "pathname") => v = base,
            Kind::Call(i) if i < render_end => {
                let call = t.events[i].call().unwrap();
                if let Some(&value) = memo.get(&call.result) {
                    v = value;
                    continue;
                }
                match router_api(t, call) {
                    Some("createPath") if !call.args.is_empty() => {
                        v = call.args[0];
                        serialized = true;
                    }
                    Some(api @ ("useResolvedPath" | "resolvePath" | "resolveTo" | "useHref")) => {
                        let site = t.events[i].site(t.p, format!("render-time resolution via `{api}`"));
                        let resolver = if serialized { format!("{api} + createPath") } else { api.into() };
                        return (TargetKind::ResolvedAtRender { resolver, serialized_with_create_path: serialized }, Some(site));
                    }
                    _ => break,
                }
            }
            _ => break,
        }
    }
    (TargetKind::UnresolvedDynamic(expression(t, v)), None)
}

fn ref_guard(t: &Trace, setup: &Run) -> Option<String> {
    t.events[setup.events.clone()].iter().find_map(|e| {
        let Action::Branch { mut value, .. } = e.action else { return None };
        if let Kind::Not(inner) = t.kind(value) {
            value = inner;
        }
        let Kind::Read { cell, base: Some(base), .. } = t.values[value] else { return None };
        (matches!(t.values[cell], Kind::Field(_, "current")) && t.writes(setup.events.clone()).any(|(_, k, _)| k == cell))
            .then(|| t.label(base).to_owned())
    })
}

struct Setup<'a> {
    root: FunctionId,
    hook: &'a str,
    site: StudySite,
    render_end: usize,
    memo: &'a BTreeMap<Id, Id>,
    guard: Option<String>,
    rollback: bool,
}

impl Setup<'_> {
    fn navigation(&self, effect: &Trace, i: usize, c: &Call, deferred: bool) -> Option<ReplayEffectIr> {
        let nav_source = navigation(effect, c)?;
        let &to = c.args.first()?;
        if effect.number(to).is_some() {
            return None;
        }
        let (target_kind, resolve_site) = destination(effect, to, self.render_end, self.memo);
        let option = |key| c.args.get(1).and_then(|&v| effect.property(v, key));
        let relative = match option("relative") {
            None => RelativeOption::DefaultRoute,
            Some(v) => match effect.kind(v) {
                Kind::Text("path") => RelativeOption::Path,
                Kind::Text("route") => RelativeOption::Route,
                _ => RelativeOption::Dynamic(expression(effect, v)),
            },
        };
        let replace = match option("replace") {
            None => ReplaceOption::Absent,
            Some(v) => match effect.bool_value(v) {
                Some(true) => ReplaceOption::True,
                Some(false) => ReplaceOption::False,
                None => ReplaceOption::Dynamic(expression(effect, v)),
            },
        };
        let nav_callee = c.receiver.map_or_else(|| c.name.into(), |v| format!("{}.navigate", effect.label(v)));
        let mut sites = vec![self.site.clone(), effect.events[i].site(effect.p, format!("navigation call `{nav_callee}(...)`"))];
        sites.extend(resolve_site);
        Some(ReplayEffectIr {
            component_name: order_flow::name(effect.p, self.root).into(),
            path: sites[0].path.clone(),
            source_digests: order_flow::digests(effect.p, &sites),
            effect_hook: self.hook.into(),
            nav_source,
            nav_callee,
            target_expr: expression(effect, to),
            target_kind,
            relative,
            replace,
            state_expr: option("state").map(|v| expression(effect, v)),
            cleanup_has_rollback: self.rollback,
            ref_guard: self.guard.clone(),
            is_async_deferred: deferred,
            sites,
        })
    }
}

fn collect_effect(t: &Trace, root: FunctionId, index: usize, memo: &BTreeMap<Id, Id>, effects: &mut Vec<ReplayEffectIr>) {
    let Some(call) = t.events[index].call() else { return };
    let Some(api) = call.api().filter(|name| hook(name) && react(t, call)) else { return };
    let Some(callback) = call.args.first().and_then(|v| t.closure(*v)) else { return };
    let mut effect = t.clone();
    let setup = effect.run(callback, None, &[]);
    let guard = ref_guard(&effect, &setup);
    let rollback = setup.result.and_then(|v| effect.closure(v)).is_some_and(|cleanup| {
        let run = effect.run(cleanup, None, &[]);
        effect
            .calls(run.events)
            .any(|(_, c)| navigation(&effect, c).is_some() || matches!(c.name, "abort" | "back" | "go" | "cancel" | "clearTimeout"))
    });
    let mut runs = vec![(setup.events.clone(), t.p.function(callback).is_async)];
    for i in setup.events {
        let Some(c) = effect.events[i].call() else { continue };
        if c.target.is_none()
            && matches!(c.name, "setTimeout" | "then" | "queueMicrotask" | "requestAnimationFrame")
            && let Some(cb) = c.args.first().and_then(|v| effect.closure(*v))
        {
            runs.push((effect.run(cb, None, &[]).events, true));
        }
    }
    let setup = Setup {
        root,
        hook: api,
        site: t.events[index].root_site(t.p, format!("{api} effect")),
        render_end: t.events.len(),
        memo,
        guard,
        rollback,
    };
    for (range, deferred) in runs {
        effects.extend(
            effect
                .calls(range.clone())
                .filter_map(|(i, c)| setup.navigation(&effect, i, c, deferred || effect.awaits(range.start..i).next().is_some())),
        );
    }
}

fn extract_program(p: &Program) -> Vec<ReplayEffectIr> {
    use rayon::prelude::*;
    let seeds = order_flow::api_users(p, hook).collect();
    let roots: Vec<FunctionId> = order_flow::callers_of(p, seeds)
        .into_iter()
        .filter_map(|(root, parents)| (parents.is_empty() || !p.function(root).exported_as.is_empty()).then_some(root))
        .collect();
    roots
        .into_par_iter()
        .flat_map(|root| {
            let mut local = Vec::new();
            let mut t = Trace::lifecycle(p);
            let render = t.run(root, None, &[]);
            let mut memo = BTreeMap::new();
            for index in render.events.clone() {
                let Some(call) = t.events[index].call() else { continue };
                if react(&t, call)
                    && call.api() == Some("useMemo")
                    && let Some(cb) = call.args.first().and_then(|v| t.closure(*v))
                {
                    let result = call.result;
                    if let Some(value) = t.run(cb, None, &[]).result {
                        memo.insert(result, value);
                    }
                }
            }
            for index in render.events {
                collect_effect(&t, root, index, &memo, &mut local);
            }
            local
        })
        .collect()
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Contract<'a> {
    Absolute(&'a str),
    Relative(&'a str),
    Resolved,
    Dynamic,
}

impl ReplayEffectIr {
    fn contract(&self) -> Option<Contract<'_>> {
        if self.ref_guard.is_some() || self.is_async_deferred || self.cleanup_has_rollback {
            return None;
        }
        Some(match &self.target_kind {
            TargetKind::AbsoluteLiteral(path) => Contract::Absolute(path),
            TargetKind::ResolvedAtRender { .. } => Contract::Resolved,
            TargetKind::UnresolvedDynamic(_) => Contract::Dynamic,
            TargetKind::RelativeLiteral(lit) => Contract::Relative(lit),
        })
    }
}

pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let head_effects = extract_program(head);
    let base_effects = base.map(extract_program).unwrap_or_default();
    let mut proofs = BTreeMap::new();
    for model in head_effects.iter().chain(&base_effects).filter_map(ReplayEffectIr::contract) {
        proofs.entry(model).or_insert_with(|| prove_effect(model));
    }
    let proof = |e| proofs.get(&ReplayEffectIr::contract(e)?)?.as_ref();
    let mut previous = BTreeMap::new();
    for e in &base_effects {
        previous.entry((&e.path, &e.component_name)).or_insert_with(std::collections::VecDeque::new).push_back(proof(e));
    }
    let mut used_ids = BTreeSet::new();
    head_effects
        .iter()
        .map(|e| {
            let before = previous.get_mut(&(&e.path, &e.component_name)).and_then(|v| v.pop_front()).flatten();
            build_case(e, proof(e), base.is_some(), before, &mut used_ids)
        })
        .collect()
}

/// Simulates a single mount (Plain: `setup`; Strict Mode: `setup -> cleanup -> setup`).
pub fn simulate_mount(
    base: &str,
    target: &str,
    mode: ResolutionMode,
    is_relative: bool,
    is_strict: bool,
    resolve_at_render: bool,
) -> MountRun {
    let (mut router, index_route_id) = RouterState::at_index_route(base);
    let expected_path = resolve_destination(target, base);
    let resolved_at_render = resolve_at_render.then(|| expected_path.clone());
    let closure = RenderClosure {
        render_pathname: base.to_string(),
        render_index_route_id: index_route_id,
        target: target.to_string(),
        resolved_at_render,
        mode,
    };

    // Mount 1: setup
    let first_path = closure.invoke_setup(&mut router);
    let second_path = if is_strict {
        // Cleanup runs (no navigation rollback), then Strict Mode replays setup with the same closure.
        Some(closure.invoke_setup(&mut router))
    } else {
        None
    };

    let final_path = second_path.as_deref().unwrap_or(first_path.as_str());
    let drifted = final_path != expected_path;

    MountRun {
        base: base.to_string(),
        target: target.to_string(),
        mode,
        is_relative,
        is_strict,
        expected_path,
        first_path,
        second_path,
        nav_count: router.published_locations.len(),
        drifted,
    }
}

/// Simulates the canonical 48-mount matrix:
/// 3 base prefixes (`["/", "/a", "/a/c"]`) x 2 children (`["b", "d"]`) x 2 modes (`["route", "path"]`)
/// x `{relative, absolute}` x `{Strict Mode, Plain}`.
pub fn prove_matrix(resolve_at_render: bool, fixed_absolute: Option<&str>) -> ReplayProof {
    let mut runs = Vec::with_capacity(48);
    for &base in &BASE_PREFIXES {
        for &child in &RELATIVE_CHILDREN {
            for mode in [ResolutionMode::Route, ResolutionMode::Path] {
                for is_relative in [true, false] {
                    let target = match fixed_absolute {
                        Some(abs) => abs.to_string(),
                        None if is_relative => child.to_string(),
                        None => resolve_destination(child, base),
                    };
                    for is_strict in [false, true] {
                        runs.push(simulate_mount(base, &target, mode, is_relative, is_strict, resolve_at_render));
                    }
                }
            }
        }
    }
    summarize_runs(runs)
}

/// Simulates a fixed relative literal across 3 base prefixes x 2 modes x `{relative, absolute control}` x `{Strict, Plain}`.
pub fn prove_relative_literal(literal: &str, resolve_at_render: bool) -> ReplayProof {
    let mut runs = Vec::with_capacity(24);
    for &base in &BASE_PREFIXES {
        for mode in [ResolutionMode::Route, ResolutionMode::Path] {
            for is_relative in [true, false] {
                let target = if is_relative { literal.to_string() } else { resolve_destination(literal, base) };
                for is_strict in [false, true] {
                    runs.push(simulate_mount(base, &target, mode, is_relative, is_strict, resolve_at_render));
                }
            }
        }
    }
    summarize_runs(runs)
}

fn summarize_runs(runs: Vec<MountRun>) -> ReplayProof {
    let total_mounts = runs.len();
    let mut strict_relative_total = 0usize;
    let mut strict_relative_drifted = 0usize;
    let mut strict_route_drifted = 0usize;
    let mut strict_path_drifted = 0usize;
    let mut controls_total = 0usize;
    let mut controls_passed = 0usize;
    let mut strict_published_total = 0usize;
    let mut plain_published_total = 0usize;

    for run in &runs {
        if run.is_strict {
            strict_published_total += run.nav_count;
        } else {
            plain_published_total += run.nav_count;
        }
        if run.is_strict && run.is_relative {
            strict_relative_total += 1;
            if run.drifted {
                strict_relative_drifted += 1;
                match run.mode {
                    ResolutionMode::Route => strict_route_drifted += 1,
                    ResolutionMode::Path => strict_path_drifted += 1,
                }
            }
        } else {
            controls_total += 1;
            if !run.drifted {
                controls_passed += 1;
            }
        }
    }

    // Prefer the canonical Astra §5 witness (`/a`, `b`, `route`) when present, else first drifting run.
    let canonical_witness = runs
        .iter()
        .find(|r| r.drifted && r.base == "/a" && r.target == "b" && r.mode == ResolutionMode::Route)
        .or_else(|| runs.iter().find(|r| r.drifted && r.base == "/a"))
        .or_else(|| runs.iter().find(|r| r.drifted))
        .cloned();

    ReplayProof {
        total_mounts,
        strict_relative_total,
        strict_relative_drifted,
        strict_route_drifted,
        strict_path_drifted,
        controls_total,
        controls_passed,
        strict_published_total,
        plain_published_total,
        runs,
        canonical_witness,
    }
}

fn prove_effect(model: Contract) -> Option<ReplayProof> {
    match model {
        Contract::Absolute(path) => Some(prove_matrix(true, Some(path))),
        Contract::Resolved => Some(prove_matrix(true, None)),
        Contract::Dynamic => Some(prove_matrix(false, None)),
        Contract::Relative(lit) => {
            let proof = prove_relative_literal(lit, false);
            if proof.strict_relative_drifted == 0 && lit.contains("..") {
                // Parent traversal (`../next`) depends on multi-segment route definitions outside single-segment model.
                None
            } else {
                Some(proof)
            }
        }
    }
}

/// Resolves `to` relative to `base_pathname` following POSIX / React Router pathname resolution.
pub fn resolve_destination(to: &str, base_pathname: &str) -> String {
    if to.starts_with('/') {
        return normalize_absolute(to);
    }
    if to.is_empty() || to == "." || to.starts_with('?') || to.starts_with('#') {
        return normalize_absolute(base_pathname);
    }
    // Strip query/hash suffix for pathname normalization while keeping it simple and exact.
    let path_part = to.split(['?', '#']).next().unwrap_or(to);
    let mut segs: Vec<&str> = base_pathname.split('/').filter(|s| !s.is_empty()).collect();
    for seg in path_part.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                segs.pop();
            }
            other => segs.push(other),
        }
    }
    if segs.is_empty() { "/".to_string() } else { format!("/{}", segs.join("/")) }
}

fn normalize_absolute(path: &str) -> String {
    let path_part = path.split(['?', '#']).next().unwrap_or(path);
    let mut segs: Vec<&str> = Vec::new();
    for seg in path_part.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                segs.pop();
            }
            other => segs.push(other),
        }
    }
    if segs.is_empty() { "/".to_string() } else { format!("/{}", segs.join("/")) }
}

fn build_segment_matches(pathname: &str) -> Vec<RouteMatch> {
    let mut matches = vec![RouteMatch { route_id: "root".to_string(), pathname_base: "/".to_string() }];
    let mut prefix = String::new();
    for seg in pathname.split('/').filter(|s| !s.is_empty()) {
        prefix.push('/');
        prefix.push_str(seg);
        matches.push(RouteMatch { route_id: format!("seg:{prefix}"), pathname_base: prefix.clone() });
    }
    matches
}

// ---------------------------------------------------------------------------
// StudyCase construction
// ---------------------------------------------------------------------------

fn build_case(
    effect: &ReplayEffectIr,
    proof: Option<&ReplayProof>,
    has_base: bool,
    base_match: Option<&ReplayProof>,
    used_ids: &mut BTreeSet<String>,
) -> StudyCase {
    let anchor = if effect.path == effect.sites[1].path { &effect.sites[1] } else { &effect.sites[0] };
    let base_id = format!("replay:{}:{:05}:{:04}", effect.path, anchor.line, anchor.column);
    let mut id = base_id.clone();
    let mut suffix = 2usize;
    while !used_ids.insert(id.clone()) {
        id = format!("{base_id}-{suffix}");
        suffix += 1;
    }

    let sites = effect.sites.clone();
    let repair_code = synthesize_render_resolution(effect);
    let alternatives = build_alternatives(effect, proof, &repair_code);
    let title = format!("Strict Mode effect replay in {} ({}:{})", effect.component_name, effect.path, anchor.line);
    let scope = "React 18 development Strict Mode (setup -> cleanup -> setup) · 48-mount matrix (3 bases x 2 children x 2 modes x {relative, absolute} x {Strict, Plain})".to_string();
    let assumptions = vec![
        "Immutable render closure shared across Mount 1 setup and Mount 2 Strict Mode replay.".to_string(),
        "Synchronous navigation publication before cleanup (no pending loaders, redirects, or suspense boundaries).".to_string(),
        "Both intended child route and drifted nested child route exist in the route table.".to_string(),
        format!(
            "Navigation via `{}` ({}) inside `{}` (relative option: {}).",
            effect.nav_callee,
            effect.nav_source,
            effect.effect_hook.as_str(),
            effect.relative.as_str()
        ),
    ];

    let Some(proof) = proof else {
        let reason = unknown_reason(effect);
        return StudyCase {
            study: "replay".to_string(),
            id,
            title,
            headline: format!("Strict Mode replay stability is unknown: {reason}"),
            status: StudyStatus::Unknown,
            scope,
            assumptions,
            source_digests: effect.source_digests.clone(),
            sites,
            summary_metrics: vec![
                ("Component".to_string(), effect.component_name.clone()),
                ("Effect hook".to_string(), effect.effect_hook.as_str().to_string()),
                ("Target".to_string(), effect.target_expr.clone()),
                ("Guard / scheduling".to_string(), unknown_tag(effect)),
            ],
            input: format!("base=\"/a\", target={}, Strict Mode (setup -> cleanup -> setup)", effect.target_expr),
            observations: vec![format!("Abstained: {reason}")],
            alternatives,
            interactive: None,
            coverage: "unknown — ref guard, async scheduling, cleanup rollback, or route-dependent parent traversal outside synchronous mount model".to_string(),
            unknown_reason: Some(reason),
        };
    };

    let status = if proof.strict_relative_drifted > 0 { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope };
    let diff_note = build_diff_note(has_base, base_match, proof);
    let headline = build_headline(effect, proof, diff_note.as_ref());

    let mut summary_metrics = vec![
        ("Strict Mode relative drift".to_string(), format!("{} / {}", proof.strict_relative_drifted, proof.strict_relative_total)),
        ("Controls passing".to_string(), format!("{} / {}", proof.controls_passed, proof.controls_total)),
        ("Published locations (Strict / Plain)".to_string(), format!("{} / {}", proof.strict_published_total, proof.plain_published_total)),
        ("Target classification".to_string(), target_label(&effect.target_kind)),
    ];
    if let Some(dn) = &diff_note {
        summary_metrics.push(("Diff vs base".to_string(), dn.metric.clone()));
    }

    let (input, observations) = build_observations(effect, proof, diff_note.as_ref());
    let interactive = build_interactive(effect, proof, &repair_code);
    let coverage = if status == StudyStatus::Witness {
        format!(
            "exhaustive over {} simulated mounts: {}/{} relative Strict Mode mounts drift; {}/{} controls pass",
            proof.total_mounts, proof.strict_relative_drifted, proof.strict_relative_total, proof.controls_passed, proof.controls_total
        )
    } else {
        format!(
            "exhaustive over {} simulated mounts: 0/{} Strict Mode drifts; {}/{} controls pass",
            proof.total_mounts, proof.strict_relative_total, proof.controls_passed, proof.controls_total
        )
    };

    StudyCase {
        study: "replay".to_string(),
        id,
        title,
        headline,
        status,
        scope,
        assumptions,
        source_digests: effect.source_digests.clone(),
        sites,
        summary_metrics,
        input,
        observations,
        alternatives,
        interactive: Some(interactive),
        coverage,
        unknown_reason: None,
    }
}

fn unknown_reason(effect: &ReplayEffectIr) -> String {
    if let Some(ref_name) = &effect.ref_guard {
        return format!(
            "effect uses a run-once ref guard (`{ref_name}.current`); while it suppresses Strict Mode's second mount, it can also suppress legitimate later updates when props or route state change, so it cannot be certified safe"
        );
    }
    if effect.cleanup_has_rollback {
        return "effect cleanup performs an abort or navigation rollback whose final destination depends on history stack state"
            .to_string();
    }
    if effect.is_async_deferred {
        return "navigation runs after an async suspension or nested callback; scheduling order relative to Strict Mode cleanup is unproved".to_string();
    }
    "relative parent traversal (`..`) depends on multi-segment route hierarchy definitions not fixed in this component".to_string()
}

fn unknown_tag(effect: &ReplayEffectIr) -> String {
    if let Some(ref_name) = &effect.ref_guard {
        format!("run-once ref guard ({ref_name}.current)")
    } else if effect.cleanup_has_rollback {
        "cleanup rollback / abort".to_string()
    } else if effect.is_async_deferred {
        "async / deferred callback".to_string()
    } else {
        "route-hierarchy dependent `..`".to_string()
    }
}

fn target_label(kind: &TargetKind) -> String {
    match kind {
        TargetKind::AbsoluteLiteral(p) => format!("absolute literal ({p})"),
        TargetKind::ResolvedAtRender { resolver, .. } => format!("resolved at render ({resolver})"),
        TargetKind::RelativeLiteral(p) => format!("unresolved relative literal ({p})"),
        TargetKind::UnresolvedDynamic(expr) => format!("unresolved dynamic ({expr})"),
    }
}

struct DiffNote {
    is_regression: bool,
    metric: String,
    observation: String,
}

fn build_diff_note(has_base: bool, base_match: Option<&ReplayProof>, head_proof: &ReplayProof) -> Option<DiffNote> {
    if !has_base {
        return None;
    }
    let Some(base_proof) = base_match else {
        if head_proof.strict_relative_drifted > 0 {
            return Some(DiffNote {
                is_regression: true,
                metric: format!(
                    "new drifting effect ({}/{} Strict Mode relative drift)",
                    head_proof.strict_relative_drifted, head_proof.strict_relative_total
                ),
                observation: format!(
                    "New navigation effect in head drifts on {}/{} relative Strict Mode mounts.",
                    head_proof.strict_relative_drifted, head_proof.strict_relative_total
                ),
            });
        }
        return None;
    };

    if base_proof.strict_relative_drifted < head_proof.strict_relative_drifted {
        return Some(DiffNote {
            is_regression: true,
            metric: format!(
                "regression: {}/{} -> {}/{} Strict Mode relative drift",
                base_proof.strict_relative_drifted,
                base_proof.strict_relative_total,
                head_proof.strict_relative_drifted,
                head_proof.strict_relative_total
            ),
            observation: format!(
                "Regression vs base: Strict Mode relative drift increased from {}/{} to {}/{}.",
                base_proof.strict_relative_drifted,
                base_proof.strict_relative_total,
                head_proof.strict_relative_drifted,
                head_proof.strict_relative_total
            ),
        });
    }

    if base_proof.strict_relative_drifted > head_proof.strict_relative_drifted {
        return Some(DiffNote {
            is_regression: false,
            metric: format!(
                "fixed: {}/{} -> {}/{} Strict Mode relative drift",
                base_proof.strict_relative_drifted,
                base_proof.strict_relative_total,
                head_proof.strict_relative_drifted,
                head_proof.strict_relative_total
            ),
            observation: format!(
                "Fixed vs base: Strict Mode relative drift dropped from {}/{} to {}/{}.",
                base_proof.strict_relative_drifted,
                base_proof.strict_relative_total,
                head_proof.strict_relative_drifted,
                head_proof.strict_relative_total
            ),
        });
    }

    Some(DiffNote {
        is_regression: false,
        metric: "unchanged".to_string(),
        observation: "Strict Mode replay behavior is unchanged relative to base.".to_string(),
    })
}

fn build_headline(effect: &ReplayEffectIr, proof: &ReplayProof, diff_note: Option<&DiffNote>) -> String {
    if let Some(dn) = diff_note
        && dn.is_regression
    {
        return format!(
            "Regression: {}/{} relative Strict Mode mounts drift to a wrong child destination ({})",
            proof.strict_relative_drifted, proof.strict_relative_total, dn.metric
        );
    }
    if let Some(w) = &proof.canonical_witness {
        let second = w.second_path.as_deref().unwrap_or(w.first_path.as_str());
        return format!(
            "{}/{} relative Strict Mode mounts drift ({} -> {} -> {})",
            proof.strict_relative_drifted, proof.strict_relative_total, w.base, w.first_path, second
        );
    }
    match &effect.target_kind {
        TargetKind::AbsoluteLiteral(path) => {
            format!("0/{} Strict Mode mounts drift — absolute literal `{path}` is replay-invariant", proof.strict_relative_total)
        }
        TargetKind::ResolvedAtRender { resolver, .. } => {
            format!("0/{} relative Strict Mode mounts drift — destination resolved at render via `{resolver}`", proof.strict_relative_total)
        }
        _ => format!("0/{} relative Strict Mode mounts drift", proof.strict_relative_total),
    }
}

fn build_observations(effect: &ReplayEffectIr, proof: &ReplayProof, diff_note: Option<&DiffNote>) -> (String, Vec<String>) {
    let mut obs = Vec::new();
    let input = if let Some(w) = &proof.canonical_witness {
        let second = w.second_path.as_deref().unwrap_or(w.first_path.as_str());
        obs.push(format!(
            "Mount 1 at `{}` resolves `{}` ({} mode) -> `{}` and mutates router location; Strict Mode Mount 2 replays the same render closure against `{}` -> `{}` instead of `{}`.",
            w.base, w.target, w.mode.as_str(), w.first_path, w.first_path, second, w.expected_path
        ));
        obs.push(format!(
            "Both route-relative ({}/{}) and path-relative ({}/{}) Strict Mode mounts drift; all {}/{} controls (plain relative, plain absolute, Strict absolute) land on the intended destination.",
            proof.strict_route_drifted,
            proof.strict_relative_total / 2,
            proof.strict_path_drifted,
            proof.strict_relative_total / 2,
            proof.controls_passed,
            proof.controls_total
        ));
        format!("base=\"{}\", to=\"{}\", relative=\"{}\", Strict Mode (setup -> cleanup -> setup)", w.base, w.target, w.mode.as_str())
    } else {
        match &effect.target_kind {
            TargetKind::ResolvedAtRender { resolver, serialized_with_create_path } => {
                obs.push(format!(
                    "Destination is resolved against render-time matches via `{resolver}` before `{}` captures it, so Mount 1 (`/a` -> `/a/b`) and Strict Mode Mount 2 (`/a/b` -> `/a/b`) publish the identical absolute path.",
                    effect.effect_hook.as_str()
                ));
                if !serialized_with_create_path {
                    obs.push("Note: serializing the resolved path with `createPath(resolved)` yields a stable primitive string dependency for the effect.".to_string());
                }
            }
            TargetKind::AbsoluteLiteral(path) => {
                obs.push(format!(
                    "Absolute target `{path}` ignores router location mutations between Mount 1 and Strict Mode Mount 2 (0/{} drifts across all base prefixes).",
                    proof.strict_relative_total
                ));
            }
            _ => {
                obs.push(format!(
                    "Target `{}` is idempotent on pathname across Strict Mode replay (0/{} drifts).",
                    effect.target_expr, proof.strict_relative_total
                ));
            }
        }
        "base=\"/a\", to=\"b\", relative=\"route\", Strict Mode (setup -> cleanup -> setup)".to_string()
    };

    obs.push(format!(
        "Navigation count stays identical ({} published across Strict mounts = 2 per mount; {} across plain mounts = 1 per mount) — the defect is destination drift, not duplicate calls.",
        proof.strict_published_total, proof.plain_published_total
    ));

    if let Some(dn) = diff_note {
        obs.push(dn.observation.clone());
    }

    (input, obs)
}

fn synthesize_render_resolution(effect: &ReplayEffectIr) -> String {
    let to_arg = &effect.target_expr;
    let resolve_call = match &effect.relative {
        RelativeOption::DefaultRoute => format!("useResolvedPath({to_arg})"),
        RelativeOption::Route => format!("useResolvedPath({to_arg}, {{ relative: 'route' }})"),
        RelativeOption::Path => format!("useResolvedPath({to_arg}, {{ relative: 'path' }})"),
        RelativeOption::Dynamic(expr) if expr == "relative" => format!("useResolvedPath({to_arg}, {{ relative }})"),
        RelativeOption::Dynamic(expr) => format!("useResolvedPath({to_arg}, {{ relative: {expr} }})"),
    };

    let mut opt_fields = Vec::new();
    let mut deps = vec![effect.nav_callee.clone(), "path".to_string()];
    match &effect.replace {
        ReplaceOption::Absent => {}
        ReplaceOption::True => opt_fields.push("replace: true".to_string()),
        ReplaceOption::False => opt_fields.push("replace: false".to_string()),
        ReplaceOption::Dynamic(expr) if expr == "replace" => {
            opt_fields.push("replace".to_string());
            deps.push("replace".to_string());
        }
        ReplaceOption::Dynamic(expr) => {
            opt_fields.push(format!("replace: {expr}"));
            deps.push(expr.clone());
        }
    }
    if let Some(state) = &effect.state_expr {
        if state == "state" {
            opt_fields.push("state".to_string());
            deps.push("state".to_string());
        } else {
            opt_fields.push(format!("state: {state}"));
            deps.push(state.clone());
        }
    }

    let nav_call = if opt_fields.is_empty() {
        format!("{}(path)", effect.nav_callee)
    } else {
        format!("{}(path, {{ {} }})", effect.nav_callee, opt_fields.join(", "))
    };
    let hook = effect.effect_hook.as_str();
    format!(
        "const resolved = {resolve_call};\nconst path = createPath(resolved);\n{hook}(() => {{\n  {nav_call};\n}}, [{}]);",
        deps.join(", ")
    )
}

fn build_alternatives(effect: &ReplayEffectIr, proof: Option<&ReplayProof>, repair_code: &str) -> Vec<StudyAlternative> {
    let mut alts = vec![StudyAlternative {
        id: "render-resolved".to_string(),
        label: "Resolve at render (useResolvedPath + createPath)".to_string(),
        summary: "0/12 Strict Mode relative drifts, 36/36 controls passing, identical navigation count (2 per Strict mount)".to_string(),
        outcome: vec![
            "Mount 1 at `/a` with `b`: `/a/b`".to_string(),
            "Strict Mode Mount 2 (replayed closure): `/a/b` (unchanged)".to_string(),
            "Preserves legitimate re-navigations when `to`, `replace`, or `state` change".to_string(),
        ],
        code: Some(repair_code.to_string()),
        highlight: Some("Captures the absolute serialized path string before the effect runs".to_string()),
        breaks: false,
    }];

    if let Some(p) = proof
        && p.strict_relative_drifted > 0
    {
        let witness_line = p
            .canonical_witness
            .as_ref()
            .map(|w| {
                format!(
                    "`{}` + `{}` -> Mount 1 `{}` -> Mount 2 `{}`",
                    w.base,
                    w.target,
                    w.first_path,
                    w.second_path.as_deref().unwrap_or("")
                )
            })
            .unwrap_or_else(|| "`/a` + `b` -> Mount 1 `/a/b` -> Mount 2 `/a/b/b`".to_string());
        alts.push(StudyAlternative {
            id: "unresolved-effect".to_string(),
            label: "Current effect closure (unresolved target)".to_string(),
            summary: format!(
                "{}/{} relative Strict Mode mounts drift to a wrong child path",
                p.strict_relative_drifted, p.strict_relative_total
            ),
            outcome: vec![
                witness_line,
                format!("{}/{} controls still pass, masking the bug outside Strict Mode", p.controls_passed, p.controls_total),
            ],
            code: Some(effect.sites[1].excerpt.clone()),
            highlight: Some("Mount 2 resolves relative to Mount 1's mutated router location".to_string()),
            breaks: true,
        });
    }

    alts.push(StudyAlternative {
        id: "ref-guard".to_string(),
        label: "Run-once ref guard (not recommended)".to_string(),
        summary: "Suppresses Strict Mode replay, but also drops legitimate subsequent navigations when props change".to_string(),
        outcome: vec![
            "Hides Strict Mode drift by skipping the second mount".to_string(),
            "Blocks later navigations when `to` or route props update on the same mounted instance".to_string(),
        ],
        code: None,
        highlight: Some("Cannot be certified safe; prefer render-time resolution".to_string()),
        breaks: true,
    });

    alts
}

fn build_interactive(effect: &ReplayEffectIr, proof: &ReplayProof, repair_code: &str) -> Value {
    let mut entries = Vec::new();
    for run in proof.runs.iter().filter(|r| r.is_strict) {
        let fixed_path = run.expected_path.clone();
        // Keep one representative child ("b", or the literal target) per (base, mode, is_relative) for compact UI.
        if !matches!(effect.target_kind, TargetKind::RelativeLiteral(_))
            && !matches!(effect.target_kind, TargetKind::AbsoluteLiteral(_))
            && run.is_relative
            && run.target != "b"
        {
            continue;
        }
        if !matches!(effect.target_kind, TargetKind::RelativeLiteral(_))
            && !matches!(effect.target_kind, TargetKind::AbsoluteLiteral(_))
            && !run.is_relative
            && !run.target.ends_with("/b")
        {
            continue;
        }
        entries.push(json!({
            "base": run.base,
            "mode": run.mode.as_str(),
            "relative": run.is_relative,
            "target": run.target,
            "mount1": run.first_path,
            "mount2": run.second_path.as_deref().unwrap_or(run.first_path.as_str()),
            "expected": run.expected_path,
            "drifted": run.drifted,
            "mount1_fixed": fixed_path,
            "mount2_fixed": run.expected_path,
        }));
    }

    json!({
        "kind": "replay",
        "component": effect.component_name,
        "target": effect.target_expr,
        "bases": BASE_PREFIXES,
        "modes": ["route", "path"],
        "entries": entries,
        "repair_code": repair_code,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unresolved_matrix_proves_12_of_12_strict_relative_drifts_and_36_controls() {
        let proof = prove_matrix(false, None);
        assert_eq!(proof.total_mounts, 48);
        assert_eq!(proof.strict_relative_total, 12);
        assert_eq!(proof.strict_relative_drifted, 12);
        assert_eq!(proof.strict_route_drifted, 6);
        assert_eq!(proof.strict_path_drifted, 6);
        assert_eq!(proof.controls_total, 36);
        assert_eq!(proof.controls_passed, 36);
        assert_eq!(proof.strict_published_total, 48);
        assert_eq!(proof.plain_published_total, 24);

        let w = proof.canonical_witness.expect("canonical witness");
        assert_eq!(w.base, "/a");
        assert_eq!(w.target, "b");
        assert_eq!(w.first_path, "/a/b");
        assert_eq!(w.second_path.as_deref(), Some("/a/b/b"));
        assert_eq!(w.expected_path, "/a/b");
        assert_eq!(w.nav_count, 2);
    }

    #[test]
    fn render_resolved_matrix_proves_0_of_12_drifts_with_identical_navigation_counts() {
        let proof = prove_matrix(true, None);
        assert_eq!(proof.total_mounts, 48);
        assert_eq!(proof.strict_relative_total, 12);
        assert_eq!(proof.strict_relative_drifted, 0);
        assert_eq!(proof.controls_total, 36);
        assert_eq!(proof.controls_passed, 36);
        assert_eq!(proof.strict_published_total, 48);
        assert_eq!(proof.plain_published_total, 24);
        assert!(proof.canonical_witness.is_none());
    }

    #[test]
    fn absolute_literal_is_invariant_across_all_bases_and_modes() {
        let proof = prove_matrix(true, Some("/dashboard"));
        assert_eq!(proof.strict_relative_drifted, 0);
        assert_eq!(proof.controls_passed, 36);
        assert!(proof.runs.iter().all(|r| r.first_path == "/dashboard" && !r.drifted));
    }

    #[test]
    fn resolve_destination_handles_root_nested_dot_and_parent() {
        assert_eq!(resolve_destination("b", "/"), "/b");
        assert_eq!(resolve_destination("b", "/b"), "/b/b");
        assert_eq!(resolve_destination("b", "/a"), "/a/b");
        assert_eq!(resolve_destination("b", "/a/b"), "/a/b/b");
        assert_eq!(resolve_destination("d", "/a/c"), "/a/c/d");
        assert_eq!(resolve_destination("d", "/a/c/d"), "/a/c/d/d");
        assert_eq!(resolve_destination("./child", "/a"), "/a/child");
        assert_eq!(resolve_destination("../next", "/a/c"), "/a/next");
        assert_eq!(resolve_destination("/abs/path", "/a/c"), "/abs/path");
        assert_eq!(resolve_destination("?tab=1", "/a"), "/a");
    }
}
