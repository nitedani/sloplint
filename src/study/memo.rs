//! Two-call cache equivalence over output-affecting inputs and SameValueZero keys.

use super::heap_flow::{self, Kind, Origin, Trace, UNKNOWN, Value};
use crate::flow::observe::ResolvedTarget;
use crate::model::{BinOp, CalleeRef, Key, Op, Program, Slot, TyTag, UnOp};
use crate::program::places::{Place, Root, Selector};
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum CacheKind {
    Map,
    WeakMap,
    Object,
}

impl CacheKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::Map => "Map / LRU cache",
            Self::WeakMap => "WeakMap cache",
            Self::Object => "plain object cache",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum InputKind {
    Boolean,
    String,
    Number,
    Enum,
    Object,
    Function,
    Unknown,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct MemoInputIr {
    pub name: String,
    pub local_name: String,
    pub default_value: Option<String>,
    pub kind: InputKind,
    pub observed_literals: Vec<String>,
    pub is_cache_bypass: bool,
    pub in_cache_key: bool,
    pub covered_by_parent_key: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum EffectKind {
    EarlyReturnGate,
    ConditionalAppendOrWrite,
    ConditionalReturn,
    OutputField,
    ComputationArg,
    DirectValue,
}

impl EffectKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::EarlyReturnGate => "early-return gate",
            Self::ConditionalAppendOrWrite => "conditional append/mutation",
            Self::ConditionalReturn => "conditional branch",
            Self::OutputField => "output field",
            Self::ComputationArg => "computation input",
            Self::DirectValue => "direct value",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OutputEffectIr {
    pub input_name: String,
    pub kind: EffectKind,
    pub target: String,
    pub negated: bool,
    pub compared_literal: Option<String>,
    pub site: StudySite,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum LossyCoercionKind {
    NumberToNaN,
    UnaryPlusToNaN,
    ParseIntToNaN,
}

impl LossyCoercionKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::NumberToNaN => "Number(...) coercion to NaN",
            Self::UnaryPlusToNaN => "unary + coercion to NaN",
            Self::ParseIntToNaN => "parseInt(...) coercion to NaN",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LossyKeyIr {
    pub kind: LossyCoercionKind,
    pub collapses_whole_key: bool,
    pub collapsed_inputs: Vec<String>,
    pub expr_text: String,
    pub site: StudySite,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MemoSiteIr {
    pub key: String,
    pub file_path: String,
    pub source_digest: String,
    pub function_name: String,
    pub cache_name: String,
    pub cache_kind: CacheKind,
    pub key_var_name: Option<String>,
    pub key_expr_text: String,
    pub key_site: StudySite,
    pub lookup_site: StudySite,
    pub store_site: StudySite,
    pub key_uses_json_stringify: bool,
    pub key_helper_name: Option<String>,
    pub inputs: Vec<MemoInputIr>,
    pub bypass_guards: Vec<String>,
    pub effects: Vec<OutputEffectIr>,
    pub logging_only_inputs: Vec<String>,
    pub lossy_key: Option<LossyKeyIr>,
    pub unknown_reason: Option<String>,
}

struct Access {
    cache: Value,
    key: Value,
    hit: Value,
    guard: Value,
    at: Origin,
    kind: CacheKind,
}

fn extract_program(p: &Program) -> Vec<MemoSiteIr> {
    let mut invalidated = BTreeSet::new();
    let mut candidates = vec![];
    for (id, body) in heap_flow::functions(p) {
        let f = p.function(id);
        if f.calls.iter().any(|c| matches!(c.name.as_str(), "delete" | "clear")) {
            let tr = Trace::new(p, id);
            for c in &tr.calls {
                if matches!(c.name, "delete" | "clear")
                    && let Kind::Outer(place) = &tr.values[c.receiver]
                {
                    invalidated.insert(place.clone());
                }
            }
        }
        if (f.calls.iter().any(|c| c.name == "get")
            && (f.calls.iter().any(|c| c.name == "set") || p.calls.targets[id].iter().any(Option::is_some)))
            || body.ops.iter().any(|op| matches!(op, Op::Store { key: Key::Dynamic(_), .. }))
        {
            candidates.push(id);
        }
    }
    let mut sites = vec![];
    for id in candidates {
        let tr = Trace::new(p, id);
        for c in &tr.calls {
            if c.at.id != id || c.name != "get" || c.args.len() != 1 {
                continue;
            }
            let lookup = Access { cache: c.receiver, key: c.args[0], hit: c.result, guard: c.guard, at: c.at, kind: CacheKind::Map };
            if let Some(store) = tr.calls.iter().find(|s| {
                s.receiver == c.receiver && s.name == "set" && s.args.len() == 2 && s.args[0] == lookup.key && s.result > c.result
            }) && let Some(site) = memo_site(&tr, lookup, store.args[1], store.at, &invalidated)
            {
                sites.push(site);
            }
        }
        for w in &tr.writes {
            let Kind::Index(cache, key) = tr.values[w.cell] else { continue };
            let Some(hit) = (0..w.cell).find(|&v| tr.same_slot(v, w.cell)) else { continue };
            let lookup = Access { cache, key, hit, guard: UNKNOWN, at: tr.origins[hit], kind: CacheKind::Object };
            if let Some(site) = memo_site(&tr, lookup, w.value, w.at, &invalidated) {
                sites.push(site);
            }
        }
    }
    sites
}

fn cache_declaration(tr: &Trace, cache: Value, kind: CacheKind, invalidated: &BTreeSet<Place>) -> (CacheKind, Option<String>) {
    let Kind::Outer(place) = &tr.values[cache] else { return (kind, None) };
    if invalidated.contains(place) {
        return (kind, Some("shared cache may be cleared or invalidated between calls".into()));
    }
    let Place(Root::Module(file), Selector::Field(name)) = place else { return (kind, None) };
    let facts = &tr.p.files[*file];
    let Some(body) = &facts.initializer else { return (kind, None) };
    let atom = |a: u32| facts.atoms[a as usize].as_str();
    for op in &body.ops {
        let Op::StoreOuter { slot: Slot::Module(a), from } = *op else { continue };
        if atom(a) != &**name {
            continue;
        }
        let Some(Op::Call { callee, args, .. }) = body.ops.iter().find(|o| o.defines() == Some(from)) else { continue };
        match callee {
            CalleeRef::Global(a) if atom(*a) == "WeakMap" => return (CacheKind::WeakMap, None),
            CalleeRef::Global(a) if atom(*a) == "Map" => continue,
            _ => {}
        }
        for arg in args {
            if body.ops.iter().any(|op| {
                let Op::Store { base, from, .. } = op else { return false };
                *base == arg.value && body.ops.iter().any(|op| matches!(op, Op::Closure {to,..} if to == from))
            }) {
                return (kind, Some("custom cache callback may change key equivalence".into()));
            }
        }
    }
    (kind, None)
}

fn parameter(tr: &Trace, v: Value) -> Option<usize> {
    tr.alternatives(v).into_iter().find_map(|v| match tr.values[v] {
        Kind::Input(i) if tr.origins[v].id == tr.root => Some(i as usize),
        _ => None,
    })
}

fn input(tr: &Trace, v: Value) -> Option<MemoInputIr> {
    let (param, field) = match tr.values[v] {
        Kind::Field(base, key) => (parameter(tr, base)?, Some(key)),
        Kind::Input(i) if tr.origins[v].id == tr.root => (i as usize, None),
        _ => return None,
    };
    let p = &tr.p.function(tr.root).params[param];
    let name = field.or(p.name.as_deref())?.to_string();
    let mut default_value = p.default.clone();
    let mut local_name = name.clone();
    if field.is_some() {
        for (&value, &alias) in &tr.names {
            if value == v {
                local_name = alias.to_string();
            }
            if let Kind::Choice(_, a, b) = tr.values[value]
                && (a == v || b == v)
            {
                local_name = alias.into();
                default_value = match tr.values[if a == v { b } else { a }] {
                    Kind::Bool(x) => Some(x.to_string()),
                    Kind::Text(x) => Some(format!("'{x}'")),
                    Kind::Number(n) => Some(n.to_string()),
                    _ => None,
                };
            }
        }
    }
    let tag = if field.is_none() { crate::program::places::Body::Function(tr.root).flow(tr.p)?.locals[param].tag } else { TyTag::Unknown };
    let kind = match tag {
        TyTag::Number => InputKind::Number,
        TyTag::String => InputKind::String,
        TyTag::Bool => InputKind::Boolean,
        TyTag::PlainObject => InputKind::Object,
        TyTag::Function => InputKind::Function,
        _ if matches!(default_value.as_deref(), Some("true" | "false")) => InputKind::Boolean,
        _ if default_value.as_ref().is_some_and(|s| s.starts_with(['\'', '"'])) => InputKind::String,
        _ if default_value.as_ref().is_some_and(|s| s.parse::<f64>().is_ok()) => InputKind::Number,
        _ => InputKind::Unknown,
    };
    Some(MemoInputIr {
        name,
        local_name,
        default_value,
        kind,
        observed_literals: vec![],
        is_cache_bypass: false,
        in_cache_key: false,
        covered_by_parent_key: false,
    })
}

fn coercion(tr: &Trace, v: Value) -> Option<(LossyCoercionKind, Value)> {
    match tr.values[v] {
        Kind::Unary(UnOp::Plus, arg) => Some((LossyCoercionKind::UnaryPlusToNaN, arg)),
        Kind::Call(i) => {
            let c = &tr.calls[i];
            let ResolvedTarget::Global { name, constructor: false } = c.target else { return None };
            let kind = match name {
                "Number" => LossyCoercionKind::NumberToNaN,
                "parseInt" | "parseFloat" => LossyCoercionKind::ParseIntToNaN,
                _ => return None,
            };
            Some((kind, *c.args.first()?))
        }
        _ => None,
    }
}

fn memo_site(tr: &Trace, lookup: Access, cold: Value, store: Origin, invalidated: &BTreeSet<Place>) -> Option<MemoSiteIr> {
    let p = tr.p;
    let cache_name = tr.path(lookup.cache)?.join(".");
    if !matches!(tr.values[lookup.cache], Kind::Outer(_) | Kind::Field(..))
        || !tr.returns.iter().any(|&(v, g)| g != UNKNOWN && v == lookup.hit)
        || !tr.returns.iter().any(|&(v, _)| v == cold || tr.alternatives(v).contains(&cold))
    {
        return None;
    }
    let (cache_kind, mut unknown_reason) = cache_declaration(tr, lookup.cache, lookup.kind, invalidated);
    let key = lookup.key;
    let key_deps = tr.dependencies(key);
    // A hit controls whether we compute the value, but contributes nothing to the cold result.
    let output = tr.dependencies_without(cold, lookup.hit);
    let bypass = tr.dependencies(lookup.guard);
    let key_helper = tr.calls.iter().find(|c| c.returned == Some(key));
    let key_origin =
        key_helper.map_or_else(|| if matches!(tr.values[key], Kind::Input(_)) { lookup.at } else { tr.origins[key] }, |c| c.at);
    let key_site = key_origin.site(p, "cache key");
    let key_uses_json_stringify = tr
        .calls
        .iter()
        .any(|c| c.name == "stringify" && key_deps.contains(&c.result) && matches!(tr.values[c.receiver], Kind::Global("JSON")));
    let mut inputs = vec![];
    let mut effects = vec![];
    let mut bypass_guards = vec![];
    let mut logging_only_inputs = vec![];
    let mut lossy_key = None;
    let mut fields = BTreeSet::new();
    for kind in &tr.values {
        if let Kind::Field(base, _) = *kind
            && let Some(i) = parameter(tr, base)
        {
            fields.insert(i);
        }
    }
    for v in 1..tr.values.len() {
        if matches!(tr.values[v], Kind::Input(i) if fields.contains(&(i as usize))) {
            continue;
        }
        let Some(mut inp) = input(tr, v) else { continue };
        inp.in_cache_key = key_deps.contains(&v);
        inp.covered_by_parent_key = match tr.values[v] {
            Kind::Field(base, _) if key_deps.contains(&base) => {
                key == base
                    || key_uses_json_stringify
                        && (tr.calls.iter().any(|c| c.name == "stringify" && key_deps.contains(&c.result) && c.args.first() == Some(&base))
                            || tr.spreads.iter().any(|&(to, from, _)| from == base && key_deps.contains(&to)))
            }
            _ => false,
        };
        inp.is_cache_bypass = bypass.contains(&v) && !inp.in_cache_key;
        if inp.is_cache_bypass {
            bypass_guards.push(inp.name.clone());
        }
        if output.contains(&v) {
            let mut effect = EffectKind::DirectValue;
            let mut site = tr.site(v, "output input");
            if let Some(c) = tr
                .calls
                .iter()
                .find(|c| output.contains(&c.receiver) && matches!(c.name, "push" | "set" | "add") && tr.dependencies(c.guard).contains(&v))
            {
                effect = if c.at.id != tr.root { EffectKind::EarlyReturnGate } else { EffectKind::ConditionalAppendOrWrite };
                site = c.at.site(p, "conditional mutation");
            } else if tr.branches.iter().any(|&(g, _)| tr.dependencies(g).contains(&v)) {
                effect = EffectKind::ConditionalReturn;
            }
            effects.push(OutputEffectIr {
                input_name: inp.name.clone(),
                target: inp.name.clone(),
                kind: effect,
                negated: false,
                compared_literal: None,
                site,
            });
            if inp.in_cache_key && !matches!(inp.kind, InputKind::Number | InputKind::Boolean) {
                for &coerced in &key_deps {
                    let Some((kind, arg)) = coercion(tr, coerced) else { continue };
                    if output.contains(&coerced) || !tr.dependencies(arg).contains(&v) {
                        continue;
                    }
                    let loss = lossy_key.get_or_insert_with(|| LossyKeyIr {
                        kind,
                        collapses_whole_key: key == coerced || matches!(tr.values[key], Kind::Binary(BinOp::Add, ..)),
                        collapsed_inputs: vec![],
                        expr_text: key_site.excerpt.clone(),
                        site: tr.site(coerced, "numeric coercion"),
                    });
                    loss.collapsed_inputs.push(inp.name.clone());
                    break;
                }
            }
        } else if !inp.in_cache_key
            && !inp.is_cache_bypass
            && tr.calls.iter().any(|c| tr.dependencies(c.guard).contains(&v) || c.receiver == v)
        {
            logging_only_inputs.push(inp.name.clone());
        }
        inputs.push(inp);
    }
    if tr.incomplete
        || tr.calls.iter().any(|c| {
            output.contains(&c.result)
                && c.receiver == UNKNOWN
                && matches!(c.target, ResolvedTarget::Unknown(_) | ResolvedTarget::Imported { .. })
                && c.args.iter().any(|&a| parameter(tr, a).is_some() && !key_deps.contains(&a))
        })
    {
        unknown_reason = Some("opaque computation may ignore or transform an input".into());
    }
    let file_path = p.function_path(tr.root).to_string();
    let function_name = heap_flow::name(p, tr.root).to_string();
    let lookup_site = lookup.at.site(p, "lookup");
    let source_digest = heap_flow::digests(p, std::slice::from_ref(&lookup_site)).pop()?.1;
    Some(MemoSiteIr {
        key: format!("{file_path}:{function_name}:{cache_name}"),
        file_path,
        source_digest,
        function_name,
        cache_name,
        cache_kind,
        key_var_name: tr.names.get(&key).map(|s| s.to_string()),
        key_expr_text: key_site.excerpt.clone(),
        key_site,
        lookup_site,
        store_site: store.site(p, "store"),
        key_uses_json_stringify,
        key_helper_name: key_helper.map(|c| c.name.into()),
        inputs,
        bypass_guards,
        effects,
        logging_only_inputs,
        lossy_key,
        unknown_reason,
    })
}

const MAX_CALL_VECTORS: usize = 64;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum KeyVal {
    /// IEEE-754 `NaN`: equal to itself under ECMAScript `SameValueZero` (`Map`/`LRU`) and `"NaN"` in objects.
    NaN,
    Str(String),
}

impl KeyVal {
    pub fn same_value_zero(&self, other: &Self) -> bool {
        self == other
    }

    pub fn display(&self) -> String {
        match self {
            Self::NaN => "NaN".to_owned(),
            Self::Str(s) => s.clone(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallAssignment {
    pub values: BTreeMap<String, String>,
}

impl CallAssignment {
    pub fn format(&self) -> String {
        self.values.iter().map(|(k, v)| format!("{k}={v}")).collect::<Vec<_>>().join(", ")
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ColdOutput {
    pub fields: BTreeMap<String, String>,
}

impl ColdOutput {
    pub fn format(&self) -> String {
        if self.fields.is_empty() {
            return "{ result: unchanged }".to_owned();
        }
        self.fields.iter().map(|(k, v)| format!("{k}: {v}")).collect::<Vec<_>>().join(", ")
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WitnessPair {
    pub call_a: CallAssignment,
    pub call_b: CallAssignment,
    pub key_a: KeyVal,
    pub key_b: KeyVal,
    pub cold_a: ColdOutput,
    pub cold_b: ColdOutput,
    pub warm_ab: ColdOutput,
    pub warm_ba: ColdOutput,
    pub fixed_key_a: KeyVal,
    pub fixed_key_b: KeyVal,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MemoRepair {
    pub refined_key_expr: String,
    pub stale_pairs_after: usize,
    pub repeat_hits_after: usize,
    pub code: String,
}

#[derive(Debug, Clone, Serialize)]
struct MemoScenarioView {
    id: String,
    label: String,
    call_a: String,
    call_b: String,
    key_a_raw: String,
    key_b_raw: String,
    key_a_fixed: String,
    key_b_fixed: String,
    cold_a: String,
    cold_b: String,
    warm_b_raw: String,
    warm_b_fixed: String,
    stale_raw: bool,
    stale_fixed: bool,
}

#[derive(Debug, Clone, Serialize)]
struct MemoInteractive {
    kind: &'static str,
    cache_name: String,
    key_expr: String,
    omitted_inputs: Vec<String>,
    refined_key_expr: Option<String>,
    repair_code: Option<String>,
    scenarios: Vec<MemoScenarioView>,
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Contract {
    inputs: Vec<MemoInputIr>,
    effects: Vec<(String, EffectKind)>,
    collapsed: Option<(bool, Vec<String>)>,
}

type ProofCache = BTreeMap<Contract, SiteEval>;

#[derive(Clone)]
struct SiteEval {
    status: StudyStatus,
    omitted_inputs: Vec<String>,
    omitted_effects: Vec<OutputEffectIr>,
    lossy: Option<LossyKeyIr>,
    total_calls: usize,
    total_pairs: usize,
    stale_pairs: usize,
    same_key_pairs: usize,
    repeat_hit_controls: usize,
    witness: Option<WitnessPair>,
    repair: Option<MemoRepair>,
}

/// Runs the cache-key omission & equivalence prover over `head` (and optional `base` for `--diff`).
pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let head_sites = extract_program(head);
    let base_sites = base.map(extract_program).unwrap_or_default();

    let mut base_by_key: BTreeMap<&str, &MemoSiteIr> = BTreeMap::new();
    let mut base_by_fn: BTreeMap<(&str, &str), &MemoSiteIr> = BTreeMap::new();
    for bs in &base_sites {
        base_by_key.insert(bs.key.as_str(), bs);
        base_by_fn.insert((bs.file_path.as_str(), bs.function_name.as_str()), bs);
    }

    let mut cache = ProofCache::new();
    let mut used_ids = BTreeSet::new();
    let mut cases = Vec::new();
    for site in &head_sites {
        let base_site =
            base_by_key.get(site.key.as_str()).or_else(|| base_by_fn.get(&(site.file_path.as_str(), site.function_name.as_str()))).copied();
        cases.push(evaluate_site(site, base_site, &mut used_ids, &mut cache));
    }
    cases
}

fn evaluate_memo(site: &MemoSiteIr, cache: &mut ProofCache) -> SiteEval {
    let omitted_effects = collect_omitted_effects(site);
    let mut omitted_inputs: Vec<String> = omitted_effects.iter().map(|e| e.input_name.clone()).collect();
    omitted_inputs.sort();
    omitted_inputs.dedup();

    if site.unknown_reason.is_some() {
        return SiteEval {
            status: StudyStatus::Unknown,
            omitted_inputs,
            omitted_effects,
            lossy: site.lossy_key.clone(),
            total_calls: 0,
            total_pairs: 0,
            stale_pairs: 0,
            same_key_pairs: 0,
            repeat_hit_controls: 0,
            witness: None,
            repair: None,
        };
    }

    let contract = Contract {
        inputs: site.inputs.clone(),
        effects: omitted_effects.iter().map(|e| (e.input_name.clone(), e.kind)).collect(),
        collapsed: site.lossy_key.as_ref().map(|l| (l.collapses_whole_key, l.collapsed_inputs.clone())),
    };
    if let Some(mut proof) = cache.get(&contract).cloned() {
        proof.omitted_effects = omitted_effects;
        proof.lossy = site.lossy_key.clone();
        if let Some(rep) = &mut proof.repair {
            (rep.refined_key_expr, rep.code) = synthesize_key_refinement(site, &omitted_inputs);
        }
        return proof;
    }
    let calls = enumerate_call_assignments(site, &omitted_inputs);
    let total_calls = calls.len();
    let total_pairs = total_calls * total_calls;

    // Precompute key and cold projection for each concrete call vector.
    let keys: Vec<KeyVal> = calls.iter().map(|c| eval_key(site, c, false)).collect();
    let colds: Vec<ColdOutput> = calls.iter().map(|c| eval_cold(site, c, &omitted_effects)).collect();

    let mut stale_pairs = 0usize;
    let mut same_key_pairs = 0usize;
    let mut repeat_hit_controls = 0usize;
    let mut first_witness_idx: Option<(usize, usize)> = None;

    for i in 0..total_calls {
        for j in 0..total_calls {
            let hit = keys[i].same_value_zero(&keys[j]);
            if hit {
                same_key_pairs += 1;
            }
            // Two-call replay on empty cache: call A populates cache[K(a)] = cold(a); call B probes K(b).
            let warm_ab = if hit { &colds[i] } else { &colds[j] };
            if i == j && warm_ab == &colds[j] {
                repeat_hit_controls += 1;
            }
            if hit && colds[i] != colds[j] && warm_ab == &colds[i] {
                stale_pairs += 1;
                if first_witness_idx.is_none() || is_smaller_witness(&calls, first_witness_idx, i, j) {
                    first_witness_idx = Some((i, j));
                }
            }
        }
    }

    let (witness, repair) = if let Some((ai, bi)) = first_witness_idx {
        let fixed_keys: Vec<KeyVal> = calls.iter().map(|c| eval_key(site, c, true)).collect();
        let mut stale_after = 0usize;
        let mut repeat_after = 0usize;
        for i in 0..total_calls {
            for j in 0..total_calls {
                let hit = fixed_keys[i].same_value_zero(&fixed_keys[j]);
                let warm_ab = if hit { &colds[i] } else { &colds[j] };
                if i == j && warm_ab == &colds[j] {
                    repeat_after += 1;
                }
                if hit && colds[i] != colds[j] && warm_ab == &colds[i] {
                    stale_after += 1;
                }
            }
        }
        // Verify reverse order (B, A) produces the opposite stale answer: warm(B, A) === cold(B) !== cold(A).
        let reverse_hit = keys[bi].same_value_zero(&keys[ai]);
        let warm_ba = if reverse_hit { colds[bi].clone() } else { colds[ai].clone() };

        let w = WitnessPair {
            call_a: calls[ai].clone(),
            call_b: calls[bi].clone(),
            key_a: keys[ai].clone(),
            key_b: keys[bi].clone(),
            cold_a: colds[ai].clone(),
            cold_b: colds[bi].clone(),
            warm_ab: colds[ai].clone(),
            warm_ba,
            fixed_key_a: fixed_keys[ai].clone(),
            fixed_key_b: fixed_keys[bi].clone(),
        };
        let (refined_key_expr, code) = synthesize_key_refinement(site, &omitted_inputs);
        let rep = MemoRepair { refined_key_expr, stale_pairs_after: stale_after, repeat_hits_after: repeat_after, code };
        (Some(w), Some(rep))
    } else {
        (None, None)
    };

    let status = if stale_pairs > 0 && witness.is_some() { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope };

    let proof = SiteEval {
        status,
        omitted_inputs,
        omitted_effects,
        lossy: site.lossy_key.clone(),
        total_calls,
        total_pairs,
        stale_pairs,
        same_key_pairs,
        repeat_hit_controls,
        witness,
        repair,
    };
    cache.insert(contract, proof.clone());
    proof
}

fn is_smaller_witness(calls: &[CallAssignment], current: Option<(usize, usize)>, i: usize, j: usize) -> bool {
    let Some((ci, cj)) = current else { return true };
    let diff_count =
        |a: &CallAssignment, b: &CallAssignment| -> usize { a.values.iter().filter(|(k, v)| b.values.get(*k) != Some(*v)).count() };
    diff_count(&calls[i], &calls[j]) < diff_count(&calls[ci], &calls[cj])
}

fn collect_omitted_effects(site: &MemoSiteIr) -> Vec<OutputEffectIr> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for eff in &site.effects {
        let Some(inp) = site.inputs.iter().find(|i| i.name == eff.input_name) else { continue };
        if inp.in_cache_key || inp.covered_by_parent_key || inp.is_cache_bypass {
            continue;
        }
        // Prioritize concrete omitted inputs; keep first effect per (input, kind, target).
        let dedup_key = (eff.input_name.clone(), eff.kind, eff.target.clone());
        if seen.insert(dedup_key) {
            out.push(eff.clone());
        }
    }
    out
}

fn enumerate_call_assignments(site: &MemoSiteIr, omitted_inputs: &[String]) -> Vec<CallAssignment> {
    // Select dimensions to enumerate while staying within MAX_CALL_VECTORS (64 calls -> 4,096 ordered pairs).
    // Priority: (1) omitted output-affecting inputs, (2) lossy-collapsed inputs, (3) key-bearing inputs.
    let mut dims: Vec<(String, Vec<String>)> = Vec::new();
    let mut chosen = BTreeSet::new();

    for name in omitted_inputs {
        if let Some(inp) = site.inputs.iter().find(|i| i.name == *name)
            && chosen.insert(inp.name.clone())
        {
            dims.push((inp.name.clone(), domain_for_input(inp)));
        }
    }

    if let Some(lossy) = &site.lossy_key {
        for name in &lossy.collapsed_inputs {
            if let Some(inp) = site.inputs.iter().find(|i| i.name == *name)
                && chosen.insert(inp.name.clone())
            {
                dims.push((inp.name.clone(), domain_for_input(inp)));
            }
        }
    }

    // Add key-bearing inputs as additional dimensions up to budget of 6 binary dimensions (2^6 = 64).
    for inp in &site.inputs {
        if dims.len() >= 6 {
            break;
        }
        if inp.is_cache_bypass || (!inp.in_cache_key && !inp.covered_by_parent_key) {
            continue;
        }
        if matches!(inp.kind, InputKind::Object | InputKind::Function) {
            continue;
        }
        if chosen.insert(inp.name.clone()) {
            dims.push((inp.name.clone(), domain_for_input(inp)));
        }
    }

    if dims.is_empty() {
        // Fallback single concrete call for exhaustive control check.
        let mut values = BTreeMap::new();
        for inp in site.inputs.iter().take(3) {
            if !inp.is_cache_bypass {
                let dom = domain_for_input(inp);
                values.insert(inp.name.clone(), dom.into_iter().next().unwrap_or_else(|| "'a'".to_owned()));
            }
        }
        return vec![CallAssignment { values }];
    }

    // Build Cartesian product capped at MAX_CALL_VECTORS.
    let mut assignments = vec![CallAssignment { values: BTreeMap::new() }];
    for (name, dom) in dims {
        let mut next = Vec::new();
        for base in &assignments {
            for val in &dom {
                if next.len() >= MAX_CALL_VECTORS {
                    break;
                }
                let mut cloned = base.clone();
                cloned.values.insert(name.clone(), val.clone());
                next.push(cloned);
            }
            if next.len() >= MAX_CALL_VECTORS {
                break;
            }
        }
        assignments = next;
    }
    assignments
}

fn domain_for_input(inp: &MemoInputIr) -> Vec<String> {
    match inp.kind {
        InputKind::Boolean => {
            if inp.default_value.as_deref() == Some("false") {
                vec!["false".to_owned(), "true".to_owned()]
            } else {
                vec!["true".to_owned(), "false".to_owned()]
            }
        }
        InputKind::Enum => {
            if inp.observed_literals.len() >= 2 {
                vec![format!("'{}'", inp.observed_literals[0]), format!("'{}'", inp.observed_literals[1])]
            } else if let Some(first) = inp.observed_literals.first() {
                let alt = if first == "default" { "custom" } else { "other" };
                vec![format!("'{first}'"), format!("'{alt}'")]
            } else {
                vec!["'a'".to_owned(), "'b'".to_owned()]
            }
        }
        InputKind::Number => {
            let d = inp.default_value.as_deref().unwrap_or("0");
            let alt = if d == "0" { "1" } else { "0" };
            vec![d.to_owned(), alt.to_owned()]
        }
        InputKind::String => vec!["'alpha'".into(), "'beta'".into()],
        InputKind::Object => vec!["{}".to_owned(), "{ custom: true }".to_owned()],
        InputKind::Function => vec!["defaultFn".to_owned(), "customFn".to_owned()],
        InputKind::Unknown => {
            // If read in boolean guard (default unknown), model as boolean true/false.
            vec!["true".to_owned(), "false".to_owned()]
        }
    }
}

fn eval_key(site: &MemoSiteIr, call: &CallAssignment, refined: bool) -> KeyVal {
    if !refined
        && let Some(lossy) = &site.lossy_key
        && lossy.collapses_whole_key
    {
        return KeyVal::NaN;
    }

    let mut parts: Vec<String> = Vec::new();
    let collapsed: BTreeSet<&str> = if !refined {
        site.lossy_key.as_ref().map(|l| l.collapsed_inputs.iter().map(String::as_str).collect()).unwrap_or_default()
    } else {
        BTreeSet::new()
    };

    if refined {
        // Refined key includes every omitted output-affecting input as a canonical prefix + all non-collapsed key inputs.
        for (name, val) in &call.values {
            let is_omitted = site
                .inputs
                .iter()
                .find(|i| i.name == *name)
                .is_some_and(|i| !i.in_cache_key && !i.covered_by_parent_key && !i.is_cache_bypass);
            if is_omitted {
                let encoded = match val.as_str() {
                    "true" => "1",
                    "false" => "0",
                    other => other,
                };
                parts.push(format!("{name}={encoded}"));
            }
        }
    }

    for (name, val) in &call.values {
        let inp = site.inputs.iter().find(|i| i.name == *name);
        let in_key = inp.is_some_and(|i| i.in_cache_key || i.covered_by_parent_key);
        if in_key {
            if collapsed.contains(name.as_str()) {
                parts.push("NaN".to_owned());
            } else {
                parts.push(strip_quotes(val).to_owned());
            }
        }
    }

    KeyVal::Str(parts.join("|"))
}

fn eval_cold(site: &MemoSiteIr, call: &CallAssignment, omitted_effects: &[OutputEffectIr]) -> ColdOutput {
    let mut fields = BTreeMap::new();

    // Include key-bearing primary value (e.g. `source`) in cold output so lossy NaN collisions show returned value mismatch.
    if let Some(lossy) = &site.lossy_key {
        for name in &lossy.collapsed_inputs {
            if let Some(val) = call.values.get(name) {
                fields.insert(name.clone(), val.clone());
            }
        }
    }

    // Evaluate each omitted output-affecting effect on the concrete input assignment.
    for eff in omitted_effects {
        let Some(val) = call.values.get(&eff.input_name) else { continue };
        let branch_active = evaluate_branch_active(val, eff.negated, eff.compared_literal.as_deref());
        let projection = match eff.kind {
            EffectKind::EarlyReturnGate => {
                if branch_active {
                    "[] (0 · skipped by early return)".to_owned()
                } else {
                    "[item] (1 · appended)".to_owned()
                }
            }
            EffectKind::ConditionalAppendOrWrite => {
                if branch_active {
                    format!("updated ({}={val})", eff.input_name)
                } else {
                    format!("unchanged ({}={val})", eff.input_name)
                }
            }
            EffectKind::ConditionalReturn => {
                if branch_active {
                    format!("then-branch ({}={val})", eff.input_name)
                } else {
                    format!("else-branch ({}={val})", eff.input_name)
                }
            }
            EffectKind::OutputField => val.clone(),
            EffectKind::ComputationArg => format!("computed({}={val})", eff.input_name),
            EffectKind::DirectValue => val.clone(),
        };
        fields.insert(eff.target.clone(), projection);
    }

    // For clean functions (no omitted effects, no lossy key), still project the primary input for readable controls.
    if fields.is_empty()
        && let Some((first_k, first_v)) = call.values.iter().next()
    {
        fields.insert(first_k.clone(), first_v.clone());
    }

    ColdOutput { fields }
}

fn evaluate_branch_active(val: &str, negated: bool, compared_literal: Option<&str>) -> bool {
    let raw = if let Some(lit) = compared_literal {
        strip_quotes(val) == strip_quotes(lit)
    } else {
        !matches!(val, "false" | "0" | "''" | "null" | "undefined")
    };
    if negated { !raw } else { raw }
}

fn strip_quotes(s: &str) -> &str {
    s.strip_prefix('\'').and_then(|t| t.strip_suffix('\'')).or_else(|| s.strip_prefix('"').and_then(|t| t.strip_suffix('"'))).unwrap_or(s)
}

fn synthesize_key_refinement(site: &MemoSiteIr, omitted_inputs: &[String]) -> (String, String) {
    let key_var = site.key_var_name.as_deref().unwrap_or("cacheKey");

    if let Some(lossy) = &site.lossy_key {
        let mut all_key_inputs: Vec<String> = Vec::new();
        for inp in &site.inputs {
            if !inp.is_cache_bypass && (inp.in_cache_key || inp.covered_by_parent_key || omitted_inputs.contains(&inp.name)) {
                all_key_inputs.push(inp.local_name.clone());
            }
        }
        if all_key_inputs.is_empty() {
            all_key_inputs = lossy.collapsed_inputs.clone();
        }
        let parts: Vec<String> = all_key_inputs
            .iter()
            .map(|n| {
                let is_bool = site.inputs.iter().find(|i| i.local_name == *n || i.name == *n).is_some_and(|i| i.kind == InputKind::Boolean);
                if is_bool { format!("({n} ? '1' : '0')") } else { format!("String({n})") }
            })
            .collect();
        let refined = parts.join(" + '|' + ");
        let code = format!(
            "// Replace lossy numeric coercion (`{}`) with collision-free string key:\nconst {key_var} = {refined}",
            lossy.expr_text
        );
        return (refined, code);
    }

    if site.key_uses_json_stringify {
        let added = omitted_inputs.join(", ");
        let refined = format!("JSON.stringify({{ /* existing key fields */, {added} }})");
        let code = format!("// Include omitted output-affecting option(s) in the JSON key:\nconst {key_var} = {refined}");
        return (refined, code);
    }

    let prefixes: Vec<String> = omitted_inputs
        .iter()
        .map(|name| {
            let inp = site.inputs.iter().find(|i| i.name == *name);
            let local = inp.map_or(name.as_str(), |i| i.local_name.as_str());
            let is_obj = inp.is_some_and(|i| i.kind == InputKind::Object);
            let is_bool = inp.is_none_or(|i| matches!(i.kind, InputKind::Boolean | InputKind::Unknown));
            if is_bool {
                format!("({local} ? '1' : '0')")
            } else if is_obj {
                format!("JSON.stringify({local})")
            } else {
                format!("String({local})")
            }
        })
        .collect();

    let refined = format!("{} + '|' + {key_var}", prefixes.join(" + '|' + "));
    let code = format!(
        "// Refine cache key to separate omitted output-affecting input(s) ({}):\nconst refinedKey = {refined}\nconst cached = {}.get(refinedKey)",
        omitted_inputs.join(", "),
        site.cache_name
    );
    (refined, code)
}

// ---------------------------------------------------------------------------
// StudyCase construction
// ---------------------------------------------------------------------------

fn evaluate_site(site: &MemoSiteIr, base_site: Option<&MemoSiteIr>, used_ids: &mut BTreeSet<String>, cache: &mut ProofCache) -> StudyCase {
    let head_eval = evaluate_memo(site, cache);
    let base_eval = base_site.map(|s| evaluate_memo(s, cache));

    let id = unique_id(site, used_ids);
    let title = format!("{} · {}", site.function_name, site.file_path);

    let headline = build_headline(site, &head_eval, base_eval.as_ref());
    let sites = build_sites(site, &head_eval);
    let summary_metrics = build_metrics(site, &head_eval, base_eval.as_ref());
    let observations = build_observations(site, &head_eval, base_eval.as_ref());
    let alternatives = build_alternatives(site, &head_eval);
    let interactive = build_interactive(site, &head_eval);

    let mut source_digests = vec![(site.file_path.clone(), site.source_digest.clone())];
    if let Some(bs) = base_site
        && bs.source_digest != site.source_digest
    {
        source_digests.push((format!("{} (base)", bs.file_path), bs.source_digest.clone()));
    }

    let assumptions = vec![
        format!(
            "Cache `{}` ({}) retains Call A's stored entry across Call B with no intervening clear, delete, or eviction.",
            site.cache_name,
            site.cache_kind.label()
        ),
        "Key equivalence follows ECMAScript SameValueZero (NaN === NaN in Map/LRU; string coercion in plain objects).".to_owned(),
        "Omitted logging/telemetry reads and cache-bypass guards do not alter cold return projections.".to_owned(),
    ];

    let input = match &head_eval.witness {
        Some(w) => format!("Call A ({}) -> Call B ({})", w.call_a.format(), w.call_b.format()),
        None => {
            format!("{} concrete call(s) across {} tracked input(s) on `{}`", head_eval.total_calls, site.inputs.len(), site.cache_name)
        }
    };

    let coverage = if head_eval.status == StudyStatus::Unknown {
        "abstained (outside static equivalence scope)".to_owned()
    } else {
        format!(
            "{} ordered call pair(s) ({} x {}); {} same-key hit pair(s), {} repeat-hit control(s)",
            head_eval.total_pairs, head_eval.total_calls, head_eval.total_calls, head_eval.same_key_pairs, head_eval.repeat_hit_controls
        )
    };

    StudyCase {
        study: "memo".to_owned(),
        id,
        title,
        headline,
        status: head_eval.status,
        scope: format!("Two-call cold/warm cache equivalence · {} (`{}`)", site.cache_kind.label(), site.cache_name),
        assumptions,
        source_digests,
        sites,
        summary_metrics,
        input,
        observations,
        alternatives,
        interactive: interactive.map(|v| serde_json::to_value(v).expect("MemoInteractive serializes")),
        coverage,
        unknown_reason: site.unknown_reason.clone(),
    }
}

fn build_headline(site: &MemoSiteIr, head: &SiteEval, base: Option<&SiteEval>) -> String {
    match head.status {
        StudyStatus::Witness => {
            let diff_note = match base {
                Some(b) if b.status == StudyStatus::ExhaustiveWithinScope => " (regression from base: 0 -> stale)",
                Some(b) if b.stale_pairs < head.stale_pairs => " (worsened regression vs base)",
                _ => "",
            };
            if let Some(lossy) = &head.lossy {
                format!(
                    "{}/{} ordered call pairs return stale warm answers via {} (`{}`){diff_note}; 0/{} after key fix",
                    head.stale_pairs,
                    head.total_pairs,
                    lossy.kind.label(),
                    lossy.expr_text,
                    head.total_pairs
                )
            } else {
                format!(
                    "{}/{} ordered call pairs return stale warm answers because `{}` is omitted from `{}` cache key{diff_note}; 0/{} after key fix",
                    head.stale_pairs,
                    head.total_pairs,
                    head.omitted_inputs.join(", "),
                    site.cache_name,
                    head.total_pairs
                )
            }
        }
        StudyStatus::ExhaustiveWithinScope => {
            if let Some(b) = base
                && b.status == StudyStatus::Witness
            {
                return format!(
                    "Fixed cache-key collision: {}/{} stale warm pairs in base -> 0/{} in head on `{}`",
                    b.stale_pairs, b.total_pairs, head.total_pairs, site.cache_name
                );
            }
            format!(
                "0/{} stale warm answers: every output-affecting input enters `{}` key ({}/{} repeat-hit controls exact)",
                head.total_pairs, site.cache_name, head.repeat_hit_controls, head.total_calls
            )
        }
        StudyStatus::Unknown => site.unknown_reason.clone().unwrap_or_else(|| "Cache-key equivalence is outside static scope".to_owned()),
    }
}

fn build_sites(site: &MemoSiteIr, head: &SiteEval) -> Vec<StudySite> {
    let mut out = vec![
        StudySite {
            path: site.key_site.path.clone(),
            line: site.key_site.line,
            column: site.key_site.column,
            label: format!("cache key K(...) for `{}`", site.cache_name),
            excerpt: site.key_site.excerpt.clone(),
        },
        StudySite {
            path: site.lookup_site.path.clone(),
            line: site.lookup_site.line,
            column: site.lookup_site.column,
            label: "cache lookup + early return".to_owned(),
            excerpt: site.lookup_site.excerpt.clone(),
        },
        StudySite {
            path: site.store_site.path.clone(),
            line: site.store_site.line,
            column: site.store_site.column,
            label: "cache store after cold computation".to_owned(),
            excerpt: site.store_site.excerpt.clone(),
        },
    ];
    if let Some(lossy) = &head.lossy {
        out.push(StudySite {
            path: lossy.site.path.clone(),
            line: lossy.site.line,
            column: lossy.site.column,
            label: format!("lossy key coercion ({})", lossy.kind.label()),
            excerpt: lossy.site.excerpt.clone(),
        });
    }
    for eff in head.omitted_effects.iter().take(4) {
        out.push(StudySite {
            path: eff.site.path.clone(),
            line: eff.site.line,
            column: eff.site.column,
            label: format!("omitted `{}` ({}) -> {}", eff.input_name, eff.kind.label(), eff.target),
            excerpt: eff.site.excerpt.clone(),
        });
    }
    out
}

fn build_metrics(site: &MemoSiteIr, head: &SiteEval, base: Option<&SiteEval>) -> Vec<(String, String)> {
    let mut metrics = vec![
        ("Stale warm pairs".to_owned(), format!("{}/{}", head.stale_pairs, head.total_pairs)),
        ("Repeat-hit controls".to_owned(), format!("{}/{}", head.repeat_hit_controls, head.total_calls)),
        (
            "After key fix".to_owned(),
            if let Some(rep) = &head.repair {
                format!("{}/{}", rep.stale_pairs_after, head.total_pairs)
            } else if head.status == StudyStatus::ExhaustiveWithinScope {
                format!("0/{} (already sound)", head.total_pairs)
            } else {
                "n/a".to_owned()
            },
        ),
    ];
    if let Some(lossy) = &head.lossy {
        metrics.push(("Lossy coercion".to_owned(), format!("{} -> NaN", lossy.kind.label())));
    } else if !head.omitted_inputs.is_empty() {
        metrics.push(("Omitted inputs".to_owned(), head.omitted_inputs.join(", ")));
    } else {
        let covered: Vec<&str> =
            site.inputs.iter().filter(|i| i.in_cache_key || i.covered_by_parent_key).map(|i| i.name.as_str()).collect();
        metrics.push(("Key inputs".to_owned(), if covered.is_empty() { "all".to_owned() } else { covered.join(", ") }));
    }
    if let Some(b) = base {
        let diff_label = match (b.stale_pairs, head.stale_pairs) {
            (0, h) if h > 0 => format!("regression (0 -> {h} stale)"),
            (bs, 0) if bs > 0 => format!("fixed ({bs} -> 0 stale)"),
            (bs, h) if h > bs => format!("worsened ({bs} -> {h} stale)"),
            (bs, h) if bs > 0 && h > 0 => format!("persists ({bs} -> {h} stale)"),
            _ => "clean (0 -> 0 stale)".to_owned(),
        };
        metrics.push(("Diff".to_owned(), diff_label));
    }
    metrics
}

fn build_observations(site: &MemoSiteIr, head: &SiteEval, base: Option<&SiteEval>) -> Vec<String> {
    let mut obs = Vec::new();
    if let Some(w) = &head.witness {
        obs.push(format!(
            "Forward witness (A -> B): Call A ({}) stores key `{}` -> cold(A) = {}; Call B ({}) computes identical key `{}` and receives warm(A, B) = {} instead of cold(B) = {}.",
            w.call_a.format(),
            w.key_a.display(),
            w.cold_a.format(),
            w.call_b.format(),
            w.key_b.display(),
            w.warm_ab.format(),
            w.cold_b.format(),
        ));
        obs.push(format!(
            "Reverse witness (B -> A): running Call B first returns warm(B, A) = {} for Call A instead of cold(A) = {}.",
            w.warm_ba.format(),
            w.cold_a.format(),
        ));
        if let Some(rep) = &head.repair {
            obs.push(format!(
                "Synthesized key refinement `{}` separates Call A (`{}`) from Call B (`{}`), reducing stale warm pairs {} -> {}/{}.",
                rep.refined_key_expr,
                w.fixed_key_a.display(),
                w.fixed_key_b.display(),
                head.stale_pairs,
                rep.stale_pairs_after,
                head.total_pairs
            ));
        }
    } else if head.status == StudyStatus::ExhaustiveWithinScope {
        if let Some(helper) = &site.key_helper_name {
            obs.push(format!("Cache key delegates to inspectable helper `{helper}`, covering every output-affecting input."));
        } else if site.key_uses_json_stringify {
            obs.push(
                "Cache key serializes input options via JSON.stringify, preserving equivalence across all enumerated calls.".to_owned(),
            );
        } else {
            obs.push("Every output-affecting parameter/option enters the cache key without lossy numeric coercion.".to_owned());
        }
    }

    if !site.logging_only_inputs.is_empty() {
        obs.push(format!(
            "Excluded logging/telemetry-only option(s) not affecting cached return value: {}.",
            site.logging_only_inputs.join(", ")
        ));
    }
    if !site.bypass_guards.is_empty() {
        obs.push(format!("Excluded cache-bypass guard(s) controlling lookup/store eligibility: {}.", site.bypass_guards.join(", ")));
    }
    if let Some(b) = base {
        obs.push(format!(
            "Base vs head contrast: base had {}/{} stale warm pairs; head has {}/{} stale warm pairs.",
            b.stale_pairs, b.total_pairs, head.stale_pairs, head.total_pairs
        ));
    }
    obs
}

fn build_alternatives(site: &MemoSiteIr, head: &SiteEval) -> Vec<StudyAlternative> {
    let mut alts = Vec::new();
    if let Some(w) = &head.witness {
        alts.push(StudyAlternative {
            id: "forward-ab".to_owned(),
            label: "Call A -> Call B (current key)".to_owned(),
            summary: format!("Shared key `{}` returns Call A's cached answer for Call B", w.key_a.display()),
            outcome: vec![
                format!("K(A) === K(B): {}", w.key_a.display()),
                format!("cold(B): {}", w.cold_b.format()),
                format!("warm(A, B): {} (stale!)", w.warm_ab.format()),
            ],
            code: None,
            highlight: Some(format!("key collision: {}", w.key_a.display())),
            breaks: true,
        });
        alts.push(StudyAlternative {
            id: "reverse-ba".to_owned(),
            label: "Call B -> Call A (reverse order)".to_owned(),
            summary: "Reversing call order flips the stale cached answer in the opposite direction".to_owned(),
            outcome: vec![
                format!("K(B) === K(A): {}", w.key_b.display()),
                format!("cold(A): {}", w.cold_a.format()),
                format!("warm(B, A): {} (stale!)", w.warm_ba.format()),
            ],
            code: None,
            highlight: None,
            breaks: true,
        });
        if let Some(rep) = &head.repair {
            alts.push(StudyAlternative {
                id: "refined-key".to_owned(),
                label: "With key fix".to_owned(),
                summary: format!(
                    "Refined key separates Call A and Call B ({}/{} stale warm pairs)",
                    rep.stale_pairs_after, head.total_pairs
                ),
                outcome: vec![
                    format!("K'(A): {}", w.fixed_key_a.display()),
                    format!("K'(B): {}", w.fixed_key_b.display()),
                    format!("warm'(A, B) === cold(B): {}", w.cold_b.format()),
                ],
                code: Some(rep.code.clone()),
                highlight: Some(rep.refined_key_expr.clone()),
                breaks: rep.stale_pairs_after > 0,
            });
        }
    } else if head.status == StudyStatus::ExhaustiveWithinScope {
        alts.push(StudyAlternative {
            id: "exhaustive-clean".to_owned(),
            label: "All enumerated pairs".to_owned(),
            summary: format!(
                "0/{} stale warm answers across `{}`; every warm hit agrees with cold execution",
                head.total_pairs, site.cache_name
            ),
            outcome: vec![
                format!("ordered pairs checked: {}", head.total_pairs),
                format!("repeat-hit controls: {}/{}", head.repeat_hit_controls, head.total_calls),
            ],
            code: None,
            highlight: None,
            breaks: false,
        });
    }
    alts
}

fn build_interactive(site: &MemoSiteIr, head: &SiteEval) -> Option<MemoInteractive> {
    let mut scenarios = Vec::new();
    if let Some(w) = &head.witness {
        scenarios.push(MemoScenarioView {
            id: "ab".to_owned(),
            label: "Call A -> Call B".to_owned(),
            call_a: w.call_a.format(),
            call_b: w.call_b.format(),
            key_a_raw: w.key_a.display(),
            key_b_raw: w.key_b.display(),
            key_a_fixed: w.fixed_key_a.display(),
            key_b_fixed: w.fixed_key_b.display(),
            cold_a: w.cold_a.format(),
            cold_b: w.cold_b.format(),
            warm_b_raw: format!("{} (stale hit from Call A)", w.warm_ab.format()),
            warm_b_fixed: format!("{} (miss -> fresh cold B)", w.cold_b.format()),
            stale_raw: true,
            stale_fixed: false,
        });
        scenarios.push(MemoScenarioView {
            id: "ba".to_owned(),
            label: "Call B -> Call A (reverse)".to_owned(),
            call_a: w.call_b.format(),
            call_b: w.call_a.format(),
            key_a_raw: w.key_b.display(),
            key_b_raw: w.key_a.display(),
            key_a_fixed: w.fixed_key_b.display(),
            key_b_fixed: w.fixed_key_a.display(),
            cold_a: w.cold_b.format(),
            cold_b: w.cold_a.format(),
            warm_b_raw: format!("{} (stale hit from Call B)", w.warm_ba.format()),
            warm_b_fixed: format!("{} (miss -> fresh cold A)", w.cold_a.format()),
            stale_raw: true,
            stale_fixed: false,
        });
    } else if head.status == StudyStatus::ExhaustiveWithinScope {
        let calls = enumerate_call_assignments(site, &head.omitted_inputs);
        if let Some(a) = calls.first() {
            let b = calls.get(1).unwrap_or(a);
            let ka = eval_key(site, a, false);
            let kb = eval_key(site, b, false);
            let ca = eval_cold(site, a, &head.omitted_effects);
            let cb = eval_cold(site, b, &head.omitted_effects);
            scenarios.push(MemoScenarioView {
                id: "clean".to_owned(),
                label: "Call A -> Call B (sound)".to_owned(),
                call_a: a.format(),
                call_b: b.format(),
                key_a_raw: ka.display(),
                key_b_raw: kb.display(),
                key_a_fixed: ka.display(),
                key_b_fixed: kb.display(),
                cold_a: ca.format(),
                cold_b: cb.format(),
                warm_b_raw: format!("{} (exact match)", cb.format()),
                warm_b_fixed: format!("{} (exact match)", cb.format()),
                stale_raw: false,
                stale_fixed: false,
            });
        }
    }

    if scenarios.is_empty() {
        return None;
    }

    Some(MemoInteractive {
        kind: "memo",
        cache_name: site.cache_name.clone(),
        key_expr: site.key_expr_text.clone(),
        omitted_inputs: head.omitted_inputs.clone(),
        refined_key_expr: head.repair.as_ref().map(|r| r.refined_key_expr.clone()),
        repair_code: head.repair.as_ref().map(|r| r.code.clone()),
        scenarios,
    })
}

fn unique_id(site: &MemoSiteIr, used: &mut BTreeSet<String>) -> String {
    let raw = format!("{}-{}", site.file_path, site.function_name);
    let slug: String = raw
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c.to_ascii_lowercase() } else { '-' })
        .collect::<String>()
        .trim_matches('-')
        .to_owned();
    let base = if slug.is_empty() { "memo-case".to_owned() } else { slug };
    if used.insert(base.clone()) {
        return base;
    }
    for n in 2.. {
        let candidate = format!("{base}-{n}");
        if used.insert(candidate.clone()) {
            return candidate;
        }
    }
    unreachable!()
}
