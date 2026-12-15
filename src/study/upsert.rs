//! Pure Rust SQL Upsert Conflict-Action Lattice & Enumeration Prover (`--study upsert`).
//!
//! For each fluent SQL upsert builder + formatter pair:
//! 1. Models conflict resolution over independent unique targets and distinct non-key update
//!    payloads under an ordered first-match contract (`M = 0` -> insert; otherwise first clause
//!    intersecting `M`, treating a targetless fallback as all keys; no match -> unhandled conflict).
//! 2. Evaluates the builder's extracted transfer function (overwrite, append, prepend) composed
//!    with the formatter's emission mode (single slot, ordered join, reversed targeted join,
//!    reversed full join) across the 3-key 8-mask table model (`158` distinct clause lists x `8`
//!    masks = `1,264` cases, with `214` no-conflict / 0-or-1-clause controls).
//! 3. Requires a behavioral row-outcome difference (`changed_actions > 0`), never flagging a
//!    list diff alone on redundant clauses, and supports bounded `O(2^k * m)` concrete chain
//!    evaluation capped at `MAX_TARGETS = 8` unique targets and `MAX_CLAUSES = 16` clauses.
//! 4. Emits `Unknown` on deliberate replacement APIs, overlapping/nullable/collated/triggered
//!    targets, uncontrolled raw SQL interpolation, or unresolved/incompatible formatters, and
//!    contrasts `base..head` revisions under `--diff`.

use super::heap_flow::{self, Kind, Origin, Trace, Value};
use crate::model::{AllocKind, CalleeRef, Const, FileKind, FunctionId, Op, Piece, Program, Term};
use crate::program::places::Body;
use crate::study::{StudyCase, StudySite, StudyStatus};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_TARGETS: usize = 8;
pub const MAX_CLAUSES: usize = 16;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ConflictActionKind {
    Ignore,
    Update,
}

impl ConflictActionKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::Ignore => "ignore",
            Self::Update => "update",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum SlotWriteMode {
    Overwrite,
    Append,
    Prepend,
}

impl SlotWriteMode {
    pub fn label(self) -> &'static str {
        match self {
            Self::Overwrite => "overwrite",
            Self::Append => "append",
            Self::Prepend => "prepend",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum FormatterJoinMode {
    SingleSlot,
    OrderedJoin,
    ReversedTargetedJoin,
    ReversedAllJoin,
    Missing,
    Opaque,
}

impl FormatterJoinMode {
    pub fn label(self) -> &'static str {
        match self {
            Self::SingleSlot => "single slot",
            Self::OrderedJoin => "ordered join",
            Self::ReversedTargetedJoin => "reversed targeted join",
            Self::ReversedAllJoin => "reversed join",
            Self::Missing => "missing formatter",
            Self::Opaque => "opaque formatter",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClauseWriteIr {
    pub action: ConflictActionKind,
    pub targeted: bool,
    pub write_mode: SlotWriteMode,
    pub site: StudySite,
    pub unmodeled_reasons: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConflictMethodIr {
    pub name: String,
    pub writes: Vec<ClauseWriteIr>,
    pub site: StudySite,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FormatterIr {
    pub path: String,
    pub digest: String,
    pub owner_name: String,
    pub method_name: String,
    pub join_mode: FormatterJoinMode,
    pub site: StudySite,
    pub unmodeled_reasons: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConcreteClauseCall {
    pub method_name: String,
    pub action: ConflictActionKind,
    pub targets: Option<Vec<String>>,
    pub payload_key: Option<String>,
    pub unmodeled_reason: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConcreteChainIr {
    pub path: String,
    pub digest: String,
    pub site: StudySite,
    pub calls: Vec<ConcreteClauseCall>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UpsertBuilderIr {
    pub path: String,
    pub builder_name: String,
    pub slot_path: Vec<String>,
    pub methods: Vec<ConflictMethodIr>,
    pub delegation_site: Option<StudySite>,
    pub formatter: Option<FormatterIr>,
    pub concrete_chains: Vec<ConcreteChainIr>,
    pub source_digests: Vec<(String, String)>,
    pub unknown_reasons: Vec<String>,
}

impl UpsertBuilderIr {
    pub fn slot_display(&self) -> String {
        self.slot_path.join(".")
    }
}

fn sql_fragments(tr: &Trace, v: Value) -> String {
    let parts = match &tr.values[v] {
        Kind::Text(t) => vec![*t],
        Kind::Parts(parts) => parts.iter().map(|&v| if let Kind::Text(t) = tr.values[v] { t } else { " ? " }).collect(),
        _ => return String::new(),
    };
    parts.join(" ").split_whitespace().collect::<Vec<_>>().join(" ").to_ascii_lowercase()
}

fn clause(tr: &Trace, v: Value, at: Origin, write_mode: SlotWriteMode) -> Option<ClauseWriteIr> {
    let deps = tr.dependencies(v);
    let mut unmodeled_reasons = vec![];
    if tr.incomplete {
        unmodeled_reasons.push("incomplete clause helper".into());
    }
    let mut found = None;
    for &value in &deps {
        if matches!(tr.values[value], Kind::Call(i) if matches!(tr.calls[i].name, "raw" | "unsafe" | "unsafeRaw")) {
            unmodeled_reasons.push("uncontrolled raw SQL interpolation".into());
        }
        let sql = sql_fragments(tr, value);
        if sql.is_empty() {
            continue;
        }
        for phrase in ["on constraint", "collate", "nulls not distinct", "before insert", "instead of", "create trigger"] {
            if sql.contains(phrase) {
                unmodeled_reasons.push(format!("unmodeled SQL semantics for {}", phrase.to_ascii_uppercase()));
            }
        }
        for (phrase, action) in [
            ("do nothing", ConflictActionKind::Ignore),
            ("or ignore", ConflictActionKind::Ignore),
            ("do ignore", ConflictActionKind::Ignore),
            ("do update", ConflictActionKind::Update),
            ("on duplicate key update", ConflictActionKind::Update),
        ] {
            if let Some((prefix, _)) = sql.split_once(phrase) {
                let targeted = prefix.contains(['?', '(']) || action == ConflictActionKind::Update;
                found = Some((action, targeted));
            }
        }
    }
    let (action, targeted) = found?;
    Some(ClauseWriteIr { action, targeted, write_mode, site: at.site(tr.p, write_mode.label()), unmodeled_reasons })
}

fn method_writes(tr: &Trace) -> BTreeMap<Vec<String>, Vec<ClauseWriteIr>> {
    let mut writes = BTreeMap::<_, Vec<_>>::new();
    let mut reset = BTreeSet::new();
    let mut record = |cell, v, at, mode| {
        if let Some(slot) = tr.path(cell)
            && slot.len() >= 2
        {
            for value in tr.alternatives(v) {
                if let Some(w) = clause(tr, value, at, mode) {
                    writes.entry(slot.clone()).or_default().push(w);
                }
            }
        }
    };
    for w in &tr.writes {
        if !matches!(tr.values[w.cell], Kind::Field(..)) {
            continue;
        }
        if matches!(tr.values[w.value], Kind::Object(AllocKind::Array)) {
            if let Some(&(_, _, at)) = tr.spreads.iter().find(|&&(to, from, _)| to == w.value && tr.dependencies(from).contains(&w.cell)) {
                for item in &tr.writes {
                    if matches!(tr.values[item.cell], Kind::Index(base, _) if base == w.value) {
                        let mode = if item.at.span.start > at.span.start { SlotWriteMode::Append } else { SlotWriteMode::Prepend };
                        record(w.cell, item.value, w.at, mode);
                    }
                }
                continue;
            }
            if !tr.dependencies(w.guard).contains(&w.cell) {
                reset.insert(w.cell);
            }
        }
        record(w.cell, w.value, w.at, SlotWriteMode::Overwrite);
    }
    for c in &tr.calls {
        let mode = match c.name {
            "push" | "unshift" if reset.contains(&c.receiver) => SlotWriteMode::Overwrite,
            "push" => SlotWriteMode::Append,
            "unshift" => SlotWriteMode::Prepend,
            _ => continue,
        };
        for &arg in &c.args {
            record(c.receiver, arg, c.at, mode);
        }
    }
    writes
}

fn replacement_api(name: &str) -> bool {
    ["set", "replace", "override", "reset", "overwrite"].iter().any(|prefix| {
        name.strip_prefix(prefix).is_some_and(|tail| tail.is_empty() || tail.starts_with('_') || tail.starts_with(char::is_uppercase))
    })
}

fn formatter(tr: &Trace, slot: &[String], delegated: bool) -> Option<FormatterIr> {
    for &(result, _) in &tr.returns {
        let deps = tr.dependencies(result);
        let Some(cell) = deps.iter().copied().find(|&v| {
            matches!(tr.values[v], Kind::Field(_, k) if Some(k) == slot.last().map(String::as_str))
                && (delegated || tr.path(v).as_deref() == Some(slot))
        }) else {
            continue;
        };
        let at = tr.origins[cell];
        let mut mode = FormatterJoinMode::SingleSlot;
        for c in &tr.calls {
            if !deps.contains(&c.result) || c.name != "join" {
                continue;
            }
            let joined = std::iter::once(c.receiver).chain(c.args.iter().copied()).find_map(|arg| {
                let d = tr.dependencies(arg);
                d.contains(&cell).then_some(d)
            });
            let Some(joined) = joined else { continue };
            mode = FormatterJoinMode::OrderedJoin;
            for r in &tr.calls {
                if r.name != "reverse" || !joined.contains(&r.result) {
                    continue;
                }
                let reversed = tr.dependencies(r.receiver);
                if !reversed.contains(&cell) {
                    continue;
                }
                mode = if tr.calls.iter().any(|q| q.name == "filter" && reversed.contains(&q.result)) {
                    FormatterJoinMode::ReversedTargetedJoin
                } else {
                    FormatterJoinMode::ReversedAllJoin
                };
            }
        }
        let site = at.site(tr.p, "formatter slot read");
        let p = tr.p;
        let digest = heap_flow::digests(p, std::slice::from_ref(&site)).pop()?.1;
        return Some(FormatterIr {
            path: site.path.clone(),
            digest,
            owner_name: p.function(at.id).class.clone().unwrap_or_default(),
            method_name: heap_flow::name(p, at.id).into(),
            join_mode: mode,
            site,
            unmodeled_reasons: vec![],
        });
    }
    None
}

fn find_formatter(p: &Program, methods: &[FunctionId], slot: &[String]) -> (Option<StudySite>, Option<FormatterIr>) {
    for &id in methods {
        let tr = Trace::new(p, id);
        if tr.returns.iter().all(|&(v, _)| matches!(tr.values[v], Kind::This | Kind::Outer(_))) {
            continue;
        }
        if let Some(fmt) = formatter(&tr, slot, false) {
            return (None, Some(fmt));
        }
        for c in &tr.calls {
            if c.at.id != id || !c.args.iter().any(|&a| tr.path(a).as_deref() == Some(&slot[..slot.len() - 1])) {
                continue;
            }
            let site = Some(c.at.site(p, "delegate to formatter"));
            let mut linked = super::order_flow::Trace::expanded(p);
            let run = linked.run(id, None, &[]);
            let target = linked.calls(run.events).find(|(_, call)| call.name == c.name).and_then(|(_, call)| call.target);
            if let Some(target) = target {
                return (site, formatter(&Trace::new(p, target), slot, true));
            }
            return (site, None);
        }
    }
    (None, None)
}

fn extract_program(p: &Program) -> Vec<UpsertBuilderIr> {
    let mut owners = BTreeMap::<_, Vec<_>>::new();
    let mut candidates = BTreeSet::new();
    let mut callers = BTreeMap::<_, Vec<_>>::new();
    for (id, body) in heap_flow::functions(p) {
        let f = p.function(id);
        let file = p.calls.functions[id].0;
        for &target in p.calls.targets[id].iter().flatten() {
            callers.entry(target).or_default().push(id);
        }
        let sql = |a: u32| {
            p.files[file].atoms[a as usize]
                .split_whitespace()
                .any(|word| ["nothing", "update", "ignore"].iter().any(|s| word.eq_ignore_ascii_case(s)))
        };
        if body.ops.iter().any(|o| match o {
            Op::Call { callee: CalleeRef::Value(_), args, .. } => {
                args.first().is_some_and(|a| body.locals[a.value as usize].tag == crate::model::TyTag::Array)
            }
            Op::Const { value: Const::String(a), .. } => sql(*a),
            Op::Concat { parts, .. } => parts.iter().any(|part| matches!(part, Piece::Text(a) if sql(*a))),
            _ => false,
        }) {
            candidates.insert(id);
        }
        if body.blocks.iter().any(|b| matches!(b.term, Term::Return(Some(_)))) {
            owners.entry((file, f.class.as_deref(), f.parent)).or_default().push(id);
        }
    }
    let mut pending: Vec<_> = candidates.iter().copied().collect();
    while let Some(id) = pending.pop() {
        if let Some(users) = callers.get(&id) {
            pending.extend(users.iter().copied().filter(|u| candidates.insert(*u)));
        }
    }
    let mut builders = vec![];
    for ((file, class, parent), ids) in owners {
        let mut slots = BTreeMap::<_, Vec<_>>::new();
        for &id in &ids {
            if !candidates.contains(&id) {
                continue;
            }
            let tr = Trace::new(p, id);
            if tr.returns.is_empty() || !tr.returns.iter().all(|&(v, _)| matches!(tr.values[v], Kind::This | Kind::Outer(_))) {
                continue;
            }
            let name = heap_flow::name(p, id);
            for (slot, writes) in method_writes(&tr) {
                slots.entry(slot).or_default().push(ConflictMethodIr {
                    name: name.into(),
                    writes,
                    site: Origin::function(p, id).site(p, "fluent conflict method"),
                });
            }
        }
        for (slot_path, methods) in slots {
            if methods.len() < 2 {
                continue;
            }
            let builder_name =
                class.or_else(|| parent.map(|i| heap_flow::name(p, p.functions_of(file).start + i))).unwrap_or(&slot_path[0]).to_string();
            let (delegation_site, formatter) = find_formatter(p, &ids, &slot_path);
            let mut unknown_reasons = vec![];
            if methods.iter().any(|m| replacement_api(&m.name)) {
                unknown_reasons.push("deliberate replacement API may intentionally overwrite a clause".into());
            }
            if delegation_site.is_some() && formatter.is_none() {
                unknown_reasons.push("could not link a unique conflict formatter".into());
            }
            let mut sites: Vec<_> = methods.iter().map(|m| m.site.clone()).collect();
            sites.extend(methods.iter().flat_map(|m| m.writes.iter().map(|w| w.site.clone())));
            sites.extend(formatter.iter().map(|f| f.site.clone()));
            builders.push(UpsertBuilderIr {
                path: p.files[file].path.to_string(),
                builder_name,
                slot_path,
                methods,
                delegation_site,
                formatter,
                concrete_chains: vec![],
                source_digests: heap_flow::digests(p, &sites),
                unknown_reasons,
            });
        }
    }
    if !builders.is_empty() {
        concrete_chains(p, &mut builders);
    }
    builders
}

fn concrete_chains(p: &Program, builders: &mut [UpsertBuilderIr]) {
    let mut owners = BTreeMap::<&str, Vec<(usize, ConflictActionKind)>>::new();
    for (i, b) in builders.iter().enumerate() {
        for m in &b.methods {
            owners.entry(&m.name).or_default().push((i, m.writes[0].action));
        }
    }
    let modules = p.files.iter().enumerate().filter_map(|(file, f)| {
        if f.kind != FileKind::Source {
            return None;
        }
        Some((Body::Module(file), f.initializer.as_ref()?))
    });
    let mut results = vec![];
    for (owner, body) in modules.chain(heap_flow::functions(p).map(|(id, b)| (Body::Function(id), b))) {
        let file = owner.file(p);
        let facts = &p.files[file];
        let mut chains = BTreeMap::<_, Vec<ConcreteClauseCall>>::new();
        for (i, op) in body.ops.iter().enumerate() {
            let Op::Call { to, callee, this: Some(receiver), args, .. } = op else { continue };
            let (name, target) = match (owner, callee) {
                (Body::Function(id), CalleeRef::Site(site)) => {
                    (&*p.function(id).calls[*site as usize].name, p.calls.targets[id][*site as usize])
                }
                (_, CalleeRef::Member { key }) => (&*facts.atoms[*key as usize], None),
                _ => continue,
            };
            let Some(candidates) = owners.get(name) else { continue };
            let matched: Vec<_> = candidates
                .iter()
                .filter(|&&(idx, _)| {
                    target.is_none_or(|id| {
                        builders[idx].path == p.function_path(id).as_str()
                            && p.function(id).class.as_ref().is_none_or(|c| *c == builders[idx].builder_name)
                    })
                })
                .collect();
            let &[&(idx, action)] = matched.as_slice() else { continue };
            let mut chain = chains.remove(&(*receiver, idx)).unwrap_or_default();
            let mut clause =
                ConcreteClauseCall { method_name: name.into(), action, targets: None, payload_key: None, unmodeled_reason: None };
            if let Some(first) = args.first() {
                let source = |local| {
                    body.ops.iter().position(|op| op.defines() == Some(local)).and_then(|i| {
                        let span = body.spans[i];
                        p.snapshot.text(&facts.path)?.get(span.start as usize..span.end as usize).map(str::to_owned)
                    })
                };
                let properties = |object| {
                    body.ops[..i].iter().filter_map(move |op| match op {
                        Op::Store { base, key, from } if *base == object => Some((key, *from)),
                        _ => None,
                    })
                };
                let mut fields = properties(first.value);
                if let Some((_, key)) = fields.next() {
                    let targets: Vec<_> = properties(key).filter_map(|(_, item)| source(item)).collect();
                    clause.targets = if targets.is_empty() { source(key).map(|x| vec![x]) } else { Some(targets) };
                    clause.payload_key = fields.next().and_then(|(_, value)| source(value));
                    if fields.next().is_some() {
                        clause.unmodeled_reason = Some("additional clause options may restrict matching".into());
                    }
                } else {
                    clause.targets = source(first.value).map(|x| vec![x]);
                }
            }
            chain.push(clause);
            chains.insert((*to, idx), chain);
        }
        for ((last, idx), calls) in chains {
            if calls.len() < 2 {
                continue;
            }
            let Some(index) = body.ops.iter().position(|op| op.defines() == Some(last)) else { continue };
            let span = body.spans[index];
            let path = facts.path.to_string();
            let Some(text) = p.snapshot.text(&facts.path) else { continue };
            let site = StudySite {
                path: path.clone(),
                line: span.line,
                column: span.column,
                label: format!("concrete fluent chain ({} conflict clauses)", calls.len()),
                excerpt: text.get(span.start as usize..span.end as usize).unwrap_or_default().chars().take(180).collect(),
            };
            let digest = heap_flow::digests(p, std::slice::from_ref(&site)).pop().unwrap().1;
            results.push((idx, ConcreteChainIr { path, digest, site, calls }));
        }
    }
    for (idx, chain) in results {
        let b = &mut builders[idx];
        if !b.source_digests.iter().any(|(path, _)| *path == chain.path) {
            b.source_digests.push((chain.path.clone(), chain.digest.clone()));
        }
        b.concrete_chains.push(chain);
    }
}

const MODEL_KEYS: usize = 3;
const MODEL_ALL_MASK: u8 = (1u8 << MODEL_KEYS) - 1; // 0b111 = 7

// ---------------------------------------------------------------------------
// Conflict-Action Lattice & Ordered First-Match Semantics
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RowAction {
    Insert,
    UnhandledConflict,
    Ignore,
    /// Distinct non-key update payload indexed by target key (`0..MAX_TARGETS`).
    Update(u8),
}

impl RowAction {
    pub fn label(self) -> &'static str {
        match self {
            Self::Insert => "insert",
            Self::UnhandledConflict => "unhandled conflict",
            Self::Ignore => "ignore",
            Self::Update(_) => "update",
        }
    }

    pub fn detailed_label(self) -> String {
        match self {
            Self::Insert => "insert".to_string(),
            Self::UnhandledConflict => "unhandled conflict".to_string(),
            Self::Ignore => "ignore".to_string(),
            Self::Update(idx) => format!("update({})", key_name(idx)),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Clause {
    pub target_mask: u8,
    pub action: RowAction,
    pub is_targetless: bool,
}

/// Evaluates an ordered list of conflict clauses on conflict bitmask `mask`.
pub fn eval_action(clauses: &[Clause], mask: u8) -> RowAction {
    if mask == 0 {
        return RowAction::Insert;
    }
    clauses.iter().find(|c| c.target_mask & mask != 0).map_or(RowAction::UnhandledConflict, |c| c.action)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuilderTransfer {
    pub targeted_ignore: Option<SlotWriteMode>,
    pub targetless_ignore: Option<SlotWriteMode>,
    pub targeted_update: Option<SlotWriteMode>,
    pub targetless_update: Option<SlotWriteMode>,
    pub join_mode: FormatterJoinMode,
    pub ignore_method_name: String,
    pub update_method_name: String,
}

impl BuilderTransfer {
    fn write_mode_for(&self, clause: Clause) -> SlotWriteMode {
        match (clause.action, clause.is_targetless) {
            (RowAction::Ignore, false) => self.targeted_ignore.or(self.targetless_ignore).unwrap_or(SlotWriteMode::Append),
            (RowAction::Ignore, true) => self.targetless_ignore.or(self.targeted_ignore).unwrap_or(SlotWriteMode::Append),
            (RowAction::Update(_), false) => self.targeted_update.or(self.targetless_update).unwrap_or(SlotWriteMode::Append),
            (RowAction::Update(_), true) => self.targetless_update.or(self.targeted_update).unwrap_or(SlotWriteMode::Append),
            _ => SlotWriteMode::Append,
        }
    }

    /// Simulates the builder's slot-write sequence followed by the formatter's join emission.
    pub fn apply(&self, wanted: &[Clause]) -> Vec<Clause> {
        let mut out: Vec<Clause> = Vec::with_capacity(wanted.len());
        for &clause in wanted {
            match self.write_mode_for(clause) {
                SlotWriteMode::Overwrite => {
                    out.clear();
                    out.push(clause);
                }
                SlotWriteMode::Append => {
                    out.push(clause);
                }
                SlotWriteMode::Prepend => {
                    out.insert(0, clause);
                }
            }
        }
        match self.join_mode {
            FormatterJoinMode::SingleSlot | FormatterJoinMode::OrderedJoin => {}
            FormatterJoinMode::ReversedTargetedJoin => {
                let end = out.iter().position(|c| c.is_targetless).unwrap_or(out.len());
                out[..end].reverse();
            }
            FormatterJoinMode::ReversedAllJoin => {
                out.reverse();
            }
            FormatterJoinMode::Missing | FormatterJoinMode::Opaque => {}
        }
        out
    }

    fn describe_builder_writes(&self) -> String {
        let modes: BTreeSet<SlotWriteMode> =
            [self.targeted_ignore, self.targetless_ignore, self.targeted_update, self.targetless_update].into_iter().flatten().collect();
        if modes.len() == 1 {
            let only = *modes.iter().next().unwrap();
            return only.label().to_string();
        }
        let labels: Vec<&str> = modes.into_iter().map(SlotWriteMode::label).collect();
        format!("mixed ({})", labels.join(" + "))
    }
}

// ---------------------------------------------------------------------------
// Witness & Proof Structures
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UpsertWitness {
    pub wanted: Vec<Clause>,
    pub actual: Vec<Clause>,
    pub conflict_mask: u8,
    pub expected_action: RowAction,
    pub actual_action: RowAction,
    pub chain_text: String,
    pub description: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConcreteChainProof {
    pub path: String,
    pub line: u32,
    pub targets_count: usize,
    pub clauses_count: usize,
    pub masks_checked: usize,
    pub changed_masks: usize,
    pub newly_unhandled_masks: usize,
    pub redundant_only: bool,
    pub first_witness: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UpsertProof {
    pub total_lists: usize,
    pub truncated_lists: usize,
    pub reordered_lists: usize,
    pub redundant_list_diffs: usize,
    pub total_cases: usize,
    pub changed_actions: usize,
    pub newly_unhandled_conflicts: usize,
    pub total_controls: usize,
    pub clean_controls: usize,
    pub reversed_targeted_baseline: usize,
    pub transfer: BuilderTransfer,
    pub shortest_witness: Option<UpsertWitness>,
    pub concrete_results: Vec<Result<ConcreteChainProof, String>>,
}

impl UpsertProof {
    pub fn has_bug(&self) -> bool {
        self.changed_actions > 0
    }
}

// ---------------------------------------------------------------------------
// 3-Key 8-Mask Universal Builder Prover
// ---------------------------------------------------------------------------

pub fn extract_transfer(builder: &UpsertBuilderIr) -> Result<BuilderTransfer, String> {
    if let Some(reason) = builder.unknown_reasons.first() {
        return Err(reason.clone());
    }
    for m in &builder.methods {
        for w in &m.writes {
            if let Some(reason) = w.unmodeled_reasons.first() {
                return Err(reason.clone());
            }
        }
    }
    if let Some(ref fmt) = builder.formatter
        && let Some(reason) = fmt.unmodeled_reasons.first()
    {
        return Err(reason.clone());
    }

    let mut targeted_ignore: Option<SlotWriteMode> = None;
    let mut targetless_ignore: Option<SlotWriteMode> = None;
    let mut targeted_update: Option<SlotWriteMode> = None;
    let mut targetless_update: Option<SlotWriteMode> = None;
    let mut ignore_method_name: Option<String> = None;
    let mut update_method_name: Option<String> = None;

    for m in &builder.methods {
        for w in &m.writes {
            match (w.action, w.targeted) {
                (ConflictActionKind::Ignore, true) => {
                    targeted_ignore = merge_write_mode(targeted_ignore, w.write_mode);
                    ignore_method_name.get_or_insert_with(|| m.name.clone());
                }
                (ConflictActionKind::Ignore, false) => {
                    targetless_ignore = merge_write_mode(targetless_ignore, w.write_mode);
                    ignore_method_name.get_or_insert_with(|| m.name.clone());
                }
                (ConflictActionKind::Update, true) => {
                    targeted_update = merge_write_mode(targeted_update, w.write_mode);
                    update_method_name.get_or_insert_with(|| m.name.clone());
                }
                (ConflictActionKind::Update, false) => {
                    targetless_update = merge_write_mode(targetless_update, w.write_mode);
                    update_method_name.get_or_insert_with(|| m.name.clone());
                }
            }
        }
    }

    let all_modes: Vec<SlotWriteMode> =
        [targeted_ignore, targetless_ignore, targeted_update, targetless_update].into_iter().flatten().collect();
    if all_modes.is_empty() {
        return Err("no chainable conflict-clause writes extracted".to_string());
    }

    let any_array_write = all_modes.iter().any(|m| matches!(m, SlotWriteMode::Append | SlotWriteMode::Prepend));
    let join_mode = match &builder.formatter {
        Some(fmt) => match fmt.join_mode {
            FormatterJoinMode::Opaque => {
                return Err(format!(
                    "formatter `{}.{}` uses an opaque consumer on `{}`",
                    fmt.owner_name,
                    fmt.method_name,
                    builder.slot_display()
                ));
            }
            FormatterJoinMode::SingleSlot if any_array_write => {
                return Err(format!(
                    "builder appends clauses into `{}` but formatter `{}.{}` interpolates it as a single slot without an explicit join",
                    builder.slot_display(),
                    fmt.owner_name,
                    fmt.method_name
                ));
            }
            mode => mode,
        },
        None => {
            if any_array_write {
                return Err(format!(
                    "formatter/dialect consumer of `{}` not found in workspace; cannot verify array join order",
                    builder.slot_display()
                ));
            }
            FormatterJoinMode::SingleSlot
        }
    };

    Ok(BuilderTransfer {
        targeted_ignore,
        targetless_ignore,
        targeted_update,
        targetless_update,
        join_mode,
        ignore_method_name: ignore_method_name.unwrap_or_default(),
        update_method_name: update_method_name.unwrap_or_default(),
    })
}

fn merge_write_mode(existing: Option<SlotWriteMode>, next: SlotWriteMode) -> Option<SlotWriteMode> {
    match (existing, next) {
        (None, m) => Some(m),
        // Overwrite dominates if a method has mixed branches; Prepend dominates Append.
        (Some(SlotWriteMode::Overwrite), _) | (_, SlotWriteMode::Overwrite) => Some(SlotWriteMode::Overwrite),
        (Some(SlotWriteMode::Prepend), _) | (_, SlotWriteMode::Prepend) => Some(SlotWriteMode::Prepend),
        (Some(SlotWriteMode::Append), SlotWriteMode::Append) => Some(SlotWriteMode::Append),
    }
}

/// Enumerates the 3-key 8-mask conflict model for `builder` and evaluates any extracted concrete chains.
pub fn prove_builder(builder: &UpsertBuilderIr) -> Result<UpsertProof, String> {
    cached_proof(builder, &mut BTreeMap::new())
}

fn cached_proof(
    builder: &UpsertBuilderIr,
    cache: &mut BTreeMap<([Option<SlotWriteMode>; 4], FormatterJoinMode), UpsertProof>,
) -> Result<UpsertProof, String> {
    let transfer = extract_transfer(builder)?;
    let key =
        ([transfer.targeted_ignore, transfer.targetless_ignore, transfer.targeted_update, transfer.targetless_update], transfer.join_mode);
    let mut proof = cache.entry(key).or_insert_with(|| prove_transfer(&transfer)).clone();
    proof.transfer = transfer.clone();
    if let Some(w) = &mut proof.shortest_witness {
        w.chain_text = format_clause_chain(&w.wanted, &transfer);
        w.description = format!(
            "{}, conflict mask {} -> expected {}, actual {}",
            w.chain_text,
            format_mask(w.conflict_mask),
            w.expected_action.label(),
            w.actual_action.label()
        );
    }
    for chain in &builder.concrete_chains {
        proof.concrete_results.push(prove_concrete_chain(chain, &transfer));
    }
    Ok(proof)
}

/// Pure-Rust universal prover over a `BuilderTransfer` on the 3-key 8-mask table model.
pub fn prove_transfer(transfer: &BuilderTransfer) -> UpsertProof {
    let has_targeted_ignore = transfer.targeted_ignore.is_some();
    let has_targeted_update = transfer.targeted_update.is_some();
    let has_targetless_ignore = transfer.targetless_ignore.is_some();

    let mut targeted_ops: Vec<fn(u8) -> RowAction> = Vec::new();
    if has_targeted_ignore {
        targeted_ops.push(|_| RowAction::Ignore);
    }
    if has_targeted_update {
        targeted_ops.push(RowAction::Update);
    }

    let mut total_lists = 0usize;
    let mut truncated_lists = 0usize;
    let mut reordered_lists = 0usize;
    let mut redundant_list_diffs = 0usize;
    let mut total_cases = 0usize;
    let mut changed_actions = 0usize;
    let mut newly_unhandled_conflicts = 0usize;
    let mut total_controls = 0usize;
    let mut clean_controls = 0usize;
    let mut reversed_targeted_baseline = 0usize;
    let mut shortest_witness: Option<UpsertWitness> = None;

    let mut visit_list = |wanted: &[Clause]| {
        let actual = transfer.apply(wanted);
        total_lists += 1;
        let list_changed = actual != wanted;
        if actual.len() < wanted.len() {
            truncated_lists += 1;
        } else if list_changed {
            reordered_lists += 1;
        }

        let mut rev_targeted = wanted.to_vec();
        let end = rev_targeted.iter().position(|c| c.is_targetless).unwrap_or(rev_targeted.len());
        rev_targeted[..end].reverse();

        let mut list_had_behavioral_diff = false;
        for mask in 0u8..(1u8 << MODEL_KEYS) {
            let expected_act = eval_action(wanted, mask);
            let actual_act = eval_action(&actual, mask);
            let rev_act = eval_action(&rev_targeted, mask);
            total_cases += 1;

            if rev_act != expected_act {
                reversed_targeted_baseline += 1;
            }
            if wanted.len() < 2 || mask == 0 {
                total_controls += 1;
                if expected_act == actual_act {
                    clean_controls += 1;
                }
            }
            if expected_act != actual_act {
                changed_actions += 1;
                list_had_behavioral_diff = true;
                if actual_act == RowAction::UnhandledConflict && expected_act != RowAction::UnhandledConflict {
                    newly_unhandled_conflicts += 1;
                }
                let is_better = match &shortest_witness {
                    None => true,
                    Some(best) => {
                        witness_rank(wanted, mask, expected_act, actual_act)
                            < witness_rank(&best.wanted, best.conflict_mask, best.expected_action, best.actual_action)
                    }
                };
                if is_better {
                    let chain_text = format_clause_chain(wanted, transfer);
                    let mask_text = format_mask(mask);
                    let desc = format!(
                        "{chain_text}, conflict mask {mask_text} -> expected {}, actual {}",
                        expected_act.label(),
                        actual_act.label()
                    );
                    shortest_witness = Some(UpsertWitness {
                        wanted: wanted.to_vec(),
                        actual: actual.clone(),
                        conflict_mask: mask,
                        expected_action: expected_act,
                        actual_action: actual_act,
                        chain_text,
                        description: desc,
                    });
                }
            }
        }
        if list_changed && !list_had_behavioral_diff {
            redundant_list_diffs += 1;
        }
    };

    if targeted_ops.is_empty() {
        // Purely targetless builder: enumerate 0, 1, and 2 chained fallback calls (all redundant on Ignore).
        let fb = Clause { target_mask: MODEL_ALL_MASK, action: RowAction::Ignore, is_targetless: true };
        visit_list(&[]);
        visit_list(&[fb]);
        visit_list(&[fb, fb]);
    } else {
        let mut buf = Vec::with_capacity(MODEL_KEYS + 1);
        enumerate_chains(&mut buf, 0, &targeted_ops, has_targetless_ignore, &mut visit_list);
    }

    UpsertProof {
        total_lists,
        truncated_lists,
        reordered_lists,
        redundant_list_diffs,
        total_cases,
        changed_actions,
        newly_unhandled_conflicts,
        total_controls,
        clean_controls,
        reversed_targeted_baseline,
        transfer: transfer.clone(),
        shortest_witness,
        concrete_results: Vec::new(),
    }
}

fn enumerate_chains(
    buf: &mut Vec<Clause>,
    used_mask: u8,
    targeted_ops: &[fn(u8) -> RowAction],
    include_targetless_fallback: bool,
    cb: &mut impl FnMut(&[Clause]),
) {
    cb(buf);
    if include_targetless_fallback {
        buf.push(Clause { target_mask: MODEL_ALL_MASK, action: RowAction::Ignore, is_targetless: true });
        cb(buf);
        buf.pop();
    }
    for i in 0..(MODEL_KEYS as u8) {
        let bit = 1u8 << i;
        if used_mask & bit != 0 {
            continue;
        }
        for op_fn in targeted_ops {
            buf.push(Clause { target_mask: bit, action: op_fn(i), is_targetless: false });
            enumerate_chains(buf, used_mask | bit, targeted_ops, include_targetless_fallback, cb);
            buf.pop();
        }
    }
}

/// Deterministic witness tie-breaking: shortest chain first, smallest conflict mask cardinality,
/// preferring a canonical `Update -> Ignore` fallback witness when tied on length and mask size.
fn witness_rank(wanted: &[Clause], mask: u8, expected: RowAction, actual: RowAction) -> (usize, u32, u8, u8, u8) {
    let has_fallback_last = u8::from(!wanted.last().is_some_and(|c| c.is_targetless));
    let update_to_ignore = u8::from(!(matches!(expected, RowAction::Update(_)) && actual == RowAction::Ignore));
    (wanted.len(), mask.count_ones(), has_fallback_last, update_to_ignore, mask)
}

// ---------------------------------------------------------------------------
// Bounded O(2^k * m) Concrete Call-Site Chain Prover (<= 8 targets, <= 16 clauses)
// ---------------------------------------------------------------------------

pub fn prove_concrete_chain(chain: &ConcreteChainIr, transfer: &BuilderTransfer) -> Result<ConcreteChainProof, String> {
    if chain.calls.len() > MAX_CLAUSES {
        return Err(format!(
            "concrete chain at {}:{} has {} clauses (exceeds {MAX_CLAUSES}-clause bound)",
            chain.path,
            chain.site.line,
            chain.calls.len()
        ));
    }

    let mut target_ids: BTreeMap<String, u8> = BTreeMap::new();
    let mut payload_ids: BTreeMap<String, u8> = BTreeMap::new();
    let mut wanted: Vec<Clause> = Vec::with_capacity(chain.calls.len());

    for call in &chain.calls {
        if let Some(ref reason) = call.unmodeled_reason {
            return Err(format!("concrete chain at {}:{}: {reason}", chain.path, chain.site.line));
        }
        let mut mask = 0u8;
        let is_targetless = match &call.targets {
            None => true,
            Some(ts) => {
                for t in ts {
                    let next_id = target_ids.len();
                    let bit_idx = *target_ids.entry(t.clone()).or_insert(next_id as u8);
                    if usize::from(bit_idx) >= MAX_TARGETS {
                        return Err(format!(
                            "concrete chain at {}:{} references more than {MAX_TARGETS} independent unique targets",
                            chain.path, chain.site.line
                        ));
                    }
                    mask |= 1u8 << bit_idx;
                }
                false
            }
        };

        let action = match call.action {
            ConflictActionKind::Ignore => RowAction::Ignore,
            ConflictActionKind::Update => {
                let pkey = call.payload_key.clone().unwrap_or_else(|| format!("update#{}", payload_ids.len()));
                let next_p = payload_ids.len() as u8;
                let pid = *payload_ids.entry(pkey).or_insert(next_p);
                RowAction::Update(pid)
            }
        };

        wanted.push(Clause { target_mask: mask, action, is_targetless });
    }

    let k = target_ids.len().max(1);
    if k > MAX_TARGETS {
        return Err(format!("concrete chain has {k} independent unique targets (exceeds {MAX_TARGETS}-target bound)"));
    }
    let all_mask: u8 = if k == 8 { u8::MAX } else { (1u8 << k) - 1 };
    for c in &mut wanted {
        if c.is_targetless {
            c.target_mask = all_mask;
        }
    }

    let actual = transfer.apply(&wanted);
    let list_diff = actual != wanted;

    let mask_count = 1usize << k;
    let mut changed_masks = 0usize;
    let mut newly_unhandled_masks = 0usize;
    let mut first_witness: Option<String> = None;

    for m in 0..mask_count {
        let mask = m as u8;
        let expected_act = eval_action(&wanted, mask);
        let actual_act = eval_action(&actual, mask);
        if expected_act != actual_act {
            changed_masks += 1;
            if actual_act == RowAction::UnhandledConflict && expected_act != RowAction::UnhandledConflict {
                newly_unhandled_masks += 1;
            }
            if first_witness.is_none() {
                first_witness = Some(format!(
                    "conflict mask 0b{mask:0width$b} -> expected {}, actual {}",
                    expected_act.label(),
                    actual_act.label(),
                    width = k
                ));
            }
        }
    }

    Ok(ConcreteChainProof {
        path: chain.path.clone(),
        line: chain.site.line,
        targets_count: target_ids.len(),
        clauses_count: wanted.len(),
        masks_checked: mask_count,
        changed_masks,
        newly_unhandled_masks,
        redundant_only: list_diff && changed_masks == 0,
        first_witness,
    })
}

// ---------------------------------------------------------------------------
// Public Study Entry Point & StudyCase Builder
// ---------------------------------------------------------------------------

type BaseBuilderEntry<'a> = (&'a UpsertBuilderIr, Result<UpsertProof, String>);

/// Runs `--study upsert` against `head` (and optional `base` for `--diff`).
pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let mut cache = BTreeMap::new();
    let head_ir = extract_program(head);
    if head_ir.is_empty() {
        return Vec::new();
    }

    let base_ir = base.map(extract_program);
    let mut base_by_full: BTreeMap<(String, String, String), BaseBuilderEntry<'_>> = BTreeMap::new();
    let mut base_by_class: BTreeMap<(String, String), BaseBuilderEntry<'_>> = BTreeMap::new();
    let mut base_by_slot: BTreeMap<(String, String), BaseBuilderEntry<'_>> = BTreeMap::new();

    if let Some(ref b_ir) = base_ir {
        for bb in b_ir {
            let res = cached_proof(bb, &mut cache);
            let slot = bb.slot_display();
            base_by_full.insert((bb.path.clone(), bb.builder_name.clone(), slot.clone()), (bb, res.clone()));
            base_by_class.entry((bb.path.clone(), bb.builder_name.clone())).or_insert((bb, res.clone()));
            base_by_slot.entry((bb.path.clone(), slot)).or_insert((bb, res));
        }
    }

    let mut used_ids = BTreeSet::new();
    let mut cases = Vec::new();
    for b in &head_ir {
        let proof_res = cached_proof(b, &mut cache);
        let slot = b.slot_display();
        let base_match = base_by_full
            .get(&(b.path.clone(), b.builder_name.clone(), slot.clone()))
            .or_else(|| base_by_class.get(&(b.path.clone(), b.builder_name.clone())))
            .or_else(|| base_by_slot.get(&(b.path.clone(), slot)));
        cases.push(build_case(b, &proof_res, base.is_some(), base_match, &mut used_ids));
    }
    cases
}

fn build_case(
    builder: &UpsertBuilderIr,
    proof_res: &Result<UpsertProof, String>,
    has_base: bool,
    base_match: Option<&BaseBuilderEntry<'_>>,
    used_ids: &mut BTreeSet<String>,
) -> StudyCase {
    let base_id = format!("upsert:{}:{}:{}", builder.path, builder.builder_name, builder.slot_display());
    let mut id = base_id.clone();
    let mut suffix = 2usize;
    while !used_ids.insert(id.clone()) {
        id = format!("{base_id}-{suffix}");
        suffix += 1;
    }

    let mut sites: Vec<StudySite> = Vec::new();
    for m in &builder.methods {
        sites.push(m.site.clone());
        for w in &m.writes {
            sites.push(w.site.clone());
        }
    }
    if let Some(ref del) = builder.delegation_site {
        sites.push(del.clone());
    }
    if let Some(ref fmt) = builder.formatter {
        sites.push(fmt.site.clone());
    }
    for ch in &builder.concrete_chains {
        sites.push(ch.site.clone());
    }

    let title = format!("SQL upsert conflict actions in `{}` (`{}`)", builder.builder_name, builder.slot_display());

    match proof_res {
        Err(reason) => build_unknown_case(id, title, builder, reason, sites),
        Ok(proof) => build_proved_case(id, title, builder, proof, has_base, base_match, sites),
    }
}

fn build_unknown_case(id: String, title: String, builder: &UpsertBuilderIr, reason: &str, sites: Vec<StudySite>) -> StudyCase {
    StudyCase {
        study: "upsert".to_string(),
        id,
        title,
        headline: format!("SQL upsert conflict-action preservation could not be proved within the modeled contract: {reason}."),
        status: StudyStatus::Unknown,
        scope: format!(
            "3-key 8-mask table model (158 clause lists × 8 conflict masks = 1,264 cases); bounded <= {MAX_TARGETS} targets, <= {MAX_CLAUSES} clauses"
        ),
        assumptions: vec![
            "Ordered first-match conflict contract: incoming rows with no conflict insert; otherwise the first matching clause wins, with targetless fallback matching all keys."
                .to_string(),
            "Requires independent unique keys, distinct non-key update payloads, shared fluent receiver, and parameterized SQL construction."
                .to_string(),
        ],
        source_digests: builder.source_digests.clone(),
        sites,
        summary_metrics: vec![
            ("Builder slot".to_string(), builder.slot_display()),
            ("Conflict methods".to_string(), builder.methods.len().to_string()),
            ("Status".to_string(), "unknown".to_string()),
        ],
        input: String::new(),
        observations: vec![format!("Stopped without a sound verdict: {reason}.")],
        alternatives: Vec::new(),
        interactive: None,
        coverage: "incomplete (deliberate replacement API, unmodeled SQL feature, or unresolved formatter)".to_string(),
        unknown_reason: Some(reason.to_string()),
    }
}

fn build_proved_case(
    id: String,
    title: String,
    builder: &UpsertBuilderIr,
    proof: &UpsertProof,
    has_base: bool,
    base_match: Option<&BaseBuilderEntry<'_>>,
    sites: Vec<StudySite>,
) -> StudyCase {
    let status = if proof.has_bug() { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope };
    let diff_note = compute_diff_note(has_base, base_match, proof);

    let headline = if proof.has_bug() {
        if proof.truncated_lists > 0 {
            format!(
                "Chained conflict clauses overwrite `{}` and lose every earlier prefix in {}/{} multi-clause lists, changing {}/{} row actions ({} newly unhandled conflicts).",
                builder.slot_display(),
                proof.truncated_lists,
                proof.total_lists,
                proof.changed_actions,
                proof.total_cases,
                proof.newly_unhandled_conflicts
            )
        } else {
            format!(
                "Reordered conflict-clause emission on `{}` changes {}/{} row actions even though all clauses remain present ({}/{} truncated lists).",
                builder.slot_display(),
                proof.changed_actions,
                proof.total_cases,
                proof.truncated_lists,
                proof.total_lists
            )
        }
    } else {
        format!(
            "All {}/{} conflict-clause lists preserve exact first-match row actions across {} conflict masks (0/{} changed actions, {}/{} controls clean).",
            proof.total_lists, proof.total_lists, proof.total_cases, proof.total_cases, proof.clean_controls, proof.total_controls
        )
    };

    let mut summary_metrics = vec![
        ("Truncated lists".to_string(), format!("{}/{}", proof.truncated_lists, proof.total_lists)),
        ("Changed actions".to_string(), format!("{}/{}", proof.changed_actions, proof.total_cases)),
        ("Newly unhandled conflicts".to_string(), proof.newly_unhandled_conflicts.to_string()),
        ("Clean controls".to_string(), format!("{}/{} clean", proof.clean_controls, proof.total_controls)),
        ("Builder transfer".to_string(), proof.transfer.describe_builder_writes()),
        ("Formatter emission".to_string(), proof.transfer.join_mode.label().to_string()),
    ];
    if proof.reordered_lists > 0 {
        summary_metrics.push(("Reordered lists".to_string(), format!("{}/{}", proof.reordered_lists, proof.total_lists)));
    }
    if let Some(ref note) = diff_note {
        summary_metrics.push(("Diff contrast".to_string(), note.clone()));
    }

    let input = match &proof.shortest_witness {
        Some(w) => w.description.clone(),
        None => format!(
            "{} distinct clause lists × 8 conflict bitmasks ({} cases) over 3 independent unique keys A, B, C",
            proof.total_lists, proof.total_cases
        ),
    };

    let mut observations = Vec::new();
    if let Some(ref w) = proof.shortest_witness {
        observations.push(format!("Shortest witness: {}.", w.description));
    }
    observations.push(format!(
        "3-key 8-mask table model: {}/{} truncated clause lists, {}/{} changed row actions ({} newly unhandled conflicts), {}/{} no-conflict and 0/1-clause controls clean.",
        proof.truncated_lists,
        proof.total_lists,
        proof.changed_actions,
        proof.total_cases,
        proof.newly_unhandled_conflicts,
        proof.clean_controls,
        proof.total_controls
    ));
    if proof.redundant_list_diffs > 0 {
        observations.push(format!(
            "{} list diff(s) produced identical row outcomes on every conflict mask (redundant clauses excluded from behavioral witness counts).",
            proof.redundant_list_diffs
        ));
    }
    if proof.reversed_targeted_baseline > 0 {
        observations.push(format!(
            "Order sensitivity check: reversing targeted clauses while keeping any targetless fallback last changes {} actions across the same model.",
            proof.reversed_targeted_baseline
        ));
    }
    for cr in &proof.concrete_results {
        match cr {
            Ok(cp) => {
                if cp.changed_masks > 0 {
                    observations.push(format!(
                        "Concrete chain at {}:{} ({} targets, {} clauses): {}/{} masks change action ({} newly unhandled){}.",
                        cp.path,
                        cp.line,
                        cp.targets_count,
                        cp.clauses_count,
                        cp.changed_masks,
                        cp.masks_checked,
                        cp.newly_unhandled_masks,
                        cp.first_witness.as_ref().map_or(String::new(), |w| format!("; first witness: {w}"))
                    ));
                } else if cp.redundant_only {
                    observations.push(format!(
                        "Concrete chain at {}:{} ({} targets, {} clauses): list differs but 0/{} masks change row outcome (redundant clauses only).",
                        cp.path, cp.line, cp.targets_count, cp.clauses_count, cp.masks_checked
                    ));
                } else {
                    observations.push(format!(
                        "Concrete chain at {}:{} ({} targets, {} clauses): 0/{} masks differ.",
                        cp.path, cp.line, cp.targets_count, cp.clauses_count, cp.masks_checked
                    ));
                }
            }
            Err(reason) => observations.push(format!("Concrete chain skipped (unknown): {reason}.")),
        }
    }
    if let Some(ref note) = diff_note {
        observations.push(format!("Diff contrast vs base: {note}."));
    }

    let assumptions = vec![
        "Table model has 3 independent unique columns (A, B, C) and a non-key payload column; an incoming row can collide with an existing row on any subset M of the 3 keys."
            .to_string(),
        "Ordered first-match contract: M = ∅ inserts; otherwise the first clause whose target intersects M wins (targetless fallback matches all keys); no match yields an unhandled conflict."
            .to_string(),
        "Behavioral witness requirement: a list difference alone is not reported unless at least one conflict bitmask changes the resulting row action."
            .to_string(),
    ];

    let coverage = format!(
        "exhaustive across {} distinct clause lists × 8 conflict bitmasks ({} cases, {} controls); concrete-chain evaluator capped at <= {MAX_TARGETS} targets and <= {MAX_CLAUSES} clauses",
        proof.total_lists, proof.total_cases, proof.total_controls
    );

    StudyCase {
        study: "upsert".to_string(),
        id,
        title,
        headline,
        status,
        scope: format!(
            "3-key 8-mask conflict model ({} lists × 8 masks = {} cases); bounded <= {MAX_TARGETS} targets, <= {MAX_CLAUSES} clauses",
            proof.total_lists, proof.total_cases
        ),
        assumptions,
        source_digests: builder.source_digests.clone(),
        sites,
        summary_metrics,
        input,
        observations,
        alternatives: Vec::new(),
        interactive: None,
        coverage,
        unknown_reason: None,
    }
}

fn compute_diff_note(has_base: bool, base_match: Option<&BaseBuilderEntry<'_>>, head_proof: &UpsertProof) -> Option<String> {
    if !has_base {
        return None;
    }
    let Some((_, base_res)) = base_match else {
        return Some(if head_proof.has_bug() {
            format!(
                "new conflict-action witness in head ({}/{} truncated lists, {}/{} changed actions, {} newly unhandled)",
                head_proof.truncated_lists,
                head_proof.total_lists,
                head_proof.changed_actions,
                head_proof.total_cases,
                head_proof.newly_unhandled_conflicts
            )
        } else {
            format!("new order-preserving upsert builder in head (0/{} changed actions)", head_proof.total_cases)
        });
    };
    let Ok(base_proof) = base_res else {
        return Some("base builder was unknown; head is now within proved scope".to_string());
    };
    let b_chg = base_proof.changed_actions;
    let h_chg = head_proof.changed_actions;
    if b_chg > 0 && h_chg == 0 {
        Some(format!(
            "resolved: truncated lists dropped from {}/{} to {}/{}; changed actions {} -> 0 (unhandled conflicts {} -> 0)",
            base_proof.truncated_lists,
            base_proof.total_lists,
            head_proof.truncated_lists,
            head_proof.total_lists,
            b_chg,
            base_proof.newly_unhandled_conflicts
        ))
    } else if b_chg == 0 && h_chg > 0 {
        Some(format!(
            "regression: truncated lists moved from {}/{} to {}/{}; changed actions 0 -> {} (unhandled conflicts 0 -> {})",
            base_proof.truncated_lists,
            base_proof.total_lists,
            head_proof.truncated_lists,
            head_proof.total_lists,
            h_chg,
            head_proof.newly_unhandled_conflicts
        ))
    } else if b_chg != h_chg || base_proof.truncated_lists != head_proof.truncated_lists {
        Some(format!(
            "changed: truncated lists {}/{} -> {}/{}; changed actions {} -> {} (unhandled conflicts {} -> {})",
            base_proof.truncated_lists,
            base_proof.total_lists,
            head_proof.truncated_lists,
            head_proof.total_lists,
            b_chg,
            h_chg,
            base_proof.newly_unhandled_conflicts,
            head_proof.newly_unhandled_conflicts
        ))
    } else {
        Some(format!(
            "unchanged: {}/{} truncated lists and {} changed actions in both base and head",
            head_proof.truncated_lists, head_proof.total_lists, h_chg
        ))
    }
}

fn format_clause_chain(clauses: &[Clause], transfer: &BuilderTransfer) -> String {
    clauses
        .iter()
        .map(|c| match (c.action, c.is_targetless) {
            (RowAction::Ignore, true) => format!("{}()", transfer.ignore_method_name),
            (RowAction::Ignore, false) => format!("{}({{ target: {} }})", transfer.ignore_method_name, mask_targets_plain(c.target_mask)),
            (RowAction::Update(_), true) => format!("{}()", transfer.update_method_name),
            (RowAction::Update(_), false) => {
                format!("{}({{ target: {} }})", transfer.update_method_name, mask_targets_plain(c.target_mask))
            }
            _ => String::new(),
        })
        .collect::<Vec<_>>()
        .join(" followed by ")
}

fn key_name(idx: u8) -> char {
    (b'A' + idx.min(25)) as char
}

fn mask_targets_plain(mask: u8) -> String {
    let names: Vec<String> = (0u8..8).filter(|&i| mask & (1u8 << i) != 0).map(|i| key_name(i).to_string()).collect();
    if names.is_empty() { "∅".to_string() } else { names.join(", ") }
}

fn format_mask(mask: u8) -> String {
    if mask == 0 {
        return "∅".to_string();
    }
    format!("{{{}}}", mask_targets_plain(mask))
}

// ---------------------------------------------------------------------------
// Pure-Rust Unit Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn drizzle_transfer(write: SlotWriteMode, join: FormatterJoinMode) -> BuilderTransfer {
        BuilderTransfer {
            targeted_ignore: Some(write),
            targetless_ignore: Some(write),
            targeted_update: Some(write),
            targetless_update: None,
            join_mode: join,
            ignore_method_name: "onConflictDoNothing".to_string(),
            update_method_name: "onConflictDoUpdate".to_string(),
        }
    }

    #[test]
    fn drizzle_overwrite_proves_exact_counts_and_shortest_witness() {
        let proof = prove_transfer(&drizzle_transfer(SlotWriteMode::Overwrite, FormatterJoinMode::SingleSlot));
        assert_eq!(proof.total_lists, 158);
        assert_eq!(proof.truncated_lists, 150);
        assert_eq!(proof.total_cases, 1264);
        assert_eq!(proof.changed_actions, 588);
        assert_eq!(proof.newly_unhandled_conflicts, 192);
        assert_eq!(proof.total_controls, 214);
        assert_eq!(proof.clean_controls, 214);
        assert_eq!(proof.reversed_targeted_baseline, 360);
        assert!(proof.has_bug());

        let w = proof.shortest_witness.expect("shortest witness");
        assert_eq!(w.wanted.len(), 2);
        assert_eq!(w.conflict_mask, 1);
        assert_eq!(w.expected_action, RowAction::Update(0));
        assert_eq!(w.actual_action, RowAction::Ignore);
        assert!(
            w.description.contains("onConflictDoUpdate({ target: A }) followed by onConflictDoNothing()"),
            "unexpected witness: {}",
            w.description
        );
        assert!(w.description.contains("conflict mask {A} -> expected update, actual ignore"), "witness: {}", w.description);
    }

    #[test]
    fn drizzle_push_and_ordered_join_proves_zero_changes_exhaustive() {
        let proof = prove_transfer(&drizzle_transfer(SlotWriteMode::Append, FormatterJoinMode::OrderedJoin));
        assert_eq!(proof.total_lists, 158);
        assert_eq!(proof.truncated_lists, 0);
        assert_eq!(proof.reordered_lists, 0);
        assert_eq!(proof.total_cases, 1264);
        assert_eq!(proof.changed_actions, 0);
        assert_eq!(proof.newly_unhandled_conflicts, 0);
        assert_eq!(proof.total_controls, 214);
        assert_eq!(proof.clean_controls, 214);
        assert_eq!(proof.reversed_targeted_baseline, 360);
        assert!(!proof.has_bug());
        assert!(proof.shortest_witness.is_none());
    }

    #[test]
    fn reversed_targeted_join_proves_exact_360_changed_actions() {
        let proof = prove_transfer(&drizzle_transfer(SlotWriteMode::Append, FormatterJoinMode::ReversedTargetedJoin));
        assert_eq!(proof.total_lists, 158);
        assert_eq!(proof.truncated_lists, 0);
        assert_eq!(proof.changed_actions, 360);
        assert_eq!(proof.newly_unhandled_conflicts, 0);
        assert_eq!(proof.total_controls, 214);
        assert_eq!(proof.clean_controls, 214);
        assert!(proof.has_bug());
    }

    #[test]
    fn reversed_full_join_proves_exact_432_changed_actions() {
        let proof = prove_transfer(&drizzle_transfer(SlotWriteMode::Append, FormatterJoinMode::ReversedAllJoin));
        assert_eq!(proof.total_lists, 158);
        assert_eq!(proof.truncated_lists, 0);
        assert_eq!(proof.changed_actions, 432);
        assert_eq!(proof.newly_unhandled_conflicts, 0);
        assert_eq!(proof.total_controls, 214);
        assert_eq!(proof.clean_controls, 214);
        assert!(proof.has_bug());
    }

    #[test]
    fn redundant_only_targetless_ignore_builder_is_clean() {
        let transfer = BuilderTransfer {
            targeted_ignore: None,
            targetless_ignore: Some(SlotWriteMode::Overwrite),
            targeted_update: None,
            targetless_update: None,
            join_mode: FormatterJoinMode::SingleSlot,
            ignore_method_name: "ignoreAll".to_string(),
            update_method_name: "update".to_string(),
        };
        let proof = prove_transfer(&transfer);
        assert_eq!(proof.changed_actions, 0);
        assert!(proof.redundant_list_diffs > 0);
        assert!(!proof.has_bug());
    }

    #[test]
    fn concrete_chain_prover_respects_bounds_and_redundancy() {
        let overwrite = drizzle_transfer(SlotWriteMode::Overwrite, FormatterJoinMode::SingleSlot);
        let mk_site =
            || StudySite { path: "src/app.ts".to_string(), line: 10, column: 2, label: "chain".to_string(), excerpt: "chain".to_string() };

        // Redundant chain: targeted ignore followed by targetless ignore -> 0 behavioral differences!
        let redundant = ConcreteChainIr {
            path: "src/app.ts".to_string(),
            digest: "fnv1a:0".to_string(),
            site: mk_site(),
            calls: vec![
                ConcreteClauseCall {
                    method_name: "onConflictDoNothing".to_string(),
                    action: ConflictActionKind::Ignore,
                    targets: Some(vec!["t.a".to_string()]),
                    payload_key: None,
                    unmodeled_reason: None,
                },
                ConcreteClauseCall {
                    method_name: "onConflictDoNothing".to_string(),
                    action: ConflictActionKind::Ignore,
                    targets: None,
                    payload_key: None,
                    unmodeled_reason: None,
                },
            ],
        };
        let res = prove_concrete_chain(&redundant, &overwrite).unwrap();
        assert_eq!(res.changed_masks, 0);
        assert!(res.redundant_only);

        // 8-target concrete chain succeeds within O(2^8 * m) bound.
        let eight_calls: Vec<ConcreteClauseCall> = (0..8)
            .map(|i| ConcreteClauseCall {
                method_name: "onConflictDoUpdate".to_string(),
                action: ConflictActionKind::Update,
                targets: Some(vec![format!("t.k{i}")]),
                payload_key: Some(format!("{{ v: {i} }}")),
                unmodeled_reason: None,
            })
            .collect();
        let at_cap =
            ConcreteChainIr { path: "src/app.ts".to_string(), digest: "fnv1a:0".to_string(), site: mk_site(), calls: eight_calls.clone() };
        let cap_res = prove_concrete_chain(&at_cap, &overwrite).unwrap();
        assert_eq!(cap_res.targets_count, 8);
        assert_eq!(cap_res.masks_checked, 256);
        assert!(cap_res.changed_masks > 0);

        // 9 targets -> Err (exceeds bound).
        let mut nine_calls = eight_calls;
        nine_calls.push(ConcreteClauseCall {
            method_name: "onConflictDoUpdate".to_string(),
            action: ConflictActionKind::Update,
            targets: Some(vec!["t.k8".to_string()]),
            payload_key: Some("{ v: 8 }".to_string()),
            unmodeled_reason: None,
        });
        let over_targets =
            ConcreteChainIr { path: "src/app.ts".to_string(), digest: "fnv1a:0".to_string(), site: mk_site(), calls: nine_calls };
        assert!(prove_concrete_chain(&over_targets, &overwrite).is_err());

        // 17 clauses -> Err (exceeds bound).
        let seventeen_calls: Vec<ConcreteClauseCall> = (0..17)
            .map(|i| ConcreteClauseCall {
                method_name: "onConflictDoNothing".to_string(),
                action: ConflictActionKind::Ignore,
                targets: Some(vec![format!("t.k{}", i % 4)]),
                payload_key: None,
                unmodeled_reason: None,
            })
            .collect();
        let over_clauses =
            ConcreteChainIr { path: "src/app.ts".to_string(), digest: "fnv1a:0".to_string(), site: mk_site(), calls: seventeen_calls };
        assert!(prove_concrete_chain(&over_clauses, &overwrite).is_err());
    }
}
