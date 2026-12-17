//! Evaluate reachable observations. Callers subscribe to the answer for their own projected
//! input, so a change can wake a recursive caller without merging it with an unrelated call.

use super::demand::{self, Needs};
use super::dependencies::Dependencies;
use super::places::{Body, Edge, Heap, Phase, Place, Root, Selector, Site, Value, Version};
use super::summaries;
use crate::finding::Span;
use crate::flow::platform::Returns;
use crate::flow::{interp, query};
use crate::model::{
    Accessor, AllocKind, BinOp, BlockId, CalleeRef, Const, Effects, FunctionId, Invoked, Key, Local, MutationKind, Op, Program, Summary,
    Term, Test, TyTag, UnOp,
};
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::hash::{Hash, Hasher};
use std::rc::{Rc, Weak};
use std::sync::Arc;

#[derive(Clone, Debug, Eq)]
pub struct Context {
    pub body: Body,
    pub entry: Option<Site>,
    pub enclosing: Option<Site>,
    pub phase: Phase,
    pub args: BTreeMap<Local, Value>,
    pub heap: Heap,
    hash: u64,
}

impl PartialEq for Context {
    fn eq(&self, other: &Self) -> bool {
        if std::ptr::eq(self, other) {
            return true;
        }
        self.hash == other.hash
            && self.body == other.body
            && self.entry == other.entry
            && self.enclosing == other.enclosing
            && self.phase == other.phase
            && self.args == other.args
            && self.heap == other.heap
    }
}

impl Hash for Context {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.hash);
    }
}

impl Ord for Context {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        if std::ptr::eq(self, other) {
            return std::cmp::Ordering::Equal;
        }
        let self_non_root = !self.is_root();
        let other_non_root = !other.is_root();
        (self.body, self_non_root, self.hash, self.entry, self.enclosing, self.phase, &self.args, &self.heap).cmp(&(
            other.body,
            other_non_root,
            other.hash,
            other.entry,
            other.enclosing,
            other.phase,
            &other.args,
            &other.heap,
        ))
    }
}

impl PartialOrd for Context {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Context {
    pub(super) fn new(
        body: Body,
        entry: Option<Site>,
        enclosing: Option<Site>,
        phase: Phase,
        args: BTreeMap<Local, Value>,
        heap: Heap,
    ) -> Self {
        let mut h = xxhash_rust::xxh3::Xxh3::new();
        body.hash(&mut h);
        entry.hash(&mut h);
        enclosing.hash(&mut h);
        phase.hash(&mut h);
        args.hash(&mut h);
        heap.hash(&mut h);
        let hash = h.finish();
        Self { body, entry, enclosing, phase, args, heap, hash }
    }

    fn is_root(&self) -> bool {
        self.entry.is_none() && self.enclosing.is_none() && self.phase == Phase::Now && self.args.is_empty() && self.heap.is_empty()
    }

    fn root(body: Body) -> Self {
        Self::new(body, None, None, Phase::Now, BTreeMap::new(), Heap::default())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Access {
    pub place: Option<Place>,
    pub receiver: Value,
    pub version: Version,
    pub write: bool,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Case {
    /// Code consulted through values, even if the operation never invoked them.
    pub(super) inspected: BTreeSet<Body>,
    pub result: Option<Value>,
    pub heap: Heap,
    pub thrown: Option<Heap>,
    pub events: BTreeSet<Site>,
    pub accesses: BTreeMap<Site, Arc<Access>>,
    pub calls: BTreeSet<(Site, Arc<Context>)>,
    pub reasons: BTreeMap<Site, Vec<Site>>,
    pub returned_by: Vec<Site>,
}

impl Case {
    fn inspect<'p>(&mut self, program: &'p Program, body: Body) -> Option<&'p crate::model::FlowBody> {
        self.inspected.insert(body);
        body.flow(program)
    }

    fn same_output(&self, previous: &Self) -> bool {
        self.result == previous.result
            && self.returned_by == previous.returned_by
            && self.heap == previous.heap
            && self.thrown == previous.thrown
    }

    /// The caller can only lose certainty once it observes a second recursive outcome.
    fn widen(&mut self, previous: &Self) {
        if let Some(thrown) = &previous.thrown {
            let mut merged = thrown.clone();
            if let Some(current) = &self.thrown {
                join_heap(&mut merged, current);
            }
            self.thrown = Some(merged);
        }
        let Some(old) = &previous.result else { return };
        match &self.result {
            None => {
                self.result = Some(old.clone());
                self.heap = previous.heap.clone();
                self.returned_by = previous.returned_by.clone();
            }
            Some(result) => {
                if old != result {
                    self.result = Some(Value::Unknown);
                    self.returned_by.clear();
                } else if (previous.returned_by.len(), &previous.returned_by) < (self.returned_by.len(), &self.returned_by) {
                    self.returned_by = previous.returned_by.clone();
                }
                let mut heap = previous.heap.clone();
                join_heap(&mut heap, &self.heap);
                self.heap = heap;
            }
        }
    }

    fn throwing(&mut self, heap: &Heap) {
        match &mut self.thrown {
            Some(thrown) => {
                join_heap(thrown, heap);
            }
            None => self.thrown = Some(heap.clone()),
        }
    }
}

#[derive(Default)]
pub struct Semantics {
    pub(super) needs: Needs,
    pub dependencies: Dependencies,
    pub cases: BTreeMap<Arc<Context>, Arc<Case>>,
    /// Includes implicit throws discovered when the receiver is supplied by the caller.
    pub may_throw: BTreeSet<Site>,
    pub unresolved_exits: BTreeSet<Site>,
}

impl Semantics {
    /// A root is the least context for its body. The solver has already removed
    /// contexts that stopped being reachable after a call target changed.
    pub fn reached(&self, body: Body) -> bool {
        self.cases.range(Context::root(body)..).next().is_some_and(|(key, _)| key.body == body)
    }
}

pub struct Solution {
    pub semantics: Arc<Semantics>,
    pub summaries: Vec<Summary>,
}

pub struct Observation<'a> {
    pub at: Site,
    pub context: &'a Context,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Answer {
    Established,
    Violated,
    Open,
}

/// Can the receiver at this exact use be read?
pub fn check(model: &Semantics, query: Observation) -> Answer {
    let Some(access) = model.cases.get(query.context).and_then(|case| case.accesses.get(&query.at)) else { return Answer::Open };
    match &access.receiver {
        Value::Unknown => Answer::Open,
        value if value.nullish() => Answer::Violated,
        _ => Answer::Established,
    }
}

struct Solver<'p> {
    program: &'p Program,
    summaries: &'p [Summary],
    needs: &'p Needs,
    cases: HashMap<Arc<Context>, Arc<Case>>,
    case_keys: Vec<Arc<Context>>,
    work: VecDeque<Arc<Context>>,
    queued: HashSet<Arc<Context>>,
    readers: Readers,
    functions: &'p BTreeMap<Place, FunctionId>,
    /// Number of distinct specialized contexts created per body, bounded so fan-in hubs
    /// fall back soundly to `Context::root(body)` instead of exploding combinatorially.
    per_body: HashMap<Body, usize>,
    /// Precomputed pure non-allocating leaf flag per function ID.
    stateless_leaf: Vec<bool>,
}

struct EvalResult {
    context: Arc<Context>,
    case: Case,
    inlined: Vec<(Body, Arc<Context>, Case, bool)>,
    subs: Vec<(Arc<Context>, Arc<Context>)>,
    discovered: Vec<(Body, Arc<Context>, bool)>,
    callbacks: Vec<Arc<Context>>,
}

struct WaveEval<'s, 'p> {
    program: &'p Program,
    summaries: &'p [Summary],
    needs: &'p Needs,
    functions: &'p BTreeMap<Place, FunctionId>,
    stateless_leaf: &'s [bool],
    cases: &'s HashMap<Arc<Context>, Arc<Case>>,
    per_body: &'s HashMap<Body, usize>,
    queued: &'s HashSet<Arc<Context>>,
    interpreters: HashMap<FunctionId, Option<Rc<interp::Cx<'p>>>>,
    accesses: HashMap<Body, Vec<Option<Arc<Access>>>>,
    local_cases: HashMap<Arc<Context>, Arc<Case>>,
    local_order: Vec<(Body, Arc<Context>, bool)>,
    active: HashSet<Arc<Context>>,
    subs: Vec<(Arc<Context>, Arc<Context>)>,
    discovered: Vec<(Body, Arc<Context>, bool)>,
    callbacks: Vec<Arc<Context>>,
}

const MAX_CONTEXTS_PER_BODY: usize = 32;
const PARALLEL_WAVE_MIN: usize = 16;
const MAX_INLINE_DFS_DEPTH: usize = 8;

impl<'p> Solver<'p> {
    fn from_cases(
        program: &'p Program,
        summaries: &'p [Summary],
        needs: &'p Needs,
        existing: BTreeMap<Arc<Context>, Arc<Case>>,
        items: Vec<Arc<Context>>,
        functions: &'p BTreeMap<Place, FunctionId>,
    ) -> Self {
        let mut cases = HashMap::with_capacity(existing.len() + items.len());
        let mut case_keys = Vec::with_capacity(existing.len() + items.len());
        let mut per_body: HashMap<Body, usize> = HashMap::new();
        for (ctx, case) in existing {
            *per_body.entry(ctx.body).or_default() += 1;
            case_keys.push(ctx.clone());
            cases.insert(ctx, case);
        }
        for ctx in &items {
            *per_body.entry(ctx.body).or_default() += 1;
        }
        let queued: HashSet<_> = items.iter().cloned().collect();
        let fn_count = program.calls.functions.len();
        let stateless_leaf: Vec<bool> = (0..fn_count)
            .into_par_iter()
            .map(|id| {
                let body = Body::Function(id);
                needs.captured.get(&body).is_none_or(|c| c.is_empty())
                    && summaries[id].effects.is_pure()
                    && body.flow(program).is_some_and(|flow| {
                        !flow.ops.iter().any(|op| {
                            matches!(
                                op,
                                Op::Alloc { .. }
                                    | Op::Closure { .. }
                                    | Op::LoadOuter { .. }
                                    | Op::StoreOuter { .. }
                                    | Op::Call { new: true, .. }
                            )
                        })
                    })
            })
            .collect();
        Self {
            program,
            summaries,
            needs,
            cases,
            case_keys,
            work: items.into_iter().collect(),
            queued,
            readers: Readers::default(),
            functions,
            per_body,
            stateless_leaf,
        }
    }

    fn into_cases(mut self) -> BTreeMap<Arc<Context>, Arc<Case>> {
        let mut out = BTreeMap::new();
        for key in self.case_keys {
            if let Some((k, v)) = self.cases.remove_entry(&key) {
                out.insert(k, v);
            }
        }
        out
    }
}

impl<'s, 'p> WaveEval<'s, 'p> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        program: &'p Program,
        summaries: &'p [Summary],
        needs: &'p Needs,
        functions: &'p BTreeMap<Place, FunctionId>,
        stateless_leaf: &'s [bool],
        cases: &'s HashMap<Arc<Context>, Arc<Case>>,
        per_body: &'s HashMap<Body, usize>,
        queued: &'s HashSet<Arc<Context>>,
    ) -> Self {
        Self {
            program,
            summaries,
            needs,
            functions,
            stateless_leaf,
            cases,
            per_body,
            queued,
            interpreters: HashMap::new(),
            accesses: HashMap::new(),
            local_cases: HashMap::new(),
            local_order: Vec::new(),
            active: HashSet::with_capacity(MAX_INLINE_DFS_DEPTH + 2),
            subs: Vec::new(),
            discovered: Vec::new(),
            callbacks: Vec::new(),
        }
    }

    fn interpreter(&mut self, id: FunctionId) -> Option<Rc<interp::Cx<'p>>> {
        if let Some(cached) = self.interpreters.get(&id) {
            return cached.clone();
        }
        let built = interp::Cx::new(self.program, self.summaries, id).map(Rc::new);
        self.interpreters.insert(id, built.clone());
        built
    }

    fn lookup_case(&self, ctx: &Context) -> Option<&Arc<Case>> {
        self.cases.get(ctx).or_else(|| self.local_cases.get(ctx))
    }

    fn eval_one(&mut self, context: Arc<Context>) -> EvalResult {
        self.subs.clear();
        self.discovered.clear();
        self.callbacks.clear();
        self.local_cases.clear();
        self.local_order.clear();
        self.active.clear();
        self.active.insert(context.clone());
        let cx = match context.body {
            Body::Function(id) => self.interpreter(id),
            Body::Module(_) => None,
        };
        let case = self.evaluate(&context, cx.as_deref());
        self.active.remove(&context);
        let local_order = std::mem::take(&mut self.local_order);
        let mut inlined = Vec::with_capacity(local_order.len());
        for (body, ctx, leaf) in local_order {
            if let Some(arc) = self.local_cases.remove(&ctx) {
                let owned = Arc::try_unwrap(arc).unwrap_or_else(|a| (*a).clone());
                inlined.push((body, ctx, owned, leaf));
            }
        }
        EvalResult {
            context,
            case,
            inlined,
            subs: std::mem::take(&mut self.subs),
            discovered: std::mem::take(&mut self.discovered),
            callbacks: std::mem::take(&mut self.callbacks),
        }
    }
}

/// Keep readers ordered by their full inputs for deterministic wakeups, while
/// following dense indices when checking cycles in the growing dependency graph.
#[derive(Default)]
struct Readers {
    ids: HashMap<Arc<Context>, usize>,
    callers: Vec<BTreeMap<Arc<Context>, usize>>,
    visit_mark: Vec<u32>,
    visit_gen: u32,
}

impl Readers {
    fn id(&mut self, context: &Arc<Context>) -> usize {
        *self.ids.entry(context.clone()).or_insert_with(|| {
            self.callers.push(BTreeMap::new());
            self.visit_mark.push(0);
            self.callers.len() - 1
        })
    }

    fn subscribe(&mut self, callee: &Arc<Context>, caller: &Arc<Context>) {
        let callee = self.id(callee);
        let caller_id = self.id(caller);
        self.callers[callee].insert(caller.clone(), caller_id);
    }

    fn of(&self, callee: &Arc<Context>) -> impl Iterator<Item = &Arc<Context>> {
        self.ids.get(callee).into_iter().flat_map(|&id| self.callers[id].keys())
    }

    /// Closure, getter and module edges can close a component during solving.
    fn recursive(&mut self, context: &Arc<Context>) -> bool {
        let Some(&start) = self.ids.get(context) else { return false };
        self.visit_gen = self.visit_gen.wrapping_add(1);
        if self.visit_gen == 0 {
            self.visit_mark.fill(0);
            self.visit_gen = 1;
        }
        let stamp = self.visit_gen;
        let mut work: Vec<_> = self.callers[start].values().copied().collect();
        while let Some(caller) = work.pop() {
            if caller == start {
                return true;
            }
            if self.visit_mark[caller] != stamp {
                self.visit_mark[caller] = stamp;
                work.extend(self.callers[caller].values().copied());
            }
        }
        false
    }
}

pub fn solve(program: &Program, previous: Option<&Program>) -> Solution {
    let mut changes = previous.and_then(|old| Dependencies::changes(program, old));
    if let (Some(old), Some(ch)) = (previous, &changes)
        && ch.map.identity
        && ch.dirty.is_empty()
    {
        return Solution { semantics: old.calls.semantics.clone(), summaries: old.summaries.clone() };
    }
    let dependencies = Dependencies::new(program);
    let needs = demand::backward(program);
    #[cfg(feature = "profiling")]
    let dirty_before_inv = changes.as_ref().map_or(program.files.len(), |ch| ch.dirty.len());
    if let (Some(old), Some(ch)) = (previous, &mut changes) {
        dependencies.invalidate(program, old, &needs, ch);
    }
    let mut dirty = changes.as_ref().map_or_else(|| (0..program.files.len()).collect(), |ch| ch.dirty.clone());
    #[cfg(feature = "profiling")]
    if previous.is_some() {
        let barrels = program.files.iter().filter(|f| super::dependencies::is_pure_barrel(f)).count();
        eprintln!(
            "{{\"stage\":\"sem-dirty\",\"before_inv\":{dirty_before_inv},\"after_inv\":{},\"barrels\":{barrels},\"total\":{}}}",
            dirty.len(),
            program.files.len()
        );
    }
    let old_to_new_file = changes.as_ref().filter(|ch| !ch.map.identity).map(|ch| ch.map.old_to_new_file.as_slice());
    let new_to_old_fn = changes.as_ref().map(|ch| ch.map.new_to_old_fn.as_slice());
    let summaries = summaries::update(program, previous, &mut dirty, old_to_new_file, new_to_old_fn);
    let mut model = Semantics { dependencies, needs, ..Semantics::default() };
    if let (Some(old), Some(ch)) = (previous, &changes)
        && dirty.len() < program.files.len()
    {
        if ch.map.identity {
            // The entire projected context is the key. A changed input therefore misses,
            // and the reachability pass below withdraws the obsolete context.
            model.cases = old.calls.semantics.cases.clone();
            model.cases.retain(|context, _| !dirty.contains(&context.body.file(program)));
        } else {
            let entries: Vec<(&Arc<Context>, &Arc<Case>)> = old.calls.semantics.cases.iter().collect();
            let mapped: Vec<_> = entries
                .par_chunks(256)
                .flat_map_iter(|chunk| {
                    let mut ctx_cache: BTreeMap<usize, Arc<Context>> = BTreeMap::new();
                    let mut local_out = Vec::with_capacity(chunk.len());
                    for &(old_ctx, old_case) in chunk {
                        let Some(new_body) = ch.map.body(old_ctx.body) else { continue };
                        let file = new_body.file(program);
                        if dirty.contains(&file) {
                            continue;
                        }
                        let ptr = Arc::as_ptr(old_ctx) as usize;
                        let mapped_ctx = if let Some(cached) = ctx_cache.get(&ptr) {
                            Some(cached.clone())
                        } else {
                            ch.map.context(old_ctx).map(|c| {
                                let arc = Arc::new(c);
                                ctx_cache.insert(ptr, arc.clone());
                                arc
                            })
                        };
                        if let (Some(new_ctx), Some(new_case)) = (mapped_ctx, ch.map.case(old_case, &mut ctx_cache)) {
                            local_out.push(Ok((new_ctx, Arc::new(new_case))));
                        } else {
                            local_out.push(Err(file));
                        }
                    }
                    local_out
                })
                .collect();
            let mut extra_dirty = BTreeSet::new();
            for item in mapped {
                match item {
                    Ok((new_ctx, new_case)) => {
                        model.cases.insert(new_ctx, new_case);
                    }
                    Err(file) => {
                        extra_dirty.insert(file);
                    }
                }
            }
            if !extra_dirty.is_empty() {
                model.cases.retain(|context, _| !extra_dirty.contains(&context.body.file(program)));
            }
        }
    }
    let mut roots = BTreeSet::new();
    let mut functions = BTreeMap::new();
    for file in 0..program.files.len() {
        let body = Body::Module(file);
        if body.flow(program).is_some_and(|b| !b.opaque) {
            roots.insert(Arc::new(Context::root(body)));
        }
        for id in program.functions_of(file) {
            let f = program.function(id);
            if f.top_level {
                for name in f.exported_as.iter().chain(&f.name) {
                    functions.insert(Place(Root::Module(file), Selector::Field(name.as_str().into())), id);
                }
            }
            if f.parent.is_none()
                && !f.inline
                && (!program.frontier.closed[id] || program.demand.callers[id].is_empty())
                && Body::Function(id).flow(program).is_some_and(|b| !b.opaque)
            {
                roots.insert(Arc::new(Context::root(Body::Function(id))));
            }
        }
    }
    let queued: Vec<Arc<Context>> = roots.iter().filter(|c| !model.cases.contains_key(*c)).cloned().collect();
    if !queued.is_empty() {
        let (mod_roots, fn_roots): (Vec<_>, Vec<_>) = queued.into_iter().partition(|c| matches!(c.body, Body::Module(_)));
        let mut solver = Solver::from_cases(program, &summaries, &model.needs, std::mem::take(&mut model.cases), mod_roots, &functions);
        solver.run_worklist();
        for ctx in fn_roots {
            if !solver.cases.contains_key(&ctx) && solver.queued.insert(ctx.clone()) {
                *solver.per_body.entry(ctx.body).or_default() += 1;
                solver.work.push_back(ctx);
            }
        }
        solver.run_worklist();
        model.cases = solver.into_cases();
    }
    // A refinement can remove the only call to a context. It can no longer witness a fault.
    let mut reachable = HashSet::with_capacity(model.cases.len());
    let mut stack: Vec<Arc<Context>> = roots.into_iter().collect();
    while let Some(context) = stack.pop() {
        if reachable.insert(context.clone())
            && let Some(case) = model.cases.get(&context)
        {
            stack.extend(case.calls.iter().map(|(_, c)| c.clone()));
        }
    }
    model.cases.retain(|c, _| reachable.contains(c));
    drop(reachable);
    for (context, case) in &model.cases {
        model.dependencies.observe(program, context, case);
        for (site, child) in &case.calls {
            if model.cases.get(child).is_none_or(|case| case.result.is_none() && case.thrown.is_none()) {
                model.unresolved_exits.insert(*site);
            }
        }
        for &event in &case.events {
            if event.continuation == Edge::Throw {
                model.may_throw.insert(Site::new(event.body, event.op));
            }
        }
    }
    Solution { semantics: Arc::new(model), summaries }
}

#[derive(Clone, Default, PartialEq, Eq)]
struct State {
    locals: BTreeMap<Local, Value>,
    reasons: BTreeMap<Local, Vec<Site>>,
    heap: Rc<Heap>,
    /// Cells a registered callback can change once this turn yields.
    deferred: BTreeSet<Place>,
    scheduled: BTreeSet<(Site, FunctionId, Option<Site>)>,
    /// Direct linked async calls, through copies up to the await that consumes each one.
    promises: BTreeMap<Local, Arc<Context>>,
    present: BTreeSet<Local>,
    phase: Phase,
}

impl State {
    fn get(&self, local: Local) -> Value {
        self.locals.get(&local).cloned().unwrap_or_default()
    }

    fn set(&mut self, local: Local, value: Value, reasons: Vec<Site>) {
        self.present.remove(&local);
        self.promises.remove(&local);
        if value == Value::Unknown {
            self.locals.remove(&local);
        } else {
            self.locals.insert(local, value);
        }
        if reasons.is_empty() {
            self.reasons.remove(&local);
        } else {
            self.reasons.insert(local, reasons);
        }
    }

    fn reasons(&self, local: Local) -> Vec<Site> {
        self.reasons.get(&local).cloned().unwrap_or_default()
    }

    fn apply(&mut self, input: &Context, site: Site, result: &Heap, after_suspend: bool) {
        // An open write forgets old fields. Apply it before the surviving specific
        // fields of the same result, e.g. an object returned as { ...opts, save }.
        for (root, fields) in &result.0 {
            let input_fields = input.heap.0.get(root);
            if input_fields.is_some_and(|old| Arc::ptr_eq(old, fields)) {
                continue;
            }
            if let Some(version) = fields.get(&Selector::Unknown) {
                let delayed = version.phase == Phase::Later && input.phase == Phase::Now;
                if input_fields.and_then(|m| m.get(&Selector::Unknown)) != Some(version) && delayed == after_suspend {
                    Rc::make_mut(&mut self.heap).write(Place(root.clone(), Selector::Unknown), version.clone());
                }
            }
            for (sel, version) in fields.iter() {
                if *sel == Selector::Unknown {
                    continue;
                }
                let delayed = version.phase == Phase::Later && input.phase == Phase::Now;
                if input_fields.and_then(|m| m.get(sel)) == Some(version) || delayed != after_suspend {
                    continue;
                }
                if let (Root::Closure(caller, _), Selector::Captured(local)) = (root, sel)
                    && site.body == Body::Function(*caller)
                {
                    self.set(*local, version.value.clone(), vec![site, version.definition]);
                }
                Rc::make_mut(&mut self.heap).write(Place(root.clone(), sel.clone()), version.clone());
            }
        }
    }

    fn join(&mut self, other: &Self) -> bool {
        // Outside the heap each collection can only lose entries or only gain them.
        // Sizes witness those changes without cloning the incoming frame at every join.
        let shape =
            |s: &Self| (s.locals.len(), s.reasons.len(), s.deferred.len(), s.scheduled.len(), s.promises.len(), s.present.len(), s.phase);
        let before = shape(self);
        self.locals.retain(|local, value| other.locals.get(local) == Some(value));
        self.reasons.retain(|local, why| self.locals.contains_key(local) && other.reasons.get(local) == Some(why));
        let changed = !Rc::ptr_eq(&self.heap, &other.heap) && join_heap(Rc::make_mut(&mut self.heap), &other.heap);
        self.deferred.extend(other.deferred.iter().cloned());
        self.scheduled.extend(other.scheduled.iter().copied());
        self.promises.retain(|local, call| other.promises.get(local) == Some(call));
        self.present.retain(|local| other.present.contains(local));
        self.phase = self.phase.max(other.phase);
        changed || before != shape(self)
    }

    fn invalidate(&mut self, place: Place, site: Site) {
        if let Place(Root::Closure(owner, _), Selector::Captured(local)) = place
            && site.body == Body::Function(owner)
        {
            self.set(local, Value::Unknown, Vec::new());
        }
        Rc::make_mut(&mut self.heap).write(place, Version { value: Value::Unknown, definition: site, phase: self.phase });
    }

    fn suspend(&mut self, site: Site) {
        self.phase = Phase::Later;
        for place in self.deferred.clone() {
            self.invalidate(place, site);
        }
    }

    fn test(&self, on: Local, test: &Test) -> Option<bool> {
        let value = self.get(on);
        if let Test::Eq { other, .. } = test
            && (value.nullish() && self.present.contains(other) || self.present.contains(&on) && self.get(*other).nullish())
        {
            return Some(false);
        }
        if value == Value::Unknown {
            return None;
        }
        Some(match test {
            Test::Truthy => return value.truthy(),
            Test::Nullish => value.nullish(),
            Test::Null => value == Value::Null,
            Test::Undefined => matches!(value, Value::Undefined | Value::Absent),
            Test::Eq { other, strict } => {
                let other = self.get(*other);
                if other == Value::Unknown {
                    return None;
                }
                if !strict && value != other && !(value.nullish() && other.nullish()) {
                    return None;
                }
                value == other || (value.nullish() && other.nullish() && (!strict || value != Value::Null && other != Value::Null))
            }
            Test::InstanceOf(_) => {
                if matches!(value, Value::Object(_) | Value::Function(..)) {
                    return None;
                }
                false
            }
            Test::In { key } if let Value::Object(root) = value => {
                let key = self.selector(*key);
                let found = self.heap.read(&Place(root, key));
                if found == Value::Unknown {
                    return None;
                }
                found != Value::Absent
            }
            _ => return None,
        })
    }

    fn selector(&self, index: Local) -> Selector {
        match self.get(index) {
            Value::Text(name) => Selector::Field(name),
            Value::Number(bits) => Selector::Field(f64::from_bits(bits).to_string().into()),
            _ => Selector::Unknown,
        }
    }
}

fn join_root_fields(
    root: &Root,
    left_arc: &mut Arc<BTreeMap<Selector, Version>>,
    right: &BTreeMap<Selector, Version>,
    other: &Heap,
) -> bool {
    // Fast scan to avoid cloning `left_arc` when both arms agree on every binding.
    let mut needs_mut = false;
    {
        let mut incoming = right.iter().peekable();
        for (sel, ver) in left_arc.iter() {
            if incoming.peek().is_some_and(|(k, _)| *k < sel) {
                needs_mut = true;
                break;
            }
            let same = if let Some((_, rv)) = incoming.next_if(|(k, _)| *k == sel) {
                *sel != Selector::Unknown && rv.value == ver.value
            } else {
                ver.value == Value::Unknown || other.read(&Place(root.clone(), sel.clone())) == ver.value
            };
            if !same && ver.value != Value::Unknown {
                needs_mut = true;
                break;
            }
        }
        if incoming.peek().is_some() {
            needs_mut = true;
        }
    }
    if !needs_mut {
        return false;
    }
    let left = Arc::make_mut(left_arc);
    let mut changed = false;
    let mut incoming = right.iter().peekable();
    let mut added = Vec::new();
    for (sel, ver) in left.iter_mut() {
        while let Some(entry) = incoming.next_if(|(k, _)| *k < sel) {
            added.push(entry);
        }
        let same = if let Some((_, rv)) = incoming.next_if(|(k, _)| *k == sel) {
            *sel != Selector::Unknown && rv.value == ver.value
        } else {
            ver.value == Value::Unknown || other.read(&Place(root.clone(), sel.clone())) == ver.value
        };
        if !same && ver.value != Value::Unknown {
            ver.value = Value::Unknown;
            changed = true;
        }
    }
    for (sel, ver) in added.into_iter().chain(incoming) {
        left.insert(sel.clone(), Version { value: Value::Unknown, ..ver.clone() });
        changed = true;
    }
    changed
}

/// Both heaps are ordered by root. Identical subtrees share an `Arc`, so untouched
/// objects skip merging in O(1) via `Arc::ptr_eq`.
fn join_heap(into: &mut Heap, other: &Heap) -> bool {
    let mut changed = false;
    let mut incoming = other.0.iter().peekable();
    let mut added = Vec::new();
    for (root, left_arc) in &mut into.0 {
        while let Some(entry) = incoming.next_if(|(key, _)| *key < root) {
            added.push(entry);
        }
        if let Some((_, right_arc)) = incoming.next_if(|(key, _)| *key == root) {
            if !Arc::ptr_eq(left_arc, right_arc) && join_root_fields(root, left_arc, right_arc, other) {
                changed = true;
            }
        } else {
            let needs_mut =
                left_arc.iter().any(|(sel, ver)| ver.value != Value::Unknown && other.read(&Place(root.clone(), sel.clone())) != ver.value);
            if needs_mut {
                let left = Arc::make_mut(left_arc);
                for (sel, ver) in left.iter_mut() {
                    if ver.value != Value::Unknown && other.read(&Place(root.clone(), sel.clone())) != ver.value {
                        ver.value = Value::Unknown;
                        changed = true;
                    }
                }
            }
        }
    }
    for (root, right_arc) in added.into_iter().chain(incoming) {
        let mut unknown = BTreeMap::new();
        for (sel, ver) in right_arc.iter() {
            unknown.insert(sel.clone(), Version { value: Value::Unknown, ..ver.clone() });
        }
        if !unknown.is_empty() {
            into.0.insert(root.clone(), Arc::new(unknown));
            changed = true;
        }
    }
    changed
}

fn enqueue(inputs: &mut [Option<State>], work: &mut BTreeSet<usize>, order: &[usize], block: BlockId, state: State) {
    let slot = &mut inputs[block as usize];
    if let Some(current) = slot {
        if !current.join(&state) {
            return;
        }
    } else {
        *slot = Some(state);
    }
    work.insert(order[block as usize]);
}

impl Solver<'_> {
    fn run_worklist(&mut self) {
        while !self.work.is_empty() {
            let mut wave = Vec::with_capacity(self.work.len());
            while let Some(context) = self.work.pop_front() {
                if self.queued.remove(&context) {
                    wave.push(context);
                }
            }
            if wave.is_empty() {
                break;
            }
            let results: Vec<EvalResult> = if wave.len() >= PARALLEL_WAVE_MIN {
                let program = self.program;
                let summaries = self.summaries;
                let needs = self.needs;
                let functions = self.functions;
                let stateless_leaf = self.stateless_leaf.as_slice();
                let cases = &self.cases;
                let per_body = &self.per_body;
                let queued = &self.queued;
                wave.into_par_iter()
                    .map_init(
                        || WaveEval::new(program, summaries, needs, functions, stateless_leaf, cases, per_body, queued),
                        |eval, context| eval.eval_one(context),
                    )
                    .collect()
            } else {
                let mut eval = WaveEval::new(
                    self.program,
                    self.summaries,
                    self.needs,
                    self.functions,
                    &self.stateless_leaf,
                    &self.cases,
                    &self.per_body,
                    &self.queued,
                );
                wave.into_iter().map(|context| eval.eval_one(context)).collect()
            };
            let in_wave: HashSet<Arc<Context>> = results.iter().map(|r| r.context.clone()).collect();
            for r in &results {
                for (target, parent) in &r.subs {
                    self.readers.subscribe(target, parent);
                }
            }
            let mut to_commit = Vec::with_capacity(results.len());
            for EvalResult { context, case, inlined, discovered, callbacks, .. } in results {
                let mut requeue_parent = false;
                for (body, child, child_case, stateless_leaf) in inlined {
                    if self.cases.contains_key(&child) || in_wave.contains(&child) {
                        continue;
                    }
                    let count = self.per_body.get(&body).copied().unwrap_or(0);
                    if !stateless_leaf && count >= MAX_CONTEXTS_PER_BODY {
                        requeue_parent = true;
                        continue;
                    }
                    if stateless_leaf && child.entry.is_some() && count >= 8 {
                        requeue_parent = true;
                        continue;
                    }
                    *self.per_body.entry(body).or_default() += 1;
                    self.queued.remove(&child);
                    self.case_keys.push(child.clone());
                    let has_exit = child_case.result.is_some() || child_case.thrown.is_some();
                    self.cases.insert(child.clone(), Arc::new(child_case));
                    if has_exit {
                        for reader in self.readers.of(&child) {
                            if !in_wave.contains(reader) && self.queued.insert(reader.clone()) {
                                self.work.push_back(reader.clone());
                            }
                        }
                    }
                }
                for (body, child, stateless_leaf) in discovered {
                    if self.cases.contains_key(&child) || self.queued.contains(&child) || in_wave.contains(&child) {
                        continue;
                    }
                    let count = self.per_body.get(&body).copied().unwrap_or(0);
                    if !stateless_leaf && count >= MAX_CONTEXTS_PER_BODY {
                        requeue_parent = true;
                        continue;
                    }
                    if stateless_leaf && child.entry.is_some() && count >= 8 {
                        requeue_parent = true;
                        continue;
                    }
                    *self.per_body.entry(body).or_default() += 1;
                    if self.queued.insert(child.clone()) {
                        self.work.push_back(child);
                    }
                }
                for callback in callbacks {
                    if !self.cases.contains_key(&callback) && !in_wave.contains(&callback) && self.queued.insert(callback.clone()) {
                        self.work.push_back(callback);
                    }
                }
                to_commit.push((context, case, requeue_parent));
            }
            for (context, mut next, requeue_parent) in to_commit {
                let previous = self.cases.get(&context);
                if let Some(old) = previous
                    && (old.result.is_some() || old.thrown.is_some())
                    && !next.same_output(old)
                    && self.readers.recursive(&context)
                {
                    next.widen(old);
                }
                // A first visit stalled at a callee still has no exit to publish. Waking all
                // its callers here would replay their prefixes without any new evidence.
                if previous.map_or(next.result.is_some() || next.thrown.is_some(), |old| !next.same_output(old)) {
                    for reader in self.readers.of(&context) {
                        if self.queued.insert(reader.clone()) {
                            self.work.push_back(reader.clone());
                        }
                    }
                }
                if requeue_parent && self.queued.insert(context.clone()) {
                    self.work.push_back(context.clone());
                }
                if !self.cases.contains_key(&context) {
                    self.case_keys.push(context.clone());
                }
                self.cases.insert(context, Arc::new(next));
            }
        }
    }
}

impl WaveEval<'_, '_> {
    fn record(&mut self, case: &mut Case, site: Site, access: Access) {
        let rows = self.accesses.entry(site.body).or_insert_with(|| vec![None; site.body.flow(self.program).unwrap().ops.len()]);
        let row = &mut rows[site.op as usize];
        let shared = match row {
            Some(existing) if **existing == access => existing.clone(),
            Some(_) => Arc::new(access),
            None => row.insert(Arc::new(access)).clone(),
        };
        case.accesses.insert(site, shared);
    }

    fn evaluate(&mut self, context: &Arc<Context>, cx: Option<&interp::Cx>) -> Case {
        let body = context.body.flow(self.program).expect("reachable body");
        let mut case = Case::default();
        let mut inputs = vec![None; body.blocks.len()];
        // A single incoming edge transfers ownership. Keep a previous input only
        // where different paths, including implicit throws, can actually meet.
        let mut incoming = vec![0usize; body.blocks.len()];
        incoming[0] = 1;
        let mut order = vec![0; body.blocks.len()];
        for (i, &(from, _)) in body.order.iter().enumerate() {
            order[from as usize] = i;
            for to in body.successors(from) {
                incoming[to as usize] += 1;
            }
            if let Some(handler) = body.blocks[from as usize].unwind {
                incoming[handler as usize] += 2;
            }
        }
        let mut work = BTreeSet::new();
        let entry = State { locals: context.args.clone(), heap: Rc::new(context.heap.clone()), phase: context.phase, ..State::default() };
        enqueue(&mut inputs, &mut work, &order, 0, entry);
        let exits = query::can_complete(body, 0);
        // Several reads can throw with exactly the same heap. A weak reference
        // detects the next write without keeping the contents alive or copying them.
        let mut last_throw = Weak::new();
        // Process both arms before their join, even when the join was allocated first.
        while let Some(pos) = work.pop_first() {
            let block = body.order[pos].0;
            let input = &mut inputs[block as usize];
            let mut state = if incoming[block as usize] > 1 { input.clone() } else { input.take() }.expect("queued block");
            let b = &body.blocks[block as usize];
            let mut normal = true;
            for (at, op) in body.block_ops(block) {
                let site = Site::new(context.body, at);
                let step = self.step(context, &mut state, &mut case, cx, site, op);
                if step.throws {
                    case.events.insert(Site { continuation: Edge::Throw, ..site });
                    let thrown = step.exception.as_deref().unwrap_or(&state);
                    if let Some(handler) = b.unwind {
                        enqueue(&mut inputs, &mut work, &order, handler, thrown.clone());
                    } else if last_throw.as_ptr() != Rc::as_ptr(&thrown.heap) {
                        case.throwing(&thrown.heap);
                        last_throw = Rc::downgrade(&thrown.heap);
                    }
                }
                if !step.normal {
                    normal = false;
                    break;
                }
            }
            if !normal {
                continue;
            }
            match &b.term {
                Term::Goto(to) => enqueue(&mut inputs, &mut work, &order, *to, state),
                Term::Branch { on, test, then, otherwise } => {
                    let answer = match test {
                        Test::Call(at) => body.ops[*at as usize].defines().and_then(|v| state.get(v).truthy()),
                        Test::TypeOf(atom) => {
                            let expected = &self.program.files[context.body.file(self.program)].atoms[*atom as usize];
                            type_of(self.program, &mut case, &state.get(*on)).map(|actual| actual == expected)
                        }
                        _ => state.test(*on, test),
                    };
                    if answer.is_none() {
                        let mut no = state.clone();
                        if *test == Test::Nullish {
                            no.present.insert(*on);
                        }
                        enqueue(&mut inputs, &mut work, &order, *otherwise, no);
                    }
                    let yes = answer != Some(false);
                    if yes && matches!(test, Test::Truthy | Test::InstanceOf(_)) || !yes && *test == Test::Nullish {
                        state.present.insert(*on);
                    }
                    enqueue(&mut inputs, &mut work, &order, if yes { *then } else { *otherwise }, state);
                }
                Term::Return(value) => {
                    self.dispatch(context, &mut state, &mut case);
                    let result = match value {
                        Some(v) => state.get(*v),
                        None if exits.falls_off || b.span.start != b.span.end => Value::Undefined,
                        None => Value::Unknown,
                    };
                    if matches!(result, Value::Function(..) | Value::Object(_))
                        && let Body::Function(owner) = context.body
                    {
                        for &local in self.needs.captured.get(&context.body).into_iter().flatten() {
                            let place = Place(Root::Closure(owner, context.entry), Selector::Captured(local));
                            let definition = context.entry.unwrap_or_else(|| Site::new(context.body, b.ops.start));
                            let value = state.get(local);
                            Rc::make_mut(&mut state.heap).write(place, Version { value, definition, phase: state.phase });
                        }
                    }
                    if let Some(old) = &case.result {
                        if *old != result {
                            case.result = Some(Value::Unknown);
                            case.returned_by.clear();
                        }
                        join_heap(&mut case.heap, &state.heap);
                    } else {
                        case.result = Some(result);
                        case.heap = Rc::unwrap_or_clone(state.heap);
                        case.returned_by = value.and_then(|v| state.reasons.remove(&v)).unwrap_or_default();
                    }
                }
                Term::Throw(_) => match b.unwind {
                    Some(to) => enqueue(&mut inputs, &mut work, &order, to, state),
                    None => {
                        self.dispatch(context, &mut state, &mut case);
                        case.throwing(&state.heap);
                    }
                },
                Term::Unreachable => {}
            }
        }
        if let Body::Function(_) = context.body {
            if let Some(result) = &case.result {
                case.heap = output_heap(context, &case.heap, Some(result));
            }
            if let Some(heap) = &mut case.thrown {
                *heap = output_heap(context, heap, None);
            }
        }
        case
    }

    fn step(&mut self, context: &Arc<Context>, state: &mut State, case: &mut Case, cx: Option<&interp::Cx>, site: Site, op: &Op) -> Step {
        let file = site.body.file(self.program);
        let facts = &self.program.files[file];
        let name = |atom: u32| facts.atoms[atom as usize].as_str();
        let selector = |key: &Key| match *key {
            Key::Static(atom) => Selector::Field(name(atom).into()),
            Key::Index(i) => Selector::Field(i.to_string().into()),
            Key::Dynamic(v) => state.selector(v),
        };
        let version = |value| Version { value, definition: site, phase: state.phase };
        let mut why = Vec::new();
        let mut step = Step::NORMAL;
        let mut result_present = false;
        let result = match op {
            Op::Const { value, .. } => match value {
                Const::Undefined => Value::Undefined,
                Const::Null => Value::Null,
                Const::Bool(b) => Value::Bool(*b),
                Const::Number(n) => Value::Number(n.to_bits()),
                Const::String(s) => Value::Text(name(*s).into()),
                Const::BigInt(_) => Value::Unknown,
            },
            Op::Alloc { kind, to } => {
                let root = Root::Allocation(site, context.entry);
                if let Some(&len) = site.body.flow(self.program).expect("lowered body").array_lengths.get(to) {
                    Rc::make_mut(&mut state.heap).array(&root, len, site, state.phase);
                } else if !matches!(kind, AllocKind::Object) {
                    Rc::make_mut(&mut state.heap).write(Place(root.clone(), Selector::Unknown), version(Value::Unknown));
                }
                Value::Object(root)
            }
            Op::Copy { from, .. } | Op::Assert { from, .. } => {
                why = state.reasons(*from);
                result_present = state.present.contains(from);
                state.get(*from)
            }
            Op::Concat { .. } => {
                result_present = true;
                Value::Unknown
            }
            Op::Unary { op: UnOp::Not, a, .. } => {
                result_present = true;
                state.get(*a).truthy().map_or(Value::Unknown, |v| Value::Bool(!v))
            }
            Op::Unary { op: UnOp::Void, .. } => Value::Undefined,
            Op::Unary { op: UnOp::TypeOf, a, .. } => {
                result_present = true;
                type_of(self.program, case, &state.get(*a)).map_or(Value::Unknown, |name| Value::Text(name.into()))
            }
            Op::Binary { op, a, b, .. } if matches!(op, BinOp::Eq | BinOp::NotEq | BinOp::StrictEq | BinOp::StrictNotEq) => {
                result_present = true;
                let strict = matches!(op, BinOp::StrictEq | BinOp::StrictNotEq);
                let negate = matches!(op, BinOp::NotEq | BinOp::StrictNotEq);
                state.test(*a, &Test::Eq { other: *b, strict }).map_or(Value::Unknown, |equal| Value::Bool(equal != negate))
            }
            Op::Binary { op: BinOp::InstanceOf, a, .. } => {
                result_present = true;
                state.test(*a, &Test::InstanceOf(*a)).map_or(Value::Unknown, Value::Bool)
            }
            Op::Binary { .. } => {
                result_present = true;
                Value::Unknown
            }
            Op::Closure { function, .. } => Value::Function(self.program.functions_of(file).start + function, context.entry),
            Op::LoadOuter { slot, .. } => {
                let Some(place) = Place::binding(self.program, file, slot, context.enclosing) else { return Step::NORMAL };
                let mut value = state.heap.read(&place);
                if !state.heap.contains_key(&place) {
                    if let Some(&function) = self.functions.get(&place) {
                        value = Value::Function(function, None);
                    } else if let Root::Module(source) = place.0
                        && context.body != Body::Module(source)
                        && !(self.needs.reassigned.contains(&place) && (context.entry.is_none() || context.phase == Phase::Later))
                    {
                        let module = Arc::new(Context::root(Body::Module(source)));
                        self.subs.push((module.clone(), context.clone()));
                        if let Some(answer) = self.cases.get(&module) {
                            value = answer.heap.read(&place);
                            if let Some(version) = answer.heap.get(&place) {
                                Rc::make_mut(&mut state.heap).insert(place.clone(), version.clone());
                            }
                            if let Value::Object(root) = &value {
                                for (r, sel, version) in answer.heap.reachable([root.clone()]).entries() {
                                    Rc::make_mut(&mut state.heap).insert_if_missing(Place(r.clone(), sel.clone()), version.clone());
                                }
                            }
                        }
                    }
                }
                self.record(
                    case,
                    site,
                    Access { place: Some(place), receiver: Value::Unknown, version: version(value.clone()), write: false },
                );
                value
            }
            Op::StoreOuter { slot, from } => {
                if let Some(place) = Place::binding(self.program, file, slot, context.enclosing) {
                    let stored = version(state.get(*from));
                    Rc::make_mut(&mut state.heap).write(place.clone(), stored.clone());
                    self.record(case, site, Access { place: Some(place), receiver: Value::Unknown, version: stored, write: true });
                }
                return step;
            }
            Op::Load { base, key, .. } => {
                let receiver = state.get(*base);
                let place = match &receiver {
                    Value::Object(root) => Some(Place(root.clone(), selector(key))),
                    _ => None,
                };
                let read = place.as_ref().map_or(Value::Unknown, |p| state.heap.read(p));
                let on = place.as_ref().and_then(|p| state.heap.get(p)).cloned().unwrap_or_else(|| version(read.clone()));
                self.record(case, site, Access { place, receiver: receiver.clone(), version: on, write: false });
                why = state.reasons(*base);
                if receiver.nullish() {
                    case.reasons.insert(site, why);
                    return Step { normal: false, throws: true, exception: None };
                }
                step.throws = receiver == Value::Unknown;
                if let Value::Function(id, enclosing) = read
                    && case.inspect(self.program, Body::Function(id)).is_some_and(|b| b.accessor == Some(Accessor::Get))
                {
                    return self.call(
                        context,
                        state,
                        case,
                        site,
                        Call { id, enclosing, receiver, args: vec![], open_tail: false, later: false },
                    );
                }
                why.push(site);
                read
            }
            Op::Store { base, key, .. } | Op::Delete { base, key, .. } => {
                let receiver = state.get(*base);
                if receiver.nullish() {
                    return Step { normal: false, throws: true, exception: None };
                }
                step.throws = receiver == Value::Unknown;
                if let Value::Object(root) = &receiver {
                    let mut place = Place(root.clone(), selector(key));
                    let value = match op {
                        Op::Store { from, .. } => state.get(*from),
                        _ => Value::Absent,
                    };
                    if let Selector::Field(name) = &place.1 {
                        let setter = Place(root.clone(), Selector::Setter(name.clone()));
                        let accessor = match value {
                            Value::Function(id, _) => case.inspect(self.program, Body::Function(id)).and_then(|b| b.accessor),
                            _ => None,
                        };
                        if accessor == Some(Accessor::Set) {
                            place = setter;
                        } else if matches!(op, Op::Delete { .. }) {
                            Rc::make_mut(&mut state.heap).remove(&setter);
                        } else if accessor.is_none()
                            && let Value::Function(id, enclosing) = state.heap.read(&setter)
                        {
                            return self.call(
                                context,
                                state,
                                case,
                                site,
                                Call { id, enclosing, receiver, args: vec![value], open_tail: false, later: false },
                            );
                        }
                    }
                    let stored = version(value);
                    Rc::make_mut(&mut state.heap).write(place.clone(), stored.clone());
                    self.record(case, site, Access { place: Some(place), receiver, version: stored, write: true });
                }
                Value::Unknown
            }
            Op::Spread { to, from, shallow } => {
                if let Value::Object(target) = state.get(*to) {
                    if *shallow && let Value::Object(source) = state.get(*from) {
                        let copied: Vec<_> = state
                            .heap
                            .0
                            .get(&source)
                            .into_iter()
                            .flat_map(|fields| fields.iter())
                            .filter(|(sel, _)| !matches!(sel, Selector::ArrayLength | Selector::Setter(_)))
                            .map(|(sel, v)| (Place(target.clone(), sel.clone()), v.clone()))
                            .collect();
                        let heap = Rc::make_mut(&mut state.heap);
                        if copied.iter().any(|(p, _)| p.1 == Selector::Unknown) {
                            heap.open_spread(target, version(Value::Unknown));
                        }
                        for (place, value) in copied {
                            if place.1 != Selector::Unknown {
                                heap.write(place, value);
                            }
                        }
                    } else {
                        Rc::make_mut(&mut state.heap).open_spread(target, version(Value::Unknown));
                    }
                }
                return step;
            }
            Op::Call { callee, this, args, new, to } => {
                let receiver = this.map_or(Value::Unknown, |v| state.get(v));
                let mut target = self.needs.targets.get(&site).copied();
                let mut enclosing = target.and_then(|id| {
                    let owner = self.program.function(id).parent?;
                    if site.body == Body::Function(self.program.functions_of(file).start + owner) {
                        context.entry
                    } else {
                        context.enclosing
                    }
                });
                let mut arguments = Vec::new();
                let mut open_tail = false;
                for arg in args {
                    let value = state.get(arg.value);
                    if !arg.spread {
                        arguments.push(value);
                    } else if let Some(items) = state.heap.elements(&value) {
                        arguments.extend(items);
                    } else {
                        open_tail = true;
                        break;
                    }
                }
                if *new
                    && let CalleeRef::Value(class) = callee
                    && let Value::Object(Root::Allocation(declaration, _)) = state.get(*class)
                    && let Some(body) = case.inspect(self.program, declaration.body)
                    && matches!(body.ops[declaration.op as usize], Op::Alloc { kind: AllocKind::Class, .. })
                    && let prototype @ Value::Object(_) = method(state, &state.get(*class), "prototype")
                {
                    let root = Root::Allocation(site, context.entry);
                    Rc::make_mut(&mut state.heap).write(Place(root.clone(), Selector::Prototype), version(prototype.clone()));
                    let receiver = Value::Object(root);
                    if let Value::Function(id, enclosing) = method(state, &prototype, "constructor") {
                        let call = Call { id, enclosing, receiver: receiver.clone(), args: arguments, open_tail, later: false };
                        let outcome = self.call(context, state, case, site, call);
                        if outcome.normal && !matches!(state.get(*to), Value::Object(_) | Value::Function(..) | Value::Unknown) {
                            state.set(*to, receiver, Vec::new());
                        }
                        return outcome;
                    }
                    state.set(*to, receiver, Vec::new());
                    return step;
                }
                if target.is_none() {
                    let function = match callee {
                        CalleeRef::Value(v) => state.get(*v),
                        CalleeRef::Member { key } => method(state, &receiver, name(*key)),
                        CalleeRef::Site(index) => {
                            cx.map_or(Value::Unknown, |cx| method(state, &receiver, &cx.function.calls[*index as usize].name))
                        }
                        CalleeRef::Global(_) => Value::Unknown,
                    };
                    if let Value::Function(id, env) = function {
                        target = Some(id);
                        enclosing = env;
                    }
                }
                if let Some(id) = target
                    && case.inspect(self.program, Body::Function(id)).is_some_and(|b| !b.opaque)
                {
                    return self.call(
                        context,
                        state,
                        case,
                        site,
                        Call { id, enclosing, receiver, args: arguments, open_tail, later: false },
                    );
                }
                let resolved = cx.map(|cx| interp::resolve(cx, site.op));
                let mut writes = BTreeSet::new();
                let mut result = Value::Unknown;
                let (effects, throws) = match resolved {
                    Some(interp::Target::Platform(row)) => {
                        if row.receiver != MutationKind::None {
                            writes.extend(object(&receiver));
                        }
                        if let Some(arg) = row.writes_arg.and_then(|i| arguments.get(i as usize)) {
                            writes.extend(object(arg));
                        }
                        result = match row.returns {
                            Returns::Receiver => receiver.clone(),
                            Returns::Arg(i) => arguments.get(i as usize).cloned().unwrap_or_default(),
                            _ => Value::Unknown,
                        };
                        if row.of == crate::flow::platform::Of::Namespace("Array") && row.member == "isArray" {
                            result = match arguments.first() {
                                Some(Value::Unknown) => Value::Unknown,
                                Some(Value::Object(root)) => {
                                    if state.heap.contains_key(&Place(root.clone(), Selector::ArrayLength)) {
                                        Value::Bool(true)
                                    } else {
                                        Value::Unknown
                                    }
                                }
                                _ => Value::Bool(false),
                            };
                        }
                        if !row.nullable
                            && !matches!(row.tag, crate::model::TyTag::Unknown | crate::model::TyTag::Null | crate::model::TyTag::Undefined)
                        {
                            result_present = true;
                        }
                        (row.effects, row.throws)
                    }
                    Some(interp::Target::Function { summary, .. }) => {
                        if summary.this.mutates.kind != MutationKind::None {
                            writes.extend(object(&receiver));
                        }
                        for (arg, param) in arguments.iter().zip(&summary.params) {
                            if param.mutates.kind != MutationKind::None {
                                writes.extend(object(arg));
                            }
                        }
                        (summary.effects, summary.throws.may())
                    }
                    _ => (Effects::UNKNOWN, true),
                };
                if effects.any(Effects::CLOBBERS.with(Effects::UNKNOWN)) {
                    writes.extend(args.iter().map(|arg| state.get(arg.value)).chain([receiver]).filter_map(|v| object(&v)));
                }
                if !writes.is_empty() {
                    let escaped = state.heap.reachable(writes.iter().cloned());
                    writes.extend(escaped.values().filter_map(|v| object(&v.value)));
                    for version in escaped.values() {
                        if let Value::Function(id, enclosing) = version.value {
                            self.escape(state, case, site, id, enclosing);
                        }
                    }
                    for root in writes {
                        state.invalidate(Place(root, Selector::Unknown), site);
                    }
                }
                for (i, arg) in args.iter().enumerate() {
                    let Value::Function(id, enclosing) = state.get(arg.value) else { continue };
                    let Some((cx, timing)) = cx.and_then(|cx| Some((cx, timing(cx, site.op, i)?))) else {
                        // The observer can invoke it now or later, with its own inputs.
                        let body = Body::Function(id);
                        if case.inspect(self.program, body).is_some_and(|b| !b.opaque) {
                            self.escape(state, case, site, id, enclosing);
                            let callback = Arc::new(Context::new(body, Some(site), None, Phase::Later, BTreeMap::new(), Heap::default()));
                            case.calls.insert((site, callback.clone()));
                            if !self.cases.contains_key(&callback) && !self.queued.contains(&callback) {
                                self.callbacks.push(callback);
                            }
                        }
                        continue;
                    };
                    if !timing.later && !timing.now {
                        continue;
                    }
                    let later = cx.definition(arg.value, site.op).map_or(timing.later, |def| {
                        query::runs_later(cx.body, cx.body.spans[def as usize], |at, arg| self::timing(cx, at, arg))
                    });
                    if later {
                        state.scheduled.insert((site, id, enclosing));
                        continue;
                    }
                    let callback = Call {
                        id,
                        enclosing,
                        receiver: Value::Unknown,
                        args: vec![Value::Unknown; self.program.function(id).params.len()],
                        open_tail: false,
                        later: false,
                    };
                    let outcome = self.call(context, state, case, site, callback);
                    if !outcome.normal {
                        return outcome;
                    }
                }
                step.throws = throws;
                result
            }
            Op::Await { .. } | Op::Yield { .. } => {
                case.events.insert(Site { continuation: Edge::Suspend, ..site });
                self.dispatch(context, state, case);
                state.suspend(site);
                step.throws = true;
                if let Op::Await { of, .. } = op
                    && let Some(input) = state.promises.get(of).cloned()
                    && let Some(answer) = self.lookup_case(&input).cloned()
                {
                    why = state.reasons(*of);
                    step.throws = answer.thrown.is_some();
                    if let Some(thrown) = &answer.thrown {
                        let mut exceptional = Box::new(state.clone());
                        exceptional.apply(&input, site, thrown, true);
                        step.exception = Some(exceptional);
                    }
                    let Some(result) = &answer.result else { return Step { normal: false, ..step } };
                    state.apply(&input, site, &answer.heap, true);
                    result.clone()
                } else {
                    Value::Unknown
                }
            }
            _ => Value::Unknown,
        };
        if let Some(to) = op.defines() {
            if result.nullish() && why.is_empty() {
                why.push(site);
            }
            let promise = match op {
                Op::Copy { from, .. } | Op::Assert { from, .. } => state.promises.get(from).cloned(),
                _ => None,
            };
            state.set(to, result, why);
            if result_present {
                state.present.insert(to);
            }
            if let Some(input) = promise {
                state.promises.insert(to, input);
            }
        }
        step
    }

    /// An opaque observer can run a callback before it returns or on a later turn.
    /// A mutation through a captured reference is also visible through its aliases.
    fn escape(&self, state: &mut State, case: &mut Case, site: Site, id: FunctionId, enclosing: Option<Site>) {
        let mut pending = vec![(id, enclosing)];
        let mut seen = BTreeSet::new();
        let mut roots = BTreeSet::new();
        while let Some((id, enclosing)) = pending.pop() {
            if !seen.insert((id, enclosing)) {
                continue;
            }
            case.inspected.insert(Body::Function(id));
            let summary = &self.summaries[id];
            for fact in &summary.outer {
                let writes = fact.access != crate::model::Access::Read;
                let Some(place) = Place::binding(self.program, fact.file, &fact.slot, enclosing) else { continue };
                let value = match &place {
                    Place(Root::Closure(owner, _), Selector::Captured(local)) if site.body == Body::Function(*owner) => state.get(*local),
                    _ => state.heap.read(&place),
                };
                if writes || summary.effects.has(Effects::UNKNOWN) {
                    if let Value::Function(next, env) = value {
                        pending.push((next, env));
                    }
                    roots.extend(object(&value));
                }
                if writes {
                    state.deferred.insert(place.clone());
                    state.invalidate(place, site);
                }
            }
        }
        if !roots.is_empty() {
            let escaped = state.heap.reachable(roots.iter().cloned());
            roots.extend(escaped.values().filter_map(|v| object(&v.value)));
            for root in roots {
                let place = Place(root, Selector::Unknown);
                state.deferred.insert(place.clone());
                state.invalidate(place, site);
            }
        }
    }

    /// A callback scheduled for later observes the state at the end of this turn.
    fn dispatch(&mut self, parent: &Arc<Context>, state: &mut State, case: &mut Case) {
        for (site, id, enclosing) in std::mem::take(&mut state.scheduled) {
            let call = Call { id, enclosing, receiver: Value::Unknown, args: Vec::new(), open_tail: true, later: true };
            self.call(parent, state, case, site, call);
        }
    }

    fn call(&mut self, parent: &Arc<Context>, state: &mut State, case: &mut Case, site: Site, call: Call) -> Step {
        let body = Body::Function(call.id);
        let Some(flow) = case.inspect(self.program, body).filter(|flow| !flow.opaque) else {
            return Step { throws: true, ..Step::NORMAL };
        };
        let phase = if call.later { Phase::Later } else { state.phase };
        let mut args = BTreeMap::new();
        let mut roots = BTreeSet::new();
        let mut projected = BTreeMap::<Root, BTreeSet<Selector>>::new();
        let mut heap = Heap::default();
        for &local in self.needs.arguments.get(&body).into_iter().flatten() {
            let value = if local == flow.this() {
                call.receiver.clone()
            } else if flow.rest && local + 1 == flow.this() {
                let root = Root::Allocation(site, Some(site));
                if call.open_tail {
                    heap.write(Place(root.clone(), Selector::Unknown), Version { value: Value::Unknown, definition: site, phase });
                } else {
                    heap.array(&root, call.args.len().saturating_sub(local as usize), site, phase);
                }
                for (i, value) in call.args.iter().skip(local as usize).enumerate() {
                    heap.write(
                        Place(root.clone(), Selector::Field(i.to_string().into())),
                        Version { value: value.clone(), definition: site, phase },
                    );
                    roots.extend(object(value));
                }
                Value::Object(root)
            } else {
                call.args.get(local as usize).cloned().unwrap_or(if call.open_tail { Value::Unknown } else { Value::Undefined })
            };
            if let Some(root) = object(&value) {
                if let Some(keys) = self.needs.fields.get(&(body, local)) {
                    projected.entry(root.clone()).or_default().extend(keys.iter().cloned());
                } else {
                    roots.insert(root);
                }
            }
            if value != Value::Unknown {
                args.insert(local, value);
            }
        }
        let source = site.body.flow(self.program).expect("caller");
        for place in self.needs.bindings.get(&body).into_iter().flatten() {
            if let Some(version) = state.heap.get(place) {
                roots.extend(object(&version.value));
                heap.insert(place.clone(), version.clone());
            }
        }
        // An accessor can inspect other keys of the same receiver. An unknown key can name all of them.
        for (root, keys) in projected {
            if keys.contains(&Selector::Unknown) || roots.contains(&root) {
                roots.insert(root);
                continue;
            }
            for key in keys.into_iter().chain([Selector::ArrayLength, Selector::Unknown]) {
                let place = Place(root.clone(), key);
                if let Some(version) = state.heap.get(&place) {
                    roots.extend(object(&version.value));
                    if matches!(version.value, Value::Function(..)) {
                        roots.insert(root.clone());
                    }
                    heap.insert(place, version.clone());
                } else if matches!(place.1, Selector::Field(_) | Selector::Setter(_)) {
                    let value = state.heap.read(&place);
                    if matches!(value, Value::Function(..)) {
                        roots.insert(root.clone());
                        continue;
                    }
                    if value != Value::Unknown && matches!(place.1, Selector::Field(_)) {
                        heap.insert(place, Version { value, definition: site, phase });
                    }
                }
            }
            // Only a key whose absence was checked on the actual can be missing here.
            if !roots.contains(&root) {
                heap.insert_if_missing(Place(root, Selector::Unknown), Version { value: Value::Unknown, definition: site, phase });
            }
        }
        heap.extend_from(state.heap.reachable(roots));
        // A callback passed as an object property needs the same cells as a bare callback.
        let mut roots = BTreeSet::new();
        let mut callbacks = Vec::new();
        let mut seen = BTreeSet::new();
        let enqueue = |pending: &mut Vec<_>, value: &Value| {
            if let Value::Function(id, _) = value
                && self.needs.environments.contains_key(id)
            {
                pending.push(*id);
            }
        };
        for value in call.args.iter().chain(heap.values().map(|v| &v.value)) {
            enqueue(&mut callbacks, value);
        }
        callbacks.push(call.id);
        while let Some(id) = callbacks.pop() {
            let Some(cells) = self.needs.environments.get(&id) else { continue };
            if !seen.insert(id) {
                continue;
            }
            if let Body::Function(caller) = site.body {
                for &(_, i) in cells.range((caller, 0)..=(caller, Local::MAX)) {
                    let value = state.get(i);
                    let place = Place(Root::Closure(caller, parent.entry), Selector::Captured(i));
                    enqueue(&mut callbacks, &value);
                    roots.extend(object(&value));
                    heap.write(place, Version { value, definition: site, phase });
                }
            }
            for (root, fields) in state.heap.0.range(Root::Closure(0, None)..Root::Global) {
                let Root::Closure(owner, _) = *root else { continue };
                for (sel, version) in fields.iter() {
                    if let Selector::Captured(local) = *sel
                        && cells.contains(&(owner, local))
                    {
                        enqueue(&mut callbacks, &version.value);
                        roots.extend(object(&version.value));
                        heap.insert_if_missing(Place(root.clone(), sel.clone()), version.clone());
                    }
                }
            }
        }
        if !roots.is_empty() {
            heap.extend_from(state.heap.reachable(roots));
        }
        let stateless_leaf = !args.is_empty() && call.enclosing.is_none() && self.stateless_leaf[call.id];
        // Once a pure non-allocating leaf helper (e.g. `hasProp`, `isObject`) is called from 8+
        // sites, normalize `entry: None` so identical `(args, heap)` inputs share one context
        // instead of hitting `MAX_CONTEXTS_PER_BODY`.
        let entry = if stateless_leaf && self.per_body.get(&body).copied().unwrap_or(0) >= 8 { None } else { Some(site) };
        let input = Context::new(body, entry, call.enclosing, phase, args, heap);
        let existing = self
            .cases
            .get_key_value(&input)
            .or_else(|| self.local_cases.get_key_value(&input))
            .map(|(key, _)| key)
            .or_else(|| self.queued.get(&input))
            .cloned();
        let (context, is_new) = if let Some(ctx) = existing {
            (ctx, false)
        } else if !stateless_leaf && self.per_body.get(&body).copied().unwrap_or(0) >= MAX_CONTEXTS_PER_BODY {
            // Sound summary-based fallback when a high-fan-in utility (e.g. `objectAssign`)
            // hits the per-body context cap: invalidate every mutable argument, receiver, and
            // written outer slot per `self.summaries[call.id]` so the caller never observes stale
            // `Absent`/`Undefined` fields after the call.
            let summary = &self.summaries[call.id];
            let mut writes = BTreeSet::new();
            if summary.this.mutates.kind != MutationKind::None || summary.effects.any(Effects::CLOBBERS.with(Effects::UNKNOWN)) {
                writes.extend(object(&call.receiver));
            }
            for (arg, param) in call.args.iter().zip(&summary.params) {
                if param.mutates.kind != MutationKind::None || summary.effects.any(Effects::CLOBBERS.with(Effects::UNKNOWN)) {
                    writes.extend(object(arg));
                }
            }
            if summary.effects.any(Effects::CLOBBERS.with(Effects::UNKNOWN)) {
                for arg in &call.args {
                    writes.extend(object(arg));
                }
            }
            if !writes.is_empty() {
                let escaped = state.heap.reachable(writes.iter().cloned());
                writes.extend(escaped.values().filter_map(|v| object(&v.value)));
                for version in escaped.values() {
                    if let Value::Function(id, enclosing) = version.value {
                        self.escape(state, case, site, id, enclosing);
                    }
                }
                for root in writes {
                    if call.later {
                        state.deferred.insert(Place(root, Selector::Unknown));
                    } else {
                        state.invalidate(Place(root, Selector::Unknown), site);
                    }
                }
            }
            for fact in &summary.outer {
                if fact.access != crate::model::Access::Read
                    && let Some(place) = Place::binding(self.program, fact.file, &fact.slot, call.enclosing)
                {
                    if call.later {
                        state.deferred.insert(place);
                    } else {
                        state.invalidate(place, site);
                    }
                }
            }
            if call.later {
                return Step::NORMAL;
            }
            let asynchronous = self.program.function(call.id).is_async;
            if let Some(to) = source.ops[site.op as usize].defines() {
                state.set(to, Value::Unknown, vec![site]);
            }
            let throws = !asynchronous && summary.throws.may();
            return Step { normal: true, throws, exception: throws.then(|| Box::new(state.clone())) };
        } else {
            (Arc::new(input), true)
        };
        case.calls.insert((site, context.clone()));
        self.subs.push((context.clone(), parent.clone()));
        if call.later {
            case.events.insert(Site { continuation: Edge::Suspend, ..site });
        }
        if self.lookup_case(&context).is_none()
            && !call.later
            && !self.active.contains(&context)
            && self.active.len() < MAX_INLINE_DFS_DEPTH
            && (stateless_leaf || self.per_body.get(&body).copied().unwrap_or(0) < 8)
            && self.local_order.len() < 16
        {
            self.active.insert(context.clone());
            let child_cx = self.interpreter(call.id);
            let child_case = self.evaluate(&context, child_cx.as_deref());
            self.active.remove(&context);
            self.local_cases.insert(context.clone(), Arc::new(child_case));
            self.local_order.push((body, context.clone(), stateless_leaf));
        }
        let Some(answer) = self.lookup_case(&context).cloned() else {
            if is_new {
                self.discovered.push((body, context, stateless_leaf));
            }
            return Step { normal: call.later, ..Step::NORMAL };
        };
        if call.later {
            for heap in [&answer.heap].into_iter().chain(&answer.thrown) {
                for (root, fields) in &heap.0 {
                    let old_fields = context.heap.0.get(root);
                    if old_fields.is_some_and(|old| Arc::ptr_eq(old, fields)) {
                        continue;
                    }
                    for (sel, version) in fields.iter() {
                        if old_fields.and_then(|m| m.get(sel)) != Some(version) {
                            state.deferred.insert(Place(root.clone(), sel.clone()));
                        }
                    }
                }
            }
            return Step::NORMAL;
        }
        let generator = self.program.function(call.id).is_generator;
        let asynchronous = self.program.function(call.id).is_async;
        let mut step = Step::NORMAL;
        if generator {
            // Invoking a generator (`function*` / `async function*`) does not execute its body
            // synchronously; it always returns a fresh Generator/AsyncGenerator object.
            if let Some(to) = source.ops[site.op as usize].defines() {
                let root = Root::Allocation(site, context.entry);
                Rc::make_mut(&mut state.heap)
                    .write(Place(root.clone(), Selector::Unknown), Version { value: Value::Unknown, definition: site, phase: state.phase });
                state.set(to, Value::Object(root), vec![site]);
            }
            return step;
        }
        if !asynchronous && let Some(thrown) = &answer.thrown {
            step.throws = true;
            if !thrown.0.is_empty() {
                let mut exceptional = Box::new(state.clone());
                exceptional.apply(&context, site, thrown, false);
                step.exception = Some(exceptional);
            }
        }
        if let Some(heap) = answer.result.as_ref().map(|_| &answer.heap).or_else(|| answer.thrown.as_ref().filter(|_| asynchronous)) {
            state.apply(&context, site, heap, false);
        } else {
            return Step { normal: asynchronous, ..step };
        }
        if let Some(to) = source.ops[site.op as usize].defines() {
            let mut why = vec![site];
            for &reason in &answer.returned_by {
                if !why.contains(&reason) {
                    why.push(reason);
                }
            }
            if asynchronous {
                state.set(to, Value::Unknown, why);
                state.promises.insert(to, context);
            } else {
                state.set(to, answer.result.clone().unwrap_or_default(), why);
            }
        }
        step
    }
}

struct Call {
    id: FunctionId,
    enclosing: Option<Site>,
    receiver: Value,
    args: Vec<Value>,
    open_tail: bool,
    later: bool,
}

struct Step {
    normal: bool,
    throws: bool,
    exception: Option<Box<State>>,
}

impl Step {
    const NORMAL: Self = Self { normal: true, throws: false, exception: None };
}

/// Only caller-visible writes and objects escaping through a result survive the frame.
fn output_heap(context: &Context, heap: &Heap, result: Option<&Value>) -> Heap {
    let mut roots: BTreeSet<_> = context.args.values().filter_map(object).chain(result.and_then(object)).collect();
    for (root, fields) in &context.heap.0 {
        roots.insert(root.clone());
        for version in fields.values() {
            roots.extend(object(&version.value));
        }
    }
    for root in heap.0.keys() {
        if matches!(root, Root::Module(_) | Root::Global)
            || (matches!(root, Root::Closure(..)) && matches!(result, Some(Value::Function(..) | Value::Object(_))))
        {
            roots.insert(root.clone());
        }
    }
    // The input remains available on the context. Retaining it again on both normal
    // and exceptional exits multiplies storage for every read-only helper.
    let mut writes = heap.reachable(roots);
    writes.0.retain(|root, fields| {
        let Some(old) = context.heap.0.get(root) else {
            return !fields.is_empty();
        };
        if Arc::ptr_eq(old, fields) {
            return false;
        }
        let mut diff = BTreeMap::new();
        for (sel, ver) in fields.iter() {
            if old.get(sel) != Some(ver) {
                diff.insert(sel.clone(), ver.clone());
            }
        }
        if diff.is_empty() {
            false
        } else {
            *fields = Arc::new(diff);
            true
        }
    });
    writes
}

fn object(value: &Value) -> Option<Root> {
    if let Value::Object(root) = value { Some(root.clone()) } else { None }
}

fn type_of(program: &Program, case: &mut Case, value: &Value) -> Option<&'static str> {
    if let Value::Object(Root::Allocation(site, _)) = value {
        case.inspected.insert(site.body);
    }
    Some(match value {
        Value::Unknown => return None,
        Value::Undefined | Value::Absent => "undefined",
        Value::Text(_) => "string",
        Value::Number(_) => "number",
        Value::Bool(_) => "boolean",
        Value::Function(..) => "function",
        Value::Object(Root::Allocation(site, _))
            if let Some(flow) = site.body.flow(program)
                && let Op::Alloc { kind: AllocKind::Class, to } = flow.ops[site.op as usize]
                && flow.locals[to as usize].tag == TyTag::Function =>
        {
            "function"
        }
        Value::Object(_) | Value::Null => "object",
    })
}

fn method(state: &State, receiver: &Value, name: &str) -> Value {
    let Some(root) = object(receiver) else { return Value::Unknown };
    state.heap.read(&Place(root, Selector::Field(name.into())))
}

fn timing(cx: &interp::Cx, at: u32, i: usize) -> Option<Invoked> {
    match interp::resolve(cx, at) {
        interp::Target::Function { summary, .. } => Some(summary.param(i)?.invoked),
        interp::Target::Platform(row) => {
            let bit = 1u8.checked_shl(i as u32)?;
            Some(Invoked { now: row.now & bit != 0, later: row.later & bit != 0, result_dropped: false })
        }
        interp::Target::Unknown => None,
    }
}

fn span(program: &Program, at: Site) -> Span {
    at.body.flow(program).expect("solved body").spans[at.op as usize]
}

mod paths;
pub use paths::findings;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{Filters, Policy};
    use crate::finding::Finding;
    use crate::snapshot::Snapshot;

    fn build(caller: &str, exports: &str, previous: Option<&Program>) -> (Program, Vec<Finding>) {
        let snapshot = Snapshot::from_texts(&[
            ("entry.ts", caller),
            ("barrel.ts", exports),
            ("read.ts", "import { get } from './get'\nexport function read(x: any) { return get(x)!.name }"),
            ("get.ts", "export function get(x: any) { return x.user }"),
            ("other.ts", "export const independent = () => 1"),
        ]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let changed = std::collections::BTreeSet::new();
        super::super::build_from(&snapshot, &policy, previous.map(|base| (base, &changed))).unwrap()
    }

    #[test]
    fn removing_an_export_or_changing_a_caller_withdraws_stale_answers() {
        let bad = "import { read } from './barrel'\nread({})";
        let good = "import { read } from './barrel'\nread({user:{name:'ok'}})";
        let star = "export * from './read'";
        let (mut previous, _) = build(bad, "export {}", None);
        for (caller, barrel, faults) in [(bad, star, 1), (good, star, 0), (bad, star, 1), (bad, "export {}", 0)] {
            let (next, incremental) = build(caller, barrel, Some(&previous));
            let (cold, raw) = build(caller, barrel, None);
            assert_eq!(findings(&next, &mut Vec::new()).len(), faults);
            assert_eq!(next.summaries, cold.summaries);
            assert_eq!(next.calls.semantics.cases, cold.calls.semantics.cases);
            assert_eq!(format!("{incremental:?}").as_bytes(), format!("{raw:?}").as_bytes());
            let other = next.file(&crate::model::RepoPath::new("other.ts")).unwrap();
            let key = Context::root(Body::Module(other));
            assert!(Arc::ptr_eq(&previous.calls.semantics.cases[&key], &next.calls.semantics.cases[&key]));
            previous = next;
        }
    }

    #[test]
    fn changing_one_caller_keeps_the_other_callers_answer_and_withdraws_orphans() {
        let run = |entry: &str, previous: Option<&Program>| {
            let snapshot = Snapshot::from_texts(&[
                ("read.ts", "export function read(x: any) { return x.user.name }"),
                ("first.ts", entry),
                ("second.ts", "import { read } from './read'\nread({user: {name: 'second'}})"),
            ]);
            let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
            let changes = BTreeSet::new();
            super::super::build_from(&snapshot, &policy, previous.map(|p| (p, &changes))).unwrap()
        };
        let bad = "import { read } from './read'\nread({})";
        let good = "import { read } from './read'\nread({user: {name: 'first'}})";
        let (mut previous, _) = run(bad, None);
        let (warm, _) = run(bad, Some(&previous));
        assert!(Arc::ptr_eq(&previous.calls.semantics, &warm.calls.semantics));
        let sibling = previous.file(&crate::model::RepoPath::new("second.ts")).unwrap();
        let key = previous.calls.semantics.cases.keys().find(|c| c.entry.is_some_and(|s| s.body == Body::Module(sibling))).unwrap().clone();
        for (input, faults) in [(good, 0), (bad, 1), ("export {}", 0), (bad, 1)] {
            let (incremental, reports) = run(input, Some(&previous));
            let (cold, expected) = run(input, None);
            assert_eq!(findings(&incremental, &mut Vec::new()).len(), faults);
            assert_eq!(incremental.summaries, cold.summaries);
            let model = &incremental.calls.semantics;
            assert_eq!(model.cases, cold.calls.semantics.cases);
            assert_eq!(model.may_throw, cold.calls.semantics.may_throw);
            assert_eq!(model.unresolved_exits, cold.calls.semantics.unresolved_exits);
            assert_eq!(format!("{reports:?}"), format!("{expected:?}"));
            assert!(Arc::ptr_eq(&previous.calls.semantics.cases[&key], &model.cases[&key]));
            previous = incremental;
        }
    }

    #[test]
    fn an_unchanged_dynamic_call_rechecks_a_replaced_callback_and_its_captures() {
        let run = |callback: &str, previous: Option<&Program>| {
            let snapshot = Snapshot::from_texts(&[
                ("entry.ts", "import { run } from './run'\nimport { factory } from './callbacks'\nrun(factory())"),
                ("run.ts", "export function run(f: () => any) { return f().name }"),
                ("callbacks.ts", callback),
            ]);
            let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
            let changes = BTreeSet::new();
            super::super::build_from(&snapshot, &policy, previous.map(|p| (p, &changes))).unwrap()
        };
        let lexical = "export function factory() { const item = {name: 'yes'}; return () => item }";
        let missing = "export function factory() { const item = {name: 'yes'}; return () => null }";
        let (mut previous, _) = run(lexical, None);
        for text in [missing, lexical, missing] {
            let (next, warm) = run(text, Some(&previous));
            let (cold, raw) = run(text, None);
            assert_eq!(findings(&cold, &mut Vec::new()).len(), usize::from(text == missing));
            assert_eq!(next.summaries, cold.summaries);
            assert_eq!(next.calls.semantics.cases, cold.calls.semantics.cases);
            assert_eq!(format!("{warm:?}"), format!("{raw:?}"));
            previous = next;
        }
    }

    #[test]
    fn a_read_only_closure_stores_only_the_cells_it_can_observe_and_no_writeback() {
        let locals = (0..40).map(|i| format!("const v{i} = {{ n: {i} }};")).collect::<String>();
        let others = (0..39).map(|i| format!("v{i}")).collect::<Vec<_>>().join(",");
        let caller = format!(
            "function run() {{ {locals} function sibling() {{ return [{others}] }}
             function finalCell() {{ return v39.n }} function readCell() {{ return finalCell() }}
             return readCell() }} run()"
        );
        let (program, _) = build(&caller, "export {}", None);
        let mut checked = BTreeSet::new();
        for (context, case) in &program.calls.semantics.cases {
            let Body::Function(id) = context.body else { continue };
            let Some(name @ ("readCell" | "finalCell")) = program.function(id).name.as_deref() else { continue };
            assert_eq!(case.result, Some(Value::Number(39f64.to_bits())));
            // readCell also holds its sibling's function binding.
            let data = context.heap.values().filter(|v| !matches!(v.value, Value::Function(..)));
            assert_eq!(data.count(), 2);
            assert!(case.heap.is_empty());
            checked.insert(name);
        }
        assert_eq!(checked, BTreeSet::from(["finalCell", "readCell"]));
    }
}
