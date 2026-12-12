//! React's render and hook semantics, read from the lowered bodies of each component and custom hook
//! and of every function written inside it: when each closure runs (during render, in an effect, or
//! later from a timer, listener or promise reaction), and where each value comes from (a state cell,
//! the props, a ref, an object this render made, state outside the component). Components, cells and
//! effects come from the front's facts; what a callee does, from `Program.summaries` and the platform
//! table. DOM event misuse is read the same way in every function.

use super::interp::{self, Cx, Domain, State, Target};
use super::platform::{self, Returns};
use crate::finding::{Finding, Span, TraceStep};
use crate::model::{
    AllocKind, BinOp, CalleeRef, Component, Effects, FileFacts, FileId, FileKind, FlowFinding, FlowKind, FunctionId, Key, Local,
    MutationKind, Op, Origin, Piece, Program, Slot, Term, Trace, TyTag, UnOp,
};
use crate::rules::Rule;
use std::collections::{BTreeMap, BTreeSet};

/// The findings of `kind`, as `rule`'s.
pub fn emit(program: &Program, kind: FlowKind, rule: &'static Rule, out: &mut Vec<Finding>) {
    for found in report(program, kind) {
        let function = program.function(found.function);
        let path = program.function_path(found.function);
        let mut finding = Finding::new(rule, path, found.span, &function.anchor, &found.message, found.message.clone());
        finding.trace = found.trace.steps;
        out.push(finding);
    }
}

/// What the program's components (for `InvalidDomEventUsage`, all its functions) prove of `kind`.
pub fn report(program: &Program, kind: FlowKind) -> Vec<FlowFinding> {
    let mut out = Vec::new();
    for (file, facts) in program.files.iter().enumerate().filter(|(_, f)| f.kind == FileKind::Source) {
        if kind == FlowKind::InvalidDomEventUsage {
            dom_events(program, file, &mut out);
            continue;
        }
        for component in &facts.components {
            let tree = Tree::new(program, file, component);
            match kind {
                FlowKind::DirectStateOrPropMutation => tree.mutations(&mut out),
                FlowKind::RenderPhaseImpurityOrRefAccess => tree.impurities(&mut out),
                FlowKind::StaleStateInDeferredCallback => tree.stale_reads(&mut out),
                FlowKind::UnstableDepEffectLoop => tree.effect_loops(&mut out),
                _ => {}
            }
        }
    }
    let mut seen = BTreeSet::new();
    out.retain(|f| seen.insert((f.function, f.span.start, f.span.end, f.message.clone())));
    out
}

/// What a value may be, joined over every assignment of its local.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Val {
    /// Bit `c`: cell `c`'s value, or an object reached through its fields.
    state: u32,
    /// Bit `c`: cell `c`'s value itself.
    own: u32,
    /// Bit `c`: computed from cell `c`'s value.
    reads: u32,
    /// Bit `c`: the setter of cell `c`.
    setter: u32,
    /// Bit `c`: the `[value, setter]` pair of cell `c`.
    pair: u32,
    /// The props object, or an object reached through its fields.
    prop: bool,
    /// Computed from what the render was given: props, state, a hook's result.
    input: bool,
    /// Bit `r`: the component's `r`-th ref object.
    refs: u32,
    /// A new object, array or function each time the code runs.
    fresh: bool,
    /// State that outlives the render: module-level, global, or captured from an enclosing function.
    outer: bool,
    /// The function it is: its index in the file's functions plus one; `MANY` when it may be several.
    func: u32,
}

const MANY: u32 = u32::MAX;

impl Val {
    fn join(self, b: Val) -> Val {
        Val {
            state: self.state | b.state,
            own: self.own | b.own,
            reads: self.reads | b.reads,
            setter: self.setter | b.setter,
            pair: self.pair | b.pair,
            prop: self.prop || b.prop,
            input: self.input || b.input,
            refs: self.refs | b.refs,
            fresh: self.fresh || b.fresh,
            outer: self.outer || b.outer,
            func: match (self.func, b.func) {
                (0, f) | (f, 0) => f,
                (f, g) if f == g => f,
                _ => MANY,
            },
        }
    }

    /// What reading one of its fields gives: part of the same state or props.
    fn field(self) -> Val {
        Val { state: self.state, reads: self.reads, prop: self.prop, input: self.input, outer: self.outer, ..Val::default() }
    }

    /// A primitive computed from it.
    fn derived(self) -> Val {
        Val { reads: self.reads, input: self.input, ..Val::default() }
    }

    fn closure(self) -> Option<usize> {
        (self.func != 0 && self.func != MANY).then(|| self.func as usize - 1)
    }
}

/// When a function runs, relative to the component's render.
const RENDER: u8 = 1;
const EFFECT: u8 = 1 << 1;
const LATER: u8 = 1 << 2;

/// Rounds of the per-body value pass; values only grow, so this bounds loops that write back.
const ROUNDS: usize = 8;

/// Methods that keep a callback and call it after they return, on receivers the platform table cannot
/// type: a promise's reactions, an event target's or emitter's listeners. Bit `i`: argument `i`.
const LATER_METHODS: &[(&str, u8)] = &[
    ("then", 0b11),
    ("catch", 1),
    ("finally", 1),
    ("addEventListener", 0b10),
    ("addListener", 0b10),
    ("on", 0b10),
    ("once", 0b10),
    ("subscribe", 1),
];

/// The effect that starts a function, by index, and where the function was handed to the timer,
/// listener or promise that calls it; `None` for the effect's own callback.
type Owner = (usize, Option<Span>);

/// A `useEffect` or `useLayoutEffect` call of the component.
struct EffectSite {
    /// The call, an op of the component's own body.
    at: u32,
    span: Span,
    /// The dependency array's elements, locals of the component's body; `None` without an array.
    deps: Option<Vec<Local>>,
}

enum When {
    Now,
    Later,
    Effect(usize),
    Never,
}

/// One component or custom hook and every function written inside it.
struct Tree<'p> {
    program: &'p Program,
    facts: &'p FileFacts,
    first: FunctionId,
    component: &'p Component,
    /// The tree's functions by index in the file, each with its context; the component first.
    members: Vec<(usize, Cx<'p>)>,
    /// Per member, what each of its locals may hold.
    values: BTreeMap<usize, Vec<Val>>,
    /// Per member, when it runs: `RENDER`, `EFFECT`, `LATER`; none for a handler.
    roles: BTreeMap<usize, u8>,
    /// Per member that runs in an effect or later: what starts it.
    owner: BTreeMap<usize, Owner>,
    effects: Vec<EffectSite>,
    /// Per cell, the tag of its initial value: an `Array`, `Map`, `Set` or plain object; else `Unknown`.
    cell_tags: Vec<TyTag>,
    /// The component's `useRef` calls, ops of its own body, at most 32.
    refs: Vec<u32>,
}

impl<'p> Tree<'p> {
    fn new(program: &'p Program, file: FileId, component: &'p Component) -> Self {
        let facts = &program.files[file];
        let first = program.calls.functions.partition_point(|(f, _)| *f < file);
        let root = component.function;
        let inside = |index: usize| {
            let mut parent = facts.functions[index].parent;
            while let Some(p) = parent {
                if p == root {
                    return true;
                }
                parent = facts.functions[p].parent;
            }
            false
        };
        let members = std::iter::once(root)
            .chain((root + 1..facts.functions.len()).take_while(|i| inside(*i)))
            .filter_map(|index| Cx::new(program, &program.summaries, first + index).filter(|cx| !cx.body.opaque).map(|cx| (index, cx)))
            .collect();
        let mut tree = Tree {
            program,
            facts,
            first,
            component,
            members,
            values: BTreeMap::new(),
            roles: BTreeMap::new(),
            owner: BTreeMap::new(),
            effects: Vec::new(),
            cell_tags: Vec::new(),
            refs: Vec::new(),
        };
        if tree.members.first().is_none_or(|(index, _)| *index != root) {
            tree.members.clear();
            return tree;
        }
        tree.read_root();
        for i in 0..tree.members.len() {
            let values = tree.evaluate(i);
            tree.values.insert(tree.members[i].0, values);
        }
        tree.assign_roles();
        tree
    }

    fn root(&self) -> &Cx<'p> {
        &self.members[0].1
    }

    /// The cells' initial values and the effects' dependency arrays, from the component's own body.
    fn read_root(&mut self) {
        let cx = self.root();
        let body = cx.body;
        let tags = self
            .component
            .cells
            .iter()
            .take(32)
            .map(|cell| {
                let Some(Op::Call { args, .. }) = call_at(cx, cell.span).map(|at| &body.ops[at as usize]) else { return TyTag::Unknown };
                let Some(def) = args.first().and_then(|a| cx.defs[a.value as usize]) else { return TyTag::Unknown };
                match &body.ops[def as usize] {
                    Op::Alloc { kind: AllocKind::Array, .. } => TyTag::Array,
                    Op::Alloc { kind: AllocKind::Object, .. } => TyTag::PlainObject,
                    Op::Call { new: true, .. } => match interp::resolve(cx, def) {
                        Target::Platform(row) => row.tag,
                        _ => TyTag::Unknown,
                    },
                    _ => TyTag::Unknown,
                }
            })
            .collect();
        let effects = self
            .component
            .effects
            .iter()
            .filter_map(|effect| {
                let at = call_at(cx, effect.span)?;
                let Op::Call { args, .. } = &body.ops[at as usize] else { return None };
                let deps = args.get(1).filter(|a| !a.spread).and_then(|a| {
                    let def = cx.defs[a.value as usize]?;
                    let Op::Alloc { to, kind: AllocKind::Array, .. } = body.ops[def as usize] else { return None };
                    let stores = body.ops.iter().filter_map(|op| match op {
                        Op::Store { base, key: Key::Index(_), from } if *base == to => Some(*from),
                        _ => None,
                    });
                    Some(stores.collect())
                });
                Some(EffectSite { at, span: effect.span, deps })
            })
            .collect();
        let refs = (0..body.ops.len() as u32)
            .filter(|at| matches!(body.ops[*at as usize], Op::Call { .. }) && call_name(cx, *at) == Some("useRef"));
        self.refs = refs.take(32).collect();
        self.cell_tags = tags;
        self.effects = effects;
    }

    /// The values of member `i`'s locals: one pass over its ops per round, joining each definition.
    fn evaluate(&self, i: usize) -> Vec<Val> {
        let (index, cx) = &self.members[i];
        let body = cx.body;
        let mut values = vec![Val::default(); body.locals.len()];
        if i == 0 {
            for (p, value) in values.iter_mut().enumerate().take(usize::from(body.params)) {
                *value = Val { input: true, prop: p == 0 && !self.component.hook, ..Val::default() };
            }
        }
        for _ in 0..ROUNDS {
            let mut changed = false;
            for (at, op) in body.ops.iter().enumerate() {
                let Some(to) = op.defines() else { continue };
                let value = self.transfer(cx, *index, at as u32, op, &values);
                let joined = values[to as usize].join(value);
                if joined != values[to as usize] {
                    values[to as usize] = joined;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        values
    }

    fn transfer(&self, cx: &Cx, index: usize, at: u32, op: &Op, values: &[Val]) -> Val {
        let v = |l: Local| values[l as usize];
        match op {
            Op::Alloc { .. } => Val { fresh: true, ..Val::default() },
            Op::Closure { function, .. } => Val { fresh: true, func: *function as u32 + 1, ..Val::default() },
            Op::Copy { from, .. } | Op::Assert { from, .. } => v(*from),
            Op::Load { base, key, .. } => {
                let base = v(*base);
                match key {
                    Key::Index(0) if base.pair != 0 => {
                        Val { state: base.pair, own: base.pair, reads: base.pair, input: true, ..Val::default() }
                    }
                    Key::Index(1) if base.pair != 0 => Val { setter: base.pair, ..Val::default() },
                    _ => base.field(),
                }
            }
            Op::Iterate { of, .. } => v(*of).field(),
            Op::LoadOuter { slot, .. } => self.outer(slot),
            Op::Unary { a, .. } => v(*a).derived(),
            Op::Binary { a, b, .. } => v(*a).derived().join(v(*b).derived()),
            Op::Concat { parts, .. } => parts
                .iter()
                .filter_map(|p| if let Piece::Hole(h) = p { Some(v(*h).derived()) } else { None })
                .fold(Val::default(), Val::join),
            Op::Spread { from, .. } => v(*from).derived(),
            Op::Call { .. } => self.call(cx, index, at, op, values),
            Op::Const { .. } | Op::Await { .. } | Op::Yield { .. } | Op::Catch { .. } | Op::Delete { .. } => Val::default(),
            Op::Store { .. } | Op::StoreOuter { .. } => Val::default(),
        }
    }

    /// A captured variable has the value its own function gave it; anything else outlives the render.
    fn outer(&self, slot: &Slot) -> Val {
        match slot {
            Slot::Captured { function, local } => match self.values.get(function) {
                Some(values) => values.get(*local as usize).copied().unwrap_or_default(),
                None if self.is_member(*function) => Val::default(),
                None => Val { outer: true, ..Val::default() },
            },
            Slot::Module(_) | Slot::Global(_) | Slot::Import { .. } => Val { outer: true, ..Val::default() },
        }
    }

    fn call(&self, cx: &Cx, index: usize, at: u32, op: &Op, values: &[Val]) -> Val {
        let Op::Call { this, args, .. } = op else { return Val::default() };
        let v = |l: Local| values[l as usize];
        let positional = |i: u8| args.iter().take_while(|a| !a.spread).nth(usize::from(i)).map_or(Val::default(), |a| v(a.value));
        let passed = || args.iter().map(|a| v(a.value)).chain(this.map(v)).fold(Val::default(), |acc, x| acc.join(x.derived()));
        if index == self.component.function
            && let Some(cell) = self.component.cells.iter().take(32).position(|c| same(c.span, cx.body.spans[at as usize]))
        {
            return Val { pair: 1 << cell, input: true, ..Val::default() };
        }
        if let Some(name) = call_name(cx, at)
            && hook(name)
        {
            let refs = if index == self.component.function && name == "useRef" {
                self.refs.iter().position(|r| *r == at).map_or(0, |r| 1 << r)
            } else {
                0
            };
            return Val { input: true, refs, ..Val::default() };
        }
        match interp::resolve(cx, at) {
            Target::Platform(row) => match row.returns {
                Returns::Fresh => Val { fresh: true, ..passed() },
                Returns::Receiver => this.map_or(Val::default(), v),
                Returns::Arg(i) => positional(i),
                Returns::Other => passed(),
            },
            Target::Function { summary, .. } => match summary.ret.origin {
                Origin::Fresh => Val { fresh: true, ..passed() },
                Origin::Param(i) => positional(i),
                Origin::ParamField(i) => positional(i).field(),
                _ => passed(),
            },
            // `f.bind(x)` makes a new function each time.
            Target::Unknown if this.is_some() && call_name(cx, at) == Some("bind") => Val { fresh: true, ..Val::default() },
            Target::Unknown => Val::default(),
        }
    }

    fn is_member(&self, index: usize) -> bool {
        self.members.iter().any(|(i, _)| *i == index)
    }

    /// When each member runs: the component during render, each closure as its callee says,
    /// propagated until nothing changes.
    fn assign_roles(&mut self) {
        self.roles.insert(self.component.function, RENDER);
        for _ in 0..=self.members.len() {
            let mut given: Vec<(usize, u8, Option<Owner>)> = Vec::new();
            for (index, cx) in &self.members {
                let roles = self.role(*index);
                let owner = self.owner.get(index).copied();
                let values = &self.values[index];
                for (at, op) in cx.body.ops.iter().enumerate() {
                    let Op::Call { args, .. } = op else { continue };
                    if let Some(k) = callee(cx, at as u32, values).closure() {
                        given.push((k, roles, owner));
                    }
                    for (i, arg) in args.iter().take_while(|a| !a.spread).enumerate() {
                        let Some(k) = values[arg.value as usize].closure() else { continue };
                        match self.when(cx, *index, at as u32, i) {
                            When::Now => given.push((k, roles, owner)),
                            When::Later => given.push((k, LATER, owner.map(|(e, _)| (e, Some(cx.body.spans[at]))))),
                            When::Effect(e) => given.push((k, EFFECT, Some((e, None)))),
                            When::Never => {}
                        }
                    }
                }
            }
            let mut changed = false;
            for (k, roles, owner) in given {
                let entry = self.roles.entry(k).or_insert(0);
                if *entry | roles != *entry {
                    *entry |= roles;
                    changed = true;
                }
                if let Some(owner) = owner
                    && !self.owner.contains_key(&k)
                {
                    self.owner.insert(k, owner);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }

    /// When the callee of the call at `at` runs its argument `arg`.
    fn when(&self, cx: &Cx, index: usize, at: u32, arg: usize) -> When {
        if index == self.component.function
            && arg == 0
            && let Some(e) = self.effects.iter().position(|e| e.at == at)
        {
            return When::Effect(e);
        }
        if let Some(name) = call_name(cx, at)
            && hook(name)
        {
            // A memo's factory and a cell's initializer run during render; other hooks keep the function.
            return match (name, arg) {
                ("useMemo", 0) | ("useState", 0) | ("useReducer", 2) => When::Now,
                _ => When::Never,
            };
        }
        let Op::Call { this, .. } = &cx.body.ops[at as usize] else { return When::Never };
        let bit = |mask: u8| arg < 8 && mask & (1 << arg) != 0;
        match interp::resolve(cx, at) {
            Target::Platform(row) if bit(row.later) => When::Later,
            Target::Platform(row) if bit(row.now) => When::Now,
            Target::Platform(_) => When::Never,
            Target::Function { summary, .. } => match summary.param(arg) {
                Some(p) if p.invoked.later => When::Later,
                Some(p) if p.invoked.now => When::Now,
                _ => When::Never,
            },
            Target::Unknown => match call_name(cx, at) {
                Some(name) if this.is_some() && LATER_METHODS.iter().any(|(m, mask)| *m == name && bit(*mask)) => When::Later,
                _ => When::Never,
            },
        }
    }

    fn role(&self, index: usize) -> u8 {
        self.roles.get(&index).copied().unwrap_or(0)
    }

    fn cell_name(&self, cell: usize) -> &str {
        &self.component.cells[cell].name
    }

    fn setter_name(&self, cell: usize) -> &str {
        self.component.cells[cell].setter.as_deref().unwrap_or("its setter")
    }

    fn step(&self, span: Span, note: String) -> TraceStep {
        TraceStep { path: self.facts.path.clone(), span, note }
    }

    fn finding(&self, kind: FlowKind, index: usize, span: Span, message: String, steps: Vec<TraceStep>) -> FlowFinding {
        let trace = Trace { steps: steps.into_iter().take(Trace::MAX_STEPS).collect(), input: None };
        FlowFinding { kind, function: self.first + index, span, message, trace }
    }

    // `direct-state-or-prop-mutation`.

    /// A state cell changed in place and then handed to its own setter (React compares by identity and
    /// skips the update), or a cell or a prop changed in place while rendering.
    fn mutations(&self, out: &mut Vec<FlowFinding>) {
        for (index, cx) in &self.members {
            let values = &self.values[index];
            let render = self.role(*index) & RENDER != 0;
            for (at, op) in cx.body.ops.iter().enumerate() {
                let span = cx.body.spans[at];
                for (changed, inside) in self.changes(cx, at as u32, op, values) {
                    let mut steps = vec![self.step(span, "changed in place here".to_string())];
                    steps.extend(inside);
                    if render && changed.prop && !self.component.hook {
                        let message = "a prop is changed in place during render: the parent's object changes under it".to_string();
                        out.push(self.finding(FlowKind::DirectStateOrPropMutation, *index, span, message, steps.clone()));
                    }
                    for cell in bits(changed.state) {
                        let name = self.cell_name(cell);
                        if render {
                            let message = format!("state `{name}` is changed in place during render: React expects it to stay as rendered");
                            out.push(self.finding(FlowKind::DirectStateOrPropMutation, *index, span, message, steps.clone()));
                            continue;
                        }
                        let Some(set) = self.same_object_set(cx, values, at as u32, cell) else { continue };
                        let setter = self.setter_name(cell);
                        let message = format!(
                            "state `{name}` is changed in place, then the same object is passed to `{setter}`: React compares by identity and skips the update"
                        );
                        let mut steps = steps.clone();
                        steps.push(self.step(cx.body.spans[set as usize], format!("`{setter}` gets the same object")));
                        out.push(self.finding(FlowKind::DirectStateOrPropMutation, *index, span, message, steps));
                    }
                }
            }
        }
    }

    /// What the op at `at` changes in place: a store or `delete` through it, a platform method that
    /// changes its receiver or an argument, or a callee whose summary changes its parameter (with the
    /// callee's own write as a trace step).
    fn changes(&self, cx: &Cx, at: u32, op: &Op, values: &[Val]) -> Vec<(Val, Vec<TraceStep>)> {
        let v = |l: Local| values[l as usize];
        match op {
            Op::Store { base, key, .. } | Op::Delete { base, key, .. } if !is_current(cx, key) => vec![(v(*base), Vec::new())],
            Op::Call { this, args, .. } => {
                let mut out = Vec::new();
                let positional = || args.iter().take_while(|a| !a.spread).enumerate();
                match interp::resolve(cx, at) {
                    Target::Platform(row) => {
                        if row.receiver != MutationKind::None
                            && let Some(t) = this
                        {
                            out.push((v(*t), Vec::new()));
                        }
                        if let Some((_, a)) = positional().find(|(i, _)| row.writes_arg == Some(*i as u8)) {
                            out.push((v(a.value), Vec::new()));
                        }
                    }
                    Target::Function { id, summary } => {
                        let inside = |span: Option<Span>| -> Vec<TraceStep> {
                            if id >= self.program.calls.functions.len() {
                                return Vec::new();
                            }
                            let label = self.program.function(id).label();
                            let path = self.program.function_path(id);
                            span.map(|span| TraceStep { path: path.clone(), span, note: format!("`{label}` changes it here") })
                                .into_iter()
                                .collect()
                        };
                        for (i, a) in positional() {
                            if let Some(fact) = summary.param(i)
                                && fact.mutates.kind != MutationKind::None
                            {
                                out.push((v(a.value), inside(fact.mutates.span)));
                            }
                        }
                        if summary.this.mutates.kind != MutationKind::None
                            && let Some(t) = this
                        {
                            out.push((v(*t), inside(summary.this.mutates.span)));
                        }
                    }
                    // A cell's own value has the kind its initial value shows, which types the method.
                    Target::Unknown => {
                        if let (Some(t), Some(name)) = (this, call_name(cx, at)) {
                            let changes = |c: &usize| {
                                let tag = self.cell_tags.get(*c).copied().unwrap_or_default();
                                platform::method(tag, name).is_some_and(|row| row.receiver != MutationKind::None)
                            };
                            let own = bits(v(*t).own).filter(changes).fold(0, |acc, c| acc | 1 << c);
                            if own != 0 {
                                out.push((Val { state: own, own, ..Val::default() }, Vec::new()));
                            }
                        }
                    }
                }
                out
            }
            _ => Vec::new(),
        }
    }

    /// A call of `cell`'s setter that control reaches from op `from` and that passes the cell's object.
    fn same_object_set(&self, cx: &Cx, values: &[Val], from: u32, cell: usize) -> Option<u32> {
        cx.body.ops.iter().enumerate().find_map(|(at, op)| {
            let Op::Call { args, .. } = op else { return None };
            let first = args.first().filter(|a| !a.spread)?;
            let sets = callee(cx, at as u32, values).setter & (1 << cell) != 0 && values[first.value as usize].state & (1 << cell) != 0;
            (sets && reaches(cx, from, at as u32)).then_some(at as u32)
        })
    }

    // `render-phase-impurity-or-ref-access`.

    /// During render: a render input written into state that outlives the render, `ref.current` read
    /// (for anything but a lazy initialization) of a ref a handler or a later callback writes, or a
    /// timer started.
    fn impurities(&self, out: &mut Vec<FlowFinding>) {
        let written = self.refs_written_outside();
        for (index, cx) in self.members.iter().filter(|(index, _)| self.role(*index) & RENDER != 0) {
            let values = &self.values[index];
            let v = |l: Local| values[l as usize];
            for (at, op) in cx.body.ops.iter().enumerate() {
                let message = match op {
                    Op::StoreOuter { slot, from } if v(*from).input && self.outlives(slot) => format!(
                        "`{}` outlives the render and is written from this render's props or state: every render of every instance shares it",
                        slot_name(self.facts, slot)
                    ),
                    Op::Store { base, from, .. } if v(*base).outer && v(*from).input => {
                        "an object that outlives the render is written from this render's props or state: every render of every instance shares it"
                            .to_string()
                    }
                    Op::Load { to, base, key } if v(*base).refs & written != 0 && is_current(cx, key) && !only_tested(cx, *to) => {
                        "`ref.current` is read during render, and a handler or callback writes it: that write renders nothing, so the output is stale"
                            .to_string()
                    }
                    Op::Call { .. } if acquires(cx, at as u32) => {
                        "a timer is started during render: each render starts another, and a render React throws away never clears it"
                            .to_string()
                    }
                    _ => continue,
                };
                out.push(self.finding(FlowKind::RenderPhaseImpurityOrRefAccess, *index, cx.body.spans[at], message, Vec::new()));
            }
        }
    }

    /// The refs whose `current` a handler or a later callback writes, with no state set after it to
    /// render the change: not the render, not an effect.
    fn refs_written_outside(&self) -> u32 {
        let outside = self.members.iter().filter(|(index, _)| {
            let role = self.role(*index);
            role & LATER != 0 || role & (RENDER | EFFECT) == 0
        });
        let mut written = 0;
        for (index, cx) in outside {
            let values = &self.values[index];
            let renders = |from: u32| (0..cx.body.ops.len() as u32).any(|at| callee(cx, at, values).setter != 0 && reaches(cx, from, at));
            for (at, op) in cx.body.ops.iter().enumerate() {
                if let Op::Store { base, key, .. } = op
                    && is_current(cx, key)
                    && !renders(at as u32)
                {
                    written |= values[*base as usize].refs;
                }
            }
        }
        written
    }

    /// Writing `slot` leaks out of the render: module or global state, or a variable of an enclosing
    /// function that is not itself a component.
    fn outlives(&self, slot: &Slot) -> bool {
        match slot {
            Slot::Module(_) | Slot::Global(_) => true,
            Slot::Captured { function, .. } => !self.is_member(*function) && !self.facts.components.iter().any(|c| c.function == *function),
            Slot::Import { .. } => false,
        }
    }

    // `stale-state-in-deferred-callback`.

    /// A timer, listener or promise callback an effect registers that sets a cell from the cell's value,
    /// while the effect's dependencies omit the cell: it sees the value of the render that ran the effect.
    fn stale_reads(&self, out: &mut Vec<FlowFinding>) {
        let Some(render) = self.values.get(&self.component.function) else { return };
        for (index, cx) in self.members.iter().filter(|(index, _)| self.role(*index) & LATER != 0) {
            let Some((e, registered)) = self.owner.get(index).copied() else { continue };
            let effect = &self.effects[e];
            let Some(deps) = &effect.deps else { continue };
            let listed = deps.iter().fold(0, |acc, d| acc | render[*d as usize].reads);
            let values = &self.values[index];
            for (at, op) in cx.body.ops.iter().enumerate() {
                let Op::Call { args, .. } = op else { continue };
                let Some(first) = args.first().filter(|a| !a.spread) else { continue };
                let value = values[first.value as usize];
                let stale = callee(cx, at as u32, values).setter & value.reads & !listed;
                let Some(cell) = bits(stale).next().filter(|_| value.func == 0) else { continue };
                let (name, setter) = (self.cell_name(cell), self.setter_name(cell));
                let span = cx.body.spans[at];
                let message = format!(
                    "`{setter}` is given `{name}` in a callback the effect leaves behind, and the effect's dependencies omit `{name}`: it reads the value of the render that ran the effect"
                );
                let mut steps = vec![self.step(effect.span, format!("the effect does not depend on `{name}`"))];
                steps.extend(registered.map(|span| self.step(span, "registers the callback".to_string())));
                steps.push(self.step(span, format!("sets `{name}` from its old value")));
                out.push(self.finding(FlowKind::StaleStateInDeferredCallback, *index, span, message, steps));
            }
        }
    }

    // `unstable-dep-effect-loop`.

    /// An effect that depends on a value the render creates anew each time and that, on every path,
    /// sets state to a new object or to a value computed from the cell: each run renders again, which
    /// creates a new dependency, which runs the effect again.
    fn effect_loops(&self, out: &mut Vec<FlowFinding>) {
        let root = self.component.function;
        let Some(render) = self.values.get(&root) else { return };
        let root_cx = self.root();
        for (e, effect) in self.effects.iter().enumerate() {
            let Some(deps) = &effect.deps else { continue };
            let Some(fresh) = deps.iter().find(|d| render[**d as usize].fresh) else { continue };
            let callback = self.members.iter().find(|(index, _)| self.owner.get(index).is_some_and(|(o, at)| *o == e && at.is_none()));
            let Some((index, cx)) = callback.filter(|(index, _)| self.role(*index) & EFFECT != 0) else { continue };
            let values = &self.values[index];
            let sets = |at: u32| {
                let Op::Call { args, .. } = &cx.body.ops[at as usize] else { return false };
                let Some(first) = args.first().filter(|a| !a.spread) else { return false };
                let (setter, value) = (callee(cx, at, values).setter, values[first.value as usize]);
                let new_object = value.fresh && value.func == 0;
                let computed = value.reads & setter != 0 && value.own & setter == 0;
                setter != 0 && (new_object || computed)
            };
            let Some(set) = on_every_path(cx, sets) else { continue };
            let dep = name_of(self.facts, root_cx, *fresh).unwrap_or("a dependency");
            let message = format!(
                "the effect depends on `{dep}`, which each render creates anew, and sets state on every run: it runs after every render, forever"
            );
            let created = root_cx.defs[*fresh as usize].map_or(effect.span, |d| root_cx.body.spans[d as usize]);
            let steps = vec![
                self.step(created, format!("`{dep}` is created anew each render")),
                self.step(cx.body.spans[set as usize], "sets state on every run".to_string()),
            ];
            out.push(self.finding(FlowKind::UnstableDepEffectLoop, root, effect.span, message, steps));
        }
    }
}

fn bits(mask: u32) -> impl Iterator<Item = usize> {
    (0..32).filter(move |b| mask & (1 << b) != 0)
}

fn same(a: Span, b: Span) -> bool {
    a.start == b.start && a.end == b.end
}

/// What the callee of the plain call at `at` may be: the value called, or for a call the call graph
/// records, the variable the lowering loaded where the call starts.
fn callee(cx: &Cx, at: u32, values: &[Val]) -> Val {
    let Op::Call { callee, this: None, .. } = &cx.body.ops[at as usize] else { return Val::default() };
    match callee {
        CalleeRef::Value(f) => values[*f as usize],
        CalleeRef::Site(_) => {
            // Every op between the callee's load and the call evaluates an argument, inside the call.
            let start = cx.body.spans[at as usize].start;
            let inside = (0..at as usize).rev().take_while(|i| cx.body.spans[*i].start >= start);
            let loaded = inside.filter(|i| cx.body.spans[*i].start == start).find(|i| matches!(cx.body.ops[*i], Op::LoadOuter { .. }));
            loaded.and_then(|i| cx.body.ops[i].defines()).map_or(Val::default(), |l| values[l as usize])
        }
        CalleeRef::Member { .. } | CalleeRef::Global(_) => Val::default(),
    }
}

/// The call op whose source is exactly `span`.
fn call_at(cx: &Cx, span: Span) -> Option<u32> {
    let mut calls = cx.body.ops.iter().enumerate().filter(|(_, op)| matches!(op, Op::Call { .. }));
    calls.find(|(at, _)| same(cx.body.spans[*at], span)).map(|(at, _)| at as u32)
}

/// The last name of the callee of the call at `at`: `useState` in `React.useState(0)`.
fn call_name<'p>(cx: &Cx<'p>, at: u32) -> Option<&'p str> {
    match &cx.body.ops[at as usize] {
        Op::Call { callee: CalleeRef::Site(site), .. } => cx.function.calls.get(*site as usize).map(|c| c.name.as_str()),
        Op::Call { callee: CalleeRef::Member { key } | CalleeRef::Global(key), .. } => Some(cx.atom(*key)),
        _ => None,
    }
}

/// A hook by the rules of hooks: `use` and a capital letter.
fn hook(name: &str) -> bool {
    name.strip_prefix("use").is_some_and(|rest| rest.starts_with(char::is_uppercase))
}

fn is_current(cx: &Cx, key: &Key) -> bool {
    matches!(key, Key::Static(atom) if cx.atom(*atom) == "current")
}

/// `local` is only tested (`if (ref.current === null)`, `if (!ref.current)`): the lazy initialization
/// React allows during render.
fn only_tested(cx: &Cx, local: Local) -> bool {
    let body = cx.body;
    let used = |l: Local| body.ops.iter().any(|op| op.uses().contains(&l));
    let left = |l: Local| body.blocks.iter().any(|b| matches!(b.term, Term::Return(Some(r)) | Term::Throw(r) if r == l));
    let branched = |l: Local| body.blocks.iter().any(|b| matches!(b.term, Term::Branch { on, .. } if on == l));
    let tests = body.ops.iter().filter(|op| op.uses().contains(&local)).all(|op| match *op {
        Op::Binary { to, op: BinOp::Eq | BinOp::NotEq | BinOp::StrictEq | BinOp::StrictNotEq, .. }
        | Op::Unary { to, op: UnOp::Not, .. } => !used(to) && !left(to) && branched(to),
        _ => false,
    });
    tests && !left(local)
}

/// The call at `at` starts a timer: its platform row or its callee's summary acquires one.
fn acquires(cx: &Cx, at: u32) -> bool {
    match interp::resolve(cx, at) {
        Target::Platform(row) => row.effects.has(Effects::ACQUIRES),
        Target::Function { summary, .. } => summary.effects.has(Effects::ACQUIRES),
        Target::Unknown => false,
    }
}

fn slot_name<'f>(facts: &'f FileFacts, slot: &Slot) -> &'f str {
    let atom = |a: u32| facts.atoms[a as usize].as_str();
    match slot {
        Slot::Module(a) | Slot::Global(a) | Slot::Import { name: a, .. } => atom(*a),
        Slot::Captured { function, local } => {
            let body = facts.flows.get(*function).and_then(Option::as_ref);
            body.and_then(|b| b.locals.get(*local as usize)).and_then(|l| l.name).map_or("a variable", atom)
        }
    }
}

/// The name of a local, following temporaries back to the variable they copy.
fn name_of<'f>(facts: &'f FileFacts, cx: &Cx, local: Local) -> Option<&'f str> {
    let mut local = local;
    for _ in 0..4 {
        if let Some(name) = cx.body.locals[local as usize].name {
            return Some(facts.atoms[name as usize].as_str());
        }
        match cx.defs[local as usize].map(|d| &cx.body.ops[d as usize]) {
            Some(Op::Copy { from, .. }) => local = *from,
            _ => return None,
        }
    }
    None
}

/// The block holding op `at`.
fn block_of(cx: &Cx, at: u32) -> usize {
    cx.body.blocks.iter().position(|b| b.ops.contains(&at)).unwrap_or(0)
}

/// Control reaches op `to` after op `from`: later in the same block, or along normal and unwind edges.
fn reaches(cx: &Cx, from: u32, to: u32) -> bool {
    let body = cx.body;
    let (start, goal) = (block_of(cx, from), block_of(cx, to));
    if start == goal && from < to {
        return true;
    }
    let next = |b: usize| body.successors(b as u32).map(|s| s as usize).chain(body.blocks[b].unwind.map(|u| u as usize));
    let mut seen = vec![false; body.blocks.len()];
    let mut work: Vec<usize> = next(start).collect();
    while let Some(b) = work.pop() {
        if b == goal {
            return true;
        }
        if !std::mem::replace(&mut seen[b], true) {
            work.extend(next(b));
        }
    }
    false
}

/// The first op where `holds`, when every normal path from the entry to a `return` passes such an op.
fn on_every_path(cx: &Cx, holds: impl Fn(u32) -> bool) -> Option<u32> {
    let body = cx.body;
    let n = body.blocks.len();
    let has: Vec<bool> = body.blocks.iter().map(|b| b.ops.clone().any(&holds)).collect();
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (b, _) in &body.order {
        for s in body.successors(*b) {
            preds[s as usize].push(*b as usize);
        }
    }
    // The greatest fixed point: a block is covered on entry when every predecessor is covered on exit.
    let mut covered = vec![true; n];
    covered[0] = false;
    for _ in 0..=n {
        let mut changed = false;
        for (b, _) in body.order.iter().skip(1) {
            let b = *b as usize;
            let value = preds[b].iter().all(|p| covered[*p] || has[*p]);
            if value != covered[b] {
                covered[b] = value;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut returns = body.order.iter().map(|(b, _)| *b as usize).filter(|b| matches!(body.blocks[*b].term, Term::Return(_))).peekable();
    returns.peek()?;
    if !returns.all(|b| covered[b] || has[b]) {
        return None;
    }
    (0..body.ops.len() as u32).find(|at| holds(*at))
}

// `invalid-dom-event-usage`.

/// In every function of the file: a listener removed with a function made on the spot, which was never
/// added; and `currentTarget` read from a parameter after an `await`, when the event has finished
/// dispatching and the browser has set it to `null`.
fn dom_events(program: &Program, file: FileId, out: &mut Vec<FlowFinding>) {
    let facts = &program.files[file];
    let first = program.calls.functions.partition_point(|(f, _)| *f < file);
    for (index, function) in facts.functions.iter().enumerate() {
        let id = first + index;
        let Some(cx) = Cx::new(program, &program.summaries, id).filter(|cx| !cx.body.opaque) else { continue };
        let mut found = |at: u32, message: String| {
            let span = cx.body.spans[at as usize];
            out.push(FlowFinding { kind: FlowKind::InvalidDomEventUsage, function: id, span, message, trace: Trace::default() });
        };
        for (at, op) in cx.body.ops.iter().enumerate() {
            let Op::Call { this: Some(_), args, .. } = op else { continue };
            if !matches!(call_name(&cx, at as u32), Some("removeEventListener" | "removeListener")) {
                continue;
            }
            let Some(listener) = args.get(1).filter(|a| !a.spread) else { continue };
            let made = match cx.defs[listener.value as usize].map(|d| (d, &cx.body.ops[d as usize])) {
                Some((_, Op::Closure { .. })) => "a function written in the call",
                Some((d, Op::Call { this: Some(_), .. })) if call_name(&cx, d) == Some("bind") => "a new function from `bind`",
                _ => continue,
            };
            found(at as u32, format!("the listener removed is {made}, never the one added: nothing is removed"));
        }
        if function.is_async {
            let mut epochs = Epochs { reads: Vec::new() };
            interp::run(&cx, &mut epochs, true);
            for at in epochs.reads {
                found(at, "`currentTarget` is read after an `await`: the event has finished dispatching, so it is `null`".to_string());
            }
        }
    }
}

/// Whether some path into an op has suspended; the reads of a parameter's `currentTarget` after one.
struct Epochs {
    reads: Vec<u32>,
}

impl Domain for Epochs {
    type Value = ();
    type Extra = bool;

    fn entry(&self, _: &Cx, _: Local) {}
    fn silent(&self) {}
    fn join(&self, _: &(), _: &()) {}
    fn join_extra(&self, into: &mut bool, other: &bool) {
        *into |= *other;
    }
    fn transfer(&mut self, _: &Cx, _: u32, op: &Op, state: &mut State<Self>) {
        if matches!(op, Op::Await { .. } | Op::Yield { .. }) {
            state.extra = true;
        }
    }
    fn call(&mut self, _: &Cx, _: u32, _: &Op, _: &Target, _: &mut State<Self>) {}
    fn report(&mut self, cx: &Cx, at: u32, op: &Op, state: &State<Self>) {
        if let Op::Load { base, key: Key::Static(key), .. } = op
            && state.extra
            && cx.atom(*key) == "currentTarget"
            && parameter(cx, *base)
        {
            self.reads.push(at);
        }
    }
}

/// `local` is one of the function's parameters, or a copy of one.
fn parameter(cx: &Cx, local: Local) -> bool {
    let mut local = local;
    for _ in 0..4 {
        if local < Local::from(cx.body.params) {
            return true;
        }
        match cx.defs[local as usize].map(|d| &cx.body.ops[d as usize]) {
            Some(Op::Copy { from, .. } | Op::Assert { from, .. }) => local = *from,
            _ => return false,
        }
    }
    false
}
