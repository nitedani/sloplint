//! Runtime operations with import or implementation evidence. An operation belongs to a site,
//! so two calls of the same wrapper still consume two slots.
use crate::finding::Span;
use crate::flow::platform::{
    self,
    transfer::{self, Input, Options, Transfer},
};
use crate::model::{
    BinOp, Call, Callee, CalleeRef, Const, Effects, ExportSource, FileId, FlowBody, FunctionId, Key, Local, Op, Owner, Program, RefTarget,
    RepoPath, Resolution, Slot, Summary, Term, TyTag, UnOp,
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Operation {
    EnterRepeatedOwner,
    OccupyOrderedSlot,
    ReadDependency,
    Subscribe,
    RegisterCleanup,
    ScheduleWork,
    CompareIdentity,
    Publish,
    Dispose,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Timing {
    Inline,
    Deferred,
    OnDispose,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Scope {
    Render,
    Tracking,
    Owner,
    Instance,
    Resource,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Cardinality {
    Once,
    Repeated,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Evidence {
    Dispatcher { package: String, export: String },
    Implementation,
    Platform(&'static str),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Boundary {
    pub origin: (RepoPath, Span),
    pub version: Option<String>,
    pub receiver: Option<Local>,
    pub operation: Operation,
    pub timing: Timing,
    pub scope: Scope,
    pub cardinality: Cardinality,
    pub evidence: Evidence,
}

/// An op offset is local to its enclosing function.
pub type Site = (FunctionId, usize);

#[derive(Default)]
pub struct Index {
    direct: BTreeMap<Site, Vec<Boundary>>,
    calls: BTreeMap<Site, BTreeSet<FunctionId>>,
    pub platform: BTreeMap<Site, Transfer>,
    pub descriptors: BTreeMap<Site, BTreeMap<String, transfer::Descriptor>>,
    invoked: BTreeMap<Site, usize>,
    returns: BTreeMap<FunctionId, BTreeSet<Local>>,
}

impl Index {
    pub fn infer(program: &Program) -> Self {
        Self::installed(program, &BTreeMap::new())
    }

    pub(super) fn installed(program: &Program, versions: &Versions) -> Self {
        Self::installed_for(program, versions, None)
    }

    pub(super) fn installed_for(program: &Program, versions: &Versions, allowed: Option<&[bool]>) -> Self {
        let mut index = Index::default();
        let mut values = Values { versions: Some(versions), ..Values::default() };
        let mut waiting = BTreeSet::new();
        let mut templates = BTreeMap::new();
        for (id, &(file, i)) in program.calls.functions.iter().enumerate() {
            if allowed.is_some_and(|mask| !mask[id]) {
                continue;
            }
            if let Some(body) = program.files[file].flows.get(i).and_then(Option::as_ref) {
                if !program.function(id).is_async
                    && let Some(shape) = Projection::of(body)
                {
                    let parameter = *templates.entry(shape.clone()).or_insert_with(|| shape.parameter());
                    if let Some(parameter) = parameter {
                        values.forwarded.insert(id, parameter);
                        continue;
                    }
                }
                waiting.insert(id);
                for block in &body.blocks {
                    if let Term::Return(Some(local)) = block.term {
                        index.returns.entry(id).or_default().insert(local);
                    }
                }
            }
        }
        while let Some(id) = waiting.pop_first() {
            if allowed.is_some_and(|mask| !mask[id]) {
                continue;
            }
            let (file, i) = program.calls.functions[id];
            let Some(body) = program.files[file].flows.get(i).and_then(Option::as_ref) else { continue };
            values.visit(program, id, body, &mut index, &mut waiting);
        }
        index
    }

    /// The ordered word at a use, expanding wrappers but cutting a recursive edge on its own path.
    pub fn at(&self, site: Site) -> Vec<&Boundary> {
        let mut result = Vec::new();
        let mut stack = vec![(site, false)];
        let mut active = BTreeSet::new();
        while let Some((site, leaving)) = stack.pop() {
            if leaving {
                active.remove(&site);
                continue;
            }
            if !active.insert(site) {
                continue;
            }
            stack.push((site, true));
            if let Some(ops) = self.direct.get(&site) {
                result.extend(ops);
                if ops.iter().any(|op| matches!(op.evidence, Evidence::Dispatcher { .. })) {
                    continue;
                }
            }
            for &id in self.calls.get(&site).into_iter().flatten().rev() {
                let children = self
                    .direct
                    .range((id, 0)..=(id, usize::MAX))
                    .map(|(s, _)| *s)
                    .chain(self.calls.range((id, 0)..=(id, usize::MAX)).map(|(s, _)| *s))
                    .collect::<BTreeSet<_>>();
                stack.extend(children.into_iter().rev().map(|s| (s, false)));
            }
        }
        result
    }

    fn emit(&mut self, site: Site, boundary: Boundary) {
        let word = self.direct.entry(site).or_default();
        if !word.contains(&boundary) {
            word.push(boundary);
        }
    }

    /// User functions retain their ids. Package functions follow them in LibrarySummaries order.
    pub(super) fn project(self, user: &Program, joined: &Program, installed: &BTreeMap<usize, usize>) -> Self {
        let id = |id: usize| {
            let (f, i) = joined.calls.functions[id];
            if let Some(lib) = installed.get(&id) {
                return user.calls.functions.len() + lib;
            }
            user.functions_of(user.file(&joined.files[f].path).unwrap()).start + i
        };
        let site = |(f, i): Site| (id(f), i);
        Self {
            direct: self.direct.into_iter().map(|(s, v)| (site(s), v)).collect(),
            calls: self.calls.into_iter().map(|(s, v)| (site(s), v.into_iter().map(id).collect())).collect(),
            descriptors: self.descriptors.into_iter().map(|(s, v)| (site(s), v)).collect(),
            platform: self.platform.into_iter().map(|(s, v)| (site(s), v)).collect(),
            ..Self::default()
        }
    }

    /// Resolve calls of parameters in the temporary graph before its SCCs are computed.
    pub(super) fn connect(&self, program: &mut Program) {
        for (&(id, at), targets) in &self.calls {
            if targets.len() != 1 {
                continue;
            }
            let (file, i) = program.calls.functions[id];
            let body = program.files[file].flows[i].as_ref().unwrap();
            if let Op::Call { callee: CalleeRef::Site(site), .. } = body.ops[at] {
                program.calls.targets[id][site as usize] = targets.first().copied();
                continue;
            }
            let facts: &mut crate::model::SourceFacts = &mut program.files[file];
            let body = facts.flows[i].as_mut().unwrap();
            let Op::Call { callee, args, this, .. } = &mut body.ops[at] else { continue };
            let site = {
                // An immediate call of a returned closure, e.g. factory()(arg), has no syntax name.
                let calls = &mut facts.functions[i].calls;
                let site = calls.iter().position(|c| c.span == body.spans[at]).unwrap_or_else(|| {
                    let site = calls.len();
                    calls.push(Call {
                        callee: Callee::Unknown,
                        name: String::new(),
                        root: None,
                        args: vec![None; args.len()],
                        receiver: if this.is_some() { Owner::Local } else { Owner::NoReceiver },
                        memo_guarded: false,
                        step: false,
                        span: body.spans[at],
                        shapes: vec![crate::model::ArgShape::Other; args.len()],
                        spreads: args.iter().any(|a| a.spread),
                        discarded: false,
                    });
                    program.calls.targets[id].push(None);
                    site
                });
                *callee = CalleeRef::Site(site as u32);
                site
            };
            program.calls.targets[id][site] = targets.first().copied();
        }
    }

    pub(super) fn transfer(&self, program: &Program, solved: &mut [Summary]) {
        // The legacy unknown-call heuristic uses spelling. Here a slot needs an actual
        // dispatcher or cursor witness. Propagate only those witnesses to callers below.
        for summary in &mut *solved {
            summary.effects = summary.effects.without(Effects::HOOKS);
        }
        for (&(id, _), &parameter) in &self.invoked {
            if let Some(p) = solved[id].params.get_mut(parameter) {
                p.invoked.now = true;
            }
        }
        for (&(id, at), transfer) in &self.platform {
            let (file, i) = program.calls.functions[id];
            let body = program.files[file].flows[i].as_ref().unwrap();
            let summary = &mut solved[id];
            summary.effects = summary.effects.with(transfer.effects);
            for &(local, invoked) in &transfer.invokes {
                if let Some(param) = summary.params.get_mut(local as usize) {
                    param.invoked.now |= invoked.now;
                    param.invoked.later |= invoked.later;
                }
            }
            if let Some(release) = transfer.released
                && let Some(p) = summary.params.get_mut(release.token as usize)
            {
                p.releases = Some(release.protocol);
            }
            for &(local, kind) in &transfer.sinks {
                if let Some(p) = summary.params.get_mut(local as usize) {
                    p.sinks.push(crate::model::SinkUse { kind, context: 0, contract: None, span: body.spans[at] });
                }
            }
            if body.ops[at].defines().is_some_and(|to| self.returns.get(&id).is_some_and(|r| r.contains(&to))) {
                summary.ret.taint.0 |= transfer.taint.0;
                if transfer.nullable {
                    summary.ret.nullish.undefined = Some(body.spans[at]);
                }
                if transfer.tag != TyTag::Unknown {
                    summary.ret.tag = transfer.tag;
                }
                if let Some(resource) = transfer.acquired {
                    summary.ret.acquires = Some(resource.protocol);
                }
            }
        }
        let mut callers = BTreeMap::<_, BTreeSet<_>>::new();
        for (&(id, _), targets) in &self.calls {
            for target in targets {
                callers.entry(*target).or_default().insert(id);
            }
        }
        let mut pending = BTreeSet::new();
        for (&site, direct) in &self.direct {
            // Call effects are propagated once over reverse edges below. Never expand recursive
            // wrapper words as part of this fixed point.
            let boundaries = if self.calls.contains_key(&site) { direct.iter().collect() } else { self.at(site) };
            for b in boundaries {
                let effects = match b.operation {
                    Operation::OccupyOrderedSlot => Effects::HOOKS,
                    Operation::ScheduleWork | Operation::Subscribe => Effects::SCHEDULES,
                    Operation::RegisterCleanup => Effects::ACQUIRES,
                    _ => continue,
                };
                solved[site.0].effects = solved[site.0].effects.with(effects);
                pending.insert(site.0);
            }
        }
        while let Some(id) = pending.pop_first() {
            let effects = solved[id].effects.only(Effects::HOOKS.with(Effects::SCHEDULES).with(Effects::ACQUIRES));
            for &caller in callers.get(&id).into_iter().flatten() {
                let next = solved[caller].effects.with(effects);
                if next != solved[caller].effects {
                    solved[caller].effects = next;
                    pending.insert(caller);
                }
            }
        }
    }
}

fn dispatcher(package: &str, export: &str) -> Vec<(Operation, Timing, Scope)> {
    use Operation::*;
    use Scope::*;
    use Timing::*;
    match (package, export) {
        ("react", "use") => vec![(ReadDependency, Inline, Render)],
        ("react", "memo") => vec![(EnterRepeatedOwner, Inline, Render), (CompareIdentity, Inline, Render)],
        ("react" | "react-dom", name) if platform::import(&Resolution::External(package.into()), package, name).is_some() => {
            let mut word = vec![(OccupyOrderedSlot, Inline, Render)];
            match name {
                "useEffect" | "useLayoutEffect" | "useInsertionEffect" | "useImperativeHandle" => {
                    word.extend([
                        (CompareIdentity, Inline, Render),
                        (ScheduleWork, Deferred, Render),
                        (RegisterCleanup, OnDispose, Render),
                    ]);
                }
                "useMemo" | "useCallback" => word.push((CompareIdentity, Inline, Render)),
                "useSyncExternalStore" => {
                    word.extend([(ReadDependency, Inline, Render), (Subscribe, Deferred, Render), (RegisterCleanup, OnDispose, Render)])
                }
                "useContext" => word.push((ReadDependency, Inline, Render)),
                _ => {}
            }
            word
        }
        ("vue" | "@vue/reactivity" | "@vue/runtime-core", "watch" | "watchEffect" | "watchSyncEffect" | "watchPostEffect") => {
            vec![(ReadDependency, Inline, Tracking), (Subscribe, Deferred, Tracking), (RegisterCleanup, OnDispose, Tracking)]
        }
        ("vue" | "@vue/reactivity", "computed" | "track" | "toValue" | "unref") => vec![(ReadDependency, Inline, Tracking)],
        ("vue" | "@vue/reactivity", "trigger" | "triggerRef") => vec![(Publish, Inline, Tracking)],
        ("vue" | "@vue/runtime-core", "onWatcherCleanup" | "onUnmounted" | "onScopeDispose") => {
            vec![(RegisterCleanup, OnDispose, Tracking)]
        }
        ("solid-js", "createRoot" | "runWithOwner") => vec![(EnterRepeatedOwner, Inline, Owner)],
        ("solid-js", "createEffect" | "createRenderEffect" | "createMemo") => {
            vec![(ReadDependency, Inline, Owner), (Subscribe, Deferred, Owner)]
        }
        ("solid-js", "onCleanup") => vec![(RegisterCleanup, OnDispose, Owner)],
        ("svelte", "onMount") => vec![(ScheduleWork, Deferred, Instance), (RegisterCleanup, OnDispose, Instance)],
        ("svelte", "onDestroy") => vec![(RegisterCleanup, OnDispose, Instance)],
        ("svelte", "beforeUpdate" | "afterUpdate" | "tick") => vec![(ScheduleWork, Deferred, Instance)],
        _ => vec![],
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Value {
    Function(usize),
    Import(FileId, usize, String),
    Object(Site),
    Global(String),
}

type Set = BTreeSet<Value>;
type Versions = BTreeMap<(RepoPath, usize), String>;

/// A closed, straight-line forwarding body. Lowered locals already have canonical indices.
/// A body with a free variable, capture, allocation, descriptor access or call cannot share
/// this transfer. The template is local to one host and is instantiated with each caller's values.
#[derive(Clone, PartialEq, Eq, Ord, PartialOrd)]
struct Projection {
    params: u16,
    tags: Vec<TyTag>,
    copies: Vec<(Local, Local)>,
    result: Local,
}

impl Projection {
    fn of(body: &FlowBody) -> Option<Self> {
        if body.opaque || body.order.as_slice() != [(0, false)] || body.locals.iter().any(|l| l.captured) {
            return None;
        }
        let Term::Return(Some(result)) = body.blocks[0].term else { return None };
        let copies = body
            .block_ops(0)
            .map(|(_, op)| match *op {
                Op::Copy { to, from } => Some((to, from)),
                _ => None,
            })
            .collect::<Option<_>>()?;
        Some(Self { params: body.params, tags: body.locals.iter().map(|l| l.tag).collect(), copies, result })
    }
    fn parameter(&self) -> Option<usize> {
        let mut value = self.result;
        for &(to, from) in self.copies.iter().rev() {
            if value == to {
                value = from;
            }
        }
        (value < Local::from(self.params)).then_some(value as usize)
    }
}

#[derive(Default)]
struct Values<'a> {
    versions: Option<&'a Versions>,
    forwarded: BTreeMap<FunctionId, usize>,
    parameters: BTreeMap<(FunctionId, usize), Set>,
    readers: BTreeMap<(FunctionId, Local), BTreeSet<FunctionId>>,
    returned: BTreeMap<FunctionId, Set>,
    callers: BTreeMap<FunctionId, BTreeSet<FunctionId>>,
    captures: BTreeMap<(FunctionId, Local), Set>,
    fields: BTreeMap<(Site, String), Set>,
    modules: BTreeMap<(FileId, u32), Set>,
}

fn origins(program: &Program, file: FileId, import: usize, name: &str) -> Set {
    let mut todo = vec![(file, import, name)];
    let mut seen = BTreeSet::new();
    let mut result = Set::new();
    while let Some((file, import, name)) = todo.pop() {
        if !seen.insert((file, import, name)) {
            continue;
        }
        let source = &program.files[file].imports[import];
        if source.type_only {
            continue;
        }
        let resolution = &program.resolutions[file][import];
        let target = program.imports.edges[file][import].map(|(f, _)| f);
        if matches!(resolution, Resolution::External(_) | Resolution::Builtin)
            || target.is_some_and(|f| program.files[f].path.as_str().contains("node_modules/"))
        {
            result.insert(Value::Import(file, import, name.into()));
        }
        let Some(target) = target else { continue };
        let facts = &program.files[target];
        let mut explicit = false;
        for export in facts.exports.iter().filter(|e| e.name == name && !e.type_only) {
            explicit = true;
            match &export.source {
                ExportSource::Reexport { import, name } => todo.push((target, *import, name)),
                ExportSource::Namespace { import } => {
                    result.insert(Value::Import(target, *import, "*".into()));
                }
                ExportSource::Local { .. } => {
                    result.extend(
                        program
                            .functions_of(target)
                            .filter(|id| program.function(*id).exported_as.iter().any(|e| e == name))
                            .map(Value::Function),
                    );
                }
            }
        }
        if !explicit && name != "default" {
            todo.extend(facts.stars.iter().map(|&i| (target, i, name)));
        }
    }
    result
}

fn module_value(program: &Program, file: FileId, name: &str) -> Set {
    let facts = &program.files[file];
    let mut result = Set::new();
    result.extend(
        program
            .functions_of(file)
            .filter(|&id| {
                let f = program.function(id);
                f.top_level && f.name.as_deref() == Some(name)
            })
            .map(Value::Function),
    );
    let mut seen = BTreeSet::new();
    let mut todo: Vec<_> = facts.decls.iter().enumerate().filter(|(_, d)| d.names.iter().any(|n| n == name)).map(|(i, _)| i).collect();
    while let Some(i) = todo.pop() {
        if !seen.insert(i) {
            continue;
        }
        let decl = &facts.decls[i];
        if let Some(f) = decl.function {
            result.insert(Value::Function(program.functions_of(file).start + f));
            continue;
        }
        let mut refs = decl.refs.iter().filter(|r| r.value && r.at_load);
        let Some(r) = refs.next() else { continue };
        if refs.next().is_some() {
            continue;
        }
        match &r.target {
            RefTarget::Local(i) => todo.push(*i),
            RefTarget::Import { import, name } => result.extend(origins(program, file, *import, name)),
        }
    }
    result
}

fn member(program: &Program, values: &Set, key: &str, fields: &BTreeMap<(Site, String), Set>) -> Set {
    let mut result = Set::new();
    for value in values {
        match value {
            Value::Import(file, i, name) if matches!(name.as_str(), "*" | "default") => result.extend(origins(program, *file, *i, key)),
            Value::Object(site) => result.extend(fields.get(&(*site, key.into())).into_iter().flatten().cloned()),
            _ => {}
        }
    }
    result
}

impl Values<'_> {
    fn capture(&mut self, key: (FunctionId, Local), values: &Set, waiting: &mut BTreeSet<usize>) {
        if values.is_empty() {
            return;
        }
        let set = self.captures.entry(key).or_default();
        let len = set.len();
        set.extend(values.iter().cloned());
        if set.len() != len {
            waiting.extend(self.readers.get(&key).into_iter().flatten().copied());
        }
    }

    fn visit(&mut self, program: &Program, id: FunctionId, body: &FlowBody, index: &mut Index, waiting: &mut BTreeSet<usize>) {
        let (file, ix) = program.calls.functions[id];
        let facts = &program.files[file];
        let f = &facts.functions[ix];
        let first = program.functions_of(file).start;
        let atom = |a: u32| facts.atoms[a as usize].as_str();
        let mut values = vec![Set::new(); body.locals.len()];
        let mut inputs: Vec<Input> =
            body.locals.iter().enumerate().map(|(i, l)| Input { local: i as Local, tag: l.tag, ..Input::default() }).collect();
        let mut awaited = BTreeMap::new();
        let mut options = BTreeMap::<Local, Options>::new();
        let mut bools = BTreeMap::new();
        let mut strings = BTreeMap::new();
        let mut own = BTreeMap::<Local, BTreeMap<String, bool>>::new();
        let mut enumerability = BTreeMap::new();
        let mut outer = BTreeMap::new();
        let mut increments = BTreeSet::new();
        let mut cursors = BTreeSet::new();
        let mut params = BTreeMap::new();
        for (i, value) in values.iter_mut().enumerate().take(usize::from(body.params)) {
            if let Some(set) = self.parameters.get(&(id, i)) {
                value.extend(set.iter().cloned());
            }
            if body.locals[i].captured {
                self.capture((id, i as Local), value, waiting);
            }
            params.insert(i as Local, i);
        }
        for &(block, _) in &body.order {
            for (at, op) in body.block_ops(block) {
                let site = (id, at as usize);
                let span = body.spans[site.1];
                let boundary = |operation, timing, scope, receiver, evidence| Boundary {
                    operation,
                    timing,
                    scope,
                    receiver,
                    evidence,
                    origin: (facts.path.clone(), span),
                    version: None,
                    cardinality: if timing == Timing::OnDispose { Cardinality::Once } else { Cardinality::Repeated },
                };
                let implementation =
                    |operation, receiver| boundary(operation, Timing::Inline, Scope::Resource, receiver, Evidence::Implementation);
                let mut out = Set::new();
                let mut transfer = None;
                match op {
                    Op::Const { to, value: Const::String(key) } => {
                        strings.insert(*to, atom(*key));
                    }
                    Op::Const { to, value: Const::Number(n) } => inputs[*to as usize].number = Some(*n),
                    Op::Unary { to, op: UnOp::Neg, a } => inputs[*to as usize].number = inputs[*a as usize].number.map(|n| -n),
                    Op::Const { to, value: Const::Bool(v) } => {
                        bools.insert(*to, *v);
                    }
                    Op::Closure { function, .. } => {
                        out.insert(Value::Function(first + function));
                    }
                    Op::Alloc { .. } => {
                        out.insert(Value::Object(site));
                    }
                    Op::LoadOuter { to, slot } => {
                        outer.insert(*to, slot);
                        out = match slot {
                            Slot::Global(a) => BTreeSet::from([Value::Global(atom(*a).into())]),
                            Slot::Import { import, name } => origins(program, file, *import, atom(*name)),
                            Slot::Module(name) => {
                                self.modules.entry((file, *name)).or_insert_with(|| module_value(program, file, atom(*name))).clone()
                            }
                            Slot::Captured { function, local } => {
                                self.readers.entry((first + function, *local)).or_default().insert(id);
                                self.captures.get(&(first + function, *local)).cloned().unwrap_or_default()
                            }
                        };
                    }
                    Op::Copy { from, to } | Op::Assert { from, to, .. } => {
                        out = values[*from as usize].clone();
                        inputs[*to as usize] = inputs[*from as usize];
                        if let Some(value) = awaited.get(from).copied() {
                            awaited.insert(*to, value);
                        }
                        if let Some(slot) = outer.get(from).copied() {
                            outer.insert(*to, slot);
                        }
                        if let Some(p) = params.get(from).copied() {
                            params.insert(*to, p);
                        }
                    }
                    Op::Await { of, to } => {
                        out = values[*of as usize].clone();
                        let tag = awaited.get(of).copied().unwrap_or(inputs[*of as usize].tag);
                        inputs[*to as usize] = Input { tag, ..inputs[*of as usize] };
                    }
                    Op::Binary { to, op: BinOp::Add, a, b } if inputs[*b as usize].number == Some(1.0) && outer.contains_key(a) => {
                        increments.insert((*to, outer[a]));
                    }
                    Op::Binary { op: BinOp::StrictEq | BinOp::StrictNotEq, a, .. } => {
                        index.emit(site, implementation(Operation::CompareIdentity, Some(*a)))
                    }
                    Op::StoreOuter { slot, from } => {
                        if increments.contains(&(*from, slot)) {
                            cursors.insert(slot);
                            outer.insert(*from, slot);
                        }
                        if params.contains_key(from) || !values[*from as usize].is_empty() {
                            index.emit(site, implementation(Operation::Publish, Some(*from)));
                        }
                    }
                    Op::Load { base, key: Key::Dynamic(cursor), .. } | Op::Store { base, key: Key::Dynamic(cursor), .. }
                        if outer.contains_key(base) && outer.get(cursor).is_some_and(|slot| cursors.contains(slot)) =>
                    {
                        index.emit(
                            site,
                            boundary(Operation::OccupyOrderedSlot, Timing::Inline, Scope::Render, Some(*base), Evidence::Implementation),
                        );
                    }
                    Op::Load { to, base, key: Key::Static(key) } => {
                        let key = atom(*key);
                        let receiver = inputs[*base as usize];
                        out = member(program, &values[*base as usize], key, &self.fields);
                        let row = values[*base as usize]
                            .iter()
                            .find_map(|v| match v {
                                Value::Global(owner) => platform::global_property(owner, key),
                                _ => None,
                            })
                            .or_else(|| platform::property(receiver.tag, key));
                        if let Some(row) = row {
                            transfer = Some(row.apply(*to, Some(receiver), &[], Options::default()));
                        }
                        let enumerable = own.get(&receiver.local).and_then(|props| props.get(key)).copied();
                        if let Some(descriptor) = transfer::descriptor(receiver.tag, key, enumerable) {
                            index.descriptors.entry(site).or_default().insert(key.into(), descriptor);
                            index.emit(site, implementation(Operation::ReadDependency, Some(*base)));
                        }
                    }
                    Op::Store { base, key: Key::Static(key), from } => {
                        let key = atom(*key);
                        for v in &values[*base as usize] {
                            if let Value::Object(o) = v {
                                self.fields.entry((*o, key.into())).or_default().extend(values[*from as usize].iter().cloned());
                            }
                        }
                        let target = inputs[*base as usize];
                        if target.tag == TyTag::PlainObject {
                            own.entry(target.local).or_default().insert(key.into(), true);
                        }
                        if let Some(row) = platform::property(target.tag, key)
                            && row.sink.is_some()
                        {
                            index.platform.insert(site, row.apply(*base, Some(target), &[inputs[*from as usize]], Options::default()));
                        }
                        let opts = options.entry(target.local).or_default();
                        match key {
                            "enumerable" => {
                                if let Some(value) = bools.get(from) {
                                    enumerability.insert(target.local, *value);
                                }
                            }
                            "once" => opts.once = bools.get(from) == Some(&true),
                            "signal" => opts.signal = Some(*from),
                            "capture" => opts.capture = bools.get(from).copied(),
                            _ => {}
                        }
                        if outer.contains_key(base) && params.contains_key(from) {
                            index.emit(site, implementation(Operation::Publish, Some(*base)));
                        }
                    }
                    Op::Spread { to, from, shallow: true } => {
                        let source = inputs[*from as usize];
                        let observed = transfer::enumerate(source.tag, own.get(&source.local));
                        for (name, d) in &observed {
                            if *d == transfer::Descriptor::Enumerable {
                                own.entry(*to).or_default().insert(name.clone(), true);
                            }
                        }
                        index.descriptors.insert(site, observed);
                    }
                    Op::Call { to, callee, this, args, new } => {
                        let mut targets = Set::new();
                        let mut row = None;
                        let mut method = None;
                        match callee {
                            CalleeRef::Site(s) => {
                                let call = &f.calls[*s as usize];
                                if let Some(target) = program.calls.targets[id][*s as usize] {
                                    targets.insert(Value::Function(target));
                                }
                                if let Callee::Import { import, name } = &call.callee {
                                    targets.extend(origins(program, file, *import, name));
                                } else if this.is_some() {
                                    method = Some(call.name.as_str());
                                } else if call.callee == Callee::Unknown {
                                    // Lowering evaluates the callee before its arguments, even for a named site.
                                    let reference = body.ops[..site.1].iter().zip(&body.spans).rev().find_map(|(op, s)| {
                                        if s.start != span.start {
                                            return None;
                                        }
                                        match op {
                                            Op::LoadOuter { to, .. } | Op::Copy { to, .. } => Some(*to),
                                            _ => None,
                                        }
                                    });
                                    if let Some(local) = reference {
                                        targets.extend(values[local as usize].iter().cloned());
                                    }
                                }
                            }
                            CalleeRef::Member { key } => method = Some(atom(*key)),
                            CalleeRef::Value(v) => {
                                targets = values[*v as usize].clone();
                                if let Some(&parameter) = params.get(v) {
                                    index.invoked.insert(site, parameter);
                                }
                            }
                            CalleeRef::Global(name) => {
                                targets.insert(Value::Global(atom(*name).into()));
                            }
                        }
                        if let (Some(base), Some(name)) = (*this, method) {
                            let receiver = &values[base as usize];
                            if name == "bind" {
                                out.extend(receiver.iter().cloned());
                            }
                            targets.extend(member(program, receiver, name, &self.fields));
                            if targets.is_empty() {
                                row = receiver
                                    .iter()
                                    .find_map(|v| if let Value::Global(owner) = v { platform::namespace(owner, name) } else { None })
                                    .or_else(|| platform::method(inputs[base as usize].tag, name));
                            }
                            if outer.contains_key(&base)
                                && let Some(arg) = args.first()
                                && params.contains_key(&arg.value)
                            {
                                match name {
                                    "add" | "push" | "set" => index.emit(site, implementation(Operation::Subscribe, Some(base))),
                                    "delete" => index.emit(site, implementation(Operation::Dispose, Some(base))),
                                    "get" | "has" => index.emit(site, implementation(Operation::ReadDependency, Some(base))),
                                    _ => {}
                                }
                            }
                        }
                        for target in &targets {
                            match target {
                                Value::Function(target) => {
                                    index.calls.entry(site).or_default().insert(*target);
                                    if let Some(&parameter) = self.forwarded.get(target) {
                                        if let Some(arg) = args.iter().take_while(|a| !a.spread).nth(parameter) {
                                            out.extend(values[arg.value as usize].iter().cloned());
                                        }
                                        continue;
                                    }
                                    self.callers.entry(*target).or_default().insert(id);
                                    out.extend(self.returned.get(target).into_iter().flatten().cloned());
                                    for (i, arg) in args.iter().take_while(|a| !a.spread).enumerate() {
                                        let param = self.parameters.entry((*target, i)).or_default();
                                        let len = param.len();
                                        param.extend(
                                            values[arg.value as usize]
                                                .iter()
                                                .filter(|v| matches!(v, Value::Function(_) | Value::Import(..)))
                                                .cloned(),
                                        );
                                        if param.len() != len
                                            && program.files[program.calls.functions[*target].0].flows[program.calls.functions[*target].1]
                                                .is_some()
                                        {
                                            waiting.insert(*target);
                                        }
                                    }
                                }
                                Value::Global(name) => row = if *new { platform::constructor(name) } else { platform::function(name) },
                                Value::Import(origin, import, name) => {
                                    let spec = &program.files[*origin].imports[*import].specifier;
                                    let resolution = &program.resolutions[*origin][*import];
                                    row = platform::import(resolution, spec, name);
                                    for (op, timing, scope) in dispatcher(spec, name) {
                                        let mut fact = boundary(
                                            op,
                                            timing,
                                            scope,
                                            *this,
                                            Evidence::Dispatcher { package: spec.clone(), export: name.clone() },
                                        );
                                        fact.version =
                                            self.versions.and_then(|m| m.get(&(program.files[*origin].path.clone(), *import))).cloned();
                                        index.emit(site, fact);
                                    }
                                }
                                _ => {}
                            }
                        }
                        if let Some(row) = row {
                            let args: Vec<_> = args.iter().map(|a| inputs[a.value as usize]).collect();
                            let opts = args
                                .get(2)
                                .map(|a| {
                                    options
                                        .get(&a.local)
                                        .copied()
                                        .unwrap_or_else(|| Options { capture: bools.get(&a.local).copied(), ..Options::default() })
                                })
                                .unwrap_or_default();
                            match (row.of, row.member, args.as_slice()) {
                                (platform::Of::Namespace("Object"), "defineProperty", [object, key, config, ..]) => {
                                    if let (Some(key), Some(enumerable)) = (strings.get(&key.local), enumerability.get(&config.local)) {
                                        own.entry(object.local).or_default().insert((*key).into(), *enumerable);
                                    }
                                }
                                (platform::Of::Namespace("Object"), "keys" | "entries" | "values", [source, ..])
                                | (platform::Of::Namespace("JSON"), "stringify", [source, ..]) => {
                                    index.descriptors.insert(site, transfer::enumerate(source.tag, own.get(&source.local)));
                                }
                                _ => {}
                            }
                            let result = row.apply(*to, this.map(|v| inputs[v as usize]), &args, opts);
                            if let Some(alias) = result.alias {
                                out.extend(values[alias as usize].iter().cloned());
                            }
                            if let Some(resource) = result.acquired {
                                let op = if resource.listener.is_some() { Operation::Subscribe } else { Operation::RegisterCleanup };
                                index.emit(
                                    site,
                                    boundary(op, Timing::Inline, Scope::Resource, Some(resource.token), Evidence::Platform(resource.name)),
                                );
                            }
                            if let Some(resource) = result.released {
                                index.emit(
                                    site,
                                    boundary(
                                        Operation::Dispose,
                                        Timing::Inline,
                                        Scope::Resource,
                                        Some(resource.token),
                                        Evidence::Platform(resource.name),
                                    ),
                                );
                            }
                            if row.of != platform::Of::Hook && result.invokes.iter().any(|(_, v)| v.later) {
                                index.emit(
                                    site,
                                    boundary(
                                        Operation::ScheduleWork,
                                        Timing::Deferred,
                                        Scope::Resource,
                                        *this,
                                        Evidence::Platform(row.member),
                                    ),
                                );
                            }
                            transfer = Some(result);
                        }
                    }
                    _ => {}
                }
                if let Some(to) = op.defines() {
                    values[to as usize].extend(out);
                    if let Some(result) = transfer {
                        inputs[to as usize] = Input {
                            local: result.alias.unwrap_or(to),
                            tag: result.tag,
                            taint: result.taint,
                            sanitized: result.sanitized,
                            number: None,
                        };
                        awaited.insert(to, result.resolves);
                        index.platform.insert(site, result);
                    }
                    if body.locals[to as usize].captured {
                        self.capture((id, to), &values[to as usize], waiting);
                    }
                }
            }
        }
        for &local in index.returns.get(&id).into_iter().flatten() {
            let ret = self.returned.entry(id).or_default();
            let len = ret.len();
            ret.extend(values[local as usize].iter().cloned());
            if ret.len() != len {
                waiting.extend(self.callers.get(&id).into_iter().flatten().copied());
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{Filters, Policy};
    use crate::snapshot::Snapshot;

    fn operations(files: &[(&str, &str)], name: &str) -> Vec<Operation> {
        let snapshot = Snapshot::from_texts(files);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let program = crate::program::analyze(&snapshot, &policy).unwrap().program;
        let index = Index::infer(&program);
        let id = (0..program.calls.functions.len()).find(|id| program.function(*id).name.as_deref() == Some(name)).unwrap();
        let (file, i) = program.calls.functions[id];
        let body = program.files[file].flows[i].as_ref().unwrap();
        (0..body.ops.len()).flat_map(|at| index.at((id, at))).map(|b| b.operation).collect()
    }

    #[test]
    fn only_a_proven_dispatcher_consumes_ordered_slots() {
        let files = [
            ("bridge.ts", "export {useState as cell} from 'react'"),
            (
                "app.ts",
                "import {cell} from './bridge';import {use as read} from 'react'; export function useConfig(){return 1} function plain(){return cell(0)} export function render(){plain();useConfig();plain()} export function suspense(p:Promise<unknown>){return read(p)}",
            ),
        ];
        assert_eq!(operations(&files, "render"), [Operation::OccupyOrderedSlot, Operation::OccupyOrderedSlot]);
        assert_eq!(operations(&files, "suspense"), [Operation::ReadDependency]);
        assert!(operations(&files, "useConfig").is_empty());
    }

    #[test]
    fn namespace_aliases_and_shadowed_hooks() {
        let files = [(
            "app.ts",
            "import * as R from 'react';export function render(){const {useState: cell}=R; return cell(0)} export function other(useState:Function){useState()}",
        )];
        assert_eq!(operations(&files, "render"), [Operation::OccupyOrderedSlot]);
        assert!(operations(&files, "other").is_empty());
    }

    #[test]
    fn projections_and_returned_methods_keep_their_actual_bindings() {
        let files = [(
            "app.ts",
            "import {useState as cell} from 'react';function select(x){return x}function plain(){}function wrap(f){return {m(){f()}}}export function a(){select(cell)()}export function b(){select(plain)()}export function c(){wrap(cell).m()}",
        )];
        assert_eq!(operations(&files, "a"), [Operation::OccupyOrderedSlot]);
        assert!(operations(&files, "b").is_empty());
        assert_eq!(operations(&files, "c"), [Operation::OccupyOrderedSlot]);
    }

    #[test]
    fn platform_rows_require_a_global_or_receiver_proof() {
        let files = [(
            "app.ts",
            "export function shadow(setTimeout: Function, Math:any){setTimeout();Math.max(1)} export function real(){setTimeout(()=>{},100);Math.max(1)}",
        )];
        assert!(operations(&files, "shadow").is_empty());
        assert!(operations(&files, "real").contains(&Operation::ScheduleWork));
    }

    #[test]
    fn platform_queries_keep_descriptors_awaited_handles_and_numeric_witnesses() {
        let program = crate::flow::interp::tests::program(
            "export async function inspect(){const response=await fetch(location.search);const ok=response.ok;await response.text();setTimeout(()=>{},-1);const error=new Error('bad');JSON.stringify(error);Object.defineProperty(error,'message',{enumerable:true});return {...error,ok}}",
        );
        let index = Index::infer(&program);
        let transfers = || index.platform.values();
        assert!(transfers().any(|t| t.taint.0 != 0));
        assert!(transfers().any(|t| t.tag == TyTag::Bool));
        let opened = transfers().filter_map(|t| t.acquired).find(|r| r.protocol == platform::protocol::RESPONSE_BODY).unwrap();
        assert!(transfers().any(|t| t.released == Some(opened)));
        assert!(transfers().any(|t| t.invalid_number.is_some()));
        let observations: Vec<_> = index.descriptors.values().filter_map(|fields| fields.get("message").copied()).collect();
        assert_eq!(observations, [transfer::Descriptor::Hidden, transfer::Descriptor::Enumerable]);
    }

    #[test]
    fn ownership_contracts_do_not_impose_react_order() {
        let files = [(
            "app.ts",
            "import {watchEffect as track} from 'vue'; import {onCleanup as end} from 'solid-js';import {onMount as mount} from 'svelte'; export function run(f:Function){track(f);end(f);mount(f)}",
        )];
        assert_eq!(
            operations(&files, "run"),
            [
                Operation::ReadDependency,
                Operation::Subscribe,
                Operation::RegisterCleanup,
                Operation::RegisterCleanup,
                Operation::ScheduleWork,
                Operation::RegisterCleanup
            ]
        );
    }

    #[test]
    fn custom_renderer_preserves_every_slot_and_an_unordered_listener_has_none() {
        let calls = "cell();".repeat(40);
        let source = format!(
            "let cursor=0;const slots=[];const listeners=new Set(); function cell(){{return slots[cursor++]}} export function render(){{{calls}}} export function listen(cb:Function){{listeners.add(cb)}}"
        );
        let files = [("app.ts", source.as_str())];
        assert_eq!(operations(&files, "render"), vec![Operation::OccupyOrderedSlot; 40]);
        assert_eq!(operations(&files, "listen"), [Operation::Subscribe]);
    }
}
