//! Per function, the sites that feed it: the calls that target it and the JSX elements that render it.

use super::link::Linker;
use crate::model::{Callee, Demand, FileId, FunctionId, Program};
use std::collections::BTreeMap;

/// Every function's sites, closed or not; a function that is no component can have open
/// render sites, the uses that pass it on.
pub fn index(program: &Program) -> Demand {
    #[cfg(test)]
    super::passes::ran("demand");
    let functions = program.calls.functions.len();
    let mut callers = vec![Vec::new(); functions];
    for (caller, targets) in program.calls.targets.iter().enumerate() {
        for (call, target) in targets.iter().enumerate() {
            if let Some(target) = target {
                callers[*target].push((caller, call));
            }
        }
    }
    let mut renders = vec![Vec::new(); functions];
    let components = Components::new(program);
    for (file, facts) in program.files.iter().enumerate() {
        for (index, render) in facts.renders.iter().enumerate() {
            if let Some(function) = components.function(file, &render.component) {
                renders[function].push((file, index));
            }
        }
    }
    Demand { callers, renders }
}

/// Resolves the name a JSX tag or a passed-on use gives to the function it means.
struct Components<'p> {
    linker: Linker<'p>,
    /// Per file, the id of its first function.
    first: Vec<FunctionId>,
    exported: BTreeMap<(FileId, &'p str), usize>,
}

impl<'p> Components<'p> {
    fn new(program: &'p Program) -> Self {
        let mut first = Vec::with_capacity(program.files.len());
        let mut exported = BTreeMap::new();
        let mut next = 0;
        for (file, facts) in program.files.iter().enumerate() {
            first.push(next);
            next += facts.functions.len();
            for (index, function) in facts.functions.iter().enumerate() {
                exported.extend(function.exported_as.iter().map(|name| ((file, name.as_str()), index)));
            }
        }
        Components { linker: program.linker(), first, exported }
    }

    fn function(&self, file: FileId, callee: &Callee) -> Option<FunctionId> {
        match callee {
            Callee::Local(index) => Some(self.first[file] + index),
            Callee::Import { import, name } => {
                let (declaring, name) = self.linker.declared(file, *import, name)?;
                self.exported.get(&(declaring, name)).map(|index| self.first[declaring] + index)
            }
            _ => None,
        }
    }
}

use super::places::{Body, Place, Root, Selector, Site};
use crate::flow::query;
use crate::model::{CalleeRef, Key, Local, Op, Slot, Term};
use std::collections::{BTreeSet, VecDeque};

/// A consumer of a call's result is a consumer of each return operand. Conversely, observing a
/// formal makes the corresponding actual live, including calls through arbitrarily many wrappers.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Node {
    Local(Body, Local),
    Result(Body),
}

#[derive(Default)]
pub struct Needs {
    pub arguments: BTreeMap<Body, BTreeSet<Local>>,
    pub fields: BTreeMap<(Body, Local), BTreeSet<Selector>>,
    pub targets: BTreeMap<Site, FunctionId>,
    pub captured: BTreeMap<Body, Vec<Local>>,
    /// Outer cells read or written by each closure or its nested consumers.
    pub environments: BTreeMap<FunctionId, BTreeSet<(FunctionId, Local)>>,
    pub bindings: BTreeMap<Body, BTreeSet<Place>>,
    pub reassigned: BTreeSet<Place>,
}

pub fn backward(program: &Program) -> Needs {
    let mut needs = Needs::default();
    let mut edges = BTreeMap::<Node, BTreeSet<Node>>::new();
    let mut work = VecDeque::new();
    let mut projections = BTreeMap::new();
    let mut captures = VecDeque::new();
    for id in 0..program.calls.functions.len() {
        let body = Body::Function(id);
        let Some(flow) = body.flow(program).filter(|flow| !flow.opaque) else { continue };
        let local = |v| Node::Local(body, v);
        let file = body.file(program);
        let mut observe = |v, key| work.push_back((local(v), key));
        let dead = query::unreachable_blocks(flow);
        for (index, block) in flow.blocks.iter().enumerate() {
            if dead.binary_search(&(index as u32)).is_ok() {
                continue;
            }
            match &block.term {
                Term::Return(Some(v)) => {
                    edges.entry(Node::Result(body)).or_default().insert(local(*v));
                    if !program.frontier.closed[id] || program.demand.callers[id].is_empty() || program.function(id).used_as_value {
                        observe(*v, None);
                    }
                }
                Term::Throw(v) => observe(*v, None),
                Term::Branch { on, test, .. } => {
                    observe(*on, None);
                    match test {
                        crate::model::Test::Call(at) => {
                            if let Some(result) = flow.ops[*at as usize].defines() {
                                observe(result, None);
                            }
                        }
                        crate::model::Test::Eq { other, .. }
                        | crate::model::Test::Compare(_, other)
                        | crate::model::Test::In { key: other }
                        | crate::model::Test::InstanceOf(other) => observe(*other, None),
                        _ => {}
                    }
                }
                _ => {}
            }
            for at in block.ops.clone() {
                let op = &flow.ops[at as usize];
                if let Op::LoadOuter { slot, .. } | Op::StoreOuter { slot, .. } = op
                    && let Slot::Captured { function, local } = slot
                {
                    captures.push_back((id, (program.functions_of(file).start + function, *local)));
                }
                match op {
                    Op::LoadOuter { slot, .. } => {
                        if let Some(place @ Place(Root::Module(_) | Root::Global, _)) = Place::binding(program, file, slot, None) {
                            needs.bindings.entry(body).or_default().insert(place);
                        }
                    }
                    Op::StoreOuter { slot, from } => {
                        observe(*from, Some(Selector::Unknown));
                        if let Some(place @ Place(Root::Module(_), _)) = Place::binding(program, file, slot, None) {
                            needs.reassigned.insert(place);
                        }
                    }
                    Op::Load { to, base, key } => {
                        let name = match *key {
                            Key::Static(atom) => Selector::Field(program.files[file].atoms[atom as usize].as_str().into()),
                            Key::Index(i) => Selector::Field(i.to_string().into()),
                            Key::Dynamic(v) => {
                                observe(v, None);
                                Selector::Unknown
                            }
                        };
                        observe(*base, None);
                        projections.insert(local(*to), (local(*base), name));
                    }
                    Op::Store { base, key, .. } | Op::Delete { base, key, .. } => {
                        // A named write needs its descriptor, not every other field
                        // and method reachable from the receiver.
                        match *key {
                            Key::Static(atom) => {
                                let name = program.files[file].atoms[atom as usize].as_str();
                                observe(*base, Some(Selector::Field(name.into())));
                                observe(*base, Some(Selector::Setter(name.into())));
                            }
                            Key::Index(i) => observe(*base, Some(Selector::Field(i.to_string().into()))),
                            Key::Dynamic(v) => {
                                observe(v, None);
                                observe(*base, Some(Selector::Unknown));
                            }
                        }
                        if let Op::Store { from, .. } = op {
                            observe(*from, Some(Selector::Unknown));
                        }
                    }
                    Op::Call { callee: CalleeRef::Site(site), to, args, this, .. }
                        if let Some(target) = program.calls.targets[id][*site as usize]
                            && let Some(callee) = Body::Function(target).flow(program) =>
                    {
                        let other = Body::Function(target);
                        needs.targets.insert(Site::new(body, at), target);
                        edges.entry(local(*to)).or_default().insert(Node::Result(other));
                        for (i, arg) in args.iter().enumerate() {
                            if arg.spread || callee.rest {
                                observe(arg.value, Some(Selector::Unknown));
                            }
                            edges.entry(Node::Local(other, i as Local)).or_default().insert(local(arg.value));
                        }
                        if let Some(receiver) = this {
                            edges.entry(Node::Local(other, callee.this())).or_default().insert(local(*receiver));
                        }
                    }
                    Op::Copy { to, from } | Op::Assert { to, from, .. } => {
                        edges.entry(local(*to)).or_default().insert(local(*from));
                    }
                    _ => {
                        for v in op.uses() {
                            observe(v, Some(Selector::Unknown));
                        }
                    }
                }
            }
        }
        for (local, info) in flow.locals.iter().enumerate() {
            if info.captured {
                needs.captured.entry(body).or_default().push(local as Local);
            }
            if local < usize::from(flow.params) && (info.captured || flow.rest) {
                observe(local as Local, Some(Selector::Unknown));
            }
        }
    }
    // A closure needs the enclosing variables of the callbacks it creates and the
    // siblings it invokes, up to the frame that declares each variable.
    while let Some((id, cell)) = captures.pop_front() {
        if id == cell.0 || !needs.environments.entry(id).or_default().insert(cell) {
            continue;
        }
        let file = program.calls.functions[id].0;
        if let Some(parent) = program.function(id).parent {
            captures.push_back((program.functions_of(file).start + parent, cell));
            captures.extend(program.demand.callers[id].iter().map(|&(caller, _)| (caller, cell)));
        }
    }
    let mut seen = BTreeSet::new();
    while let Some((node, field)) = work.pop_front() {
        if !seen.insert((node, field.clone())) {
            continue;
        }
        if let Node::Local(body, local) = node
            && local <= body.flow(program).expect("lowered operand").this()
        {
            needs.arguments.entry(body).or_default().insert(local);
            if let Some(field) = &field {
                needs.fields.entry((body, local)).or_default().insert(field.clone());
            }
        }
        if let Some((base, key)) = projections.get(&node) {
            work.push_back((*base, Some(key.clone())));
        }
        work.extend(edges.get(&node).into_iter().flatten().map(|&next| (next, field.clone())));
    }
    needs
}
