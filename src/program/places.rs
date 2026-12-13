//! Addresses shared by the call solver and its consumers. Atoms in two files need not have the same number.

use crate::model::{FileId, FunctionId, Local, Program, Slot};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Body {
    Module(FileId),
    Function(FunctionId),
}

impl Body {
    pub fn file(self, program: &Program) -> FileId {
        match self {
            Self::Module(file) => file,
            Self::Function(id) => program.calls.functions[id].0,
        }
    }

    pub fn flow(self, program: &Program) -> Option<&crate::model::FlowBody> {
        match self {
            Self::Module(file) => program.files.get(file)?.initializer.as_ref(),
            Self::Function(id) => {
                let (file, index) = program.calls.functions[id];
                program.files[file].flows.get(index)?.as_ref()
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Edge {
    Normal,
    Throw,
    Suspend,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Site {
    pub body: Body,
    pub op: u32,
    pub continuation: Edge,
}

impl Site {
    pub fn new(body: Body, op: u32) -> Self {
        Site { body, op, continuation: Edge::Normal }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Root {
    Module(FileId),
    Allocation(Site, Option<Site>),
    Closure(FunctionId, Option<Site>),
    Global,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Selector {
    Field(Arc<str>),
    Setter(Arc<str>),
    Captured(Local),
    ArrayLength,
    Prototype,
    Unknown,
    /// An unknown spread may or may not have replaced this callback.
    PossibleCallback(Arc<str>),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Place(pub Root, pub Selector);

impl Place {
    pub fn binding(program: &Program, file: FileId, slot: &Slot, enclosing: Option<Site>) -> Option<Self> {
        let atom = |name: u32| Selector::Field(Arc::from(program.files[file].atoms[name as usize].as_str()));
        Some(match *slot {
            Slot::Module(name) => Place(Root::Module(file), atom(name)),
            Slot::Global(name) => Place(Root::Global, atom(name)),
            Slot::Captured { function, local } => {
                Place(Root::Closure(program.functions_of(file).start + function, enclosing), Selector::Captured(local))
            }
            Slot::Import { import, name } => {
                let (target, name) = program.linker().declared(file, import, &program.files[file].atoms[name as usize])?;
                let local = Body::Module(target).flow(program).and_then(|b| b.export_bindings.get(name));
                let name = local.map_or(name, |&atom| program.files[target].atoms[atom as usize].as_str());
                Place(Root::Module(target), Selector::Field(name.into()))
            }
        })
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Value {
    #[default]
    Unknown,
    Absent,
    Undefined,
    Null,
    Bool(bool),
    Number(u64),
    Text(Arc<str>),
    Object(Root),
    Function(FunctionId, Option<Site>),
}

impl Value {
    pub fn nullish(&self) -> bool {
        matches!(self, Self::Absent | Self::Undefined | Self::Null)
    }

    pub fn truthy(&self) -> Option<bool> {
        Some(match self {
            Self::Unknown => return None,
            Self::Bool(b) => *b,
            Self::Number(bits) => f64::from_bits(*bits) != 0. && !f64::from_bits(*bits).is_nan(),
            Self::Text(s) => !s.is_empty(),
            Self::Function(..) | Self::Object(_) => true,
            _ => false,
        })
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Phase {
    #[default]
    Now,
    Later,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Version {
    pub value: Value,
    pub definition: Site,
    pub phase: Phase,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Heap(pub BTreeMap<Root, Arc<BTreeMap<Selector, Version>>>);

impl Heap {
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    #[cfg(feature = "profiling")]
    pub fn cell_count(&self) -> usize {
        self.0.values().map(|fields| fields.len()).sum()
    }

    pub fn get(&self, place: &Place) -> Option<&Version> {
        self.0.get(&place.0)?.get(&place.1)
    }

    pub fn contains_key(&self, place: &Place) -> bool {
        self.0.get(&place.0).is_some_and(|fields| fields.contains_key(&place.1))
    }

    pub fn insert(&mut self, place: Place, version: Version) {
        Arc::make_mut(self.0.entry(place.0).or_default()).insert(place.1, version);
    }

    pub fn insert_if_missing(&mut self, place: Place, version: Version) {
        let fields = self.0.entry(place.0).or_default();
        if !fields.contains_key(&place.1) {
            Arc::make_mut(fields).insert(place.1, version);
        }
    }

    pub fn extend_from(&mut self, other: Self) {
        for (root, fields) in other.0 {
            match self.0.entry(root) {
                std::collections::btree_map::Entry::Vacant(slot) => {
                    slot.insert(fields);
                }
                std::collections::btree_map::Entry::Occupied(mut slot) => {
                    if !Arc::ptr_eq(slot.get(), &fields) {
                        let dst = Arc::make_mut(slot.get_mut());
                        for (sel, ver) in fields.iter() {
                            dst.insert(sel.clone(), ver.clone());
                        }
                    }
                }
            }
        }
    }

    pub fn remove(&mut self, place: &Place) -> Option<Version> {
        let fields = self.0.get_mut(&place.0)?;
        let removed = Arc::make_mut(fields).remove(&place.1);
        if fields.is_empty() {
            self.0.remove(&place.0);
        }
        removed
    }

    pub fn entries(&self) -> impl Iterator<Item = (&Root, &Selector, &Version)> + '_ {
        self.0.iter().flat_map(|(root, fields)| fields.iter().map(move |(sel, ver)| (root, sel, ver)))
    }

    pub fn values(&self) -> impl Iterator<Item = &Version> + '_ {
        self.0.values().flat_map(|fields| fields.values())
    }

    pub fn array(&mut self, root: &Root, len: usize, definition: Site, phase: Phase) {
        let value = Value::Number((len as f64).to_bits());
        self.write(Place(root.clone(), Selector::ArrayLength), Version { value, definition, phase });
    }

    pub fn elements(&self, value: &Value) -> Option<impl Iterator<Item = Value> + '_> {
        let Value::Object(root) = value else { return None };
        let Value::Number(bits) = self.read(&Place(root.clone(), Selector::ArrayLength)) else { return None };
        let root = root.clone();
        Some((0..f64::from_bits(bits) as usize).map(move |i| self.read(&Place(root.clone(), Selector::Field(i.to_string().into())))))
    }

    pub fn read(&self, place: &Place) -> Value {
        if place.1 == Selector::Unknown {
            return Value::Unknown;
        }
        let fields = self.0.get(&place.0);
        if let Some(version) = fields.and_then(|m| m.get(&place.1)) {
            return version.value.clone();
        }
        let Place(root, key) = place;
        if let Selector::Field(name) = key
            && fields.is_some_and(|m| m.contains_key(&Selector::Setter(name.clone())))
        {
            return Value::Undefined;
        }
        // A constructed instance points at the class's method table, never another instance.
        if matches!(key, Selector::Field(_) | Selector::Setter(_))
            && let Some(Version { value: Value::Object(prototype), .. }) = fields.and_then(|m| m.get(&Selector::Prototype))
        {
            return self.0.get(prototype).and_then(|m| m.get(key)).map(|v| v.value.clone()).unwrap_or_default();
        }
        if let Selector::Field(name) = key
            && name.parse::<u32>().is_err()
            && let Some(len) = fields.and_then(|m| m.get(&Selector::ArrayLength))
        {
            return if &**name == "length" { len.value.clone() } else { Value::Unknown };
        }
        if let (Root::Allocation(..), Selector::Field(name)) = (root, key)
            && !fields.is_some_and(|m| m.contains_key(&Selector::Unknown))
            && !matches!(
                &**name,
                "constructor" | "hasOwnProperty" | "valueOf" | "isPrototypeOf" | "toString" | "propertyIsEnumerable" | "toLocaleString"
            )
            && !name.starts_with("__")
        {
            return Value::Absent;
        }
        Value::Unknown
    }

    pub fn write(&mut self, place: Place, version: Version) {
        if place.1 == Selector::Unknown {
            let mut next = BTreeMap::new();
            next.insert(Selector::Unknown, version);
            self.0.insert(place.0, Arc::new(next));
            return;
        }
        let fields = Arc::make_mut(self.0.entry(place.0).or_default());
        if let Selector::Field(name) = &place.1 {
            fields.remove(&Selector::PossibleCallback(name.clone()));
            if let Some(len) = fields.get_mut(&Selector::ArrayLength)
                && (&**name == "length"
                    || (name
                        .parse::<u32>()
                        .is_ok_and(|i| matches!(len.value, Value::Number(bits) if f64::from(i) >= f64::from_bits(bits)))))
            {
                len.value = Value::Unknown;
            }
        }
        fields.insert(place.1, version);
    }

    /// A callback installed before an open spread can still escape via this object.
    /// The field is no longer a definite target of a call.
    pub fn open_spread(&mut self, root: Root, version: Version) {
        let mut next = BTreeMap::new();
        if let Some(old) = self.0.get(&root) {
            for (sel, val) in old.iter() {
                if let Selector::Field(name) = sel
                    && matches!(val.value, Value::Function(..))
                {
                    next.insert(Selector::PossibleCallback(name.clone()), val.clone());
                } else if matches!(sel, Selector::PossibleCallback(_)) {
                    next.insert(sel.clone(), val.clone());
                }
            }
        }
        next.insert(Selector::Unknown, version);
        self.0.insert(root, Arc::new(next));
    }

    /// The transitive mutable state reachable from the arguments. Keep alias equality.
    pub fn reachable(&self, inputs: impl IntoIterator<Item = Root>) -> Self {
        let mut pending = inputs.into_iter().collect::<Vec<_>>();
        let mut seen = BTreeSet::new();
        let mut result = Self::default();
        while let Some(root) = pending.pop() {
            if !seen.insert(root.clone()) {
                continue;
            }
            if let Some(fields) = self.0.get(&root) {
                for v in fields.values() {
                    if let Value::Object(child) = &v.value {
                        pending.push(child.clone());
                    }
                }
                result.0.insert(root, Arc::clone(fields));
            }
        }
        result
    }
}
