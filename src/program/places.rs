//! Addresses shared by the call solver and its consumers. Atoms in two files need not have the same number.

use crate::model::{FileId, FunctionId, Local, Program, Slot};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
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

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Edge {
    Normal,
    Throw,
    Suspend,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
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

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Root {
    Module(FileId),
    Allocation(Site, Option<Site>),
    Closure(FunctionId, Option<Site>),
    Global,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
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

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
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

#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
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

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub enum Phase {
    #[default]
    Now,
    Later,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Version {
    pub value: Value,
    pub definition: Site,
    pub phase: Phase,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Heap(pub BTreeMap<Place, Version>);

impl Heap {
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
        if let Some(version) = self.0.get(place) {
            return version.value.clone();
        }
        let Place(root, key) = place;
        if let Selector::Field(name) = key
            && self.0.contains_key(&Place(root.clone(), Selector::Setter(name.clone())))
        {
            return Value::Undefined;
        }
        // A constructed instance points at the class's method table, never another instance.
        if matches!(key, Selector::Field(_) | Selector::Setter(_))
            && let Some(Version { value: Value::Object(prototype), .. }) = self.0.get(&Place(root.clone(), Selector::Prototype))
        {
            return self.0.get(&Place(prototype.clone(), key.clone())).map(|v| v.value.clone()).unwrap_or_default();
        }
        if let Selector::Field(name) = key
            && name.parse::<u32>().is_err()
            && let Some(len) = self.0.get(&Place(root.clone(), Selector::ArrayLength))
        {
            return if &**name == "length" { len.value.clone() } else { Value::Unknown };
        }
        if let (Root::Allocation(..), Selector::Field(name)) = (root, key)
            && !self.0.contains_key(&Place(root.clone(), Selector::Unknown))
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
            self.0.retain(|p, _| p.0 != place.0);
        } else if let Selector::Field(name) = &place.1 {
            self.0.remove(&Place(place.0.clone(), Selector::PossibleCallback(name.clone())));
            if let Some(len) = self.0.get_mut(&Place(place.0.clone(), Selector::ArrayLength))
                && (&**name == "length"
                    || (name
                        .parse::<u32>()
                        .is_ok_and(|i| matches!(len.value, Value::Number(bits) if f64::from(i) >= f64::from_bits(bits)))))
            {
                len.value = Value::Unknown;
            }
        }
        self.0.insert(place, version);
    }

    /// A callback installed before an open spread can still escape via this object.
    /// The field is no longer a definite target of a call.
    pub fn open_spread(&mut self, root: Root, version: Version) {
        let start = Place(root.clone(), Selector::Field("".into()));
        let end = Place(root.clone(), Selector::Unknown);
        let mut callbacks = Vec::new();
        for (place, old) in self.0.extract_if(start..=end.clone(), |_, _| true) {
            if let Selector::Field(name) = place.1
                && matches!(old.value, Value::Function(..))
            {
                callbacks.push((Place(root.clone(), Selector::PossibleCallback(name)), old));
            }
        }
        self.0.extend(callbacks);
        self.0.insert(end, version);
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
            let start = Place(root.clone(), Selector::Field("".into()));
            for (p, v) in self.0.range(start..).take_while(|(p, _)| p.0 == root) {
                if let Value::Object(child) = &v.value {
                    pending.push(child.clone());
                }
                result.0.insert(p.clone(), v.clone());
            }
        }
        result
    }
}
