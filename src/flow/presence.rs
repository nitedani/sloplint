//! A missing property, a present undefined value and null have different guards and defaults.

use super::numeric::NONE;
use crate::model::{Nullability, OracleType, TyTag};

const MISSING: u8 = 1;
const UNDEFINED: u8 = 2;
const NULL: u8 = 4;
const PRIMITIVE: u8 = 8;
const OBJECT: u8 = 16;
const CALLABLE: u8 = 32;
const ABSENT: u8 = MISSING | UNDEFINED | NULL;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Producer {
    Value,
    Field,
    Getter,
    Return,
    Parameter,
    Fulfillment,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Presence {
    alternatives: u8,
    pub source: Producer,
    pub at: u32,
}

impl Presence {
    pub const UNKNOWN: Self = Self { alternatives: 0, source: Producer::Value, at: NONE };

    pub fn from_tag(tag: TyTag) -> Self {
        let alternatives = match tag {
            TyTag::Null => NULL,
            TyTag::Undefined => UNDEFINED,
            TyTag::Function => CALLABLE,
            TyTag::String | TyTag::Number | TyTag::BigInt | TyTag::Bool | TyTag::Symbol => PRIMITIVE,
            TyTag::Unknown => 0,
            _ => OBJECT,
        };
        Self { alternatives, ..Self::UNKNOWN }
    }

    pub fn typed(t: &OracleType, source: Producer, at: u32) -> Self {
        let mut p = Self::from_tag(t.tag);
        p.alternatives |= match t.nullability {
            Nullability::NonNull => 0,
            Nullability::NullOnly => NULL,
            Nullability::MaybeUndefined => UNDEFINED,
            Nullability::Nullable => UNDEFINED | NULL,
        };
        p.witness(source, at)
    }

    pub fn missing(source: Producer, at: u32) -> Self {
        Self { alternatives: MISSING, source, at }
    }

    pub fn witness(mut self, source: Producer, at: u32) -> Self {
        if self.alternatives & ABSENT != 0 {
            self.source = source;
            self.at = at;
        }
        self
    }

    pub fn join(self, other: Self) -> Self {
        let witness = if self.at <= other.at { self } else { other };
        Self { alternatives: self.alternatives | other.alternatives, ..witness }
    }

    pub fn may_be_undefined(self) -> bool {
        self.alternatives & (MISSING | UNDEFINED) != 0
    }

    pub fn may_be_null(self) -> bool {
        self.alternatives & NULL != 0
    }

    pub fn exclude(&mut self, null: bool, undefined: bool) {
        if null {
            self.alternatives &= !NULL;
        }
        if undefined {
            self.alternatives &= !(MISSING | UNDEFINED);
        }
        if self.alternatives & ABSENT == 0 {
            self.at = NONE;
        }
    }
}

/// Concrete object arguments reaching a parameter. A spread leaves the set of fields open.
#[derive(Default)]
pub(super) struct Callers(std::collections::BTreeMap<(usize, usize), Vec<(usize, usize)>>);

impl Callers {
    pub fn record(&mut self, program: &crate::model::Program, caller: usize, site: usize, target: usize) {
        use crate::model::ArgShape;
        let call = &program.function(caller).calls[site];
        if call.spreads {
            return;
        }
        for (i, arg) in call.shapes.iter().enumerate() {
            if matches!(arg, ArgShape::Object { open: false, .. }) {
                self.0.entry((target, i)).or_default().push((caller, site));
            }
        }
    }

    /// Follow a direct field projection through its actual argument. Only closed literals
    /// prove absence. A declared optional field alone cannot overturn a type assertion.
    pub fn missing_field(&self, cx: &super::interp::Cx, at: u32, callee: usize) -> Option<crate::finding::TraceStep> {
        use crate::model::{ArgShape, Key, Op, Term};
        let Op::Call { args, .. } = &cx.body.ops[at as usize] else { return None };
        let (file, index) = *cx.program.calls.functions.get(callee)?;
        let facts = &cx.program.files[file];
        let body = facts.flows.get(index)?.as_ref()?;
        let [Op::Load { base, key: Key::Static(atom), to }] = body.ops.as_slice() else { return None };
        if *base >= body.this() || body.opaque || !matches!(body.blocks.first()?.term,Term::Return(Some(l)) if l==*to) {
            return None;
        }
        let key = &facts.atoms[*atom as usize];
        if matches!(
            key.as_str(),
            "constructor"
                | "toString"
                | "valueOf"
                | "__proto__"
                | "hasOwnProperty"
                | "toLocaleString"
                | "propertyIsEnumerable"
                | "isPrototypeOf"
        ) {
            return None;
        }
        let actual = args.get(*base as usize)?.value;
        if actual >= cx.body.this() || args.iter().any(|arg| arg.spread) {
            return None;
        }
        if cx.body.ops[..at as usize]
            .iter()
            .any(|op| op.defines() == Some(actual) || matches!(op, Op::Store { .. } | Op::Call { .. } | Op::Await { .. }))
        {
            return None;
        }
        let sites = self.0.get(&(cx.id, actual as usize))?;
        sites.iter().find_map(|&(caller, site)| {
            let call = &cx.program.function(caller).calls[site];
            let ArgShape::Object { keys, .. } = &call.shapes[actual as usize] else { return None };
            (!keys.contains(key)).then(|| crate::finding::TraceStep {
                path: cx.program.function_path(caller).clone(),
                span: call.span,
                note: format!("the argument omits `{key}`"),
            })
        })
    }
}
