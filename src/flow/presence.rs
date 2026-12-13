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

/// On both paths out of `acc[k] ??= {}` the same entry exists. A subsequent
/// synchronous iteration can read it through its captured bindings.
pub(super) fn initialized_entry(cx: &super::interp::Cx, base: crate::model::Local, key: &crate::model::Key) -> Option<()> {
    use super::interp::{Cx, Target, resolve};
    use crate::model::{AllocKind, CalleeRef, Effects, Key, Local, Op, Slot, Term, Test};
    let Key::Dynamic(index) = *key else { return None };
    if !cx.function.inline {
        return None;
    }
    let parent = cx.function.parent?;
    let (file, child) = cx.program.calls.functions[cx.id];
    let outer = Cx::new(cx.program, cx.summaries, cx.program.functions_of(file).start + parent)?;
    let captured = |cx: &Cx, local: Local| {
        let at = cx.defs[local as usize]?;
        match cx.body.ops[at as usize] {
            Op::LoadOuter { slot: Slot::Captured { function, local }, .. } => Some((function, local)),
            _ => None,
        }
    };
    let root = captured(cx, base)?;
    let key = captured(cx, index)?;
    let identity = |l: Local| captured(&outer, l).unwrap_or((parent, l));
    let invalidates = |op: &Op| match op {
        Op::StoreOuter { slot: Slot::Captured { function, local }, .. } => [root, key].contains(&(*function, *local)),
        Op::Delete { .. } | Op::Await { .. } | Op::Yield { .. } => true,
        _ => false,
    };
    let may_write = |context: &Cx, at: u32| match resolve(context, at) {
        Target::Function { summary, .. } => summary.effects.any(Effects::CLOBBERS.with(Effects::UNKNOWN)),
        Target::Platform(row) => row.effects.any(Effects::CLOBBERS) || row.writes_arg.is_some(),
        Target::Unknown => true,
    };
    if cx.body.ops.iter().enumerate().any(|(i, op)| {
        invalidates(op)
            || match op {
                Op::Store { base, .. } => captured(cx, *base) == Some(root),
                Op::Call { args, this, .. } => {
                    may_write(cx, i as u32)
                        || this.is_some_and(|l| captured(cx, l) == Some(root))
                        || args.iter().any(|a| captured(cx, a.value) == Some(root))
                }
                _ => false,
            }
    }) {
        return None;
    }
    for block in &outer.body.blocks {
        let Term::Branch { on, test: Test::Nullish, then, otherwise } = block.term else { continue };
        let Some(at) = outer.defs[on as usize] else { continue };
        let Op::Load { base, key: Key::Dynamic(k), .. } = outer.body.ops[at as usize] else { continue };
        if identity(base) != root || identity(k) != key {
            continue;
        }
        if !matches!(outer.body.blocks[then as usize].term,Term::Goto(join) if join==otherwise) {
            continue;
        }
        let initialized = outer.body.block_ops(then).any(|(_, op)| {
            let Op::Store { base: b, key: Key::Dynamic(i), from } = op else {
                return false;
            };
            *b == base
                && *i == k
                && outer.defs[*from as usize]
                    .is_some_and(|d| matches!(outer.body.ops[d as usize], Op::Alloc { kind: AllocKind::Object, .. }))
        });
        if !initialized {
            continue;
        }
        let mut closure = None;
        for (i, op) in outer.body.block_ops(otherwise) {
            if invalidates(op) || op.defines().is_some_and(|l| [root, key].contains(&identity(l))) {
                break;
            }
            match op {
                Op::Closure { to, function } if *function == child => closure = Some(*to),
                Op::Store { .. } => break,
                Op::Call { callee: CalleeRef::Site(site), args, .. }
                    if closure.is_some() && args.first().is_some_and(|a| Some(a.value) == closure && !a.spread) =>
                {
                    let span = outer.body.spans[i as usize];
                    if outer.function.calls[*site as usize].name == "forEach"
                        && outer.facts.oracle_types.get(&(span.start, span.end)).is_some_and(|ty| ty.bundled)
                    {
                        return Some(());
                    }
                    break;
                }
                Op::Call { args, this, .. }
                    if may_write(&outer, i)
                        || this.is_some_and(|l| identity(l) == root)
                        || args.iter().any(|a| identity(a.value) == root) =>
                {
                    break;
                }
                _ => {}
            }
        }
    }
    None
}

/// Node's address is nullable before 'listening' and after 'close'. The awaited
/// Promise below can only fulfill via this fresh server's listening callback.
pub(super) fn listening(cx: &super::interp::Cx, at: u32, server: crate::model::Local) -> Option<()> {
    use crate::model::{Callee, CalleeRef, Op, Slot};
    let creation = cx.defs[server as usize]?;
    let creation = match cx.body.ops[creation as usize] {
        Op::Copy { from, .. } => cx.defs[from as usize]?,
        _ => creation,
    };
    let Op::Call { callee: CalleeRef::Site(site), .. } = &cx.body.ops[creation as usize] else { return None };
    let Callee::Import { import, name } = &cx.function.calls[*site as usize].callee else { return None };
    if name != "createServer" || !matches!(cx.facts.imports[*import].specifier.as_str(), "node:http" | "node:https" | "http" | "https") {
        return None;
    }
    let block = cx.body.blocks.iter().find(|block| block.ops.contains(&creation) && block.ops.contains(&at))?;
    let before = cx.body.ops.get((creation + 1) as usize..at as usize)?;
    let [
        prefix @ ..,
        Op::Closure { to: executor, function },
        Op::Call { to, callee: CalleeRef::Global(name), args, new: true, .. },
        Op::Await { of, .. },
    ] = before
    else {
        return None;
    };
    if cx.atom(*name) != "Promise"
        || to != of
        || !matches!(args.as_slice(),[arg] if !arg.spread && arg.value==*executor)
        || !prefix.iter().all(|op| matches!(op,Op::Copy{to,..} if *to==server))
        || block.unwind.is_some()
    {
        return None;
    }
    let (_, parent) = cx.program.calls.functions[cx.id];
    let body = cx.facts.flows[*function].as_ref()?;
    if body.params == 0 || body.order.len() != 1 {
        return None;
    }
    let [
        Op::LoadOuter { to: receiver, slot: Slot::Captured { function: owner, local } },
        params @ ..,
        Op::Call { callee: CalleeRef::Site(site), this: Some(this), args, .. },
    ] = body.ops.as_slice()
    else {
        return None;
    };
    if *owner != parent
        || *local != server
        || receiver != this
        || cx.facts.functions[*function].calls[*site as usize].name != "listen"
        || !params.iter().all(|op| matches!(op, Op::Const { .. }))
        || !args.last().is_some_and(|arg| !arg.spread && arg.value == 0)
    {
        return None;
    }
    Some(())
}
