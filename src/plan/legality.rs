//! What a move may do, one definition each: the solvers read these to prune their candidates.

use crate::finding::Span;
use crate::model::{CalleeRef, DeclKind, Effects, FileFacts, FlowBody, FunctionId, Init, Local, Op, Program, Slot, Term, TopDecl, Use};
use std::collections::BTreeSet;

/// No burden passed to an independent consumer.
pub fn relocates(kept: u32, total: u32) -> bool {
    kept >= total
}

/// It runs code at load, or is a `let`: what a reader sees depends on when its module loads.
pub fn ordered(decl: &TopDecl) -> bool {
    decl.init == Init::Effect || decl.kind == DeclKind::Let
}

/// `u` reads `target` while its module loads, so moving one of them away from the other changes
/// what it reads.
pub fn load_order_blocks(target: &TopDecl, u: &Use) -> bool {
    ordered(target) && u.value && u.at_load
}

/// What a function and the functions written inside it do that its callers see, without spans:
/// the state outside them they write, and whether it may throw, awaits or returns a value.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Behavior {
    pub writes: BTreeSet<String>,
    pub throws: bool,
    pub awaits: bool,
    pub returns: bool,
}

impl Behavior {
    /// The first thing `after` does differently, as a verb: `throws`, `awaits`, `returns`, `writes`.
    pub fn changed(&self, after: &Behavior) -> Option<&'static str> {
        let differs =
            [(self.throws != after.throws, "throws"), (self.awaits != after.awaits, "awaits"), (self.returns != after.returns, "returns")];
        differs.into_iter().find_map(|(d, what)| d.then_some(what)).or_else(|| (self.writes != after.writes).then_some("writes"))
    }
}

/// The function of `facts` that most tightly holds `span`.
pub fn around(facts: &FileFacts, span: Span) -> Option<usize> {
    let holds = facts.functions.iter().enumerate().filter(|(_, f)| f.span.start <= span.start && span.end <= f.span.end);
    holds.min_by_key(|(_, f)| f.span.end - f.span.start).map(|(i, _)| i)
}

/// The behavior of function `index` of `facts` and every function written inside it; `None` when a
/// body is opaque or not lowered. A call adds what the summary of the program function `callee`
/// gives for it (by function index and call site) says.
pub fn behavior(program: &Program, facts: &FileFacts, index: usize, callee: impl Fn(usize, u32) -> Option<FunctionId>) -> Option<Behavior> {
    let inside = |mut f: usize| loop {
        if f == index {
            return true;
        }
        match facts.functions[f].parent {
            Some(parent) => f = parent,
            None => return false,
        }
    };
    let family: Vec<usize> = (0..facts.functions.len()).filter(|f| inside(*f)).collect();
    let mut out = Behavior::default();
    for &f in &family {
        let body = facts.flows.get(f)?.as_ref().filter(|b| !b.opaque)?;
        for block in &body.blocks {
            out.throws |= matches!(block.term, Term::Throw(_));
            out.returns |= f == index && matches!(block.term, Term::Return(Some(_)));
        }
        for op in &body.ops {
            match op {
                Op::Await { .. } => out.awaits |= f == index,
                Op::StoreOuter { slot: Slot::Captured { function, .. }, .. } if family.contains(function) => {}
                Op::StoreOuter { slot, .. } => _ = out.writes.insert(slot_name(facts, slot)),
                Op::Store { base, .. } | Op::Delete { base, .. } => {
                    if let Some(name) = reached(facts, body, f, *base) {
                        out.writes.insert(name);
                    }
                }
                Op::Call { callee: CalleeRef::Site(site), this, .. } => {
                    if let Some(summary) = callee(f, *site).and_then(|id| program.summaries.get(id)) {
                        out.throws |= summary.throws.may();
                        if summary.effects.has(Effects::WRITES_OUTER) || summary.effects.has(Effects::WRITES_SLOT) {
                            out.writes.insert(format!("through `{}`", facts.functions[f].calls[*site as usize].name));
                        }
                    } else if let Some(receiver) = this
                        && is_mutating_array_method(&facts.functions[f].calls[*site as usize].name)
                        && let Some(name) = reached(facts, body, f, *receiver)
                    {
                        out.writes.insert(name);
                    }
                }
                Op::Call { callee: CalleeRef::Member { key }, this: Some(receiver), .. }
                    if is_mutating_array_method(&facts.atoms[*key as usize]) =>
                {
                    if let Some(name) = reached(facts, body, f, *receiver) {
                        out.writes.insert(name);
                    }
                }
                _ => {}
            }
        }
    }
    Some(out)
}

fn is_mutating_array_method(name: &str) -> bool {
    matches!(name, "sort" | "reverse" | "splice" | "fill" | "copyWithin" | "push" | "pop" | "shift" | "unshift")
}

/// The outer state a write through `local` reaches: a parameter, `this`, or a variable outside the function.
fn reached(facts: &FileFacts, body: &FlowBody, function: usize, local: Local) -> Option<String> {
    let mut current = local;
    for _ in 0..body.ops.len() {
        if current < u32::from(body.params) {
            let name =
                body.locals[current as usize].name.map_or_else(|| format!("parameter {current}"), |a| facts.atoms[a as usize].clone());
            return Some(format!("{name} of {}", facts.functions[function].name.as_deref().unwrap_or("a callback")));
        }
        if current == body.this() {
            return Some("`this`".to_string());
        }
        let defined = body.ops.iter().find(|op| op.defines() == Some(current))?;
        current = match defined {
            Op::Load { base, .. } | Op::Copy { from: base, .. } | Op::Assert { from: base, .. } => *base,
            Op::LoadOuter { slot, .. } => return Some(slot_name(facts, slot)),
            _ => return None,
        };
    }
    None
}

fn slot_name(facts: &FileFacts, slot: &Slot) -> String {
    let atom = |a: &u32| facts.atoms[*a as usize].clone();
    match slot {
        Slot::Module(name) | Slot::Global(name) | Slot::Import { name, .. } => atom(name),
        Slot::Captured { function, local } => {
            let body = facts.flows.get(*function).and_then(Option::as_ref);
            let name = body.and_then(|b| b.locals.get(*local as usize)?.name);
            name.map_or_else(|| "a captured variable".to_string(), |a| facts.atoms[a as usize].clone())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::relocates;

    #[test]
    fn relocation_requires_the_whole_burden_to_stay() {
        assert_eq!([relocates(89, 100), relocates(90, 100), relocates(370, 415), relocates(410, 410)], [false, false, false, true]);
    }
}
