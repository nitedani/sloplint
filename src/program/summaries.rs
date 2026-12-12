//! Every function's `Summary`, bottom-up over the call graph: callees before callers, so a call is
//! instantiated from its callee's final summary. A strongly connected component (mutual or self
//! recursion) iterates its members in id order from the empty summary until none changes, at most
//! `ROUNDS` times; a component that does not settle is truncated, which reads as unknown. A function
//! with no lowered body is opaque: unknown, never pure.

use super::calls;
use crate::finding::Finding;
use crate::flow::{EffectsDomain, interp};
use crate::model::{Access, Effects, FunctionId, Op, Pending, Program, Slot, Summary, Trust, Unless};
use rayon::prelude::*;

/// Rounds a component iterates before its members are truncated.
const ROUNDS: usize = 8;

pub fn compute(program: &Program) -> Vec<Summary> {
    let graph = &program.calls;
    let named = calls::named(&program.files, graph);
    let edges = edges(program);
    let components = tarjan(&edges);
    // A component's level is one more than its callees' highest, so components of one level read only
    // finished summaries and run in parallel.
    let mut component_of = vec![0usize; edges.len()];
    for (c, members) in components.iter().enumerate() {
        for &m in members {
            component_of[m] = c;
        }
    }
    let mut level = vec![0usize; components.len()];
    for (c, members) in components.iter().enumerate() {
        level[c] = members
            .iter()
            .flat_map(|&m| &edges[m])
            .map(|&callee| component_of[callee])
            .filter(|&d| d != c)
            .map(|d| level[d] + 1)
            .max()
            .unwrap_or(0);
    }
    let mut levels: Vec<Vec<usize>> = vec![Vec::new(); level.iter().max().map_or(0, |l| l + 1)];
    for (c, l) in level.iter().enumerate() {
        levels[*l].push(c);
    }
    let mut summaries = vec![Summary::default(); edges.len()];
    for components_here in levels {
        let (single, cyclic): (Vec<usize>, Vec<usize>) =
            components_here.into_iter().partition(|&c| components[c].len() == 1 && !edges[components[c][0]].contains(&components[c][0]));
        let done: Vec<(FunctionId, Summary)> = single
            .par_iter()
            .map(|&c| {
                let id = components[c][0];
                (id, summarize(program, &summaries, id, named[id]))
            })
            .collect();
        for (id, summary) in done {
            summaries[id] = summary;
        }
        for c in cyclic {
            iterate(program, &mut summaries, &components[c], &named);
        }
    }
    for (id, summary) in summaries.iter_mut().enumerate() {
        summary.forwards_to = calls::forwards_to(&program.files, graph, id);
    }
    summaries
}

/// Iterates one recursive component to its fixed point.
fn iterate(program: &Program, summaries: &mut [Summary], members: &[FunctionId], named: &[Effects]) {
    for _ in 0..ROUNDS {
        let mut changed = false;
        for &id in members {
            let summary = summarize(program, summaries, id, named[id]);
            if summary != summaries[id] {
                summaries[id] = summary;
                changed = true;
            }
        }
        if !changed {
            return;
        }
    }
    for &id in members {
        summaries[id].trust = Trust::Truncated;
        summaries[id].effects = summaries[id].effects.with(Effects::UNKNOWN);
    }
}

/// One function's summary, read against `summaries`. The report pass hands the domain the calls
/// nothing resolves, with their final states.
fn summarize(program: &Program, summaries: &[Summary], id: FunctionId, named: Effects) -> Summary {
    let opaque = || Summary { effects: named.with(Effects::UNKNOWN), trust: Trust::Opaque, ..Summary::default() };
    let Some(cx) = interp::Cx::new(program, summaries, id) else { return opaque() };
    if cx.body.opaque {
        return opaque();
    }
    let mut domain = EffectsDomain::new(&cx);
    let outcome = interp::run(&cx, &mut domain, true);
    domain.summary(&cx, named, outcome.truncated)
}

/// The findings of every file's syntax packs that the summaries do not rule out.
#[allow(dead_code, reason = "the integrator collects the packs' pending findings into `FileFacts::pending` and reports these")]
pub fn settle(program: &Program) -> Vec<Finding> {
    let pending = program.files.iter().flat_map(|f| &f.pending);
    pending.filter(|p| stands(program, p)).map(|p| p.finding.clone()).collect()
}

/// Whether a pending finding stands: no callee it names may do what would rule it out. A call that
/// resolves to no exact summary may do anything, so it rules the finding out (unknown is silent).
fn stands(program: &Program, pending: &Pending) -> bool {
    let finding = &pending.finding;
    let Some(caller) = program.file(&finding.path).and_then(|_| program.function_at(&finding.path, finding.span)) else { return false };
    let callee = |site: u32| {
        let target = program.calls.targets[caller].get(site as usize).copied().flatten()?;
        Some((target, &program.summaries[target])).filter(|(_, s)| s.trust == Trust::Exact)
    };
    let rules_out = |unless: &Unless| match *unless {
        Unless::Writes { site, ref what } => callee(site).is_none_or(|(target, s)| writes(program, caller, target, s, what)),
        Unless::Impure { site } => callee(site).is_none_or(|(_, s)| !s.effects.is_pure()),
        Unless::Throws { site } => callee(site).is_none_or(|(_, s)| s.throws.may()),
        Unless::Keeps { site, arg } => callee(site)
            .is_none_or(|(_, s)| s.param(usize::from(arg)).is_none_or(|p| p.escapes.stored || p.escapes.captured || p.invoked.later)),
    };
    !pending.unless.iter().any(rules_out)
}

/// Whether `target`, called from `caller`, may write `what`, a slot as `caller`'s file names it.
fn writes(program: &Program, caller: FunctionId, target: FunctionId, summary: &Summary, what: &Slot) -> bool {
    let (file, other) = (program.calls.functions[caller].0, program.calls.functions[target].0);
    let atoms = |f: usize| &program.files[f].atoms;
    let same = |slot: &Slot| match (slot, what) {
        (Slot::Module(a), Slot::Module(b)) | (Slot::Global(a), Slot::Global(b)) => atoms(other)[*a as usize] == atoms(file)[*b as usize],
        (a, b) => a == b,
    };
    let named = summary.outer.iter().filter(|f| f.access != Access::Read);
    if file != other || summary.outer.len() >= Summary::MAX_OUTER {
        // Slots of another file, or past the slots a summary keeps, cannot be matched by name.
        return summary.effects.any(Effects::WRITES_SLOT.with(Effects::WRITES_GLOBAL));
    }
    named.clone().any(|f| same(&f.slot)) || summary.effects.has(Effects::WRITES_SLOT) && named.count() == 0
}

/// Per function, the functions its summary reads: its resolved calls and the closures it creates.
fn edges(program: &Program) -> Vec<Vec<FunctionId>> {
    let graph = &program.calls;
    let mut first = vec![0usize; program.files.len()];
    for (id, (file, index)) in graph.functions.iter().enumerate() {
        if *index == 0 {
            first[*file] = id;
        }
    }
    (0..graph.functions.len())
        .map(|id| {
            let (file, index) = graph.functions[id];
            let mut out: Vec<FunctionId> = graph.targets[id].iter().flatten().copied().collect();
            if let Some(Some(body)) = program.files[file].flows.get(index) {
                out.extend(body.ops.iter().filter_map(|op| match op {
                    Op::Closure { function, .. } => Some(first[file] + *function),
                    _ => None,
                }));
            }
            out.sort_unstable();
            out.dedup();
            out
        })
        .collect()
}

/// Tarjan's strongly connected components, iteratively, callees' components first; members sorted.
fn tarjan(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    const UNSEEN: usize = usize::MAX;
    let n = edges.len();
    let mut index = vec![UNSEEN; n];
    let mut low = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut stack = Vec::new();
    let mut components = Vec::new();
    let mut next = 0usize;
    for root in 0..n {
        if index[root] != UNSEEN {
            continue;
        }
        // (node, position in its edge list)
        let mut frames = vec![(root, 0usize)];
        index[root] = next;
        low[root] = next;
        next += 1;
        stack.push(root);
        on_stack[root] = true;
        while let Some(&mut (v, ref mut at)) = frames.last_mut() {
            if let Some(&w) = edges[v].get(*at) {
                *at += 1;
                if index[w] == UNSEEN {
                    index[w] = next;
                    low[w] = next;
                    next += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    frames.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
                continue;
            }
            frames.pop();
            if let Some(&(parent, _)) = frames.last() {
                low[parent] = low[parent].min(low[v]);
            }
            if low[v] == index[v] {
                let mut members = Vec::new();
                while let Some(w) = stack.pop() {
                    on_stack[w] = false;
                    members.push(w);
                    if w == v {
                        break;
                    }
                }
                members.sort_unstable();
                components.push(members);
            }
        }
    }
    components
}

#[cfg(test)]
mod tests {
    use super::{stands, tarjan};
    use crate::config::{Filters, Policy};
    use crate::finding::Finding;
    use crate::model::{Effects, Pending, Program, Unless};
    use crate::snapshot::Snapshot;

    fn program(files: &[(&str, &str)]) -> Program {
        let snapshot = Snapshot::from_texts(files);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        crate::program::analyze(&snapshot, &policy).unwrap().program
    }

    fn id(program: &Program, name: &str) -> usize {
        (0..program.calls.functions.len()).find(|id| program.function(*id).name.as_deref() == Some(name)).unwrap()
    }

    /// The bits of `mask` each named function of `src/a.ts` has, in source order.
    fn effects(text: &str, mask: Effects) -> Vec<(String, Effects)> {
        let program = program(&[("src/a.ts", text)]);
        let named = (0..program.calls.functions.len()).filter_map(|id| Some((program.function(id).name.clone()?, id)));
        named.map(|(name, id)| (name, program.summaries[id].effects.only(mask))).collect()
    }

    fn of(bits: &[Effects]) -> Effects {
        bits.iter().fold(Effects::default(), |all, bit| all.with(*bit))
    }

    #[test]
    fn components_come_callees_first() {
        // 0 -> 1 <-> 2 -> 3
        let edges = vec![vec![1], vec![2], vec![1, 3], vec![]];
        assert_eq!(tarjan(&edges), vec![vec![3], vec![1, 2], vec![0]]);
    }

    #[test]
    fn each_effect_is_derived_from_the_body_and_joined_over_what_it_calls() {
        let text = "import { readFileSync } from 'node:fs'\nimport { thing } from 'some-package'\nlet count = 0\n\
            export const pure = (x: number) => Math.max(x * x, 0)\n\
            export const chained = (xs: number[]) => xs.map((x) => Math.max(x, 0)).filter((x) => x > 1)\n\
            export const local = () => {\n  const xs: number[] = []\n  xs.push(1)\n  return JSON.stringify(xs)\n}\n\
            export const clock = () => Math.random()\n\
            export const env = () => process.env.HOME\n\
            export const log = () => console.log('hi')\n\
            export const read = (p: string) => readFileSync(p, 'utf8')\n\
            export const viaClock = () => clock() + 1\n\
            export const bump = () => {\n  count += 1\n}\n\
            export const viaBump = () => bump()\n\
            export const fill = (xs: number[]) => xs.push(1)\n\
            export async function wait() {\n  await Promise.resolve(1)\n}\n\
            export const viaWait = () => wait()\n\
            export const external = () => thing()\n\
            export function fail(x: number) {\n  if (x < 0) throw new Error('negative')\n  return x\n}\n\
            export const viaFail = () => fail(1)\n";
        let mask = of(&[Effects::WRITES_OUTER, Effects::IO, Effects::AWAITS, Effects::UNKNOWN, Effects::THROWS]);
        let none = Effects::default();
        let expected = [
            ("pure", none),
            // What `map` returns has no tag the syntax gives, so `filter` on it resolves to nothing.
            ("chained", Effects::UNKNOWN),
            ("local", Effects::THROWS),
            ("clock", Effects::IO),
            ("env", Effects::IO),
            ("log", Effects::IO),
            ("read", of(&[Effects::IO, Effects::UNKNOWN])),
            ("viaClock", Effects::IO),
            ("bump", Effects::WRITES_OUTER),
            ("viaBump", Effects::WRITES_OUTER),
            ("fill", Effects::WRITES_OUTER),
            ("wait", Effects::AWAITS),
            // The callee's suspension is not the caller's: the caller does not await it.
            ("viaWait", none),
            ("external", Effects::UNKNOWN),
            ("fail", Effects::THROWS),
            ("viaFail", Effects::THROWS),
        ];
        let expected: Vec<(String, Effects)> = expected.into_iter().map(|(n, e)| (n.to_string(), e)).collect();
        assert_eq!(effects(text, mask), expected);
    }

    #[test]
    fn a_callback_run_now_brings_its_effects_and_a_captured_variable_of_the_caller_stays_its_own() {
        let text = "let seen: string[] = []\n\
            export function first(xs: string[]) {\n  xs.forEach((x) => {\n    seen.push(x)\n  })\n}\n\
            export function counted(xs: string[]) {\n  let n = 0\n  const bump = () => {\n    n += 1\n  }\n  bump()\n  return n\n}\n";
        let found = effects(text, of(&[Effects::WRITES_OUTER, Effects::UNKNOWN]));
        // `forEach` is a method of whatever `xs` is: the call is unknown, and the callback may run.
        assert_eq!(found[0], ("first".to_string(), of(&[Effects::WRITES_OUTER, Effects::UNKNOWN])));
        assert_eq!(found[1], ("counted".to_string(), Effects::default()));
    }

    #[test]
    fn a_pending_finding_stands_only_when_no_callee_it_names_may_rule_it_out() {
        let program = program(&[(
            "src/a.ts",
            "import { other } from 'lib'\nlet state = 0\nfunction calm(x: number) {\n  return x + 1\n}\n\
             function bump() {\n  state += 1\n}\nexport function f() {\n  calm(1)\n  bump()\n  other()\n}\n",
        )]);
        let f = id(&program, "f");
        let function = program.function(f);
        let finding =
            Finding::new(crate::rules::RULES[0], &program.files[0].path, function.calls[0].span, &function.anchor, "s", "m".into());
        let site = |name: &str| function.calls.iter().position(|c| c.name == name).unwrap() as u32;
        let pending = |unless: Unless| Pending { finding: finding.clone(), unless: vec![unless] };
        assert!(stands(&program, &pending(Unless::Impure { site: site("calm") })));
        assert!(!stands(&program, &pending(Unless::Impure { site: site("bump") })));
        // A call nothing resolves may do anything.
        assert!(!stands(&program, &pending(Unless::Throws { site: site("other") })));
        assert!(stands(&program, &pending(Unless::Throws { site: site("bump") })));
    }
}
