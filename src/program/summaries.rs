//! Compute the effect projection in dependency order. A changed recursive summary wakes only
//! the members that read it.

use super::calls;
use super::places::{Body, Site};
use crate::finding::Finding;
use crate::flow::{EffectsDomain, interp};
use crate::flow::{observation, query};
use crate::model::{Effects, FunctionId, MutationKind, Op, Pending, Program, Summary, Term, Throws, Trust, Unless};
use rayon::prelude::*;

use std::collections::{BTreeMap, BTreeSet};

/// Summarize only `roots` and the functions they transitively reach through calls and closures.
/// Unreached slots stay `Summary::default()`.
pub fn compute_reached(program: &Program, roots: &BTreeSet<FunctionId>) -> Vec<Summary> {
    let graph = &program.calls;
    let total = graph.functions.len();
    if roots.is_empty() || total == 0 {
        return vec![Summary::default(); total];
    }
    let mut first = vec![0usize; program.files.len()];
    for (id, (file, index)) in graph.functions.iter().enumerate() {
        if *index == 0 {
            first[*file] = id;
        }
    }
    let mut reached = BTreeSet::new();
    let mut stack: Vec<FunctionId> = roots.iter().copied().collect();
    let mut adj: BTreeMap<FunctionId, Vec<FunctionId>> = BTreeMap::new();
    while let Some(id) = stack.pop() {
        if !reached.insert(id) {
            continue;
        }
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
        for &target in &out {
            if !reached.contains(&target) {
                stack.push(target);
            }
        }
        adj.insert(id, out);
    }
    let nodes: Vec<FunctionId> = reached.iter().copied().collect();
    let mut dense = BTreeMap::new();
    for (i, &id) in nodes.iter().enumerate() {
        dense.insert(id, i);
    }
    let sub_edges: Vec<Vec<usize>> = nodes.iter().map(|id| adj[id].iter().map(|t| dense[t]).collect()).collect();
    let components = crate::graph::scc(&sub_edges);
    let mut component_of = vec![0usize; nodes.len()];
    for (c, members) in components.iter().enumerate() {
        for &m in members {
            component_of[m] = c;
        }
    }
    let mut level = vec![0usize; components.len()];
    for (c, members) in components.iter().enumerate() {
        level[c] = members
            .iter()
            .flat_map(|&m| &sub_edges[m])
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
    let named = calls::named(&program.files, graph);
    let mut full_edges = vec![Vec::new(); total];
    for (id, out) in adj {
        full_edges[id] = out;
    }
    let mut summaries = vec![Summary::default(); total];
    for components_here in levels {
        let (single, cyclic): (Vec<usize>, Vec<usize>) = components_here
            .into_iter()
            .partition(|&c| components[c].len() == 1 && !sub_edges[components[c][0]].contains(&components[c][0]));
        let done: Vec<(FunctionId, Summary)> = single
            .par_iter()
            .map(|&c| {
                let id = nodes[components[c][0]];
                (id, summarize(program, &summaries, id, named[id]))
            })
            .collect();
        for (id, summary) in done {
            summaries[id] = summary;
        }
        for c in cyclic {
            let members: Vec<FunctionId> = components[c].iter().map(|&m| nodes[m]).collect();
            iterate(program, &mut summaries, &members, &named, &full_edges);
        }
    }
    for &id in &nodes {
        summaries[id].forwards_to = calls::forwards_to(&program.files, graph, id);
    }
    summaries
}

pub fn update(
    program: &Program,
    previous: Option<&Program>,
    dirty: &mut BTreeSet<usize>,
    old_to_new_file: Option<&[Option<crate::model::FileId>]>,
    new_to_old_fn: Option<&[Option<FunctionId>]>,
) -> Vec<Summary> {
    let graph = &program.calls;
    let named = calls::named(&program.files, graph);
    let edges = edges(program);
    let components = crate::graph::scc(&edges);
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
    let mut extra_dirty = Vec::new();
    let mut summaries: Vec<_> = graph
        .functions
        .iter()
        .enumerate()
        .map(|(id, (file, _))| {
            if dirty.contains(file) {
                Summary::default()
            } else {
                let prev = previous.expect("reusable component");
                let old_id = new_to_old_fn.and_then(|m| m[id]).unwrap_or(id);
                let mut cloned = prev.summaries[old_id].clone();
                if let Some(file_map) = old_to_new_file {
                    let mut ok = true;
                    for fact in &mut cloned.outer {
                        if let Some(nf) = file_map.get(fact.file).copied().flatten() {
                            fact.file = nf;
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    if !ok {
                        extra_dirty.push(*file);
                        return Summary::default();
                    }
                }
                cloned
            }
        })
        .collect();
    dirty.extend(extra_dirty);
    for components_here in levels {
        let (single, cyclic): (Vec<usize>, Vec<usize>) = components_here
            .into_iter()
            .filter(|&c| components[c].iter().any(|&id| dirty.contains(&graph.functions[id].0)))
            .partition(|&c| components[c].len() == 1 && !edges[components[c][0]].contains(&components[c][0]));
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
            iterate(program, &mut summaries, &components[c], &named, &edges);
        }
    }
    for (id, summary) in summaries.iter_mut().enumerate() {
        summary.forwards_to = calls::forwards_to(&program.files, graph, id);
    }
    summaries
}

/// Iterates one recursive component to its fixed point in callee-first DFS postorder so long
/// cycles converge in ~2 sweeps instead of O(|SCC|^2).
fn iterate(program: &Program, summaries: &mut [Summary], members: &[FunctionId], named: &[Effects], edges: &[Vec<FunctionId>]) {
    let mut local_of = std::collections::HashMap::with_capacity(members.len());
    for (idx, &id) in members.iter().enumerate() {
        local_of.insert(id, idx);
    }
    let mut readers: Vec<Vec<usize>> = vec![Vec::new(); members.len()];
    let mut intra: Vec<Vec<usize>> = vec![Vec::new(); members.len()];
    for (caller_idx, &caller) in members.iter().enumerate() {
        for &callee in &edges[caller] {
            if let Some(&callee_idx) = local_of.get(&callee) {
                readers[callee_idx].push(caller_idx);
                intra[caller_idx].push(callee_idx);
            }
        }
    }
    // Iterative DFS postorder gives callees smaller ranks than their callers.
    let mut visited = vec![false; members.len()];
    let mut rank = vec![0usize; members.len()];
    let mut next_rank = 0usize;
    let mut stack: Vec<(usize, usize)> = Vec::with_capacity(members.len());
    for start in 0..members.len() {
        if visited[start] {
            continue;
        }
        visited[start] = true;
        stack.push((start, 0));
        while let Some((u, pos)) = stack.last_mut() {
            if let Some(&v) = intra[*u].get(*pos) {
                *pos += 1;
                if !visited[v] {
                    visited[v] = true;
                    stack.push((v, 0));
                }
            } else {
                let done = *u;
                stack.pop();
                rank[done] = next_rank;
                next_rank += 1;
            }
        }
    }
    let max_evals = members.len().saturating_mul(256).max(4096);
    let mut evals = 0usize;
    let mut work: BTreeSet<(usize, usize)> = (0..members.len()).map(|i| (rank[i], i)).collect();
    while let Some((_, idx)) = work.pop_first() {
        evals += 1;
        let id = members[idx];
        let mut next = summarize(program, summaries, id, named[id]);
        let old = &summaries[id];
        // Recursive calls can expose the same mutation through different fields on each turn.
        for (new, prev) in next.params.iter_mut().zip(&old.params).chain([(&mut next.this, &old.this)]) {
            if new.mutates.kind == prev.mutates.kind && new.mutates.path != prev.mutates.path {
                new.mutates.path = vec![String::from("*")];
            }
        }
        if next != *old {
            if evals > max_evals {
                next.effects = next.effects.with(Effects::UNKNOWN);
                next.trust = Trust::Truncated;
                summaries[id] = next;
                continue;
            }
            summaries[id] = next;
            for &caller_idx in &readers[idx] {
                work.insert((rank[caller_idx], caller_idx));
            }
        }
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Verdict {
    Stands,
    Refuted,
    Open,
}

/// A counterexample settles an obligation even if some other target is still open.
fn stands(cx: &interp::Cx, pending: &Pending) -> Verdict {
    let mut result = Verdict::Stands;
    for unless in &pending.unless {
        let site = match *unless {
            Unless::Impure { site } | Unless::Throws { site } => site,
        };
        debug_assert_eq!(site.body, Body::Function(cx.id));
        if cx.program.calls.semantics.unresolved_exits.contains(&site) {
            result = Verdict::Open;
            continue;
        }
        let answer = match interp::resolve(cx, site.op) {
            interp::Target::Function { summary, .. } if summary.effects.has(Effects::UNKNOWN) => Verdict::Open,
            interp::Target::Function { summary, .. } => {
                let impure = !summary.effects.is_pure()
                    || summary.this.mutates.kind != MutationKind::None
                    || summary.params.iter().any(|p| p.mutates.kind != MutationKind::None || p.invoked.later || p.escapes.stored);
                let throws =
                    matches!(summary.throws, Throws::May { sync: true, .. }) || cx.program.calls.semantics.may_throw.contains(&site);
                let blocked = match unless {
                    Unless::Impure { .. } => impure || throws || summary.throws.may() || !observation::harmless(cx, site.op),
                    Unless::Throws { .. } => throws,
                };
                if blocked { Verdict::Refuted } else { Verdict::Stands }
            }
            interp::Target::Platform(row) if matches!(unless, Unless::Throws { .. }) && row.now == 0 => {
                let Op::Call { args, .. } = &cx.body.ops[site.op as usize] else { return Verdict::Open };
                if row.throws {
                    Verdict::Refuted
                } else if observation::valid_arguments(cx, site.op, row, args) {
                    Verdict::Stands
                } else {
                    Verdict::Open
                }
            }
            _ if observation::harmless(cx, site.op) => Verdict::Stands,
            _ => Verdict::Open,
        };
        match answer {
            Verdict::Refuted => return Verdict::Refuted,
            Verdict::Open => result = Verdict::Open,
            Verdict::Stands => {}
        }
    }
    result
}

/// Finish the syntax rules after linking, with one obligation per actual lowered call.
pub fn resolve_pending(program: &Program, findings: &mut Vec<Finding>) {
    use crate::front::local::{ignored_pure_return, unthrowing_try};
    let mut candidates = vec![Vec::new(); program.calls.functions.len()];
    let mut ready = Vec::new();
    for finding in findings.drain(..) {
        if finding.rule.name() == ignored_pure_return::RULE.id
            && let Some(id) = program.function_at(&finding.path, finding.span)
        {
            candidates[id].push(finding);
        } else {
            ready.push(finding);
        }
    }
    let resolved: Vec<Vec<Finding>> = candidates
        .into_par_iter()
        .enumerate()
        .map(|(id, id_candidates)| {
            let (file, index) = program.calls.functions[id];
            let Some(Some(body)) = program.files[file].flows.get(index) else { return Vec::new() };
            if body.handlers.is_empty() && id_candidates.is_empty() {
                return Vec::new();
            }
            let Some(cx) = interp::Cx::new(program, &program.summaries, id) else { return Vec::new() };
            let site = |op| Site::new(Body::Function(id), op);
            let mut pending = Vec::new();
            for finding in id_candidates {
                let unless = body
                    .ops
                    .iter()
                    .enumerate()
                    .filter(|&(i, op)| matches!(op, Op::Call { .. }) && body.spans[i] == finding.span)
                    .map(|(i, _)| Unless::Impure { site: site(i as u32) })
                    .collect();
                pending.push(Pending { finding, unless });
            }
            for &(handler, span) in &body.handlers {
                let mut unless = Vec::new();
                let mut other_throw = false;
                for &(block, _) in &body.order {
                    let block = &body.blocks[block as usize];
                    if block.unwind != Some(handler) {
                        continue;
                    }
                    other_throw |= matches!(block.term, Term::Throw(_));
                    for op in block.ops.clone() {
                        let instr = &body.ops[op as usize];
                        if matches!(instr, Op::Call { .. }) {
                            unless.push(Unless::Throws { site: site(op) });
                        } else {
                            other_throw |= query::implicit_throw(instr);
                        }
                    }
                }
                if !other_throw && !unless.is_empty() {
                    let path = program.function_path(id);
                    let text = &program.snapshot.text(path).expect("source")[span.start as usize..span.end as usize];
                    let finding = Finding::new(
                        &unthrowing_try::RULE,
                        path,
                        span,
                        &cx.function.anchor,
                        text,
                        "the calls in this `try` cannot throw into its handler".into(),
                    );
                    pending.push(Pending { finding, unless });
                }
            }
            pending.into_iter().filter(|p| stands(&cx, p) == Verdict::Stands).map(|p| p.finding).collect()
        })
        .collect();
    for batch in resolved {
        ready.extend(batch);
    }
    *findings = ready;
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

#[cfg(test)]
mod tests {
    use super::{Body, Site, Verdict, stands};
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
        assert_eq!(crate::graph::scc(&edges), vec![vec![3], vec![1, 2], vec![0]]);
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
            ("read", of(&[Effects::IO, Effects::THROWS])),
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
        let cx = crate::flow::interp::Cx::new(&program, &program.summaries, f).unwrap();
        let site = |name: &str| {
            let index = function.calls.iter().position(|c| c.name == name).unwrap() as u32;
            let op = cx
                .body
                .ops
                .iter()
                .position(|op| matches!(op, crate::model::Op::Call { callee: crate::model::CalleeRef::Site(s), .. } if *s == index))
                .unwrap();
            Site::new(Body::Function(f), op as u32)
        };
        let pending = |unless: Unless| Pending { finding: finding.clone(), unless: vec![unless] };
        assert_eq!(stands(&cx, &pending(Unless::Impure { site: site("calm") })), Verdict::Stands);
        assert_eq!(stands(&cx, &pending(Unless::Impure { site: site("bump") })), Verdict::Refuted);
        assert_eq!(stands(&cx, &pending(Unless::Throws { site: site("other") })), Verdict::Open);
        assert_eq!(stands(&cx, &pending(Unless::Throws { site: site("bump") })), Verdict::Stands);
    }
}
