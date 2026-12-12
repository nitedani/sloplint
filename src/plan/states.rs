//! `synthesize-union`: the reachable states of each state machine, factored into independent groups, and a union type per constrained group.

use super::{Board, Edit, Generator, Move, MoveKind, PlanCx, Proof, Step};
use crate::model::{FileId, Liveness, MachineKind, Profile, Program, SlotDomain, SlotValue, StateMachine};
use std::collections::{BTreeMap, BTreeSet};

/// The most slots of one component, and reachable states of one, solved; past either, no group is
/// claimed on it.
const SLOTS: usize = 16;
const STATES: usize = 20_000;
/// A group prints as a union when its reachable combinations fit in this many variants, and its
/// invariant when it has at most this many slots.
const VARIANTS: usize = 6;
const INVARIANT_SLOTS: usize = 6;
/// An object type's states are its construction sites; fewer than this says too little.
const SITES: usize = 3;
/// The rules whose findings a union answers when they sit on the machine.
const RULES: &[&str] = &[
    "impossible-states",
    "state-explosion",
    "boolean-state-soup",
    "exclusive-optional-fields",
    "redundant-state-flag",
    "stuck-inflight-flag",
    "module-state",
    "state-accretion",
];

pub struct SynthesizeUnion;

impl Generator for SynthesizeUnion {
    fn generate(&self, _board: &Board, cx: &PlanCx) -> Vec<Move> {
        let program = cx.program;
        let mut aims: BTreeMap<(FileId, usize), Vec<usize>> = BTreeMap::new();
        for (index, reported) in cx.reported.iter().enumerate() {
            let finding = &reported.finding;
            if !RULES.contains(&finding.rule.name()) {
                continue;
            }
            let Some(file) = program.file(&finding.path) else { continue };
            for (m, machine) in program.files[file].machines.iter().enumerate() {
                let on = machine.anchor == finding.anchor || machine.span.contains(finding.span) || finding.span.contains(machine.span);
                if on {
                    aims.entry((file, m)).or_default().push(index);
                }
            }
        }
        let mut moves = Vec::new();
        for ((file, m), aims) in aims {
            let machine = &program.files[file].machines[m];
            for group in machine.groups(program, file) {
                if let Some(union) = group.union(machine) {
                    moves.push(union_move(program, file, m, machine, &group, union, aims.clone()));
                }
            }
        }
        moves
    }
}

fn union_move(
    program: &Program,
    file: FileId,
    m: usize,
    machine: &StateMachine,
    group: &Group,
    union: Vec<Cube>,
    aims: Vec<usize>,
) -> Move {
    let names = group.names(machine);
    let type_name = union_name(machine);
    let first = &machine.slots[usize::from(group.slots[0])];
    let mut steps = vec![Step {
        text: format!("replace {names} with one value of type `{type_name}`: {} of {} combinations", group.reachable.len(), group.raw),
        at: Some((file, first.span)),
    }];
    if let Some(never) = group.never(machine) {
        steps.push(Step { text: format!("never: {never}"), at: None });
    }
    steps.push(Step { text: proof_basis(program, file, machine), at: None });
    let mut text = format!("type {type_name} =");
    for cube in &union {
        text.push_str(&format!("\n  | {}", group.variant(machine, cube)));
    }
    Move {
        kind: MoveKind::SynthesizeUnion,
        edits: vec![Edit::Unite { file, machine: m, slots: group.slots.clone(), variants: union.len() as u16 }],
        aims,
        proof: Proof::States { raw: group.raw, reachable: group.reachable.len() as u64, variants: union.len() as u16 },
        steps,
        text: Some(text),
    }
}

/// What the analyzer proved from the codebase for this union's soundness.
fn proof_basis(program: &Program, file: FileId, machine: &StateMachine) -> String {
    let files = program.files.len();
    match machine.kind {
        MachineKind::Component => match react_major(program, file) {
            Some(major) => format!("proved: React {major} in package.json batches handler updates; all setter calls in scope"),
            None => "proved: all setter calls in scope (no react version in package.json; requires React 18+ batching)".to_string(),
        },
        MachineKind::Class => {
            format!("proved: 0 external field writes across {files} files; constructor intermediate states analyzed")
        }
        MachineKind::Module | MachineKind::Closure => "proved: lexically scoped; all writes in file analyzed".to_string(),
        MachineKind::ObjectType => {
            format!("proved: closed type, 0 post-construction field writes across {files} files")
        }
    }
}

/// The major version of `react` declared in the nearest enclosing `package.json`, if any.
fn react_major(program: &Program, file: FileId) -> Option<u32> {
    let path = &program.files[file].path;
    let mut pkgs: Vec<_> = program.workspace.packages.iter().filter(|p| path.is_under(&p.dir)).collect();
    pkgs.sort_by_key(|a| std::cmp::Reverse(a.dir.len()));
    for pkg in pkgs {
        for field in ["dependencies", "peerDependencies", "devDependencies", "optionalDependencies"] {
            if let Some(spec) = pkg.manifest[field]["react"].as_str()
                && let Some(major) = parse_major(spec)
            {
                return Some(major);
            }
        }
    }
    None
}

fn parse_major(spec: &str) -> Option<u32> {
    let start = spec.find(|c: char| c.is_ascii_digit())?;
    let digits: String = spec[start..].chars().take_while(char::is_ascii_digit).collect();
    digits.parse().ok()
}

fn union_name(machine: &StateMachine) -> String {
    if machine.kind == MachineKind::ObjectType {
        return machine.name.clone();
    }
    let mut chars = machine.name.chars();
    let pascal: String = chars.next().map(|c| c.to_uppercase().chain(chars).collect()).unwrap_or_default();
    format!("{pascal}State")
}

/// `a`, `a and b`, `a, b and c`.
fn list(items: impl Iterator<Item = String>) -> String {
    let items: Vec<String> = items.collect();
    match items.split_last() {
        Some((last, rest)) if !rest.is_empty() => format!("{} and {last}", rest.join(", ")),
        Some((last, _)) => last.clone(),
        None => String::new(),
    }
}

/// Slots of one machine that vary together, and the combinations of their values the code reaches.
#[derive(Debug)]
pub struct Group {
    /// Indexes into the machine's slots, ascending.
    pub slots: Vec<u16>,
    /// Combinations the slots' types allow.
    pub raw: u64,
    /// Each reachable combination: per slot of `slots`, an index into its domain's values.
    pub reachable: BTreeSet<Vec<u8>>,
}

/// Per slot of a group, a value's index, or `None` for any value.
pub type Cube = Vec<Option<u8>>;

impl Group {
    /// A combination its types allow that the code never reaches.
    pub fn constrained(&self) -> bool {
        self.slots.len() >= 2 && (self.reachable.len() as u64) < self.raw
    }

    /// Few enough reachable combinations for one variant each.
    pub fn fits(&self) -> bool {
        self.reachable.len() <= VARIANTS
    }

    /// The slots' names: "`a`, `b` and `c`".
    pub fn names(&self, machine: &StateMachine) -> String {
        list(self.slots.iter().map(|&s| format!("`{}`", machine.slots[usize::from(s)].name)))
    }

    /// The fewest disjoint variants that admit exactly the reachable combinations; `None` past
    /// [`VARIANTS`] or for a group with nothing to unite.
    pub fn union(&self, machine: &StateMachine) -> Option<Vec<Cube>> {
        if !self.constrained() || self.reachable.len() > 4 * VARIANTS {
            return None;
        }
        let sizes = self.sizes(machine);
        let cubes = implicants(&self.reachable, &sizes)?;
        let cover = cover(&self.reachable, &cubes, &sizes, true, VARIANTS)?;
        (cover.len() <= VARIANTS).then_some(cover)
    }

    /// The combinations never reached, as the fewest conjunctions that cover them: "`saving` while
    /// `failed` is set". `None` for a group too wide to print.
    pub fn never(&self, machine: &StateMachine) -> Option<String> {
        if !self.constrained() || self.slots.len() > INVARIANT_SLOTS {
            return None;
        }
        let sizes = self.sizes(machine);
        let unreached: BTreeSet<Vec<u8>> =
            expand(&vec![None; sizes.len()], &sizes).into_iter().filter(|s| !self.reachable.contains(s)).collect();
        let primes = primes(&unreached, &sizes)?;
        let cover = cover(&unreached, &primes, &sizes, false, unreached.len())?;
        Some(cover.iter().map(|cube| self.conjunction(machine, cube)).collect::<Vec<_>>().join("; "))
    }

    fn sizes(&self, machine: &StateMachine) -> Vec<u8> {
        self.slots.iter().map(|&s| domain_values(&machine.slots[usize::from(s)].domain).len() as u8).collect()
    }

    fn conjunction(&self, machine: &StateMachine, cube: &Cube) -> String {
        let mut parts = Vec::new();
        for (i, value) in cube.iter().enumerate() {
            let Some(value) = value else { continue };
            let slot = &machine.slots[usize::from(self.slots[i])];
            parts.push(match (&slot.domain, value) {
                (SlotDomain::Bool, 1) => format!("`{}`", slot.name),
                (SlotDomain::Bool, _) => format!("not `{}`", slot.name),
                (SlotDomain::Nullable, 1) => format!("`{}` is set", slot.name),
                (SlotDomain::Nullable, _) => format!("`{}` is unset", slot.name),
                (SlotDomain::Literals(literals), v) => format!("`{}` is '{}'", slot.name, literals[usize::from(*v)]),
            });
        }
        match parts.split_first() {
            Some((first, rest)) if !rest.is_empty() => format!("{first} while {}", list(rest.iter().cloned())),
            Some((first, _)) => first.clone(),
            None => String::new(),
        }
    }

    /// One variant as a TypeScript object type: literal and boolean slots always, a nullable slot
    /// when it is set.
    pub fn variant(&self, machine: &StateMachine, cube: &Cube) -> String {
        let mut fields = Vec::new();
        for (i, value) in cube.iter().enumerate() {
            let slot = &machine.slots[usize::from(self.slots[i])];
            let field = match (&slot.domain, value) {
                (SlotDomain::Literals(literals), Some(v)) => format!("{}: '{}'", slot.name, literals[usize::from(*v)]),
                (SlotDomain::Literals(_), None) => format!("{}: {}", slot.name, slot.type_text),
                (SlotDomain::Bool, Some(v)) => format!("{}: {}", slot.name, *v == 1),
                (SlotDomain::Bool, None) => format!("{}: boolean", slot.name),
                (SlotDomain::Nullable, Some(1)) => format!("{}: {}", slot.name, slot.type_text),
                (SlotDomain::Nullable, Some(_)) => continue,
                (SlotDomain::Nullable, None) => format!("{}?: {}", slot.name, slot.type_text),
            };
            fields.push(field);
        }
        if fields.is_empty() { "{}".to_string() } else { format!("{{ {} }}", fields.join("; ")) }
    }
}

/// The values of a domain, in index order.
fn domain_values(domain: &SlotDomain) -> Vec<SlotValue> {
    match domain {
        SlotDomain::Bool => vec![SlotValue::False, SlotValue::True],
        SlotDomain::Nullable => vec![SlotValue::Null, SlotValue::Set],
        SlotDomain::Literals(literals) => (0..literals.len()).map(|i| SlotValue::Literal(i as u16)).collect(),
    }
}

/// The domain indexes a written value stands for: one, or all for `Any`.
fn indexes(domain: &SlotDomain, value: SlotValue) -> Vec<u8> {
    let values = domain_values(domain);
    match values.iter().position(|v| *v == value) {
        Some(i) => vec![i as u8],
        None => (0..values.len() as u8).collect(),
    }
}

impl StateMachine {
    /// The groups of closed slots that vary together, each with the combinations the code reaches.
    /// Empty when code the program cannot see may change the state, or the machine is too large.
    pub fn groups(&self, program: &Program, file: FileId) -> Vec<Group> {
        match self.opened(program, file) {
            Some(open) => self.solve(&open),
            None => Vec::new(),
        }
    }

    /// Per slot, whether code outside the machine may write it; `None` when it may build the whole
    /// state: a library's users, a subclass, or an object type built in files that name it.
    fn opened(&self, program: &Program, file: FileId) -> Option<Vec<bool>> {
        let facts = &program.files[file];
        let mut open: Vec<bool> = self.slots.iter().map(|s| s.open).collect();
        let declared = facts.types.iter().position(|t| t.span.start == self.span.start && t.name == self.name);
        match self.kind {
            MachineKind::Class => {
                let index = declared?;
                if program.implementers.contains_key(&(file, index)) {
                    return None;
                }
                // A library, or a file code outside the program may import, hands its objects to that code.
                let outside = program.roots.contains(&file) || program.templated[file] || program.liveness[file] == Liveness::Unknown;
                let exported = facts.types[index].exported_as.iter().any(|name| {
                    let mut exports = facts.exports.iter().enumerate().filter(|(_, e)| e.name == *name);
                    outside || exports.any(|(e, _)| program.referrers.get(&(file, e)).is_some_and(|r| r.iter().any(|r| r.interface)))
                });
                let public = exported || program.profile(&facts.path) == Profile::Library;
                for (slot, open) in self.slots.iter().zip(open.iter_mut()) {
                    // `private` binds only the type checker; a `#` field no other code can reach.
                    let private = slot.name.starts_with('#');
                    let elsewhere = || {
                        program
                            .files
                            .iter()
                            .enumerate()
                            .any(|(f, other)| f != file && other.names.mutated.binary_search(&slot.name).is_ok())
                    };
                    *open |= !private && (public || elsewhere());
                }
            }
            MachineKind::ObjectType => {
                let index = declared?;
                let named_elsewhere = facts.exports.iter().enumerate().any(|(e, export)| {
                    export.name == self.name && program.referrers.get(&(file, e)).is_some_and(|r| r.iter().any(|r| !r.interface))
                });
                // Code outside the program builds an open type's values too, and another file's are not seen.
                if !program.frontier.closed_types.contains(&(file, index)) || named_elsewhere || self.constructed.len() < SITES {
                    return None;
                }
                for (slot, open) in self.slots.iter().zip(open.iter_mut()) {
                    *open |= program.files.iter().any(|other| other.names.mutated.binary_search(&slot.name).is_ok());
                }
            }
            MachineKind::Component => {
                if react_major(program, file).is_some_and(|major| major < 18) {
                    return None;
                }
            }
            MachineKind::Module | MachineKind::Closure => {}
        }
        Some(open)
    }

    /// The reachable set, factored: each slot with more than one reachable value and closed joins a
    /// group, and two groups merge while their joint combinations are fewer than the product of
    /// theirs, until no pair does.
    pub fn solve(&self, open: &[bool]) -> Vec<Group> {
        let mut out = Vec::new();
        for component in self.components() {
            let Some(states) = self.reach(&component, open) else { continue };
            let live: Vec<usize> = (0..component.len()).filter(|&i| !open[component[i]] && projection(&states, &[i]).len() > 1).collect();
            let mut groups: Vec<Vec<usize>> = live.iter().map(|&i| vec![i]).collect();
            let mut independent = BTreeSet::new();
            while let Some((a, b)) = dependent_pair(&states, &groups, &mut independent) {
                let merged = groups.remove(b);
                groups[a].extend(merged);
                groups[a].sort_unstable();
            }
            out.extend(groups.into_iter().map(|local| {
                let raw = local.iter().map(|&i| domain_values(&self.slots[component[i]].domain).len() as u64).product();
                Group { reachable: projection(&states, &local), raw, slots: local.iter().map(|&i| component[i] as u16).collect() }
            }));
        }
        out.sort_unstable_by(|a, b| a.slots.cmp(&b.slots));
        out
    }

    /// The slots some batch writes together, joined, in ascending order. Batches carry no guards,
    /// so slots of two components change independently: the reachable set is the product of each
    /// component's. An object type's sites tie all its slots.
    fn components(&self) -> Vec<Vec<usize>> {
        let mut root: Vec<usize> = (0..self.slots.len()).collect();
        let find = |root: &mut Vec<usize>, mut s: usize| {
            while root[s] != s {
                root[s] = root[root[s]];
                s = root[s];
            }
            s
        };
        let together: Vec<Vec<usize>> = if self.kind == MachineKind::ObjectType {
            vec![(0..self.slots.len()).collect()]
        } else {
            self.batches.iter().map(|b| b.writes.iter().map(|&(s, _)| usize::from(s)).collect()).collect()
        };
        for slots in &together {
            for pair in slots.windows(2) {
                let (a, b) = (find(&mut root, pair[0]), find(&mut root, pair[1]));
                root[a.max(b)] = a.min(b);
            }
        }
        let mut components: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for s in 0..self.slots.len() {
            let r = find(&mut root, s);
            components.entry(r).or_default().push(s);
        }
        components.into_values().collect()
    }

    /// Every state of `component`'s slots reachable from a start state through any sequence of
    /// batches, a value per slot in `component`'s order; an object type's states are its
    /// construction sites. `None` past the size limits.
    fn reach(&self, component: &[usize], open: &[bool]) -> Option<BTreeSet<Vec<u8>>> {
        if component.len() > SLOTS {
            return None;
        }
        let domain = |s: usize| &self.slots[s].domain;
        let mut states = BTreeSet::new();
        if self.kind == MachineKind::ObjectType {
            for site in &self.constructed {
                let choices: Vec<Vec<u8>> = component.iter().map(|&s| indexes(domain(s), site[s])).collect();
                states.extend(product(&choices, STATES)?);
            }
            return (states.len() <= STATES).then_some(states);
        }
        let start: Vec<Vec<u8>> = component
            .iter()
            .map(|&s| {
                let slot = &self.slots[s];
                let mut values: BTreeSet<u8> = slot.start.iter().flat_map(|v| indexes(&slot.domain, *v)).collect();
                if values.is_empty() {
                    values.extend(indexes(&slot.domain, SlotValue::Any));
                }
                values.into_iter().collect()
            })
            .collect();
        // Per batch, the positions it writes and every combination of the values it may write there.
        let position = |s: usize| component.binary_search(&s).ok();
        let mut batches: Vec<(Vec<usize>, Vec<Vec<u8>>)> = Vec::new();
        for batch in &self.batches {
            let Some(positions) = batch.writes.iter().map(|&(s, _)| position(usize::from(s))).collect::<Option<Vec<_>>>() else { continue };
            let values: Vec<Vec<u8>> = batch.writes.iter().map(|&(s, v)| indexes(domain(usize::from(s)), v)).collect();
            batches.push((positions, product(&values, STATES)?));
        }
        for (i, &s) in component.iter().enumerate().filter(|(_, s)| open[**s]) {
            batches.push((vec![i], indexes(domain(s), SlotValue::Any).into_iter().map(|v| vec![v]).collect()));
        }
        let mut queue: Vec<Vec<u8>> = product(&start, STATES)?;
        states.extend(queue.iter().cloned());
        while let Some(state) = queue.pop() {
            for (positions, writes) in &batches {
                for values in writes {
                    let mut next = state.clone();
                    for (&p, &v) in positions.iter().zip(values) {
                        next[p] = v;
                    }
                    if !states.contains(&next) {
                        states.insert(next.clone());
                        if states.len() > STATES {
                            return None;
                        }
                        queue.push(next);
                    }
                }
            }
        }
        Some(states)
    }
}

/// Every combination of one value per position; `None` past `limit`.
fn product(choices: &[Vec<u8>], limit: usize) -> Option<Vec<Vec<u8>>> {
    let mut out = vec![Vec::with_capacity(choices.len())];
    for values in choices {
        if out.len() * values.len() > limit {
            return None;
        }
        out = out.iter().flat_map(|prefix| values.iter().map(move |&v| [prefix.as_slice(), &[v]].concat())).collect();
    }
    Some(out)
}

fn projection(states: &BTreeSet<Vec<u8>>, slots: &[usize]) -> BTreeSet<Vec<u8>> {
    states.iter().map(|s| slots.iter().map(|&i| s[i]).collect()).collect()
}

/// Two groups whose joint combinations are fewer than the product of each one's. `independent`
/// keeps the pairs already found independent, which a merge elsewhere leaves so.
fn dependent_pair(
    states: &BTreeSet<Vec<u8>>,
    groups: &[Vec<usize>],
    independent: &mut BTreeSet<(Vec<usize>, Vec<usize>)>,
) -> Option<(usize, usize)> {
    let sizes: Vec<usize> = groups.iter().map(|g| projection(states, g).len()).collect();
    for a in 0..groups.len() {
        for b in a + 1..groups.len() {
            let pair = (groups[a].clone(), groups[b].clone());
            if independent.contains(&pair) {
                continue;
            }
            let joint: Vec<usize> = groups[a].iter().chain(&groups[b]).copied().collect();
            if projection(states, &joint).len() < sizes[a] * sizes[b] {
                return Some((a, b));
            }
            independent.insert(pair);
        }
    }
    None
}

/// The combinations a cube stands for.
fn expand(cube: &Cube, sizes: &[u8]) -> Vec<Vec<u8>> {
    let choices: Vec<Vec<u8>> = cube.iter().zip(sizes).map(|(v, &n)| v.map_or_else(|| (0..n).collect(), |v| vec![v])).collect();
    product(&choices, usize::MAX).unwrap_or_default()
}

/// Every cube all of whose combinations are in `set`; `None` when there are too many cubes to list.
fn implicants(set: &BTreeSet<Vec<u8>>, sizes: &[u8]) -> Option<Vec<Cube>> {
    let choices: Vec<Vec<Option<u8>>> = sizes.iter().map(|&n| std::iter::once(None).chain((0..n).map(Some)).collect()).collect();
    let count: usize = choices.iter().map(Vec::len).product();
    if count > 50_000 {
        return None;
    }
    let mut cubes = vec![Vec::new()];
    for values in &choices {
        cubes = cubes.iter().flat_map(|prefix: &Cube| values.iter().map(move |v| [prefix.as_slice(), &[*v]].concat())).collect();
    }
    Some(cubes.into_iter().filter(|c| expand(c, sizes).iter().all(|s| set.contains(s))).collect())
}

/// The implicants no other implicant contains: Quine–McCluskey's prime implicants, by enumeration.
fn primes(set: &BTreeSet<Vec<u8>>, sizes: &[u8]) -> Option<Vec<Cube>> {
    let cubes = implicants(set, sizes)?;
    let freed = |cube: &Cube, i: usize| -> Cube {
        let mut wider = cube.clone();
        wider[i] = None;
        wider
    };
    let all: BTreeSet<&Cube> = cubes.iter().collect();
    Some(cubes.iter().filter(|c| (0..c.len()).all(|i| c[i].is_none() || !all.contains(&freed(c, i)))).cloned().collect())
}

/// The fewest cubes covering `set` exactly, pairwise disjoint when asked; ties go to the cover with
/// fewer fixed values, then to the first in order. `None` when no cover of at most `limit` exists.
fn cover(set: &BTreeSet<Vec<u8>>, cubes: &[Cube], sizes: &[u8], disjoint: bool, limit: usize) -> Option<Vec<Cube>> {
    let members: Vec<BTreeSet<Vec<u8>>> = cubes.iter().map(|c| expand(c, sizes).into_iter().collect()).collect();
    let mut best: Option<Vec<usize>> = None;
    let mut chosen = Vec::new();
    search(set, &members, cubes, disjoint, limit, &BTreeSet::new(), &mut chosen, &mut best);
    best.map(|b| b.into_iter().map(|i| cubes[i].clone()).collect())
}

#[allow(clippy::too_many_arguments, reason = "the recursion's state")]
fn search(
    set: &BTreeSet<Vec<u8>>,
    members: &[BTreeSet<Vec<u8>>],
    cubes: &[Cube],
    disjoint: bool,
    limit: usize,
    covered: &BTreeSet<Vec<u8>>,
    chosen: &mut Vec<usize>,
    best: &mut Option<Vec<usize>>,
) {
    let fixed = |list: &[usize]| list.iter().map(|&i| cubes[i].iter().filter(|v| v.is_some()).count()).sum::<usize>();
    let Some(first) = set.iter().find(|s| !covered.contains(*s)) else {
        let better = best.as_ref().is_none_or(|b| chosen.len() < b.len() || (chosen.len() == b.len() && fixed(chosen) < fixed(b)));
        if better {
            *best = Some(chosen.clone());
        }
        return;
    };
    let bound = best.as_ref().map_or(limit, Vec::len);
    if chosen.len() >= bound {
        return;
    }
    for (i, cube) in members.iter().enumerate() {
        if !cube.contains(first) || (disjoint && !cube.is_disjoint(covered)) {
            continue;
        }
        chosen.push(i);
        let covered: BTreeSet<Vec<u8>> = covered.union(cube).cloned().collect();
        search(set, members, cubes, disjoint, limit, &covered, chosen, best);
        chosen.pop();
    }
}

#[cfg(test)]
mod tests {
    use super::{Generator, SynthesizeUnion};
    use crate::config::{Filters, Policy};
    use crate::diff::Reported;
    use crate::finding::{Span, Status};
    use crate::model::{Batch, MachineKind, Program, SlotDomain, SlotValue, StateMachine, StateSlot};
    use crate::plan::{Board, PlanCx, Proof};
    use crate::rules::{Priority, RULES, Run};
    use crate::snapshot::Snapshot;
    use crate::targets::Targets;
    use SlotValue::{Any, False, Null, Set, True};

    fn slot(name: &str, domain: SlotDomain, start: SlotValue, type_text: &str) -> StateSlot {
        StateSlot {
            name: name.to_string(),
            domain,
            start: vec![start],
            type_text: type_text.to_string(),
            span: Span::default(),
            open: false,
        }
    }

    /// `loading`, `error` and `data` of a fetch: started, then succeeded or failed.
    fn fetching(batches: &[&[(u16, SlotValue)]]) -> StateMachine {
        StateMachine {
            kind: MachineKind::Component,
            name: "panel".to_string(),
            anchor: "Panel".to_string(),
            span: Span::default(),
            slots: vec![
                slot("loading", SlotDomain::Bool, False, "boolean"),
                slot("error", SlotDomain::Nullable, Null, "string"),
                slot("data", SlotDomain::Nullable, Null, "Data"),
            ],
            batches: batches.iter().map(|w| Batch { writes: w.to_vec(), span: Span::default() }).collect(),
            constructed: Vec::new(),
            coarse: false,
        }
    }

    const FETCH: [&[(u16, SlotValue)]; 3] = [&[(0, True), (1, Null), (2, Null)], &[(0, False), (2, Set)], &[(0, False), (1, Set)]];

    #[test]
    fn factoring_reaches_a_fixed_point() {
        // `loading` and `error` merge first; only the merged pair depends on `data`.
        let groups = fetching(&FETCH).solve(&[false; 3]);
        assert_eq!(groups.len(), 1);
        assert_eq!((groups[0].slots.as_slice(), groups[0].raw, groups[0].reachable.len()), (&[0, 1, 2][..], 8, 5));
    }

    #[test]
    fn an_open_slot_joins_no_group() {
        let groups = fetching(&FETCH).solve(&[false, true, false]);
        let slots: Vec<&[u16]> = groups.iter().map(|g| g.slots.as_slice()).collect();
        assert_eq!(slots, [&[0, 2][..]]);
        assert_eq!(groups[0].reachable.len(), 3);
    }

    #[test]
    fn independent_slots_form_no_group() {
        let machine = fetching(&[&[(0, Any)], &[(1, Any)], &[(2, Any)]]);
        assert!(machine.solve(&[false; 3]).iter().all(|g| g.slots.len() == 1));
    }

    #[test]
    fn slots_no_batch_writes_together_are_solved_apart() {
        // 3 + 20 slots: past the slot limit as one machine, two million states as one product.
        let mut machine = fetching(&FETCH);
        for i in 0..20u16 {
            machine.slots.push(slot(&format!("flag{i}"), SlotDomain::Bool, False, "boolean"));
            machine.batches.push(Batch { writes: vec![(3 + i, True)], span: Span::default() });
        }
        let groups = machine.solve(&[false; 23]);
        assert_eq!(groups.len(), 21);
        assert_eq!((groups[0].slots.as_slice(), groups[0].reachable.len()), (&[0, 1, 2][..], 5));
    }

    #[test]
    fn the_union_merges_what_a_variant_leaves_free() {
        let machine = fetching(&FETCH);
        let group = &machine.solve(&[false; 3])[0];
        let union = group.union(&machine).unwrap();
        let variants: Vec<String> = union.iter().map(|c| group.variant(&machine, c)).collect();
        assert_eq!(variants, ["{ loading: false; error?: string; data?: Data }", "{ loading: true }"]);
        assert_eq!(group.never(&machine).unwrap(), "`loading` while `data` is set; `loading` while `error` is set");
    }

    #[test]
    fn a_union_variant_is_one_per_reachable_state_when_nothing_merges() {
        let machine = StateMachine {
            kind: MachineKind::ObjectType,
            name: "Sending".to_string(),
            slots: vec![
                slot("sent", SlotDomain::Nullable, Any, "string"),
                slot("status", SlotDomain::Literals(vec!["queued".to_string(), "sent".to_string(), "failed".to_string()]), Any, ""),
            ],
            constructed: vec![vec![Null, SlotValue::Literal(0)], vec![Set, SlotValue::Literal(1)], vec![Null, SlotValue::Literal(2)]],
            ..fetching(&[])
        };
        let group = &machine.solve(&[false; 2])[0];
        let variants: Vec<String> = group.union(&machine).unwrap().iter().map(|c| group.variant(&machine, c)).collect();
        assert_eq!(variants, ["{ status: 'queued' }", "{ status: 'failed' }", "{ sent: string; status: 'sent' }"]);
    }

    fn program(files: &[(&str, &str)]) -> Program {
        let snapshot = Snapshot::from_texts(files);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        crate::program::analyze(&snapshot, &policy).unwrap().program
    }

    const PACKAGE: (&str, &str) =
        ("package.json", "{ \"name\": \"app\", \"private\": true, \"type\": \"module\", \"main\": \"src/main.ts\" }\n");
    const MAIN: (&str, &str) = (
        "src/main.ts",
        "import { send } from './sending'\n\nconst sending = await send(['a'], 'hi')\nexport const said = sending.sent ?? sending.unsent ?? sending.start?.title\n",
    );
    const SENDING: (&str, &str) = (
        "src/sending.ts",
        "interface Sending {\n  sent?: string\n  start?: { prompt: string; title: string }\n  unsent?: string\n}\n\n\
         export async function send(sessions: string[], text: string): Promise<Sending> {\n  for (const session of sessions) {\n    \
         try {\n      await fetch(session)\n      return { sent: session }\n    } catch (error) {\n      return { unsent: String(error) }\n    }\n  }\n  \
         return { start: { prompt: text, title: 'Design' } }\n}\n",
    );

    #[test]
    fn a_closed_object_type_built_three_ways_gets_its_union() {
        let program = program(&[PACKAGE, MAIN, SENDING]);
        let Some(Run::Program(run)) = RULES.iter().find(|r| r.id == "impossible-states").map(|r| &r.run) else { panic!("no rule") };
        let mut findings = Vec::new();
        run(&program, &mut findings);
        assert_eq!(findings.len(), 1, "{findings:?}");
        let reported: Vec<Reported> = findings
            .into_iter()
            .map(|finding| Reported { finding, priority: Priority::P3, status: Status::New, base_measure: 0 })
            .collect();
        let targets = Targets { list: Vec::new(), of: Vec::new(), health: None };
        let moves = SynthesizeUnion.generate(&Board::new(&program), &PlanCx { program: &program, reported: &reported, targets: &targets });
        assert_eq!(moves.len(), 1);
        assert_eq!(
            moves[0].text.as_deref(),
            Some("type Sending =\n  | { sent?: string }\n  | { unsent: string }\n  | { start: { prompt: string; title: string } }")
        );
        assert!(matches!(moves[0].proof, Proof::States { raw: 8, reachable: 4, variants: 3 }), "{:?}", moves[0].proof);
        assert_eq!(moves[0].aims, [0]);
    }

    #[test]
    fn an_object_type_another_file_names_is_left_alone() {
        let main = "import { send, type Sending } from './sending'\n\nconst both: Sending = { sent: 'a', unsent: 'b' }\n\
            const sending = Math.random() > 0.5 ? await send(['a'], 'hi') : both\nexport const said = sending.sent ?? sending.unsent ?? sending.start?.title\n";
        let sending = SENDING.1.replace("interface Sending", "export interface Sending");
        let program = program(&[PACKAGE, ("src/main.ts", main), ("src/sending.ts", &sending)]);
        let file = program.file(&crate::model::RepoPath::new("src/sending.ts")).unwrap();
        let machine = program.files[file].machines.iter().find(|m| m.kind == MachineKind::ObjectType).unwrap();
        assert!(machine.groups(&program, file).is_empty());
    }

    #[test]
    fn post_construction_mutation_in_another_file_opens_the_slot() {
        let mutating_main = "import { send } from './sending'\n\nconst sending = await send(['a'], 'hi')\nsending.sent = 'forced'\nexport const said = sending.sent ?? sending.unsent ?? sending.start?.title\n";
        let program = program(&[PACKAGE, ("src/main.ts", mutating_main), SENDING]);
        let file = program.file(&crate::model::RepoPath::new("src/sending.ts")).unwrap();
        let machine = program.files[file].machines.iter().find(|m| m.kind == MachineKind::ObjectType).unwrap();
        let groups = machine.groups(&program, file);
        // `sent` is mutated in `src/main.ts`, so it must stay open and never join a union group.
        let sent = machine.slots.iter().position(|s| s.name == "sent").unwrap() as u16;
        assert!(groups.iter().all(|g| !g.slots.contains(&sent)), "{groups:?}");
    }

    #[test]
    fn react_17_is_not_assumed_to_auto_batch_handlers() {
        let pkg17 = ("package.json", "{ \"name\": \"app\", \"private\": true, \"dependencies\": { \"react\": \"^17.0.2\" } }\n");
        let comp = (
            "src/panel.tsx",
            "import { useState } from 'react'\nexport function Panel() {\n  const [loading, setLoading] = useState(false)\n  const [error, setError] = useState<string | null>(null)\n  async function run() { setLoading(true); setError(null); setLoading(false); setError('x') }\n  return <button onClick={run}>{loading ? '...' : error}</button>\n}\n",
        );
        let program = program(&[pkg17, comp]);
        let file = program.file(&crate::model::RepoPath::new("src/panel.tsx")).unwrap();
        let machine = program.files[file].machines.iter().find(|m| m.kind == MachineKind::Component).unwrap();
        assert!(machine.groups(&program, file).is_empty());
    }
}
