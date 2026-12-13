//! Join each declaration to the places that construct, read and change its instances.

use super::relations::{Count, Cube, Invariant, Machine, MachineIndex, Owner, Participant, Transition, UseRole};
use crate::model::{FileId, Liveness, MachineKind, Profile, Program, SlotDomain, SlotValue, StateMachine, site_state};
use std::collections::BTreeSet;

#[derive(Debug)]
pub struct Sites {
    pub states: Vec<(FileId, Vec<SlotValue>)>,
    pub files: BTreeSet<FileId>,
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

#[derive(Clone, Debug)]
pub struct Group {
    pub slots: Vec<usize>,
    pub raw: Count,
    pub reachable: Count,
    pub excluded: Count,
    pub union: Vec<Cube>,
    forbidden: Vec<Cube>,
}

impl From<Invariant> for Group {
    fn from(proof: Invariant) -> Self {
        Self {
            slots: proof.cells,
            raw: proof.raw,
            reachable: proof.reachable,
            excluded: proof.excluded,
            union: proof.allowed,
            forbidden: proof.forbidden,
        }
    }
}

impl Group {
    pub fn constrained(&self) -> bool {
        self.slots.len() >= 2 && self.reachable != self.raw
    }

    /// The slots' names: "`a`, `b` and `c`".
    pub fn names(&self, machine: &StateMachine) -> String {
        list(self.slots.iter().map(|&s| format!("`{}`", machine.slots[s].name)))
    }

    pub fn never(&self, machine: &StateMachine) -> Option<String> {
        self.constrained().then(|| self.forbidden.iter().map(|cube| self.conjunction(machine, cube)).collect::<Vec<_>>().join("; "))
    }

    fn conjunction(&self, machine: &StateMachine, cube: &Cube) -> String {
        let mut parts = Vec::new();
        for (i, value) in cube.iter().enumerate() {
            let Some(value) = value else { continue };
            let slot = &machine.slots[self.slots[i]];
            parts.push(match (&slot.domain, value) {
                (SlotDomain::Bool, 1) => format!("`{}`", slot.name),
                (SlotDomain::Bool, _) => format!("not `{}`", slot.name),
                (SlotDomain::Nullable, 1) => format!("`{}` is set", slot.name),
                (SlotDomain::Nullable, _) => format!("`{}` is unset", slot.name),
                (SlotDomain::Literals(literals), v) => format!("`{}` is '{}'", slot.name, literals[*v]),
            });
        }
        match parts.split_first() {
            Some((first, rest)) if !rest.is_empty() => format!("{first} while {}", list(rest.iter().cloned())),
            Some((first, _)) => first.clone(),
            None => String::new(),
        }
    }

    /// The compact display can omit absent fields. An assignable type must explicitly forbid them.
    pub fn variant(&self, machine: &StateMachine, cube: &Cube, exclusive: bool) -> String {
        let mut fields = Vec::new();
        let mut absent = Vec::new();
        for (i, value) in cube.iter().enumerate() {
            let slot = &machine.slots[self.slots[i]];
            let field = match (&slot.domain, value) {
                (SlotDomain::Literals(literals), Some(v)) => {
                    format!("{}: '{}'", slot.name, literals[*v].replace('\\', "\\\\").replace('\'', "\\'"))
                }
                (SlotDomain::Literals(_) | SlotDomain::Bool, None) => format!("{}: {}", slot.name, slot.type_text),
                (SlotDomain::Bool, Some(v)) => format!("{}: {}", slot.name, *v == 1),
                (SlotDomain::Nullable, Some(1)) => format!("{}: {}", slot.name, slot.type_text),
                (SlotDomain::Nullable, Some(_)) => {
                    if exclusive {
                        absent.push(format!("{}?: never", slot.name));
                    }
                    continue;
                }
                (SlotDomain::Nullable, None) => format!("{}?: {}", slot.name, slot.type_text),
            };
            fields.push(field);
        }
        fields.extend(absent);
        if fields.is_empty() { "{}".to_string() } else { format!("{{ {} }}", fields.join("; ")) }
    }
}

fn index(value: SlotValue) -> Option<usize> {
    match value {
        SlotValue::False | SlotValue::Null => Some(0),
        SlotValue::True | SlotValue::Set => Some(1),
        SlotValue::Literal(i) => Some(i),
        SlotValue::Any => None,
    }
}

impl MachineIndex {
    /// An importer invokes a writer through the declaration that captured its live binding.
    pub fn lexical(&mut self, program: &Program) {
        let symbols = &program.symbols;
        for (file, facts) in program.files.iter().enumerate() {
            for (m, machine) in facts.machines.iter().enumerate() {
                if machine.kind == MachineKind::ObjectType {
                    continue;
                }
                let owner = (file, m);
                let first = symbols.decls.partition_point(|(f, _)| *f < file);
                let mut pending: Vec<_> = facts
                    .decls
                    .iter()
                    .enumerate()
                    .filter(|(_, decl)| {
                        if machine.kind == MachineKind::Module {
                            machine.slots.iter().any(|slot| decl.span.contains(slot.span))
                        } else {
                            decl.span.contains(machine.span)
                        }
                    })
                    .map(|(i, _)| first + i)
                    .collect();
                let mut seen = BTreeSet::new();
                while let Some(decl) = pending.pop() {
                    if !seen.insert(decl) {
                        continue;
                    }
                    for &consumer in &symbols.users[decl] {
                        let (other, local) = symbols.decls[consumer];
                        let user = &program.files[other].decls[local];
                        if !symbols.uses[consumer].iter().any(|r| r.target == Some(decl) && r.value) {
                            continue;
                        }
                        if other == file {
                            pending.push(consumer);
                        } else {
                            let name = user.names.join(", ");
                            let role = if user.function.is_some() { UseRole::Invoke } else { UseRole::Read };
                            self.families.entry(owner).or_default().uses.insert(Participant {
                                file: other,
                                span: user.span,
                                role,
                                field: name,
                            });
                        }
                    }
                }
            }
        }
    }

    pub fn participants(&self, owner: Owner) -> impl Iterator<Item = &Participant> {
        self.families.get(&owner).into_iter().flat_map(|f| &f.uses)
    }

    pub fn sites(&self, program: &Program, owner: Owner) -> Option<Sites> {
        let machine = &program.files[owner.0].machines[owner.1];
        let mut sites = machine.sites(program, owner.0)?;
        if let Some(family) = self.families.get(&owner)
            && !family.states.is_empty()
        {
            // The checker has expression types, including for loop elements and inferred calls.
            // Keep syntax-only constructions in files for which it has no typed owner.
            let typed: BTreeSet<_> = family.states.iter().map(|(file, _)| *file).collect();
            sites.states.retain(|(file, _)| !typed.contains(file));
            sites.files.extend(typed);
            sites.states.extend_from_slice(&family.states);
        }
        Some(sites)
    }

    pub fn groups(&self, program: &Program, owner: Owner) -> Vec<Group> {
        if let Some(cached) = self.groups_cache.read().unwrap().get(&owner) {
            return cached.clone();
        }
        let computed = self.compute_groups(program, owner);
        self.groups_cache.write().unwrap().insert(owner, computed.clone());
        computed
    }

    fn compute_groups(&self, program: &Program, owner: Owner) -> Vec<Group> {
        let (file, m) = owner;
        let machine = &program.files[file].machines[m];
        let mut open: Vec<_> = machine.slots.iter().map(|s| s.open).collect();
        let mut sites = machine.constructed.clone();
        let facts = &program.files[file];
        match machine.kind {
            MachineKind::Class => {
                let Some(i) = machine.declared(program, file) else { return Vec::new() };
                let outside = program.roots.contains(&file) || program.templated[file] || program.liveness[file] == Liveness::Unknown;
                let exported = outside && !facts.types[i].exported_as.is_empty();
                let public = exported || program.profile(&facts.path) == Profile::Library || program.implementers.contains_key(&(file, i));
                for (slot, opened) in machine.slots.iter().zip(&mut open) {
                    *opened |= public && !slot.name.starts_with('#');
                }
            }
            MachineKind::ObjectType => {
                let Some(found) = self.sites(program, owner) else { return Vec::new() };
                sites = found.states.into_iter().map(|(_, state)| state).collect();
            }
            MachineKind::Module | MachineKind::Closure | MachineKind::Component => {}
        }
        for edge in self.participants(owner) {
            if !matches!(edge.role, UseRole::Escape | UseRole::Mutate) {
                continue;
            }
            for (slot, opened) in machine.slots.iter().zip(&mut open) {
                *opened |= !slot.name.starts_with('#') && (edge.field.is_empty() || edge.field == slot.name);
            }
        }
        machine.solve_guarded(&open, &sites, self.families.get(&owner))
    }
}

impl StateMachine {
    #[cfg(test)]
    fn groups(&self, program: &Program, file: FileId) -> Vec<Group> {
        let m = program.files[file].machines.iter().position(|m| m.span == self.span && m.kind == self.kind).unwrap();
        MachineIndex::build(program).groups(program, (file, m))
    }

    /// Follow the declaration, including type-only barrels. A reader contributes no constructor.
    pub fn sites(&self, program: &Program, file: FileId) -> Option<Sites> {
        let index = self.declared(program, file)?;
        let facts = &program.files[file];
        if !program.frontier.closed_types.contains(&(file, index)) && program.profile(&facts.path) == Profile::Library {
            return None;
        }
        let mut sites = Sites { states: self.constructed.iter().map(|state| (file, state.clone())).collect(), files: BTreeSet::new() };
        if !sites.states.is_empty() {
            sites.files.insert(file);
        }
        let linker = program.linker();
        let mut seen = BTreeSet::new();
        for (export, _) in facts.exports.iter().enumerate().filter(|(_, e)| facts.types[index].exported_as.contains(&e.name)) {
            for r in program.referrers.get(&(file, export)).into_iter().flatten() {
                if !seen.insert(r.file) {
                    continue;
                }
                let other = &program.files[r.file];
                if other.casts.iter().any(|cast| linker.type_decl(r.file, &cast.target) == Some((file, index))) {
                    return None;
                }
                for imported in &other.imported_sites {
                    if linker.origin(r.file, imported.import, &imported.name) != Some((file, export)) {
                        continue;
                    }
                    for fields in &imported.sites {
                        if let Some(state) = site_state(fields, &self.slots) {
                            sites.files.insert(r.file);
                            sites.states.push((r.file, state));
                        }
                    }
                }
            }
        }
        Some(sites)
    }

    /// The machine's type among its file's `types`, for a class or an object type.
    fn declared(&self, program: &Program, file: FileId) -> Option<usize> {
        program.files[file].types.iter().position(|t| t.span.start == self.span.start && t.name == self.name)
    }

    #[cfg(test)]
    fn solve(&self, open: &[bool], sites: &[Vec<SlotValue>]) -> Vec<Group> {
        self.solve_guarded(open, sites, None)
    }

    fn solve_guarded(&self, open: &[bool], sites: &[Vec<SlotValue>], family: Option<&super::relations::Family>) -> Vec<Group> {
        let sizes = self
            .slots
            .iter()
            .map(|s| match &s.domain {
                SlotDomain::Literals(values) => values.len(),
                SlotDomain::Bool | SlotDomain::Nullable => 2,
            })
            .collect();
        let mut machine = Machine::new(sizes);
        if sites.is_empty() && self.kind != MachineKind::ObjectType {
            let initial: Vec<_> = self
                .slots
                .iter()
                .map(|s| match s.start.as_slice() {
                    [value] => index(*value),
                    _ => None,
                })
                .collect();
            machine.start(&initial);
        }
        for site in sites {
            machine.start(&site.iter().copied().map(index).collect::<Vec<_>>());
        }
        for (i, batch) in self.batches.iter().enumerate() {
            let writes: Vec<_> = batch.writes.iter().map(|&(s, v)| (s, index(v))).collect();
            let enabled = writes
                .iter()
                .filter_map(|&(slot, value)| {
                    let &(guard, sense) = family?.guards.get(&(slot, value?))?;
                    // A step that also writes the guard can test its new value.
                    (!writes.iter().any(|&(i, _)| i == guard)).then_some((guard, sense))
                })
                .collect();
            machine.step(Transition { enabled, writes, cut: i + 1 });
        }
        for (i, _) in open.iter().enumerate().filter(|(_, opened)| **opened) {
            machine.step(Transition { enabled: Vec::new(), writes: vec![(i, None)], cut: self.batches.len() + i + 1 });
        }
        machine.solve();
        let closed: Vec<_> = (0..open.len()).filter(|&i| !open[i]).collect();
        machine.factors(&closed).into_iter().map(Group::from).collect()
    }
}

#[cfg(test)]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::finding::Span;
    use crate::model::{Batch, MachineKind, Program, RepoPath, SlotDomain, SlotValue, StateMachine, StateSlot};
    use crate::snapshot::Snapshot;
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
    fn fetching(batches: &[&[(usize, SlotValue)]]) -> StateMachine {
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
            batches: batches.iter().map(|w| Batch { writes: w.to_vec() }).collect(),
            constructed: Vec::new(),
            coarse: false,
        }
    }

    const FETCH: [&[(usize, SlotValue)]; 3] = [&[(0, True), (1, Null), (2, Null)], &[(0, False), (2, Set)], &[(0, False), (1, Set)]];

    #[test]
    fn factoring_reaches_a_fixed_point() {
        // `loading` and `error` merge first; only the merged pair depends on `data`.
        let groups = fetching(&FETCH).solve(&[false; 3], &[]);
        assert_eq!(groups.len(), 1);
        assert_eq!(
            (groups[0].slots.as_slice(), groups[0].raw.as_u64().unwrap(), groups[0].reachable.as_u64().unwrap()),
            (&[0, 1, 2][..], 8, 5)
        );
    }

    #[test]
    fn an_open_slot_joins_no_group() {
        let groups = fetching(&FETCH).solve(&[false, true, false], &[]);
        let slots: Vec<&[usize]> = groups.iter().map(|g| g.slots.as_slice()).collect();
        assert_eq!(slots, [&[0, 2][..]]);
        assert_eq!(groups[0].reachable.as_u64().unwrap(), 3);
    }

    #[test]
    fn independent_slots_form_no_group() {
        let machine = fetching(&[&[(0, Any)], &[(1, Any)], &[(2, Any)]]);
        assert!(machine.solve(&[false; 3], &[]).iter().all(|g| g.slots.len() == 1));
    }

    #[test]
    fn slots_no_batch_writes_together_are_solved_apart() {
        // 3 + 20 slots: past the slot limit as one machine, two million states as one product.
        let mut machine = fetching(&FETCH);
        for i in 0..20usize {
            machine.slots.push(slot(&format!("flag{i}"), SlotDomain::Bool, False, "boolean"));
            machine.batches.push(Batch { writes: vec![(3 + i, True)] });
        }
        let groups = machine.solve(&[false; 23], &[]);
        assert_eq!(groups.len(), 21);
        assert_eq!((groups[0].slots.as_slice(), groups[0].reachable.as_u64().unwrap()), (&[0, 1, 2][..], 5));
    }

    #[test]
    fn the_union_merges_what_a_variant_leaves_free() {
        let machine = fetching(&FETCH);
        let group = &machine.solve(&[false; 3], &[])[0];
        let union = &group.union;
        let variants: Vec<String> = union.iter().map(|c| group.variant(&machine, c, false)).collect();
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
        let group = &machine.solve(&[false; 2], &machine.constructed)[0];
        let variants: Vec<String> = group.union.iter().map(|c| group.variant(&machine, c, false)).collect();
        assert_eq!(variants, ["{ status: 'queued' }", "{ status: 'failed' }", "{ sent: string; status: 'sent' }"]);
    }

    fn program(files: &[(&str, &str)]) -> Program {
        let snapshot = Snapshot::from_texts(files);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        crate::program::analyze(&snapshot, &policy).unwrap().program
    }

    const PACKAGE: (&str, &str) =
        ("package.json", "{ \"name\": \"app\", \"private\": true, \"type\": \"module\", \"main\": \"src/main.ts\" }\n");
    const SENDING: (&str, &str) = (
        "src/sending.ts",
        "interface Sending {\n  sent?: string\n  start?: { prompt: string; title: string }\n  unsent?: string\n}\n\n\
         export async function send(sessions: string[], text: string): Promise<Sending> {\n  for (const session of sessions) {\n    \
         try {\n      await fetch(session)\n      return { sent: session }\n    } catch (error) {\n      return { unsent: String(error) }\n    }\n  }\n  \
         return { start: { prompt: text, title: 'Design' } }\n}\n",
    );

    /// The machine of the object type `Sending` declared in `src/sending.ts`.
    fn sending(program: &Program) -> (usize, &StateMachine) {
        let file = program.file(&RepoPath::new("src/sending.ts")).unwrap();
        (file, program.files[file].machines.iter().find(|m| m.kind == MachineKind::ObjectType).unwrap())
    }

    #[test]
    fn an_object_type_another_file_builds_joins_its_sites() {
        let main = "import { send } from './sending'\nimport { both } from './both'\n\n\
            const sending = Math.random() > 0.5 ? await send(['a'], 'hi') : both\nexport const said = sending.sent ?? sending.unsent ?? sending.start?.title\n";
        let both = "import type { Sending } from './sending'\n\nexport const both: Sending = { sent: 'a', unsent: 'b' }\n";
        let exported = SENDING.1.replace("interface Sending", "export interface Sending");
        let joined = program(&[PACKAGE, ("src/main.ts", main), ("src/both.ts", both), ("src/sending.ts", &exported)]);
        let (file, machine) = sending(&joined);
        let sites = machine.sites(&joined, file).unwrap();
        assert_eq!((sites.states.len(), sites.files.len()), (4, 2));
        // The three states `sending.ts` builds, and `both.ts`'s `sent` and `unsent` together.
        let groups = machine.groups(&joined, file);
        assert_eq!((groups.len(), groups[0].reachable.as_u64().unwrap(), groups[0].raw.as_u64().unwrap()), (1, 4, 8));
        // A cast where another file names the type is a value the walk cannot follow.
        let cast = both.replace("both: Sending = { sent: 'a', unsent: 'b' }", "both = { sent: 'a', unsent: 'b' } as Sending");
        let cast = program(&[PACKAGE, ("src/main.ts", main), ("src/both.ts", &cast), ("src/sending.ts", &exported)]);
        let (file, machine) = sending(&cast);
        assert!(machine.sites(&cast, file).is_none());
        assert!(machine.groups(&cast, file).is_empty());
    }

    #[test]
    fn post_construction_mutation_in_another_file_opens_the_slot() {
        let mutating_main = "import { send } from './sending'\n\nconst sending = await send(['a'], 'hi')\nsending.sent = 'forced'\nexport const said = sending.sent ?? sending.unsent ?? sending.start?.title\n";
        let program = program(&[PACKAGE, ("src/main.ts", mutating_main), SENDING]);
        let (file, machine) = sending(&program);
        let groups = machine.groups(&program, file);
        // `sent` is mutated in `src/main.ts`, so it must stay open and never join a union group.
        let sent = machine.slots.iter().position(|s| s.name == "sent").unwrap();
        assert!(groups.iter().all(|g| !g.slots.contains(&sent)), "{groups:?}");
    }

    #[test]
    fn the_package_version_does_not_decide_when_a_handler_can_be_observed() {
        let pkg17 = ("package.json", "{ \"name\": \"app\", \"private\": true, \"dependencies\": { \"react\": \"^17.0.2\" } }\n");
        let comp = (
            "src/panel.tsx",
            "import { useState } from 'react'\nexport function Panel() {\n  const [loading, setLoading] = useState(false)\n  const [error, setError] = useState<string | null>(null)\n  async function run() { setLoading(true); setError(null); setLoading(false); setError('x') }\n  return <button onClick={run}>{loading ? '...' : error}</button>\n}\n",
        );
        let program = program(&[pkg17, comp]);
        let file = program.file(&RepoPath::new("src/panel.tsx")).unwrap();
        let machine = program.files[file].machines.iter().find(|m| m.kind == MachineKind::Component).unwrap();
        let groups = machine.groups(&program, file);
        let pkg18 = ("package.json", pkg17.1.replace("17.0.2", "18.0.2"));
        let other = self::program(&[(pkg18.0, &pkg18.1), comp]);
        assert_eq!(groups.len(), machine.groups(&other, file).len());
    }
}
