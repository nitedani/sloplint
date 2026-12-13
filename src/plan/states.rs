//! `synthesize-union`: a union type per constrained group of a state machine, with the proof the
//! machine analysis gives for it.

use super::{Edit, Generator, Move, MoveKind, PlanCx, Proof, Step};
use crate::finding::Span;
use crate::front::rewrite::{FileRewriteCx, arch};
use crate::model::{FileId, MachineKind, Program, StateMachine};
use crate::program::machines::Group;
use crate::program::relations::{MachineIndex, Owner, UseRole};
use std::collections::{BTreeMap, BTreeSet};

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
    fn seeds(&self, cx: &PlanCx) -> Vec<Move> {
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
        if aims.is_empty() {
            return moves;
        }
        let index = &program.machines;
        for (owner, aims) in aims {
            if cx.budget.expired() {
                break;
            }
            for group in index.groups(program, owner) {
                if cx.budget.expired() {
                    break;
                }
                if group.constrained()
                    && let Some(mv) = union_move(program, index, owner, &group, aims.clone())
                {
                    moves.push(mv);
                }
            }
        }
        moves
    }
}

fn printed_machine(machine: &StateMachine, source: &str) -> Option<StateMachine> {
    let mut printed = machine.clone();
    for slot in &mut printed.slots {
        if machine.kind == MachineKind::ObjectType {
            let field = source.get(slot.span.start as usize..slot.span.end as usize)?;
            if let Some((key, _)) = field.split_once(':') {
                slot.name = key.trim().trim_end_matches('?').trim_end().to_owned();
            }
        } else if machine.kind == MachineKind::Class {
            slot.name = slot.name.trim_start_matches('#').to_owned();
        }
    }
    Some(printed)
}

fn render_union(type_name: &str, group: &Group, printed: &StateMachine, exclusive: bool) -> String {
    let mut text = format!("type {type_name} =");
    for cube in &group.union {
        text.push_str(&format!("\n  | {}", group.variant(printed, cube, exclusive)));
    }
    text
}

struct ObjectRewrite {
    span: Span,
    exact: String,
    replacement: String,
    has_common_fields: bool,
    site_files: BTreeSet<FileId>,
}

fn object_rewrite(
    program: &Program,
    index: &MachineIndex,
    owner: Owner,
    group: &Group,
    source: &str,
    type_name: &str,
    printed: &StateMachine,
) -> Option<ObjectRewrite> {
    let (file, m) = owner;
    let machine = &program.files[file].machines[m];
    let sites = index.sites(program, owner)?;
    let decl = &source[machine.span.start as usize..machine.span.end as usize];
    let (name_end, first_member) = index.families.get(&owner)?.header?;
    let body = decl.get(..first_member.checked_sub(machine.span.start)? as usize)?.rfind('{')?;
    let start = name_end.checked_sub(machine.span.start)? as usize;
    let generic = decl.get(start..body)?.trim().trim_end_matches('=').trim_end();
    let mut common = decl[body..=decl.rfind('}')?].to_string();
    for &i in group.slots.iter().rev() {
        let slot = &machine.slots[i];
        let base = machine.span.start as usize + body;
        common.replace_range(slot.span.start as usize - base..slot.span.end as usize - base, "");
    }
    let prefix = format!("type {type_name}{generic} =");
    let rhs = render_union(type_name, group, printed, true);
    let rhs = rhs.strip_prefix(&format!("type {type_name} ="))?;
    let fields = common.trim_matches(|c: char| c.is_whitespace() || matches!(c, '{' | '}' | ';' | ','));
    let exact = if fields.is_empty() { format!("{prefix}{rhs}") } else { format!("{prefix} {common} & ({rhs}\n)") };
    let suffix = if decl.ends_with(';') { ";" } else { "" };
    Some(ObjectRewrite {
        span: machine.span,
        replacement: format!("{exact}{suffix}"),
        exact,
        has_common_fields: !fields.is_empty(),
        site_files: sites.files.clone(),
    })
}

fn store_rewrite(
    file: FileId,
    facts: &crate::model::FileFacts,
    source: &str,
    machine: &StateMachine,
    group: &Group,
    type_name: &str,
    printed: &StateMachine,
) -> Option<(Span, String)> {
    let union_def = render_union(type_name, group, printed, true);
    if let Some(changes) = machine.atomic_store(&facts.path, source, &group.slots, type_name, &union_def) {
        // The declaration, writes and reads are inseparable. A partial application
        // would reference a binding that does not exist in that version of the file.
        let mut span = changes.first()?.0;
        span.end = changes.last()?.0.end;
        let mut replacement = source[span.start as usize..span.end as usize].to_owned();
        for (at, value) in changes.into_iter().rev() {
            replacement.replace_range((at.start - span.start) as usize..(at.end - span.start) as usize, &value);
        }
        return Some((span, replacement));
    }
    let fcx = FileRewriteCx { file, path: &facts.path, text: source, facts };
    if machine.kind == MachineKind::Class {
        return arch::class_tagged_state_rewrite(&fcx, machine, &group.slots, type_name, &union_def);
    }
    arch::relaxed_store_rewrite(&fcx, machine, &group.slots, type_name, &union_def)
}

/// Computes the rewrite span and replacement for a standalone `Edit::Unite` without re-running the checker.
pub(super) fn unite_rewrite(program: &Program, index: &MachineIndex, owner: Owner, group: &Group) -> Option<(FileId, Span, String)> {
    let (file, m) = owner;
    let facts = &program.files[file];
    let machine = &facts.machines[m];
    let type_name = union_name(machine);
    let source = program.snapshot.text(&facts.path)?;
    let printed = printed_machine(machine, source)?;
    if machine.kind == MachineKind::ObjectType {
        let obj = object_rewrite(program, index, owner, group, source, &type_name, &printed)?;
        Some((file, obj.span, obj.replacement))
    } else {
        let (span, replacement) = store_rewrite(file, facts, source, machine, group, &type_name, &printed)?;
        Some((file, span, replacement))
    }
}

pub(super) fn union_move(program: &Program, index: &MachineIndex, owner: Owner, group: &Group, aims: Vec<usize>) -> Option<Move> {
    let (file, m) = owner;
    let facts = &program.files[file];
    let machine = &facts.machines[m];
    let names = group.names(machine);
    let type_name = union_name(machine);
    let first = &machine.slots[group.slots[0]];
    let mut steps = vec![Step {
        text: format!("replace {names} with one value of type `{type_name}`: {} of {} combinations", group.reachable, group.raw),
        at: Some((file, first.span)),
    }];
    if let Some(never) = group.never(machine) {
        steps.push(Step { text: format!("never: {never}"), at: None });
    }
    let raw = group.raw.clone();
    let reachable = group.reachable.clone();
    let variants = group.union.len();
    let mut edits = Vec::new();
    let source = program.snapshot.text(&facts.path)?;
    let printed = printed_machine(machine, source)?;
    let mut text = render_union(&type_name, group, &printed, false);
    let mut files = BTreeSet::from([file]);
    files.extend(index.participants(owner).map(|p| p.file));
    if machine.kind == MachineKind::ObjectType {
        let obj = object_rewrite(program, index, owner, group, source, &type_name, &printed)?;
        files.extend(&obj.site_files);
        let changes = vec![(file, obj.span, obj.replacement)];
        if !MachineIndex::check_edits(program, &files, &changes) {
            return None;
        }
        edits.push(Edit::Unite { file, machine: m, slots: group.slots.clone(), variants });
        edits.extend(changes.into_iter().map(|(file, span, text)| Edit::Rewrite { file, span, text }));
        if !machine.slots.iter().any(|s| s.domain == crate::model::SlotDomain::Bool) || obj.has_common_fields {
            text = obj.exact;
        }
        steps.push(Step {
            text: format!(
                "proved: closed type, built in {} file(s), checked under strict TypeScript with exact optional properties both on and off",
                obj.site_files.len()
            ),
            at: None,
        });
    } else {
        if let Some((span, replacement)) = store_rewrite(file, facts, source, machine, group, &type_name, &printed)
            && MachineIndex::check_edits(program, &files, &[(file, span, replacement.clone())])
        {
            edits.push(Edit::Unite { file, machine: m, slots: group.slots.clone(), variants });
            edits.push(Edit::Rewrite { file, span, text: replacement });
            let msg = if machine.kind == MachineKind::Class {
                "replace coupled optional class fields with one discriminated state union and atomic transitions"
            } else {
                "assign each complete variant together and preserve null at every original read"
            };
            steps.push(Step { text: msg.into(), at: None });
        }
        steps.push(Step { text: format!("proved at observable cuts across {} file(s)", files.len()), at: None });
    }
    for p in index.participants(owner).filter(|p| matches!(p.role, UseRole::Mutate | UseRole::Escape)) {
        steps.push(Step { text: format!("keep `{}` outside this union because of this write", p.field), at: Some((p.file, p.span)) });
    }
    Some(Move { kind: MoveKind::SynthesizeUnion, edits, aims, proof: Proof::States { raw, reachable, variants }, steps, text: Some(text) })
}

fn union_name(machine: &StateMachine) -> String {
    if machine.kind == MachineKind::ObjectType {
        return machine.name.clone();
    }
    let mut chars = machine.name.chars();
    let pascal: String = chars.next().map(|c| c.to_uppercase().chain(chars).collect()).unwrap_or_default();
    format!("{pascal}State")
}

#[cfg(test)]
mod tests {
    use super::{Generator, SynthesizeUnion};
    use crate::config::{Filters, Policy};
    use crate::diff::Reported;
    use crate::finding::Status;
    use crate::model::Program;
    use crate::plan::{PlanCx, Proof};
    use crate::rules::{Priority, RULES, Run};
    use crate::snapshot::Snapshot;
    use crate::targets::Targets;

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
        let moves = SynthesizeUnion.seeds(&PlanCx {
            program: &program,
            policy: &Policy::load(&program.snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap(),
            reported: &reported,
            targets: &targets,
            budget: crate::plan::Budget::unlimited(),
        });
        assert_eq!(moves.len(), 1);
        assert_eq!(
            moves[0].text.as_deref(),
            Some(
                "type Sending =\n  | { unsent: string; sent?: never; start?: never }\n  | { start: { prompt: string; title: string }; sent?: never; unsent?: never }\n  | { sent: string; start?: never; unsent?: never }"
            )
        );
        assert!(
            matches!(&moves[0].proof, Proof::States { raw, reachable, variants: 3 } if raw.as_u64()==Some(8) && reachable.as_u64()==Some(3)),
            "{:?}",
            moves[0].proof
        );
        assert_eq!(moves[0].aims, [0]);
    }
}
