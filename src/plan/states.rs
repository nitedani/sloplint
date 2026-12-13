//! `synthesize-union`: a union type per constrained group of a state machine, with the proof the
//! machine analysis gives for it.

use super::{Edit, Generator, Move, MoveKind, PlanCx, Proof, Step};
use crate::model::{FileId, MachineKind, Program, StateMachine};
use crate::program::machines::{Cube, Group, proof_basis};
use std::collections::BTreeMap;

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
        });
        assert_eq!(moves.len(), 1);
        assert_eq!(
            moves[0].text.as_deref(),
            Some("type Sending =\n  | { sent?: string }\n  | { unsent: string }\n  | { start: { prompt: string; title: string } }")
        );
        assert!(matches!(moves[0].proof, Proof::States { raw: 8, reachable: 4, variants: 3 }), "{:?}", moves[0].proof);
        assert_eq!(moves[0].aims, [0]);
    }
}
