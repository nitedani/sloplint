use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{FileKind, MachineKind, Program, SlotDomain};
use crate::program::relations::{MachineIndex, Participant, UseRole};

pub static RULE: Rule = Rule {
    id: "impossible-states",
    summary: "Pieces of state that are never set together in some of the combinations their types allow, such as busy while failed",
    help: "replace them with one union type that has a variant per state the code reaches",
    profile: None,
    priority: Priority::P3,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

/// Combinations a group must rule out before it is worth a union: one is a single guard's worth.
const UNREACHED: u64 = 2;

/// A group of a state machine's closed slots that reaches fewer combinations than its types allow,
/// with a witness for each distributed participant.
fn run(program: &Program, out: &mut Vec<Finding>) {
    let index = MachineIndex::build(program);
    for (file, facts) in program.files.iter().enumerate().filter(|(_, f)| f.kind == FileKind::Source) {
        for (m, machine) in facts.machines.iter().enumerate() {
            for group in index.groups(program, (file, m)) {
                let reachable = &group.reachable;
                let excluded = group.excluded.as_u64().unwrap_or(u64::MAX);
                if !group.constrained() || excluded < UNREACHED {
                    continue;
                }
                let slots: Vec<_> = group.slots.iter().map(|&s| &machine.slots[usize::from(s)]).collect();
                let names = group.names(machine);
                let never = group.never(machine).map_or_else(String::new, |never| format!("; never {never}"));
                let message = format!(
                    "{} `{}`: {names} reach {reachable} of their {} combinations{never}",
                    noun(machine.kind),
                    machine.name,
                    group.raw
                );
                let subject = format!("{}:{}", machine.name, slots.iter().map(|s| s.name.as_str()).collect::<Vec<_>>().join(","));
                let mut finding = Finding::new(&RULE, &facts.path, machine.span, &machine.anchor, &subject, message);
                finding.measure = u32::try_from(excluded).unwrap_or(u32::MAX);
                finding.witness = slots
                    .iter()
                    .map(|s| Witness {
                        path: facts.path.clone(),
                        span: s.span,
                        note: format!("`{}`: {}", s.name, domain(&s.domain, &s.type_text)),
                    })
                    .collect();
                finding.witness.extend(
                    index
                        .participants((file, m))
                        .filter(|p| p.file != file || matches!(p.role, UseRole::Mutate | UseRole::Escape))
                        .map(|p| witness(program, p)),
                );
                out.push(finding);
            }
        }
    }
    for protocol in &index.protocols {
        let path = &program.files[protocol.at.file].path;
        let message = format!("shared state `{}`: {}", protocol.owner, protocol.conclusions.join("; "));
        let mut finding = Finding::new(&RULE, path, protocol.at.span, &protocol.owner, &protocol.owner, message);
        finding.witness = protocol.observations.iter().map(|p| witness(program, p)).collect();
        out.push(finding);
    }
}

fn witness(program: &Program, site: &Participant) -> Witness {
    let action = match site.role {
        UseRole::Mutate => "writes",
        UseRole::Escape => "open writer",
        UseRole::Read => "reads",
        UseRole::Construct => "builds",
        UseRole::Publish => "publishes",
        UseRole::PassThrough => "forwards",
        UseRole::Invoke => "calls",
    };
    Witness {
        path: program.files[site.file].path.clone(),
        span: site.span,
        note: format!("{action} {}", site.field).trim_end().to_string(),
    }
}

fn noun(kind: MachineKind) -> &'static str {
    match kind {
        MachineKind::Component => "component",
        MachineKind::Class => "class",
        MachineKind::Module => "module",
        MachineKind::Closure => "function",
        MachineKind::ObjectType => "type",
    }
}

fn domain(domain: &SlotDomain, type_text: &str) -> String {
    match domain {
        SlotDomain::Nullable => format!("{type_text} or nothing"),
        SlotDomain::Bool | SlotDomain::Literals(_) => type_text.to_string(),
    }
}
