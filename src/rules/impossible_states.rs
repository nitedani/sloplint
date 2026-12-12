use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{FileKind, MachineKind, Program, SlotDomain};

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
/// at least two fewer, in at most as many as a union prints.
fn run(program: &Program, out: &mut Vec<Finding>) {
    for (file, facts) in program.files.iter().enumerate().filter(|(_, f)| f.kind == FileKind::Source) {
        for machine in &facts.machines {
            for group in machine.groups(program, file) {
                let reachable = group.reachable.len() as u64;
                if !group.constrained() || group.raw - reachable < UNREACHED || !group.fits() {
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
                finding.measure = (group.raw - reachable) as u32;
                finding.witness = slots
                    .iter()
                    .map(|s| Witness {
                        path: facts.path.clone(),
                        span: s.span,
                        note: format!("`{}`: {}", s.name, domain(&s.domain, &s.type_text)),
                    })
                    .collect();
                out.push(finding);
            }
        }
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
