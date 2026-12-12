use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{FileKind, Program};

pub static RULE: Rule = Rule {
    id: "deps-suppression-density",
    summary: "A component with three or more `react-hooks/exhaustive-deps` disables, or one on a `useMemo` or `useCallback`",
    help: "make the dependencies honest: move the logic into an event handler, or read the latest value through a ref",
    profile: None,
    priority: Priority::P2,
    category: Category::Integrity,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(program: &Program, out: &mut Vec<Finding>) {
    for file in program.files.iter().filter(|file| file.kind == FileKind::Source) {
        for component in &file.components {
            let mut disables: std::collections::BTreeMap<_, _> =
                component.effects.iter().filter_map(|effect| Some((effect.deps_disabled?, "on an effect"))).collect();
            disables.extend(component.memo_disables.iter().map(|&span| (span, "on a memo or callback hook")));
            if disables.len() < 3 && component.memo_disables.is_empty() {
                continue;
            }
            let function = &file.functions[component.function];
            let count = disables.len();
            let mut finding = Finding::new(
                &RULE,
                &file.path,
                function.span,
                &function.anchor,
                RULE.id,
                format!("`{}` suppresses exhaustive dependency checking on {count} hook sites", function.label()),
            );
            finding.measure = count as u32;
            finding.witness.extend(disables.into_iter().map(|(span, note)| Witness {
                path: file.path.clone(),
                span,
                note: note.to_owned(),
            }));
            out.push(finding);
        }
    }
}
