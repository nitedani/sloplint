use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{FileKind, Program};

pub static RULE: Rule = Rule {
    id: "reset-effect",
    summary: "A React effect that only sets state back to constants when a dependency changes",
    help: "render the component with `key={dependency}` so React resets its state, or derive the value during render",
    profile: None,
    priority: Priority::P2,
    category: Category::Lifecycle,
    lane: Lane::Shape,
    shadows: &["derived-state-effect"],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(program: &Program, out: &mut Vec<Finding>) {
    for file in program.files.iter().filter(|file| file.kind == FileKind::Source) {
        for component in &file.components {
            let function = &file.functions[component.function];
            for effect in &component.effects {
                let Some(deps) = &effect.deps else { continue };
                if deps.is_empty()
                    || effect.sets.is_empty()
                    || effect.cleanup
                    || effect.outside
                    || effect.sets.iter().any(|set| !set.value_const || deps.contains(&set.cell))
                {
                    continue;
                }
                let cells = effect.sets.iter().map(|set| set.cell.as_str()).collect::<Vec<_>>().join(", ");
                let deps = deps.join(", ");
                let mut finding = Finding::new(
                    &RULE,
                    &file.path,
                    effect.span,
                    &function.anchor,
                    &format!("{cells} <- {deps}"),
                    format!("this effect resets state when [{deps}] changes"),
                );
                finding.witness.extend(effect.sets.iter().map(|set| Witness {
                    path: file.path.clone(),
                    span: set.span,
                    note: format!("resets `{}`", set.cell),
                }));
                finding.witness.push(Witness { path: file.path.clone(), span: effect.span, note: format!("dependencies [{deps}]") });
                out.push(finding);
            }
        }
    }
}
