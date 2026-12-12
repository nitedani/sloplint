use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{FileKind, Program};

pub static RULE: Rule = Rule {
    id: "state-explosion",
    summary: "A React component or custom hook with `max` (9) or more state cells of its own",
    help: "group the cells that change together into one reducer or a discriminated union of modes, or split the component",
    profile: None,
    priority: Priority::P2,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: Some(9),
    run: Run::Program(run),
    rewitness: None,
};

fn run(program: &Program, out: &mut Vec<Finding>) {
    for file in program.files.iter().filter(|file| file.kind == FileKind::Source) {
        for component in &file.components {
            if component.cells.is_empty() {
                continue;
            }
            let function = &file.functions[component.function];
            let label = function.label();
            let count = component.cells.len();
            let unit = if component.hook { "hook" } else { "component" };
            let mut finding = Finding::new(
                &RULE,
                &file.path,
                function.span,
                &function.anchor,
                RULE.id,
                format!("`{label}` owns {count} state cells in one {unit}"),
            );
            finding.measure = count as u32;
            finding.witness.extend(component.cells.iter().take(12).map(|cell| Witness {
                path: file.path.clone(),
                span: cell.span,
                note: format!("state cell `{}`{}", cell.name, if cell.nullable { " (nullable)" } else { "" }),
            }));
            let nullable: std::collections::BTreeSet<_> = component.cells.iter().filter(|c| c.nullable).map(|c| c.name.as_str()).collect();
            let mode = (nullable.len() >= 3)
                .then(|| {
                    component
                        .effects
                        .iter()
                        .find_map(|effect| {
                            let cells: std::collections::BTreeSet<_> = effect
                                .sets
                                .iter()
                                .filter(|set| set.value_const && nullable.contains(set.cell.as_str()))
                                .map(|set| set.cell.as_str())
                                .collect();
                            (cells.len() >= 3).then(|| (effect.span, cells.into_iter().collect::<Vec<_>>().join("`, `")))
                        })
                        .or_else(|| {
                            let text = program.snapshot.text(&file.path)?;
                            file.handler_reset(component, text)
                        })
                })
                .flatten();
            if let Some((span, cells)) = mode {
                let note = format!("`{cells}` reset together and may represent one mode");
                finding.message.push_str(&format!(". {note}"));
                finding.witness.push(Witness { path: file.path.clone(), span, note });
            }
            out.push(finding);
        }
    }
}
