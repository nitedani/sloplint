use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{Program, TypeShape};
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "duplicate-type-shape",
    summary: "The same object type of four or more members, declared again in another file",
    help: "declare it once and import it",
    profile: None,
    priority: Priority::P3,
    category: Category::Duplication,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(program: &Program, out: &mut Vec<Finding>) {
    let mut by_shape: BTreeMap<u64, Vec<(usize, &TypeShape)>> = BTreeMap::new();
    for (file, facts) in program.files.iter().enumerate() {
        for shape in &facts.shapes {
            by_shape.entry(shape.hash).or_default().push((file, shape));
        }
    }
    for (hash, members) in by_shape {
        if members.iter().map(|(file, _)| file).collect::<BTreeSet<_>>().len() < 2 {
            continue;
        }
        let ((file, first), rest) = members.split_first().expect("a shape has a declaration");
        let what = first.name.as_ref().map_or_else(|| "this type".to_string(), |n| format!("`{n}`"));
        let message = format!("{what} has the same {} members as {} other declarations", first.members, rest.len());
        let mut finding = Finding::new(&RULE, &program.files[*file].path, first.span, &first.anchor, "", message);
        finding.content = hash;
        finding.measure = members.len() as u32;
        finding.witness = rest
            .iter()
            .map(|(file, shape)| {
                let note = shape.name.as_ref().map_or_else(|| "the same members".to_string(), |n| format!("as `{n}`"));
                Witness { path: program.files[*file].path.clone(), span: shape.span, note }
            })
            .collect();
        out.push(finding);
    }
}
