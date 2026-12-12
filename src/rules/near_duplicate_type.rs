//! Two object types that are almost the same: most fields shared by name and type, a few apart.
//! One is usually the other plus or minus a field, written out again.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};

pub static RULE: Rule = Rule {
    id: "near-duplicate-type",
    summary: "Two named object types of four or more fields sharing 80% of them by name and type, but not all",
    help: "derive one from the other (`extends`, `Pick`, `Omit`, `&`) so they cannot drift",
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
use crate::model::{FileKind, Program};
use std::collections::BTreeMap;

const MIN_FIELDS: usize = 4;
/// Shared fields over the larger type's fields, in percent.
const MIN_SHARED: usize = 80;

fn run(program: &Program, out: &mut Vec<Finding>) {
    let mut types = Vec::new();
    for facts in program.files.iter().filter(|f| f.kind == FileKind::Source) {
        for declared in facts.types.iter().filter(|t| t.fields.len() >= MIN_FIELDS) {
            let mut fields: Vec<(&str, bool, u64)> = declared.fields.iter().map(|f| (f.name.as_str(), f.optional, f.type_hash)).collect();
            fields.sort();
            fields.dedup();
            types.push((facts, declared, fields));
        }
    }
    let mut by_field: BTreeMap<(&str, bool, u64), Vec<usize>> = BTreeMap::new();
    for (i, (_, _, fields)) in types.iter().enumerate() {
        for field in fields {
            by_field.entry(*field).or_default().push(i);
        }
    }
    let mut reported = vec![false; types.len()];
    for (j, (facts, declared, fields)) in types.iter().enumerate() {
        let mut shared: BTreeMap<usize, usize> = BTreeMap::new();
        for field in fields {
            for i in by_field[field].iter().filter(|i| **i < j) {
                *shared.entry(*i).or_default() += 1;
            }
        }
        let close = shared.into_iter().find(|(i, n)| {
            let larger = fields.len().max(types[*i].2.len());
            let extends =
                declared.extends.iter().any(|e| e.name == types[*i].1.name) || types[*i].1.extends.iter().any(|e| e.name == declared.name);
            *n * 100 >= larger * MIN_SHARED && *n < larger && !extends && !reported[*i]
        });
        let Some((i, n)) = close else { continue };
        reported[j] = true;
        let (other_facts, other, _) = &types[i];
        let message = format!("`{}` shares {n} of its fields with `{}`", declared.name, other.name);
        let mut finding = Finding::new(&RULE, &facts.path, declared.span, &declared.anchor, &other.name, message);
        finding.witness.push(Witness { path: other_facts.path.clone(), span: other.span, note: format!("`{}`", other.name) });
        out.push(finding);
    }
}
