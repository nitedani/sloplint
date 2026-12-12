//! A new export that one other module alone imports: the code lives in one module and serves
//! another, which is where it belongs.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};

pub static RULE: Rule = Rule {
    id: "misplaced-export",
    summary: "A new export of an existing module that the module does not use itself and exactly one other module imports",
    help: "move it into the module that uses it",
    profile: None,
    priority: Priority::P3,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Delta(run),
    rewitness: None,
};
use crate::model::{ExportSource, FileKind, Program};
use std::collections::BTreeSet;

fn run(head: &Program, base: &Program, out: &mut Vec<Finding>) {
    for (file, facts) in head.files.iter().enumerate() {
        let Some(before) = base.file(&facts.path).map(|f| &base.files[f]) else { continue };
        if facts.kind != FileKind::Source || head.roots.contains(&file) || facts.path.file_name().starts_with("index.") {
            continue;
        }
        for (index, export) in facts.exports.iter().enumerate() {
            let fresh = !before.exports.iter().any(|e| e.name == export.name);
            if !fresh || export.type_only || !matches!(export.source, ExportSource::Local { used_locally: false }) {
                continue;
            }
            let Some(referrers) = head.referrers.get(&(file, index)) else { continue };
            let importers: BTreeSet<usize> = referrers.iter().map(|r| r.file).collect();
            let [importer] = importers.into_iter().collect::<Vec<_>>()[..] else { continue };
            if referrers.iter().any(|r| r.interface) || head.files[importer].kind != FileKind::Source {
                continue;
            }
            let other = &head.files[importer].path;
            let message = format!("`{}` is new here, unused here, and only `{other}` imports it", export.name);
            let mut finding = Finding::new(&RULE, &facts.path, export.span, &export.anchor, &export.name, message);
            finding.witness.push(Witness { path: other.clone(), span: referrers[0].span, note: "its one importer".to_string() });
            out.push(finding);
        }
    }
}
