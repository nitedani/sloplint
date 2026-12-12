use super::{Category, Lane, Priority, Rule, Run};
use crate::correspondence::Correspondence;
use crate::finding::{Finding, Witness};
use crate::front::typecheck::exposed_types;
use crate::model::{Export, ExportSource, FileKind, Liveness, Program};

pub static RULE: Rule = Rule {
    id: "unused-export",
    summary: "An export of a module no root loads from outside, which no other module imports",
    help: "delete it, or drop `export` when the module uses it itself",
    profile: None,
    priority: Priority::P2,
    category: Category::Architecture,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: Some(rewitness),
};

fn run(program: &Program, out: &mut Vec<Finding>) {
    for (file, facts) in program.files.iter().enumerate() {
        let live = matches!(program.liveness[file], Liveness::Production | Liveness::TestOnly);
        if facts.kind != FileKind::Source || !live || program.roots.contains(&file) || program.templated[file] {
            continue;
        }
        let exposed = exposed_types(program, file, facts);
        for (index, export) in facts.exports.iter().enumerate() {
            if program.referrers.contains_key(&(file, index)) || exposed.contains(&index) {
                continue;
            }
            let name = &export.name;
            let message = match export.source {
                ExportSource::Local { used_locally: true } => {
                    format!("no other module imports `{name}`; this module uses it, so drop `export`")
                }
                ExportSource::Local { used_locally: false } => format!("nothing imports or uses `{name}`; delete it"),
                ExportSource::Reexport { .. } | ExportSource::Namespace { .. } => {
                    format!("no module imports `{name}` through this re-export; remove it")
                }
            };
            out.push(finding(facts.path.clone(), export, message));
        }
    }
}

fn finding(path: crate::model::RepoPath, export: &Export, message: String) -> Finding {
    let mut finding = Finding::new(&RULE, &path, export.span, &export.anchor, "", message);
    finding.content = export.content;
    finding
}

/// In a diff, the witness is where the base imported the export.
fn rewitness(places: &Correspondence, finding: &mut Finding) {
    let (head, base) = (places.after(), places.before());
    let head_file = head.file(&finding.path).expect("an unused-export finding names a file of the program");
    let export = head.files[head_file].exports.iter().find(|e| e.span == finding.span).expect("and one of its exports");
    let Some(file) = base.file(&finding.path) else { return };
    let Some(index) = base.files[file].exports.iter().position(|e| e.name == export.name) else { return };
    for referrer in base.referrers.get(&(file, index)).into_iter().flatten() {
        let how = if referrer.interface { "exported" } else { "imported" };
        finding.witness.push(Witness {
            path: base.files[referrer.file].path.clone(),
            span: referrer.span,
            note: format!("{how} `{}` here at base", export.name),
        });
    }
}
