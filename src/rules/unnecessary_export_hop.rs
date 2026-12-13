//! A module that passes on another module's export only to importers of its own package: one more
//! file to read on the way to the code, with no interface to justify it.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};

pub static RULE: Rule = Rule {
    id: "unnecessary-export-hop",
    summary: "A module that is neither an entry point nor an `index` re-exporting another module's export that only its own package imports",
    help: "import from the module that declares it, and drop the re-export",
    profile: None,
    priority: Priority::P3,
    category: Category::Architecture,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};
use crate::model::{EdgeKind, ExportSource, FileKind, Program};

fn run(program: &Program, out: &mut Vec<Finding>) {
    // Modules reached through dynamic `import()` are intentional code-splitting / lazy-loading
    // boundaries; bypassing them defeats chunk splitting.
    let mut dynamic_targets = vec![false; program.files.len()];
    for from in 0..program.files.len() {
        for (_, to, kind) in program.imports.of(from) {
            if kind == EdgeKind::Dynamic {
                dynamic_targets[to] = true;
            }
        }
    }
    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source
            || program.roots.contains(&file)
            || dynamic_targets[file]
            || facts.path.file_name().starts_with("index.")
        {
            continue;
        }
        let package = program.workspace.package_of(&facts.path).map(|p| &p.dir);
        for (index, export) in facts.exports.iter().enumerate() {
            let ExportSource::Reexport { .. } = export.source else { continue };
            if export.type_only {
                continue;
            }
            let Some(referrers) = program.referrers.get(&(file, index)) else { continue };
            let internal = !referrers.is_empty()
                && referrers
                    .iter()
                    .all(|r| !r.interface && program.workspace.package_of(&program.files[r.file].path).map(|p| &p.dir) == package);
            if internal {
                let message = format!("`{}` passes through this module on its way to importers of the same package", export.name);
                let mut finding = Finding::new(&RULE, &facts.path, export.span, &export.anchor, &export.name, message);
                finding.witness = referrers
                    .iter()
                    .map(|r| Witness { path: program.files[r.file].path.clone(), span: r.span, note: "imported here".to_string() })
                    .collect();
                out.push(finding);
            }
        }
    }
}
