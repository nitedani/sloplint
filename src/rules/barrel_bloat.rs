use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::{ExportSource, FileId, FileKind, Profile, Program, Resolution, Uses};
use std::collections::BTreeSet;

pub static RULE: Rule = Rule {
    id: "barrel-bloat",
    summary: "An internal `index` file that re-exports ten or more modules, whose importers each use one or two of them",
    help: "import from the module that declares the name; keep an index only where it is a package's interface",
    profile: Some(Profile::App),
    priority: Priority::P3,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

const SOURCES: usize = 10;
const SPARSE: usize = 2;
const CONSUMERS: usize = 2;

fn run(program: &Program, out: &mut Vec<Finding>) {
    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source || !facts.path.file_name().starts_with("index.") || program.roots.contains(&file) {
            continue;
        }
        let target = |import: usize| match &program.resolutions[file][import] {
            Resolution::File(path) => program.file(path),
            _ => None,
        };
        let sources: BTreeSet<FileId> = facts
            .exports
            .iter()
            .filter(|e| !e.type_only)
            .filter_map(|e| match &e.source {
                ExportSource::Reexport { import, .. } | ExportSource::Namespace { import } => target(*import),
                ExportSource::Local { .. } => None,
            })
            .chain(facts.stars.iter().filter_map(|i| target(*i)))
            .collect();
        if sources.len() < SOURCES {
            continue;
        }
        // Per importer, the modules behind the names it takes; unknown when a name comes through `export *`.
        let mut sparse = 0;
        for (importer, other) in program.files.iter().enumerate() {
            for (import, resolution) in other.imports.iter().zip(&program.resolutions[importer]) {
                let (Resolution::File(path), Uses::Names(names)) = (resolution, &import.uses) else { continue };
                if path != &facts.path {
                    continue;
                }
                let origins: Option<BTreeSet<FileId>> = names
                    .iter()
                    .map(|n| {
                        facts.exports.iter().find(|e| e.name == n.name).and_then(|e| match &e.source {
                            ExportSource::Reexport { import, .. } | ExportSource::Namespace { import } => target(*import),
                            ExportSource::Local { .. } => Some(file),
                        })
                    })
                    .collect();
                if origins.is_some_and(|o| o.len() <= SPARSE) {
                    sparse += 1;
                }
            }
        }
        if sparse >= CONSUMERS {
            let message =
                format!("this index re-exports {} modules, and {sparse} of its importers use at most {SPARSE} of them", sources.len());
            out.push(Finding::at_file(&RULE, &facts.path, message));
        }
    }
}
