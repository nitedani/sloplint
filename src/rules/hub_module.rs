//! A module that many modules import and that itself imports many: every change to it or to
//! what it imports ripples through the repository.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;

pub static RULE: Rule = Rule {
    id: "hub-module",
    summary: "A module that ten or more modules import and that itself imports `max` (15) or more modules of the repository",
    help: "split it so each part has the importers and the dependencies it needs",
    profile: None,
    priority: Priority::P2,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: Some(15),
    run: Run::Program(run),
    rewitness: None,
};
use crate::model::{FileId, FileKind, ImportKind, Program, Resolution};
use std::collections::BTreeSet;

const MIN_IMPORTERS: usize = 10;

/// Reports every module with enough importers, its fan-out as the measure: the pipeline keeps
/// those at or over the configured `max`.
fn run(program: &Program, out: &mut Vec<Finding>) {
    let mut importers: Vec<BTreeSet<FileId>> = vec![BTreeSet::new(); program.files.len()];
    let mut imported: Vec<BTreeSet<FileId>> = vec![BTreeSet::new(); program.files.len()];
    for (file, facts) in program.files.iter().enumerate() {
        for (import, resolution) in facts.imports.iter().zip(&program.resolutions[file]) {
            let Resolution::File(path) = resolution else { continue };
            let Some(target) = program.file(path).filter(|t| *t != file) else { continue };
            if import.type_only || import.kind == ImportKind::Mock {
                continue;
            }
            importers[target].insert(file);
            imported[file].insert(target);
        }
    }
    for (file, facts) in program.files.iter().enumerate() {
        let entry = program.roots.contains(&file) || facts.path.file_name().starts_with("index.");
        if facts.kind != FileKind::Source || entry || importers[file].len() < MIN_IMPORTERS {
            continue;
        }
        let message = format!("{} modules import this one, and it imports {}", importers[file].len(), imported[file].len());
        let mut finding = Finding::at_file(&RULE, &facts.path, message);
        finding.measure = imported[file].len() as u32;
        out.push(finding);
    }
}
