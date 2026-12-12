//! The symbol graph: every top-level declaration and what it uses, each import followed through
//! any chain of re-exports to the declaration it names.

use super::link::Linker;
use crate::model::{DeclId, ExportSource, FileFacts, FileId, ImportKind, RefTarget, SymbolGraph, Use, Uses};
use rayon::prelude::*;
use std::collections::BTreeMap;

/// `verbatim` says whether a file's package keeps every import without `type` as written.
pub fn graph(files: &[FileFacts], linker: &Linker, verbatim: impl Fn(FileId) -> bool + Sync) -> SymbolGraph {
    let decls: Vec<(FileId, usize)> = files.iter().enumerate().flat_map(|(f, facts)| (0..facts.decls.len()).map(move |i| (f, i))).collect();
    let mut first = Vec::with_capacity(files.len());
    let mut next = 0;
    for facts in files {
        first.push(next);
        next += facts.decls.len();
    }
    // Per file, per export: the declaration it exports.
    let declares: Vec<Vec<Option<DeclId>>> = files
        .iter()
        .enumerate()
        .map(|(file, facts)| {
            let mut out = vec![None; facts.exports.len()];
            for (index, decl) in facts.decls.iter().enumerate() {
                for export in &decl.exports {
                    out[*export] = Some(first[file] + index);
                }
            }
            out
        })
        .collect();
    let declaration = |file: FileId, import: usize, name: &str| {
        let (declaring, export) = linker.origin(file, import, name)?;
        declares[declaring][export]
    };
    let per_file: Vec<(Vec<Vec<Use>>, Vec<Use>)> = files
        .par_iter()
        .enumerate()
        .map(|(file, facts)| {
            let mut resolved: BTreeMap<(usize, &str), Option<DeclId>> = BTreeMap::new();
            let mut uses = Vec::with_capacity(facts.decls.len());
            for decl in &facts.decls {
                let mut out = Vec::with_capacity(decl.refs.len());
                for r in &decl.refs {
                    let (target, via, import) = match &r.target {
                        RefTarget::Local(index) => (Some(first[file] + index), file, None),
                        RefTarget::Import { import, name } => {
                            let Some(via) = linker.target(file, *import) else { continue };
                            let target = match name.as_str() {
                                "*" => None,
                                name => *resolved.entry((*import, name)).or_insert_with(|| declaration(file, *import, name)),
                            };
                            (target, via, Some(*import))
                        }
                    };
                    out.push(Use { target, via, import, value: r.value, at_load: r.at_load });
                }
                uses.push(out);
            }
            (uses, file_uses(file, facts, linker, verbatim(file), &declaration))
        })
        .collect();
    let (uses, file_uses): (Vec<Vec<Vec<Use>>>, Vec<Vec<Use>>) = per_file.into_iter().unzip();
    let uses: Vec<Vec<Use>> = uses.into_iter().flatten().collect();
    let mut users = vec![Vec::new(); decls.len()];
    for (user, used) in uses.iter().enumerate() {
        for target in used.iter().filter_map(|u| u.target) {
            users[target].push(user);
        }
    }
    for list in &mut users {
        list.dedup();
    }
    SymbolGraph { decls, uses, users, file_uses }
}

/// Imports that belong to the file rather than to a declaration: re-exports, bare imports, and
/// under `verbatimModuleSyntax` every import without `type`, which stays as written.
fn file_uses(
    file: FileId,
    facts: &FileFacts,
    linker: &Linker,
    verbatim: bool,
    declaration: &impl Fn(FileId, usize, &str) -> Option<DeclId>,
) -> Vec<Use> {
    let mut out = Vec::new();
    for (index, import) in facts.imports.iter().enumerate() {
        let Some(via) = linker.target(file, index) else { continue };
        let runs = !import.type_only;
        let whole = |value| Use { target: None, via, import: Some(index), value, at_load: true };
        match import.kind {
            ImportKind::Static if verbatim || matches!(import.uses, Uses::Nothing) => out.push(whole(runs)),
            ImportKind::ReExport => {
                if verbatim || facts.stars.contains(&index) {
                    out.push(whole(runs));
                }
                for export in &facts.exports {
                    let target = match &export.source {
                        ExportSource::Reexport { import, name } if *import == index => declaration(file, index, name),
                        ExportSource::Namespace { import } if *import == index => None,
                        _ => continue,
                    };
                    let value = runs && linker.forwards_a_value(file, export);
                    out.push(Use { target, via, import: Some(index), value, at_load: true });
                }
            }
            _ => {}
        }
    }
    out
}
