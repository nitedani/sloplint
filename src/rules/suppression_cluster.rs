use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Span, Witness};
use crate::model::{EscapeFact, EscapeKind, ExportSource, FileId, FileKind, Program, TypeRef, Uses};
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "suppression-cluster",
    summary: "A declaration whose uses need five or more type escapes (`@ts-ignore`, `as any`, `as unknown as`) in three or more files",
    help: "fix the declaration's type, so its callers no longer need to escape it",
    profile: None,
    priority: Priority::P2,
    category: Category::Types,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

const MIN_ESCAPES: usize = 5;
const MIN_FILES: usize = 3;
/// Escape sites a finding lists.
const WITNESSES: usize = 8;

/// A declaration, by its file and index into that file's `exports`.
type Declaration = (FileId, usize);

fn run(program: &Program, out: &mut Vec<Finding>) {
    let declarations = imported_declarations(program);
    let mut escapes: BTreeMap<Declaration, Vec<(FileId, &EscapeFact)>> = BTreeMap::new();
    for (file, facts) in program.files.iter().enumerate().filter(|(_, f)| f.kind == FileKind::Source) {
        for escape in &facts.seams.escapes {
            let targets: BTreeSet<Declaration> = escape.reads.iter().filter_map(|r| declaration(program, &declarations, file, r)).collect();
            for target in targets {
                escapes.entry(target).or_default().push((file, escape));
            }
        }
    }
    for ((file, export), sites) in escapes {
        let files: BTreeSet<FileId> = sites.iter().map(|(f, _)| *f).collect();
        if sites.len() < MIN_ESCAPES || files.len() < MIN_FILES {
            continue;
        }
        let export = &program.files[file].exports[export];
        let message = format!("uses of `{}` need {} type escapes in {} files", export.name, sites.len(), files.len());
        let mut finding = Finding::new(&RULE, &program.files[file].path, export.span, &export.anchor, &export.name, message);
        finding.measure = sites.len() as u32;
        for (site_file, escape) in sites.iter().take(WITNESSES) {
            let note = match escape.kind {
                EscapeKind::TsIgnore => "`@ts-ignore`",
                EscapeKind::TsExpectError => "`@ts-expect-error`",
                EscapeKind::AsAny => "`as any`",
                EscapeKind::DoubleCast => "`as unknown as`",
                EscapeKind::DisabledRule => "a disabled type rule",
            };
            finding.witness.push(Witness { path: program.files[*site_file].path.clone(), span: escape.span, note: note.to_string() });
        }
        out.push(finding);
    }
}

/// Per importing file, import and imported name, the declaration it reaches through any re-exports.
fn imported_declarations(program: &Program) -> BTreeMap<(FileId, usize, &str), Declaration> {
    let mut uses: BTreeMap<(FileId, Span), (usize, &str)> = BTreeMap::new();
    for (file, facts) in program.files.iter().enumerate() {
        for (index, import) in facts.imports.iter().enumerate() {
            if let Uses::Names(names) = &import.uses {
                uses.extend(names.iter().map(|n| ((file, n.span), (index, n.name.as_str()))));
            }
        }
    }
    let mut out = BTreeMap::new();
    for ((file, export), referrers) in &program.referrers {
        if !matches!(program.files[*file].exports[*export].source, ExportSource::Local { .. }) {
            continue;
        }
        for referrer in referrers.iter().filter(|r| !r.interface) {
            if let Some((import, name)) = uses.get(&(referrer.file, referrer.span)) {
                out.insert((referrer.file, *import, *name), (*file, *export));
            }
        }
    }
    out
}

fn declaration(
    program: &Program,
    imported: &BTreeMap<(FileId, usize, &str), Declaration>,
    file: FileId,
    read: &TypeRef,
) -> Option<Declaration> {
    match &read.import {
        Some((import, name)) => imported.get(&(file, *import, name.as_str())).copied(),
        None => {
            let exports = program.files[file].exports.iter();
            let mut own = exports.enumerate().filter(|(_, e)| e.name == read.name && matches!(e.source, ExportSource::Local { .. }));
            own.next().map(|(index, _)| (file, index))
        }
    }
}
