//! Pack C's rules that need the linked modules: imports, exports and package manifests.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::front::local::pack_modules::checker_skips;
use crate::model::{DeclKind, FileId, FileKind, ImportKind, Init, Owner, Profile, Program, Resolution, Uses};
use crate::workspace::Package;
use std::collections::{BTreeMap, BTreeSet};

pub static TYPE_ONLY_IMPORT_EXPORT_LEAK: Rule = Rule {
    id: "type-only-import-export-leak",
    summary: "An import or export of types only, written as a value import, where the value import loads a module inside a cycle or a module with load-time effects",
    help: "write it as `import type` or `export type`",
    profile: None,
    priority: Priority::P2,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(type_only_import_export_leak),
    rewitness: None,
};

pub static SELF_IMPORT: Rule = Rule {
    id: "self-import",
    summary: "A module importing itself",
    help: "import from the module that defines the name, or use the local binding",
    profile: None,
    priority: Priority::P1,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(self_import),
    rewitness: None,
};

pub static MISSING_OR_INVALID_NAMED_IMPORT: Rule = Rule {
    id: "missing-or-invalid-named-import",
    summary: "An import of a name the target module does not export, in a file the checker does not check: the binding is `undefined`",
    help: "import a name the module exports",
    profile: None,
    priority: Priority::P1,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(missing_or_invalid_named_import),
    rewitness: None,
};

/// Checks libraries only: a library's users install what its manifest lists, and nothing else.
pub static UNDECLARED_PACKAGE_DEPENDENCY: Rule = Rule {
    id: "undeclared-package-dependency",
    summary: "An import of a package the importing package's `package.json` does not list: it works only while another package installs it",
    help: "add the package to `dependencies`",
    profile: Some(Profile::Library),
    priority: Priority::P1,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(undeclared_package_dependency),
    rewitness: None,
};

pub static MUTABLE_ESM_EXPORT: Rule = Rule {
    id: "mutable-esm-export",
    summary: "An exported `let` that the module reassigns after load while an importer copied it at load: the copy keeps the old value",
    help: "export a getter or an object whose fields change",
    profile: None,
    priority: Priority::P2,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(mutable_esm_export),
    rewitness: None,
};

/// Files whose imports the rules read: not generated, not declarations.
fn checked_files(program: &Program) -> impl Iterator<Item = (FileId, &crate::model::FileFacts)> {
    program.files.iter().enumerate().filter(|(_, f)| f.parsed && !matches!(f.kind, FileKind::Generated | FileKind::Declaration))
}

fn target_file(program: &Program, resolution: &Resolution) -> Option<FileId> {
    match resolution {
        Resolution::File(path) => program.file(path),
        _ => None,
    }
}

// ---- type-only-import-export-leak ----

/// Under `verbatimModuleSyntax` an import without `type` stays in the output as written, so one
/// whose names are read only as types still loads its target. That matters when the target is in
/// a runtime cycle with the importer, or runs code when it loads.
fn type_only_import_export_leak(program: &Program, out: &mut Vec<Finding>) {
    for (file, facts) in checked_files(program) {
        if !program.workspace.package_of(&facts.path).is_some_and(|p| p.verbatim) {
            continue;
        }
        for (import, resolution) in facts.imports.iter().zip(&program.resolutions[file]) {
            let types_only = match &import.uses {
                Uses::Names(names) => !names.is_empty() && names.iter().all(|n| !n.value),
                Uses::All { type_only } => *type_only,
                Uses::Nothing => false,
            };
            if import.kind != ImportKind::Static || import.type_only || !types_only {
                continue;
            }
            let Some(target) = target_file(program, resolution) else { continue };
            let reason = if reaches(program, target, file) {
                "inside a runtime cycle with this module"
            } else if program.files[target].decls.iter().any(|d| d.init == Init::Effect) {
                "which runs code when it loads"
            } else {
                continue;
            };
            let message =
                format!("`{}` is imported for types only, yet the import keeps loading it at runtime, {reason}", import.specifier);
            let mut finding =
                Finding::new(&TYPE_ONLY_IMPORT_EXPORT_LEAK, &facts.path, import.span, &import.anchor, &import.specifier, message);
            finding.witness = vec![Witness {
                path: program.files[target].path.clone(),
                span: program.files[target].decls.first().map_or(import.span, |d| d.span),
                note: "loaded by the import".to_string(),
            }];
            out.push(finding);
        }
    }
}

/// Whether `from` loads `to` at runtime, through any chain of imports.
fn reaches(program: &Program, from: FileId, to: FileId) -> bool {
    let mut seen = BTreeSet::from([from]);
    let mut stack = vec![from];
    while let Some(file) = stack.pop() {
        for edge in &program.runtime_edges[file] {
            if edge.to == to {
                return true;
            }
            if seen.insert(edge.to) {
                stack.push(edge.to);
            }
        }
    }
    false
}

// ---- self-import ----

fn self_import(program: &Program, out: &mut Vec<Finding>) {
    for (file, facts) in checked_files(program) {
        for (import, resolution) in facts.imports.iter().zip(&program.resolutions[file]) {
            if import.kind != ImportKind::Mock && !import.type_only && target_file(program, resolution) == Some(file) {
                let message = format!("`{}` is this module itself", import.specifier);
                out.push(Finding::new(&SELF_IMPORT, &facts.path, import.span, &import.anchor, &import.specifier, message));
            }
        }
    }
}

// ---- missing-or-invalid-named-import ----

/// A named or default import, in a file the checker skips, of an ES module that exports no such
/// name through its own exports or its `export *` chains. CommonJS targets and chains that leave
/// the repository are not judged.
fn missing_or_invalid_named_import(program: &Program, out: &mut Vec<Finding>) {
    for (file, facts) in checked_files(program) {
        let text = program.snapshot.text(&facts.path).map_or("", AsRef::as_ref);
        if !checker_skips(&facts.path, text) {
            continue;
        }
        for (import, resolution) in facts.imports.iter().zip(&program.resolutions[file]) {
            let (ImportKind::Static, Uses::Names(names)) = (import.kind, &import.uses) else { continue };
            let Some(target) = target_file(program, resolution) else { continue };
            if !is_es_module(program, target) {
                continue;
            }
            for name in names {
                if exports_name(program, target, &name.name, &mut BTreeSet::new()) == Some(false) {
                    let shown = if name.name == "default" { "a default export".to_string() } else { format!("`{}`", name.name) };
                    let message = format!("`{}` exports no {shown}: the binding is `undefined`", import.specifier);
                    let subject = format!("{}:{}", import.specifier, name.name);
                    out.push(Finding::new(&MISSING_OR_INVALID_NAMED_IMPORT, &facts.path, name.span, &import.anchor, &subject, message));
                }
            }
        }
    }
}

/// A parsed ES module: no `module.exports`, `exports.x =` or `export =`.
fn is_es_module(program: &Program, file: FileId) -> bool {
    let facts = &program.files[file];
    let text = program.snapshot.text(&facts.path).map_or("", AsRef::as_ref);
    let commonjs = text.contains("module.exports")
        || text.contains("export =")
        || text
            .match_indices("exports.")
            .any(|(at, _)| text[..at].chars().next_back().is_none_or(|c| !(c.is_alphanumeric() || c == '_' || c == '$' || c == '.')));
    facts.parsed && facts.kind != FileKind::Declaration && !facts.path.as_str().ends_with(".cjs") && !commonjs
}

/// Whether `file` exports `name`, following `export *`; `None` when a chain leaves what the
/// program can read.
fn exports_name(program: &Program, file: FileId, name: &str, visited: &mut BTreeSet<FileId>) -> Option<bool> {
    if !visited.insert(file) {
        return Some(false);
    }
    let facts = &program.files[file];
    if facts.exports.iter().any(|e| e.name == name) {
        return Some(true);
    }
    if name == "default" {
        return Some(false);
    }
    let mut unknown = false;
    for &star in &facts.stars {
        match target_file(program, &program.resolutions[file][star]) {
            Some(target) if is_es_module(program, target) => match exports_name(program, target, name, visited) {
                Some(true) => return Some(true),
                Some(false) => {}
                None => unknown = true,
            },
            _ => unknown = true,
        }
    }
    (!unknown).then_some(false)
}

// ---- undeclared-package-dependency ----

/// A runtime import, in a library's source, of a package its manifest does not list. Its tests
/// and tools may lean on the workspace root's packages; its users install only what it lists.
/// Virtual modules (`virtual:x`), subpath imports (`#x`) and aliases (`@/x`, `~/x`) are no packages.
fn undeclared_package_dependency(program: &Program, out: &mut Vec<Finding>) {
    for (file, facts) in checked_files(program).filter(|(_, f)| f.kind == FileKind::Source) {
        let Some(package) = owning_package(&program.workspace.packages, &facts.path) else { continue };
        let mut reported = BTreeSet::new();
        for (import, resolution) in facts.imports.iter().zip(&program.resolutions[file]) {
            let Resolution::External(name) = resolution else { continue };
            let runtime = match (&import.kind, &import.uses) {
                (ImportKind::Static, Uses::Names(names)) => names.is_empty() || names.iter().any(|n| n.value),
                (ImportKind::Static, Uses::All { type_only }) => !type_only,
                (ImportKind::Static | ImportKind::ReExport, _) => true,
                _ => false,
            };
            if !runtime || import.type_only || !is_package_name(name) || package.name.as_deref() == Some(name) {
                continue;
            }
            let listed = package.dependency(name).is_some() || package.dependency(&types_package(name)).is_some();
            if listed || !reported.insert(name.as_str()) {
                continue;
            }
            let manifest = if package.dir.is_empty() { "package.json".to_string() } else { format!("{}/package.json", package.dir) };
            let message = format!("`{name}` is not in `{manifest}`: it resolves only while another package installs it");
            out.push(Finding::new(&UNDECLARED_PACKAGE_DEPENDENCY, &facts.path, import.span, &import.anchor, name, message));
        }
    }
}

/// The nearest package above `path` that names itself or lists dependencies: a manifest holding
/// only `"type": "module"` belongs to the package around it.
fn owning_package<'p>(packages: &'p [Package], path: &crate::model::RepoPath) -> Option<&'p Package> {
    const FIELDS: &[&str] = &["name", "dependencies", "devDependencies", "peerDependencies", "optionalDependencies"];
    packages.iter().filter(|p| path.is_under(&p.dir) && FIELDS.iter().any(|f| !p.manifest[*f].is_null())).max_by_key(|p| p.dir.len())
}

fn is_package_name(name: &str) -> bool {
    !name.contains(':') && !name.starts_with(['#', '~', '$', '@']) || name.starts_with('@') && !name.starts_with("@/") && name.contains('/')
}

/// `@types/node` for `node`, `@types/scope__name` for `@scope/name`.
fn types_package(name: &str) -> String {
    match name.strip_prefix('@') {
        Some(scoped) => format!("@types/{}", scoped.replacen('/', "__", 1)),
        None => format!("@types/{name}"),
    }
}

// ---- mutable-esm-export ----

/// An exported `let` that a function of its module reassigns, read as a value by another module's
/// top-level declaration while that module loads: the declaration keeps the value of that moment.
fn mutable_esm_export(program: &Program, out: &mut Vec<Finding>) {
    let mut copies: BTreeMap<usize, Vec<Witness>> = BTreeMap::new();
    for (decl, uses) in program.symbols.uses.iter().enumerate() {
        let (file, _) = program.symbols.decls[decl];
        let copier = program.decl(decl);
        if copier.names.is_empty() || !matches!(copier.kind, DeclKind::Const | DeclKind::Let) {
            continue;
        }
        for target in uses.iter().filter(|u| u.at_load && u.value && u.import.is_some()).filter_map(|u| u.target) {
            let (target_file, _) = program.symbols.decls[target];
            let exported = program.decl(target);
            if target_file == file || exported.kind != DeclKind::Let || exported.exports.is_empty() {
                continue;
            }
            if reassigned_later(program, target_file, &exported.names).is_some() {
                let note = format!("`{}` copies it while this module loads", copier.names.join("`, `"));
                copies.entry(target).or_default().push(Witness { path: program.files[file].path.clone(), span: copier.span, note });
            }
        }
    }
    for (target, witness) in copies {
        let (file, _) = program.symbols.decls[target];
        let facts = &program.files[file];
        let decl = program.decl(target);
        let name = reassigned_later(program, file, &decl.names).expect("kept only when reassigned");
        let export = &facts.exports[decl.exports[0]];
        let message = format!("`{name}` is reassigned after load, but {} copied it at load and keeps the old value", witness[0].path);
        let mut finding = Finding::new(&MUTABLE_ESM_EXPORT, &facts.path, export.span, &export.anchor, name, message);
        finding.measure = witness.len() as u32;
        finding.witness = witness;
        out.push(finding);
    }
}

/// The first of `names` that a function of `file` assigns as a whole.
fn reassigned_later<'n>(program: &Program, file: FileId, names: &'n [String]) -> Option<&'n str> {
    let writes = program.files[file].functions.iter().flat_map(|f| &f.writes).filter(|w| w.target == Owner::Module);
    let written: BTreeSet<&str> = writes.map(|w| w.text.as_str()).collect();
    names.iter().find(|n| written.contains(n.as_str())).map(String::as_str)
}
