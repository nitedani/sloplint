use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::{FileKind, Import, ImportKind, Program, RepoPath, Resolution, Uses};
use serde_json::Value;

pub static RULE: Rule = Rule {
    id: "layer-inversion",
    summary: "An import that reaches past another package's `exports` into its files, or up a `[[layer]]` the config forbids",
    help: "import what the package exports, or move the code so a lower layer does not depend on a higher one",
    profile: None,
    priority: Priority::P1,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(program: &Program, out: &mut Vec<Finding>) {
    for (file, facts) in program.files.iter().enumerate().filter(|(_, f)| f.kind == FileKind::Source) {
        for (import, resolution) in facts.imports.iter().zip(&program.resolutions[file]) {
            let Resolution::File(target) = resolution else { continue };
            if !at_runtime(import) {
                continue;
            }
            let Some(message) = inverted_layer(program, &facts.path, target).or_else(|| bypass(program, &facts.path, import, target))
            else {
                continue;
            };
            out.push(Finding::new(&RULE, &facts.path, import.span, &import.anchor, &import.specifier, message));
        }
    }
}

/// An import that runs the target: not `import type`, a mock, or one only read in types.
fn at_runtime(import: &Import) -> bool {
    !import.type_only
        && import.kind != ImportKind::Mock
        && match &import.uses {
            Uses::Nothing => true,
            Uses::Names(names) => names.iter().any(|n| n.value),
            Uses::All { type_only } => !type_only,
        }
}

fn inverted_layer(program: &Program, from: &RepoPath, to: &RepoPath) -> Option<String> {
    let layer = |path: &RepoPath| program.layers.iter().position(|l| l.contains(path));
    let (own, target) = (layer(from)?, layer(to)?);
    (target < own).then(|| format!("layer `{}` imports `{}`, a layer above it", program.layers[own].name, program.layers[target].name))
}

/// An import of another package's source file that its `exports` map does not list.
fn bypass(program: &Program, from: &RepoPath, import: &Import, to: &RepoPath) -> Option<String> {
    let workspace = &program.workspace;
    let (own, package) = (workspace.package_of(from), workspace.package_of(to)?);
    let source = program.file(to).is_some_and(|f| program.files[f].kind == FileKind::Source);
    if own.is_some_and(|p| p.dir == package.dir) || package.dir.is_empty() || !source {
        return None;
    }
    let name = package.name.as_deref()?;
    let exports = package.manifest.get("exports")?;
    let subpath = if import.specifier.starts_with('.') {
        None
    } else {
        Some(format!(".{}", import.specifier.strip_prefix(name)?.strip_prefix('/').map(|s| format!("/{s}"))?))
    };
    if subpath.as_deref().is_some_and(|s| exported(exports, s)) {
        return None;
    }
    Some(format!("this reaches into `{name}` past its `exports`, to `{to}`"))
}

/// Whether an `exports` map lists `subpath` (`./a`), exactly or through a `*` pattern.
fn exported(exports: &Value, subpath: &str) -> bool {
    let Value::Object(map) = exports else { return false };
    map.keys().any(|key| match key.split_once('*') {
        Some((prefix, suffix)) => subpath.starts_with(prefix) && subpath.ends_with(suffix),
        None => key == subpath,
    })
}
