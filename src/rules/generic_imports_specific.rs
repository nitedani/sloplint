//! Generic code (`utils/`, `shared/`, `core/`) that imports a feature (`pages/`, `components/`):
//! the dependency points the wrong way, so the generic layer can no longer be reused alone.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;

pub static RULE: Rule = Rule {
    id: "generic-imports-specific",
    summary: "A module under `utils/`, `shared/`, `common/`, `core/` or `lib/` that imports one under `pages/`, `routes/`, `features/`, `views/` or `components/`",
    help: "move what the generic module needs out of the feature, or move the module into the feature",
    profile: None,
    priority: Priority::P2,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};
use crate::model::{EdgeKind, FileKind, Program, RepoPath};

const GENERIC: &[&str] = &["utils", "util", "shared", "common", "core", "lib", "helpers"];
const SPECIFIC: &[&str] = &["pages", "routes", "features", "views", "components", "screens"];

fn has_dir(path: &RepoPath, dirs: &[&str]) -> bool {
    path.as_str().split('/').rev().skip(1).any(|d| dirs.contains(&d))
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source || !has_dir(&facts.path, GENERIC) || has_dir(&facts.path, SPECIFIC) {
            continue;
        }
        for (index, target, kind) in program.imports.of(file) {
            let (import, target) = (&facts.imports[index], &program.files[target].path);
            if !matches!(kind, EdgeKind::Load | EdgeKind::Dynamic) || !has_dir(target, SPECIFIC) || has_dir(target, GENERIC) {
                continue;
            }
            let message = format!("generic code imports the feature module `{target}`");
            out.push(Finding::new(&RULE, &facts.path, import.span, &import.anchor, &import.specifier, message));
        }
    }
}
