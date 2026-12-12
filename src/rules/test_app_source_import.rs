use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::{Program, Resolution};

pub static RULE: Rule = Rule {
    id: "test-app-source-import",
    summary: "An example, e2e or test app that imports another package's source by a relative path",
    help: "import the package by its name, so the app runs against what users install",
    profile: None,
    priority: Priority::P2,
    category: Category::Tests,
    lane: Lane::Local,
    shadows: &["layer-inversion"],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

/// Directories that hold apps exercising a package from the outside.
fn is_app_dir(dir: &str) -> bool {
    matches!(dir, "examples" | "example" | "tests" | "test") || dir.starts_with("e2e")
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    for (facts, resolutions) in program.files.iter().zip(&program.resolutions) {
        if !facts.path.as_str().split('/').rev().skip(1).any(is_app_dir) {
            continue;
        }
        let own = program.workspace.package_of(&facts.path).map(|p| p.dir.as_str());
        for (import, resolution) in facts.imports.iter().zip(resolutions) {
            let Resolution::File(target) = resolution else { continue };
            if !import.specifier.starts_with('.') {
                continue;
            }
            let Some(package) = program.workspace.package_of(target) else { continue };
            let Some(name) = &package.name else { continue };
            let source = if package.dir.is_empty() { "src/".to_string() } else { format!("{}/src/", package.dir) };
            if Some(package.dir.as_str()) == own || !target.as_str().starts_with(&source) {
                continue;
            }
            let message = format!("`{}` reaches into the source of `{name}`; import `{name}` instead", import.specifier);
            out.push(Finding::new(&RULE, &facts.path, import.span, &import.anchor, &import.specifier, message));
        }
    }
}
