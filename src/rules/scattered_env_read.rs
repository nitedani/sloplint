//! One environment variable read in many files: its name, its parsing and its default are
//! repeated everywhere, and a rename misses some of them.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};

pub static RULE: Rule = Rule {
    id: "scattered-env-read",
    summary: "The same `process.env.KEY` or `import.meta.env.KEY` read in three or more source files of one package",
    help: "read it once in a config module and import the value",
    profile: None,
    priority: Priority::P3,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};
use crate::model::{FileKind, Program};
use std::collections::BTreeMap;

const MIN_FILES: usize = 3;
/// Variables a bundler or runtime defines for every project: reading them anywhere is the convention.
const STANDARD: &[&str] = &["NODE_ENV", "MODE", "DEV", "PROD", "SSR", "BASE_URL"];
/// Directories of separate example apps, each reading its own environment.
const EXAMPLES: &[&str] = &["examples", "example", "demo", "demos"];

fn run(program: &Program, out: &mut Vec<Finding>) {
    let mut readers: BTreeMap<(&str, &str), Vec<(usize, usize)>> = BTreeMap::new();
    for (file, facts) in program.files.iter().enumerate().filter(|(_, f)| f.kind == FileKind::Source) {
        if facts.path.as_str().split('/').rev().skip(1).any(|d| EXAMPLES.contains(&d)) {
            continue;
        }
        let package = program.workspace.package_of(&facts.path).map_or("", |p| p.dir.as_str());
        for (index, read) in facts.env_reads.iter().enumerate() {
            let files = readers.entry((package, read.name.as_str())).or_default();
            if !STANDARD.contains(&read.name.as_str()) && files.last().is_none_or(|(f, _)| *f != file) {
                files.push((file, index));
            }
        }
    }
    for ((_, key), files) in readers {
        if files.len() < MIN_FILES {
            continue;
        }
        let read = |(file, index): (usize, usize)| (&program.files[file].path, program.files[file].env_reads[index].span);
        let (path, span) = read(files[0]);
        let message = format!("`{key}` is read in {} files", files.len());
        let mut finding = Finding::new(&RULE, path, span, crate::finding::MODULE_ANCHOR, key, message);
        finding.measure = files.len() as u32;
        for reader in &files[1..] {
            let (path, span) = read(*reader);
            finding.witness.push(Witness { path: path.clone(), span, note: format!("reads `{key}`") });
        }
        out.push(finding);
    }
}
