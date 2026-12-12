use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{FileFacts, FileId, FileKind, ProdTestDoubleFact, Program, RepoPath, Resolution};
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "test-double-in-prod-type",
    summary: "An exported production type with a `'fake'`, `'mock'`, `'stub'`, `'dummy'` or `'test'` member that production code branches on",
    help: "inject the test double from the test instead of teaching production code about it",
    profile: None,
    priority: Priority::P2,
    category: Category::Integrity,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

/// Directories and package names of test tooling, where test doubles are the product.
const TOOLING: &[&str] = &["testing", "test-utils", "test-helpers", "testutils", "mocks", "fixtures", "fakes", "stubs"];

fn run(program: &Program, out: &mut Vec<Finding>) {
    let production = |facts: &FileFacts| facts.kind == FileKind::Source && !is_tooling(program, &facts.path);
    let reads: Vec<(FileId, &ProdTestDoubleFact)> = program
        .files
        .iter()
        .enumerate()
        .filter(|(_, f)| production(f))
        .flat_map(|(file, f)| f.seams.test_doubles.iter().filter(|d| d.declared_in.is_none()).map(move |d| (file, d)))
        .collect();
    for (file, facts) in program.files.iter().enumerate().filter(|(_, f)| production(f)) {
        let text = program.snapshot.text(&facts.path).map_or("", |t| t);
        let mut unions: BTreeMap<&str, Vec<&ProdTestDoubleFact>> = BTreeMap::new();
        for double in &facts.seams.test_doubles {
            let Some(declared_in) = &double.declared_in else { continue };
            if is_literal(text, double) {
                unions.entry(declared_in).or_default().push(double);
                continue;
            }
            let readers: Vec<&(FileId, &ProdTestDoubleFact)> =
                reads.iter().filter(|(f, r)| r.name == double.name && sees(program, *f, file)).collect();
            if readers.is_empty() {
                continue;
            }
            let message =
                format!("production code branches on `{}`, a test-double switch on the exported type `{declared_in}`", double.name);
            let mut finding =
                Finding::new(&RULE, &facts.path, double.span, &double.anchor, &format!("{declared_in}.{}", double.name), message);
            for (reader, read) in readers {
                let note = format!("branches on `.{}`", read.name);
                finding.witness.push(Witness { path: program.files[*reader].path.clone(), span: read.span, note });
            }
            out.push(finding);
        }
        for (declared_in, members) in unions {
            let names: Vec<String> = members.iter().map(|m| format!("`'{}'`", m.name)).collect();
            let message = format!("the exported type `{declared_in}` has a test-double member: {}", names.join(", "));
            out.push(Finding::new(&RULE, &facts.path, members[0].span, &members[0].anchor, declared_in, message));
        }
    }
}

/// A union member's span holds the quoted literal alone; a property's holds its signature.
fn is_literal(text: &str, double: &ProdTestDoubleFact) -> bool {
    let written = text.get(double.span.start as usize..double.span.end as usize).unwrap_or("");
    written.len() == double.name.len() + 2 && written.starts_with(['\'', '"', '`'])
}

/// The reading file is the declaring one, imports it, or shares its package.
fn sees(program: &Program, reader: FileId, declaring: FileId) -> bool {
    let path = &program.files[declaring].path;
    let package = |p: &RepoPath| program.workspace.package_of(p).map(|p| p.dir.as_str());
    reader == declaring
        || package(&program.files[reader].path) == package(path)
        || program.resolutions[reader].iter().any(|r| matches!(r, Resolution::File(p) if p == path))
}

fn is_tooling(program: &Program, path: &RepoPath) -> bool {
    let in_dir = path.as_str().split('/').rev().skip(1).any(|d| TOOLING.contains(&d));
    let name = program.workspace.package_of(path).and_then(|p| p.name.as_deref()).unwrap_or("");
    in_dir || ["test", "mock", "fake"].iter().any(|w| name.contains(w))
}
