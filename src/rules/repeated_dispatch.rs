//! One string-literal union branched on member by member in many functions: a new member is an
//! edit in each of them, and the one that is missed falls through to a default.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Span, Witness};
use crate::model::{FileKind, Function, Program, UnionDecl};
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "repeated-dispatch",
    summary: "A string-literal union tested member by member in four or more functions across three or more files",
    help: "handle the union in one place, such as a table or a handler per member, so a new member is added once",
    profile: None,
    priority: Priority::P3,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: Some(4),
    run: Run::Program(run),
    rewitness: None,
};

const MIN_FILES: usize = 3;

/// A function that tests one expression against some members of a union: how many, and where first.
struct Dispatcher {
    members: usize,
    span: Span,
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    let sources = || program.files.iter().enumerate().filter(|(_, f)| f.kind == FileKind::Source);
    // One union per member set: a copy declared in another file is `duplicate-union`'s finding.
    let mut by_members: BTreeMap<BTreeSet<&str>, (usize, &UnionDecl)> = BTreeMap::new();
    for (file, facts) in sources() {
        for union in &facts.unions {
            by_members.entry(union.members.iter().map(String::as_str).collect()).or_insert((file, union));
        }
    }
    let unions: Vec<(BTreeSet<&str>, (usize, &UnionDecl))> = by_members.into_iter().collect();
    let mut by_literal: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (index, (members, _)) in unions.iter().enumerate() {
        for member in members {
            by_literal.entry(member).or_default().push(index);
        }
    }
    let mut dispatchers: Vec<BTreeMap<(usize, usize), Dispatcher>> = (0..unions.len()).map(|_| BTreeMap::new()).collect();
    for (file, facts) in sources() {
        // Per tested expression, the literals the file compares it with, and those each function does.
        let mut in_file: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
        let mut tests: BTreeMap<(usize, &str), (BTreeSet<&str>, Span)> = BTreeMap::new();
        for test in &facts.literal_tests {
            in_file.entry(&test.tested).or_default().insert(&test.literal);
            let Some(function) = test.function else { continue };
            let key = (outermost(&facts.functions, function), test.tested.as_str());
            tests.entry(key).or_insert_with(|| (BTreeSet::new(), test.span)).0.insert(&test.literal);
        }
        for ((function, tested), (literals, span)) in tests {
            // Two members at least: a single-state read is no dispatch.
            let count = literals.len();
            if count < 2 {
                continue;
            }
            let compared = &in_file[tested];
            let mut hits: BTreeMap<usize, usize> = BTreeMap::new();
            for index in compared.iter().filter_map(|l| by_literal.get(l)).flatten() {
                *hits.entry(*index).or_default() += 1;
            }
            for (index, hits) in hits {
                // A value of the union's type is compared only with its members, as TypeScript requires, and a
                // dispatcher tests at least half of them.
                if hits < compared.len() || count * 2 < unions[index].0.len() {
                    continue;
                }
                let dispatcher = dispatchers[index].entry((file, function)).or_insert(Dispatcher { members: count, span });
                if count > dispatcher.members {
                    *dispatcher = Dispatcher { members: count, span };
                }
            }
        }
    }
    for ((members, (file, union)), found) in unions.iter().zip(&dispatchers) {
        let files = found.keys().map(|(file, _)| file).collect::<BTreeSet<_>>().len();
        // A union inside a larger one that every one of its dispatchers also tests is reported as the larger one.
        let covered = || {
            unions.iter().zip(&dispatchers).any(|((other, _), theirs)| {
                other.len() > members.len() && other.is_superset(members) && found.keys().all(|k| theirs.contains_key(k))
            })
        };
        if files < MIN_FILES || covered() {
            continue;
        }
        let message = format!("`{}` is tested member by member in {} functions across {files} files", union.name, found.len());
        let mut finding = Finding::new(&RULE, &program.files[*file].path, union.span, &union.anchor, &union.name, message);
        finding.measure = found.len() as u32;
        finding.witness = found
            .iter()
            .map(|((file, function), dispatcher)| {
                let function = &program.files[*file].functions[*function];
                let name = function.name.as_deref().unwrap_or(&function.anchor);
                let note = format!("`{name}` tests {} of {} members", dispatcher.members, members.len());
                Witness { path: program.files[*file].path.clone(), span: dispatcher.span, note }
            })
            .collect();
        out.push(finding);
    }
}

/// The function a callback runs as part of: `items.filter(r => r.status === 'done')` tests in its caller.
fn outermost(functions: &[Function], mut function: usize) -> usize {
    while let (true, Some(parent)) = (functions[function].inline, functions[function].parent) {
        function = parent;
    }
    function
}
