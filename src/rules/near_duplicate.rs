use super::{Category, Lane, Priority, Rule, Run, at_function, function_witness};
use crate::finding::Finding;
use crate::graph::UnionFind;
use crate::model::{FunctionId, Program};
use crate::program::clones::near_duplicates;
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "near-duplicate",
    summary: "Functions that are copies of one another with a few statements changed",
    help: "keep one function and pass in what differs",
    profile: None,
    priority: Priority::P2,
    category: Category::Duplication,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(program: &Program, out: &mut Vec<Finding>) {
    let mut in_class: BTreeSet<(FunctionId, FunctionId)> = BTreeSet::new();
    for class in &program.clones {
        for a in &class.members {
            in_class.extend(class.members.iter().map(|b| (a.function, b.function)));
        }
    }
    // Functions alike in pairs form clusters; each cluster is one finding, at its first function.
    let mut clusters = UnionFind::new(program.calls.functions.len());
    let mut similarity: BTreeMap<FunctionId, f64> = BTreeMap::new();
    for (a, b, s) in near_duplicates(&program.files, &program.calls.functions) {
        if in_class.contains(&(a, b)) {
            continue;
        }
        clusters.union(a, b);
        for f in [a, b] {
            let best = similarity.entry(f).or_insert(s);
            *best = best.max(s);
        }
    }
    for members in clusters.groups() {
        let (first, rest) = members.split_first().expect("a group holds two functions or more");
        let lowest = rest.iter().chain([first]).map(|f| similarity[f]).fold(1.0, f64::min);
        let message = format!("{} functions share at least {:.0}% of their statements with one another", rest.len() + 1, lowest * 100.0);
        let mut finding = at_function(&RULE, program, *first, message);
        let contents: Vec<u8> = std::iter::once(first).chain(rest).flat_map(|f| program.function(*f).content.to_le_bytes()).collect();
        finding.content = xxhash_rust::xxh3::xxh3_64(&contents);
        finding.measure = rest.len() as u32 + 1;
        finding.witness = rest.iter().map(|f| function_witness(program, *f, format!("`{}`", program.function(*f).label()))).collect();
        out.push(finding);
    }
}
