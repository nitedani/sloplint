//! Inherited names appear only at terminals, so a failed path cannot change a later decision.
use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, MODULE_ANCHOR, Witness};
use crate::model::{IssueWalk, Program};

pub static INHERITED_ERROR_NODE: Rule = Rule {
    id: "inherited-error-node",
    summary: "An inherited function is mistaken for a child error node and throws before the mapper runs",
    help: "check ownership at every depth and define missing children as own data properties",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

#[derive(Debug, Default)]
pub struct IssuePathProof {
    pub histories: usize,
    pub failures: usize,
    pub shortest: Option<Vec<&'static str>>,
}

pub fn prove(walk: &IssueWalk) -> IssuePathProof {
    let mut proof = IssuePathProof::default();
    // Only terminals can be inherited. A successful earlier issue cannot mask one.
    let mut bad = vec![false]; // The empty path appends at the root.
    for prefix in [None, Some("a"), Some("b")] {
        let null = if prefix.is_none() { walk.null_root } else { walk.null_child };
        for key in ["a", "b", "valueOf", "toString", "constructor"] {
            let inherited = !null && !walk.lookup.own() && !matches!(key, "a" | "b");
            if inherited && proof.shortest.is_none() {
                proof.shortest = Some(prefix.into_iter().chain([key]).collect());
            }
            bad.push(inherited);
        }
    }
    for &first in &bad {
        proof.histories += 1;
        proof.failures += usize::from(first);
        for &second in &bad {
            proof.histories += 1;
            proof.failures += usize::from(first || second);
            for &third in &bad {
                proof.histories += 1;
                proof.failures += usize::from(first || second || third);
            }
        }
    }
    proof
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    for file in &program.files {
        for walk in &file.issue_paths {
            let proof = prove(walk);
            let Some(path) = proof.shortest else { continue };
            let subject = format!("{}[{}]", walk.root, walk.path);
            let message = format!(
                "Path {path:?} selects inherited Object.prototype.{} instead of a child. Reading .{}.push throws before {} runs in {}/{} issue histories.",
                path.last().unwrap(),
                walk.errors,
                walk.mapper,
                proof.failures,
                proof.histories
            );
            let mut finding = Finding::new(&INHERITED_ERROR_NODE, &file.path, walk.lookup_span, MODULE_ANCHOR, &subject, message);
            finding.measure = proof.failures as u32;
            finding.witness.push(Witness {
                path: file.path.clone(),
                span: walk.push_span,
                note: format!("The inherited function has no {} array for {path:?}", walk.errors),
            });
            out.push(finding);
        }
    }
}
