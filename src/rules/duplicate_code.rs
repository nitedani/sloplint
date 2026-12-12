use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{CloneMember, Program, RepoPath};

pub static RULE: Rule = Rule {
    id: "duplicate-code",
    summary: "The same code in several places: two whole function bodies, or a run of statements three times",
    help: "keep one copy and call it from every place",
    profile: None,
    priority: Priority::P2,
    category: Category::Duplication,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: Some(rewitness),
};

fn path<'p>(program: &'p Program, member: &CloneMember) -> &'p RepoPath {
    program.function_path(member.function)
}

fn witness(program: &Program, member: &CloneMember) -> Witness {
    let note = format!("also in `{}`", program.function(member.function).label());
    Witness { path: path(program, member).clone(), span: member.span, note }
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    for class in &program.clones {
        let (first, rest) = class.members.split_first().expect("a class has members");
        let message = format!("this code appears {} times; first in `{}`", class.members.len(), program.function(first.function).label());
        let anchor = &program.function(first.function).anchor;
        let mut finding = Finding::new(&RULE, path(program, first), first.span, anchor, "", message);
        finding.content = class.content;
        finding.measure = class.members.len() as u32;
        finding.witness = rest.iter().map(|m| witness(program, m)).collect();
        out.push(finding);
    }
}

/// Points the finding at a copy the change added: one whose function at base, found by file and
/// name, did not hold the same elements.
fn rewitness(head: &Program, base: &Program, finding: &mut Finding) {
    let Some(class) = head.clones.iter().find(|c| c.content == finding.content && path(head, &c.members[0]) == &finding.path) else {
        return;
    };
    let existed = |member: &CloneMember| {
        let function = head.function(member.function);
        let copy: Vec<u64> = function.elements[member.start..member.start + class.length].iter().map(|e| e.hash).collect();
        let Some(file) = base.file(path(head, member)) else { return false };
        let same_name = base.files[file].functions.iter().filter(|f| f.anchor == function.anchor);
        same_name.into_iter().any(|f| f.elements.windows(copy.len()).any(|w| w.iter().map(|e| e.hash).eq(copy.iter().copied())))
    };
    let Some(added) = class.members.iter().find(|m| !existed(m)) else { return };
    finding.path = path(head, added).clone();
    finding.span = added.span;
    finding.anchor = head.function(added.function).anchor.clone();
    finding.witness = class.members.iter().filter(|m| !std::ptr::eq(*m, added)).map(|m| witness(head, m)).collect();
}
