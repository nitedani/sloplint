use super::{Category, Priority, Rule, Run};
use crate::finding::{Finding, Level, Witness};
use crate::model::{FileKind, Function, Program, RepoPath};
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "complexity-regression",
    summary: "A function whose cognitive complexity rose by 5 or more, to 10 or more",
    help: "move the new branches into functions of their own",
    default: [Level::Warn; 2],
    priority: Priority::P2,
    category: Category::Readability,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Delta(run),
    rewitness: None,
};

const MIN_SCORE: u32 = 10;
const MIN_RISE: u32 = 5;

/// Functions by file and anchor, where the anchor names one function only.
fn by_anchor<'p>(program: &'p Program, kinds: &[FileKind]) -> BTreeMap<(&'p RepoPath, &'p str), Option<&'p Function>> {
    let mut out = BTreeMap::new();
    for facts in program.files.iter().filter(|f| kinds.contains(&f.kind)) {
        for function in &facts.functions {
            out.entry((&facts.path, function.anchor.as_str())).and_modify(|f| *f = None).or_insert(Some(function));
        }
    }
    out
}

fn run(head: &Program, base: &Program, out: &mut Vec<Finding>) {
    let kinds = [FileKind::Source];
    let base_functions = by_anchor(base, &kinds);
    for ((path, anchor), function) in by_anchor(head, &kinds) {
        let Some(function) = function else { continue };
        let Some(Some(before)) = base_functions.get(&(path, anchor)) else { continue };
        if function.cognitive < MIN_SCORE || function.cognitive < before.cognitive + MIN_RISE {
            continue;
        }
        let message = format!("cognitive complexity rose from {} to {}", before.cognitive, function.cognitive);
        let mut finding = Finding::new(&RULE, path, function.span, anchor, "", message);
        finding.content = function.content;
        finding.measure = function.cognitive;
        let note = format!("scored {} at base", before.cognitive);
        finding.witness.push(Witness { path: path.clone(), span: before.span, note });
        out.push(finding);
    }
}
