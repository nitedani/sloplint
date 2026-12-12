use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Span, Witness};
use crate::model::{FileKind, Program};
use crate::workspace;
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "tangle",
    summary: "A directory and its subdirectory that import each other at runtime",
    help: "move what the subdirectory needs from its parent down into it, or into a sibling both import",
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

/// One runtime import that crosses between a directory and its child: importer, span, target.
type Crossing<'p> = (&'p str, Span, &'p str);

/// The imports between a directory and one of its children.
#[derive(Default)]
struct Crossings<'p> {
    /// From a file directly in the parent into the child's subtree.
    down: Vec<Crossing<'p>>,
    /// From the child's subtree to a file directly in the parent.
    up: Vec<Crossing<'p>>,
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    let mut pairs: BTreeMap<(&str, &str), Crossings> = BTreeMap::new();
    let counted = |file: usize| !matches!(program.files[file].kind, FileKind::Test | FileKind::Story | FileKind::Generated);
    for (from, edges) in program.runtime_edges.iter().enumerate() {
        for edge in edges.iter().filter(|e| !e.reexport && counted(from) && counted(e.to)) {
            let (importer, target) = (program.files[from].path.as_str(), program.files[edge.to].path.as_str());
            let crossing = (importer, edge.span, target);
            let (importer_dir, target_dir) = (workspace::parent(importer), workspace::parent(target));
            if let Some(child) = child_of(importer_dir, target_dir) {
                pairs.entry((importer_dir, child)).or_default().down.push(crossing);
            } else if let Some(child) = child_of(target_dir, importer_dir) {
                pairs.entry((target_dir, child)).or_default().up.push(crossing);
            }
        }
    }
    for ((parent, child), Crossings { mut down, mut up }) in pairs {
        if down.is_empty() || up.is_empty() {
            continue;
        }
        down.sort();
        up.sort();
        let first = down[0].min(up[0]);
        let shown_parent = if parent.is_empty() { "the repository root" } else { parent };
        let message = format!("`{shown_parent}` and its subdirectory `{child}` import each other");
        let subject = format!("{parent}\n{child}");
        let path = crate::model::RepoPath::new(first.0);
        let mut finding = Finding::new(&RULE, &path, first.1, crate::finding::MODULE_ANCHOR, &subject, message);
        finding.measure = (down.len() + up.len()) as u32;
        finding.witness = [down[0], up[0]]
            .into_iter()
            .map(|(importer, span, target)| Witness {
                path: crate::model::RepoPath::new(importer),
                span,
                note: format!("imports {target}"),
            })
            .collect();
        out.push(finding);
    }
}

/// The immediate child of `parent` that holds `dir`, when `dir` lies below `parent`.
fn child_of<'d>(parent: &str, dir: &'d str) -> Option<&'d str> {
    let rest = if parent.is_empty() { dir } else { dir.strip_prefix(parent)?.strip_prefix('/')? };
    let name = rest.split('/').next().filter(|n| !n.is_empty())?;
    Some(&dir[..dir.len() - rest.len() + name.len()])
}
