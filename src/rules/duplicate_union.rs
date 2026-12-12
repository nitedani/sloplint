use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{FileKind, Program, UnionDecl};
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "duplicate-union",
    summary: "A string-literal union of three or more members declared again in another file",
    help: "export one union and import it where the other is declared",
    profile: None,
    priority: Priority::P3,
    category: Category::Duplication,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(program: &Program, out: &mut Vec<Finding>) {
    let mut by_members: BTreeMap<Vec<&str>, Vec<(usize, &UnionDecl)>> = BTreeMap::new();
    for (file, facts) in program.files.iter().enumerate() {
        if matches!(facts.kind, FileKind::Test | FileKind::Story | FileKind::Generated) {
            continue;
        }
        for union in &facts.unions {
            let members: BTreeSet<&str> = union.members.iter().map(String::as_str).collect();
            by_members.entry(members.into_iter().collect()).or_default().push((file, union));
        }
    }
    for (members, declarations) in by_members {
        if declarations.iter().map(|(file, _)| file).collect::<BTreeSet<_>>().len() < 2 {
            continue;
        }
        let ((file, first), rest) = declarations.split_first().expect("a member set has a declaration");
        let others = match rest {
            [(other, union)] => format!("`{}` in {}", union.name, program.files[*other].path.as_str()),
            _ => format!("{} other unions", rest.len()),
        };
        let message = format!("`{}` has the same {} members as {others}", first.name, members.len());
        let mut finding = Finding::new(&RULE, &program.files[*file].path, first.span, &first.anchor, &members.join("|"), message);
        finding.measure = declarations.len() as u32;
        finding.witness = rest
            .iter()
            .map(|(file, union)| Witness {
                path: program.files[*file].path.clone(),
                span: union.span,
                note: format!("as `{}`", union.name),
            })
            .collect();
        out.push(finding);
    }
}
