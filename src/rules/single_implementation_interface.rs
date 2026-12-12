use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{FileKind, Program, TypeKind};

pub static RULE: Rule = Rule {
    id: "single-implementation-interface",
    summary: "An interface or abstract class that exactly one class implements and no entry point exports",
    help: "use the class itself until a second implementation exists",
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

fn run(program: &Program, out: &mut Vec<Finding>) {
    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source {
            continue;
        }
        for (index, decl) in facts.types.iter().enumerate() {
            let what = match decl.kind {
                TypeKind::Interface => "interface",
                TypeKind::Class { is_abstract: true } => "abstract class",
                TypeKind::Class { is_abstract: false } | TypeKind::Alias => continue,
            };
            if program.roots.contains(&file) && !decl.exported_as.is_empty() {
                continue;
            }
            let Some([(class_file, class)]) = program.implementers.get(&(file, index)).map(Vec::as_slice) else { continue };
            let implementer = &program.files[*class_file].types[*class];
            let message = format!("only `{}` implements the {what} `{}`", implementer.name, decl.name);
            let mut finding = Finding::new(&RULE, &facts.path, decl.span, &decl.anchor, &decl.name, message);
            let note = "the one implementation".to_string();
            finding.witness.push(Witness { path: program.files[*class_file].path.clone(), span: implementer.span, note });
            out.push(finding);
        }
    }
}
