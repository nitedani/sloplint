//! An exported parameter or property that callers could leave out at base and must pass now.

use super::{Category, Lane, Priority, Rule, Run};
use crate::correspondence::{self, Correspondence};
use crate::finding::{Finding, Witness};

pub static RULE: Rule = Rule {
    id: "optionality-regression",
    summary: "An exported function parameter, or a property of an exported type, that was optional at base and is required now: every caller that left it out breaks",
    help: "keep it optional with a default, or update every caller in the same change",
    profile: None,
    priority: Priority::P2,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Delta(run),
    rewitness: None,
};
use crate::model::{DeclId, Program, TypeDecl};

fn run(places: &Correspondence, out: &mut Vec<Finding>) {
    let (head, base) = (places.after(), places.before());
    for super::Continued { path, function, base_path, before, .. } in super::same_functions(places) {
        if function.exported_as.is_empty() || before.exported_as.is_empty() {
            continue;
        }
        for (old, param) in correspondence::params(before, function) {
            if old.optional && !param.optional {
                let name = param.name.as_deref().unwrap_or("a parameter");
                let message = format!("`{name}` of `{}` was optional and is required now", function.label());
                let mut finding = Finding::new(&RULE, path, function.span, &function.anchor, name, message);
                finding.witness.push(Witness { path: base_path.clone(), span: before.span, note: "optional at base".to_string() });
                out.push(finding);
            }
        }
    }
    for (a, b) in places.decls() {
        let (Some(old), Some(declared)) = (exported_type(base, a), exported_type(head, b)) else { continue };
        let (old_path, path) = (&base.files[base.symbols.decls[a].0].path, &head.files[head.symbols.decls[b].0].path);
        for field in &declared.fields {
            if !field.optional && old.fields.iter().any(|f| f.name == field.name && f.optional) {
                let message = format!("`{}.{}` was optional and is required now", declared.name, field.name);
                let mut finding = Finding::new(&RULE, path, declared.span, &declared.anchor, &field.name, message);
                finding.witness.push(Witness { path: old_path.clone(), span: old.span, note: "optional at base".to_string() });
                out.push(finding);
            }
        }
    }
}

/// The exported type `decl` declares.
fn exported_type(program: &Program, decl: DeclId) -> Option<&TypeDecl> {
    let (file, _) = program.symbols.decls[decl];
    program.decl(decl).type_decl.map(|t| &program.files[file].types[t]).filter(|t| !t.exported_as.is_empty())
}
