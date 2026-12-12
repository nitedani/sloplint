use super::Cx;
use crate::finding::{Finding, Level};
use crate::rules::{Category, Priority, Rule, Run};
use oxc_ast::ast::{ModuleDeclaration, Statement};

pub static RULE: Rule = Rule {
    id: "reexport-only-module",
    summary: "A module that only re-exports other modules, where `[policy] no_reexport_only` forbids one",
    help: "import from the modules that declare the names",
    default: [Level::Off; 2],
    priority: Priority::P3,
    category: Category::Policy,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let body = &cx.semantic.nodes().program().body;
    let reexport = |s: &Statement| {
        matches!(s.as_module_declaration(), Some(ModuleDeclaration::ExportAllDeclaration(_) | ModuleDeclaration::ExportFromDeclaration(_)))
    };
    if !body.is_empty() && body.iter().all(reexport) && cx.conventions().forbids_reexport_only(cx.path()) {
        let message = "this module only re-exports other modules".to_string();
        out.push(Finding::at_file(&RULE, cx.path(), message));
    }
}
