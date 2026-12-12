use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;

pub static RULE: Rule = Rule {
    id: "imported-state-mutation",
    summary: "A module changing state it imports from another module of the repository: `config.debug = true`, `items.push(x)`, `cache.clear()`",
    help: "export a function from the owning module that makes the change, so the state has one writer",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};
use crate::model::FileKind;
use oxc_ast::ast::{ImportDeclarationSpecifier, ImportOrExportKind, Statement};
use oxc_span::GetSpan;
use oxc_syntax::operator::UnaryOperator;

const MUTATING: &[&str] = &["push", "pop", "shift", "unshift", "splice", "sort", "reverse", "set", "delete", "clear"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.kind != FileKind::Source {
        return;
    }
    let scoping = cx.semantic.scoping();
    for statement in &cx.semantic.nodes().program().body {
        let Statement::ImportDeclaration(d) = statement else { continue };
        let source = d.source.value.as_str().unwrap_or_default();
        let local = source.starts_with('.') || source.starts_with("~/") || source.starts_with("@/") || source.starts_with('#');
        if d.import_kind == ImportOrExportKind::Type || !local {
            continue;
        }
        for specifier in d.specifiers.iter().flatten() {
            let (binding, type_only) = match specifier {
                ImportDeclarationSpecifier::ImportSpecifier(s) => (&s.local, s.import_kind == ImportOrExportKind::Type),
                ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => (&s.local, false),
                ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => (&s.local, false),
            };
            let Some(symbol) = binding.symbol_id.get().filter(|_| !type_only) else { continue };
            for reference in scoping.get_resolved_references(symbol) {
                let at = cx.semantic.nodes().kind(reference.node_id()).span();
                let (member, kind) = cx.parent(reference.node_id());
                let name = match kind {
                    AstKind::StaticMemberExpression(m) => m.property.name.as_str(),
                    // `frame[HEADER] = …` changes `frame`, not the imported key.
                    AstKind::ComputedMemberExpression(m) if m.object.span() == at => "",
                    _ => continue,
                };
                let target = cx.semantic.nodes().kind(member).span();
                let changes = match cx.parent(member).1 {
                    AstKind::CallExpression(c) => c.callee.span() == target && MUTATING.contains(&name),
                    AstKind::AssignmentExpression(e) => e.left.span() == target,
                    AstKind::UpdateExpression(_) => true,
                    AstKind::UnaryExpression(u) => u.operator == UnaryOperator::Delete,
                    _ => false,
                };
                if changes {
                    let message = format!("this changes `{}`, which `{source}` owns", binding.name);
                    out.push(cx.finding(&RULE, member, message));
                }
            }
        }
    }
}
