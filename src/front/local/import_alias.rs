use super::Cx;
use crate::finding::{Finding, Level};
use crate::rules::{Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::ModuleExportName;
use oxc_semantic::NodeId;

pub static RULE: Rule = Rule {
    id: "import-alias",
    summary: "`import { a as b }` when nothing in the file would collide with `a`",
    help: "import it under its own name, so every file calls it the same",
    default: [Level::Error; 2],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let scoping = cx.semantic.scoping();
    for node in cx.nodes() {
        let AstKind::ImportSpecifier(s) = node.kind() else { continue };
        let ModuleExportName::IdentifierName(imported) = &s.imported else { continue };
        let (imported, local) = (imported.name.as_str(), s.local.name.as_str());
        if imported == local || imported == "default" || is_strict_assert(cx, node.id(), imported, local) {
            continue;
        }
        let collides = scoping.symbol_ids().any(|symbol| scoping.symbol_name(symbol) == imported);
        if !collides {
            out.push(cx.finding(&RULE, node.id(), format!("`{imported}` is renamed to `{local}` with nothing to collide with")));
        }
    }
}

/// `import { strict as assert } from 'node:assert'` is how Node documents strict assertions.
fn is_strict_assert(cx: &Cx, specifier: NodeId, imported: &str, local: &str) -> bool {
    let AstKind::ImportDeclaration(declaration) = cx.parent(specifier).1 else { return false };
    (imported, local) == ("strict", "assert") && matches!(declaration.source.value.as_str(), Some("node:assert" | "assert"))
}
