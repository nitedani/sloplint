use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::ModuleExportName;
use oxc_ast::{AstKind, AstType};
use oxc_semantic::NodeId;
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "import-alias",
    summary: "`import { a as b }` when nothing would collide with `a`: no binding of the file, no other import of `a`, no global",
    help: "import it under its own name, so every file calls it the same",
    profile: None,
    priority: Priority::P4,
    category: Category::Readability,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

/// Globals of JavaScript, the DOM and Node that an import under its own name would shadow.
const GLOBALS: &[&str] = &[
    "setTimeout",
    "setInterval",
    "clearTimeout",
    "clearInterval",
    "fetch",
    "Request",
    "Response",
    "Headers",
    "URL",
    "URLSearchParams",
    "Error",
    "Event",
    "CustomEvent",
    "PointerEvent",
    "MouseEvent",
    "KeyboardEvent",
    "FocusEvent",
    "DragEvent",
    "ClipboardEvent",
    "FormEvent",
    "ChangeEvent",
    "WheelEvent",
    "TouchEvent",
    "UIEvent",
    "Element",
    "HTMLElement",
    "Node",
    "Document",
    "Window",
    "Map",
    "Set",
    "WeakMap",
    "WeakSet",
    "Symbol",
    "Promise",
    "Object",
    "Array",
    "Number",
    "String",
    "Boolean",
    "Function",
    "Date",
    "RegExp",
    "Buffer",
    "console",
    "process",
    "globalThis",
    "TextEncoder",
    "TextDecoder",
    "AbortController",
    "AbortSignal",
    "ReadableStream",
    "WritableStream",
    "TransformStream",
    "WebSocket",
    "Blob",
    "File",
    "FormData",
    "crypto",
    "performance",
    "queueMicrotask",
    "structuredClone",
];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let scoping = cx.semantic.scoping();
    // Per imported name, the modules it is imported from.
    let mut sources: BTreeMap<&str, BTreeSet<Option<&str>>> = BTreeMap::new();
    for node in cx.of_kind(AstType::ImportSpecifier) {
        let AstKind::ImportSpecifier(s) = node.kind() else { continue };
        let AstKind::ImportDeclaration(declaration) = cx.parent(node.id()).1 else { continue };
        sources.entry(s.imported.name().as_str()).or_default().insert(declaration.source.value.as_str());
    }
    for node in cx.of_kind(AstType::ImportSpecifier) {
        let AstKind::ImportSpecifier(s) = node.kind() else { continue };
        let ModuleExportName::IdentifierName(imported) = &s.imported else { continue };
        let (imported, local) = (imported.name.as_str(), s.local.name.as_str());
        if imported == local || imported == "default" || is_strict_assert(cx, node.id(), imported, local) {
            continue;
        }
        let collides = scoping.symbol_ids().any(|symbol| scoping.symbol_name(symbol) == imported)
            || sources[imported].len() > 1
            || GLOBALS.contains(&imported);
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
