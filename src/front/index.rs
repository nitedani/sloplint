//! One file's lookups that the passes share: the function a node is in, the binding a name reads,
//! and the names the file exports a binding under.
#![allow(dead_code, reason = "the extractors move onto it one family at a time")]

use super::local::Cx;
use oxc_ast::AstKind;
use oxc_ast::ast::IdentifierReference;
use oxc_semantic::{NodeId, Scoping, SymbolId};
use std::collections::BTreeMap;

pub struct Index<'s> {
    scoping: &'s Scoping,
    /// Per node, the innermost function with a body around it, by index into the file's functions.
    owner: Vec<Option<usize>>,
    exported: BTreeMap<SymbolId, Vec<String>>,
}

impl<'s> Index<'s> {
    pub fn new(cx: &Cx<'s, '_>) -> Self {
        let nodes = cx.semantic.nodes();
        let mut owner: Vec<Option<usize>> = vec![None; nodes.len()];
        let mut functions = 0;
        // Nodes are in source order and every parent comes before its children.
        let mut own: Vec<Option<usize>> = vec![None; nodes.len()];
        for node in cx.nodes() {
            let id = node.id();
            if id.index() == 0 {
                continue;
            }
            let parent = nodes.parent_id(id).index();
            owner[id.index()] = own[parent].or(owner[parent]);
            if has_body(&node.kind()) {
                own[id.index()] = Some(functions);
                functions += 1;
            }
        }
        Index { scoping: cx.semantic.scoping(), owner, exported: super::functions::exported_symbols(cx) }
    }

    /// The innermost function with a body around `node`, not counting `node` itself, by index into
    /// the file's `functions`; `None` at module level.
    pub fn owner(&self, node: NodeId) -> Option<usize> {
        self.owner[node.index()]
    }

    /// The binding a name reads; `None` for a global.
    pub fn symbol(&self, id: &IdentifierReference) -> Option<SymbolId> {
        id.reference_id.get().and_then(|r| self.scoping.get_reference(r).symbol_id())
    }

    pub fn is_global(&self, id: &IdentifierReference) -> bool {
        self.symbol(id).is_none()
    }

    /// The names the file exports `symbol` under, `default` included; empty when it does not.
    pub fn exported(&self, symbol: SymbolId) -> &[String] {
        self.exported.get(&symbol).map_or(&[], Vec::as_slice)
    }
}

fn has_body(kind: &AstKind) -> bool {
    match kind {
        AstKind::Function(f) => f.body.is_some(),
        AstKind::ArrowFunctionExpression(_) => true,
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::Index;
    use crate::config::{Filters, Policy};
    use crate::front::local::{Cx, LineIndex};
    use crate::front::{FilePolicy, parse};
    use crate::model::{FileKind, JsxRuntime, RepoPath};
    use crate::snapshot::Snapshot;
    use oxc_allocator::Allocator;
    use oxc_ast::AstKind;
    use oxc_semantic::SemanticBuilder;

    const SOURCE: &str = "import { read } from './read'\n\
        const limit = 3\n\
        export function load(path: string) {\n  const parse = (text: string) => text.trim()\n  return parse(read(path, limit))\n}\n\
        export default load\n\
        console.info(globalThis)\n";

    #[test]
    fn index_answers_owner_symbol_export_and_global() {
        let path = RepoPath::new("src/load.ts");
        let snapshot = Snapshot::from_texts(&[]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let file_policy = FilePolicy { kind: FileKind::Source, jsx: JsxRuntime::Unknown, released: false, policy: &policy };
        let allocator = Allocator::default();
        let parsed = parse(&allocator, &path, SOURCE);
        let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
        let lines = LineIndex::new(SOURCE);
        let cx = Cx::new(&semantic, &path, &lines, FileKind::Source, &file_policy);
        let index = Index::new(&cx);

        let reference = |name: &str| {
            let node = cx.nodes().find(|n| matches!(n.kind(), AstKind::IdentifierReference(r) if r.name == name)).unwrap();
            let AstKind::IdentifierReference(r) = node.kind() else { unreachable!() };
            (node.id(), r)
        };
        let (text, text_ref) = reference("text");
        let (limit, limit_ref) = reference("limit");
        let (_, global) = reference("globalThis");
        assert_eq!(index.owner(text), Some(1), "inside the arrow, the file's second function");
        assert_eq!(index.owner(limit), Some(0), "inside `load`, around the arrow");
        assert_eq!(index.owner(reference("load").0), None, "`export default load` is at module level");

        let load = index.symbol(reference("load").1).unwrap();
        assert_eq!(index.exported(load), ["load", "default"]);
        assert!(index.exported(index.symbol(limit_ref).unwrap()).is_empty());
        assert!(index.symbol(text_ref).is_some());
        assert!(index.is_global(global) && !index.is_global(limit_ref));
    }
}
