//! One file's lookups that the passes share, built once per file: the function a node is in, the
//! binding a name reads, the names the file exports a binding under, and its comments as prose.

use super::local::Cx;
use oxc_ast::AstKind;
use oxc_ast::ast::{Comment, Declaration, ExportDefaultDeclarationKind, Expression, IdentifierReference, ModuleExportName, Statement};
use oxc_semantic::{NodeId, Scoping, Semantic, SymbolId};
use std::cell::OnceCell;
use std::collections::BTreeMap;
use std::sync::LazyLock;

/// The view `Cx::index` gives of the tables its file builds once.
#[derive(Clone, Copy)]
pub struct Index<'c> {
    scoping: &'c Scoping,
    comments: &'c [Comment],
    text: &'c str,
    tables: &'c Tables,
}

/// What a file's `Index` answers from, kept by its `Cx`.
pub struct Tables {
    owners: Owners,
    exported: BTreeMap<SymbolId, Vec<String>>,
    prose: OnceCell<Vec<Option<String>>>,
}

impl Tables {
    pub fn new(cx: &Cx) -> Self {
        Tables { owners: Owners::new(cx), exported: exported(cx.semantic), prose: OnceCell::new() }
    }
}

impl<'c> Index<'c> {
    pub fn new(semantic: &'c Semantic, tables: &'c Tables) -> Self {
        Index { scoping: semantic.scoping(), comments: semantic.comments(), text: semantic.source_text(), tables }
    }

    /// The innermost function with a body around `node`, not counting `node` itself, by index into
    /// the file's `functions`; `None` at module level.
    pub fn owner(self, node: NodeId) -> Option<usize> {
        self.tables.owners.of(node)
    }

    /// Each function-like node with a body, in the order of the file's `functions`.
    pub fn functions(self) -> &'c [NodeId] {
        &self.tables.owners.nodes
    }

    /// The binding a name reads; `None` for a global.
    pub fn symbol(self, id: &IdentifierReference) -> Option<SymbolId> {
        id.reference_id.get().and_then(|r| self.scoping.get_reference(r).symbol_id())
    }

    pub fn is_global(self, id: &IdentifierReference) -> bool {
        self.symbol(id).is_none()
    }

    /// The names the file exports `symbol` under, `default` included; empty when it does not.
    pub fn exported(self, symbol: SymbolId) -> &'c [String] {
        self.tables.exported.get(&symbol).map_or(&[], Vec::as_slice)
    }

    /// Each comment with its text with slopzero rule ids blanked out: naming `compat-shim` in a
    /// directive is not a compatibility shim.
    pub fn prose(self) -> impl Iterator<Item = (&'c Comment, &'c str)> {
        let body = |c: &Comment| c.content_span().source_text(self.text);
        let prose = self.tables.prose.get_or_init(|| self.comments.iter().map(|c| blank_rule_ids(body(c))).collect());
        self.comments.iter().zip(prose).map(move |(c, text)| (c, text.as_deref().unwrap_or_else(|| body(c))))
    }
}

/// Most IDs have a hyphen. Index them by the byte after it and check single words separately.
#[derive(Default)]
struct RuleIds {
    words: Vec<&'static str>,
    hyphenated: BTreeMap<u8, Vec<(&'static str, usize)>>,
}

fn blank_rule_ids(text: &str) -> Option<String> {
    static IDS: LazyLock<RuleIds> = LazyLock::new(|| {
        let mut ids = RuleIds::default();
        for rule in crate::rules::RULES {
            let id = rule.id;
            if let Some(i) = id.find('-') {
                ids.hyphenated.entry(id.as_bytes()[i + 1]).or_default().push((id, i));
            } else {
                ids.words.push(id);
            }
        }
        ids
    });
    // Removals can expose another ID. Visit matches in registry order, once per ID.
    let mut result = None;
    let mut previous = None;
    loop {
        let body = result.as_deref().unwrap_or(text);
        let pending = |id| previous.is_none_or(|last| id > last);
        let words = IDS.words.iter().copied().filter(|&id| pending(id) && body.contains(id));
        let hyphenated = body.match_indices('-').filter_map(|(i, _)| {
            let group = IDS.hyphenated.get(body.as_bytes().get(i + 1)?)?;
            group.iter().find_map(|&(id, offset)| {
                (pending(id) && body[..i].ends_with(&id[..offset]) && body[i..].starts_with(&id[offset..])).then_some(id)
            })
        });
        let Some(id) = words.chain(hyphenated).min() else { return result };
        result = Some(body.replace(id, ""));
        previous = Some(id);
    }
}

/// The function-like nodes with a body, in source order, and the innermost one around each node.
pub struct Owners {
    function_of: Vec<Option<usize>>,
    /// Each function's node, in the order of the file's `functions`.
    pub nodes: Vec<NodeId>,
}

impl Owners {
    pub fn new(cx: &Cx) -> Owners {
        let nodes = cx.semantic.nodes();
        let mut function_of: Vec<Option<usize>> = vec![None; nodes.len()];
        let mut own: Vec<Option<usize>> = vec![None; nodes.len()];
        let mut functions = Vec::new();
        // Nodes are in source order and every parent comes before its children.
        for node in nodes.iter() {
            let id = node.id();
            if id.index() == 0 {
                continue;
            }
            let parent = nodes.parent_id(id).index();
            function_of[id.index()] = own[parent].or(function_of[parent]);
            if has_body(&node.kind()) {
                own[id.index()] = Some(functions.len());
                functions.push(id);
            }
        }
        Owners { function_of, nodes: functions }
    }

    /// The innermost function around `node`, not counting `node` itself.
    pub fn of(&self, node: NodeId) -> Option<usize> {
        self.function_of[node.index()]
    }
}

fn has_body(kind: &AstKind) -> bool {
    match kind {
        AstKind::Function(f) => f.body.is_some(),
        AstKind::ArrowFunctionExpression(_) => true,
        _ => false,
    }
}

/// Symbols the file exports, with the names they go by outside.
fn exported(semantic: &Semantic) -> BTreeMap<SymbolId, Vec<String>> {
    let scoping = semantic.scoping();
    let mut out: BTreeMap<SymbolId, Vec<String>> = BTreeMap::new();
    let mut add = |symbol: Option<SymbolId>, name: &str| {
        if let Some(symbol) = symbol {
            out.entry(symbol).or_default().push(name.to_string());
        }
    };
    let symbol = |id: &IdentifierReference| id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id());
    for statement in &semantic.nodes().program().body {
        match statement {
            Statement::ExportDeclaration(d) => match &d.declaration {
                Declaration::VariableDeclaration(v) => {
                    for id in v.declarations.iter().flat_map(|d| d.id.get_binding_identifiers()) {
                        add(id.symbol_id.get(), &id.name);
                    }
                }
                Declaration::FunctionDeclaration(f) => f.id.iter().for_each(|id| add(id.symbol_id.get(), &id.name)),
                Declaration::ClassDeclaration(c) => c.id.iter().for_each(|id| add(id.symbol_id.get(), &id.name)),
                Declaration::TSInterfaceDeclaration(i) => add(i.id.symbol_id.get(), &i.id.name),
                Declaration::TSTypeAliasDeclaration(t) => add(t.id.symbol_id.get(), &t.id.name),
                Declaration::TSEnumDeclaration(e) => add(e.id.symbol_id.get(), &e.id.name),
                Declaration::TSNamespaceDeclaration(n) => add(n.id.symbol_id.get(), &n.id.name),
                _ => {}
            },
            Statement::ExportDefaultDeclaration(d) => match &d.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => f.id.iter().for_each(|id| add(id.symbol_id.get(), "default")),
                ExportDefaultDeclarationKind::ClassDeclaration(c) => c.id.iter().for_each(|id| add(id.symbol_id.get(), "default")),
                kind => {
                    if let Some(Expression::Identifier(id)) = kind.as_expression().map(|e| e.get_inner_expression()) {
                        add(symbol(id), "default");
                    }
                }
            },
            Statement::ExportNamedDeclaration(d) => {
                for s in &d.specifiers {
                    if let ModuleExportName::IdentifierReference(local) = &s.local {
                        add(symbol(local), &s.exported.name());
                    }
                }
            }
            _ => {}
        }
    }
    out
}

#[cfg(test)]
mod tests {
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
        export enum Mode { Fast }\n\
        export namespace Tools { export const x = 1 }\n\
        // the `unused-export` rule\n\
        console.info(globalThis, Mode, Tools)\n";

    #[test]
    fn prose_blanks_ids_in_registry_order_and_keeps_the_reason() {
        for marker in ["slopzero-ignore", "zeroslop-ignore", "sloplint-ignore", "eslint-disable"] {
            let text = format!("{marker} compat-shim, unused-export: keep compat-shim for v1");
            assert_eq!(super::blank_rule_ids(&text), Some(format!("{marker} , : keep  for v1")));
        }
        assert_eq!(super::blank_rule_ids("π: near-duplicate-type and tangle.").as_deref(), Some("π: -type and ."));
    }

    #[test]
    fn ordinary_prose_needs_no_replacement_buffer() {
        assert_eq!(super::blank_rule_ids("Offsets are in bytes, even for UTF-16 input."), None);
        assert_eq!(super::blank_rule_ids("A non-empty string ending in -"), None);
    }

    #[test]
    fn index_answers_owner_symbol_export_global_and_prose() {
        let path = RepoPath::new("src/load.ts");
        let snapshot = Snapshot::from_texts(&[]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let file_policy = FilePolicy { kind: FileKind::Source, jsx: JsxRuntime::Unknown, released: false, bin: false, policy: &policy };
        let allocator = Allocator::default();
        let parsed = parse(&allocator, &path, SOURCE);
        let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
        let lines = LineIndex::new(SOURCE);
        let cx = Cx::new(&semantic, &path, &lines, FileKind::Source, &file_policy);
        let index = cx.index();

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
        assert_eq!(index.functions().len(), 2);

        let load = index.symbol(reference("load").1).unwrap();
        assert_eq!(index.exported(load), ["load", "default"]);
        assert_eq!(index.exported(index.symbol(reference("Mode").1).unwrap()), ["Mode"]);
        assert_eq!(index.exported(index.symbol(reference("Tools").1).unwrap()), ["Tools"]);
        assert!(index.exported(index.symbol(limit_ref).unwrap()).is_empty());
        assert!(index.symbol(text_ref).is_some());
        assert!(index.is_global(global) && !index.is_global(limit_ref));

        let prose: Vec<&str> = index.prose().map(|(_, text)| text).collect();
        assert_eq!(prose, [" the `` rule"]);
        assert!(std::ptr::eq(index.functions(), cx.index().functions()), "built once per file");
    }
}
