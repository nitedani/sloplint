//! Lowers every function body of one file to a `FlowBody` on the walk that already built the
//! file's scopes and `oxc_cfg`, so the flow engines read function bodies without the parser.

mod lower;

pub use lower::declared_tag;

use super::extract::ImportBindings;
use super::functions::Owners;
use super::local::Cx;
use crate::model::{FlowBody, Function, RegexLiteral};
use oxc_semantic::SymbolId;
use std::collections::HashMap;

/// A file's lowered bodies and the strings and regexes they index.
#[derive(Default)]
pub struct Lowered {
    pub initializer: Option<FlowBody>,
    pub flows: Vec<Option<FlowBody>>,
    pub atoms: Vec<String>,
    pub regexes: Vec<RegexLiteral>,
}

/// The interned strings of one file.
#[derive(Default)]
pub struct Atoms {
    strings: Vec<String>,
    index: HashMap<String, u32>,
}

impl Atoms {
    pub fn text(&self, atom: u32) -> &str {
        &self.strings[atom as usize]
    }

    pub fn intern(&mut self, text: &str) -> u32 {
        if let Some(atom) = self.index.get(text) {
            return *atom;
        }
        let atom = self.strings.len() as u32;
        self.strings.push(text.to_string());
        self.index.insert(text.to_string(), atom);
        atom
    }
}

pub fn lower(cx: &Cx, functions: &[Function], bindings: &ImportBindings) -> Lowered {
    let owners = Owners::new(cx);
    let vars = lower::variables(cx, &owners, functions.len());
    let by_span = functions.iter().enumerate().map(|(i, f)| ((f.span.start, f.span.end), i)).collect();
    let file = lower::File { owners: &owners, vars: &vars, bindings, functions, by_span };
    let mut atoms = Atoms::default();
    let mut regexes = Vec::new();
    let flows: Vec<Option<FlowBody>> = (0..functions.len())
        .map(|index| {
            let body = lower::function(cx, &file, index, &mut atoms, &mut regexes);
            #[cfg(debug_assertions)]
            check_coverage(cx, &owners, index, &body);
            Some(body)
        })
        .collect();
    let initializer = Some(lower::function(cx, &file, functions.len(), &mut atoms, &mut regexes));
    regexes.extend(module_regexes(cx));
    Lowered { initializer, flows, atoms: atoms.strings, regexes }
}

/// The regex literals module-level `const`s hold: a function reads them by name.
fn module_regexes<'c>(cx: &'c Cx) -> impl Iterator<Item = RegexLiteral> + 'c {
    use oxc_ast::AstKind;
    use oxc_ast::ast::{Expression, VariableDeclarationKind};
    let scoping = cx.semantic.scoping();
    cx.nodes().filter_map(move |node| {
        let AstKind::VariableDeclarator(d) = node.kind() else { return None };
        let Some(Expression::RegExpLiteral(r)) = d.init.as_ref().map(|e| e.get_inner_expression()) else { return None };
        let constant = matches!(cx.parent(node.id()).1, AstKind::VariableDeclaration(v) if v.kind == VariableDeclarationKind::Const);
        let id = d.id.get_binding_identifier().filter(|_| constant)?;
        let symbol = id.symbol_id.get().filter(|s| scoping.symbol_scope_id(*s) == scoping.root_scope_id())?;
        let (pattern, flags) = (r.regex.pattern.text.to_string(), r.regex.flags.to_string());
        Some(RegexLiteral { pattern, flags, module: Some(scoping.symbol_name(symbol).to_string()) })
    })
}

/// Per function: its variables, each with the local the lowering gives it.
pub type Variables = Vec<HashMap<SymbolId, u32>>;

/// The property a lowered body must have: every statement of the function that `oxc_cfg` places in a
/// reachable basic block produced an op or a terminator within its span. Debug builds check it on
/// every file, so the corpus and integration tests run it as a property test over every construct
/// they contain; a statement the lowering skipped fails the run.
#[cfg(debug_assertions)]
fn check_coverage(cx: &Cx, owners: &Owners, index: usize, body: &FlowBody) {
    use oxc_ast::AstKind;
    use oxc_ast::ast::VariableDeclarationKind;
    use oxc_span::GetSpan;
    if body.opaque {
        return;
    }
    let Some(cfg) = cx.semantic.cfg() else { return };
    let mut covered: Vec<(u32, u32)> = body.spans.iter().chain(body.blocks.iter().map(|b| &b.span)).map(|s| (s.start, s.end)).collect();
    covered.sort_unstable();
    let nodes = cx.semantic.nodes();
    for block in cfg.basic_blocks.iter().filter(|b| !b.is_unreachable()) {
        for instruction in block.instructions() {
            let Some(node) = instruction.node_id else { continue };
            if owners.of(node) != Some(index) || inside_class_body(cx, node, owners.nodes[index]) {
                continue;
            }
            let kind = nodes.kind(node);
            let silent = match kind {
                AstKind::VariableDeclaration(d) => {
                    d.declare || (d.kind == VariableDeclarationKind::Var && d.declarations.iter().all(|v| v.init.is_none()))
                }
                AstKind::EmptyStatement(_)
                | AstKind::DebuggerStatement(_)
                | AstKind::BlockStatement(_)
                | AstKind::LabeledStatement(_)
                | AstKind::TSTypeAliasDeclaration(_)
                | AstKind::TSInterfaceDeclaration(_)
                | AstKind::TSNamespaceDeclaration(_)
                | AstKind::TSExternalModuleDeclaration(_)
                | AstKind::TSGlobalDeclaration(_)
                | AstKind::TSImportEqualsDeclaration(_)
                | AstKind::ExportNamedDeclaration(_)
                | AstKind::ExportDefaultDeclaration(_)
                | AstKind::ExportAllDeclaration(_)
                | AstKind::ImportDeclaration(_) => true,
                AstKind::Function(f) => f.body.is_none() || f.declare,
                AstKind::TSEnumDeclaration(e) => e.declare,
                AstKind::Class(c) => c.declare,
                _ => false,
            };
            if silent {
                continue;
            }
            let span = kind.span();
            let first = covered.partition_point(|(start, _)| *start < span.start);
            let inside =
                covered[first..].iter().take_while(|(start, _)| *start < span.end.max(span.start + 1)).any(|(_, end)| *end <= span.end);
            let around = !inside && covered.iter().any(|(start, end)| *start <= span.start && span.end <= *end);
            assert!(
                inside || around,
                "{}: the lowering of function {index} skipped the statement at {}..{}: `{}`",
                cx.path(),
                span.start,
                span.end,
                &cx.text()[span.start as usize..span.end as usize],
            );
        }
    }
}

/// A node of a class body that no function contains: a field initializer runs at construction, not
/// where the class is written.
#[cfg(debug_assertions)]
fn inside_class_body(cx: &Cx, node: oxc_semantic::NodeId, function: oxc_semantic::NodeId) -> bool {
    use oxc_ast::AstKind;
    cx.ancestors(node)
        .take_while(|(id, _)| *id != function)
        .any(|(_, k)| matches!(k, AstKind::PropertyDefinition(_) | AstKind::AccessorProperty(_)))
}
