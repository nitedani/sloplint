//! A finding's identity without positions: the declarations around it and a normalized hash of it.
//!
//! The hash reads zeroslop's own tag table, not the parser's type names, so a parser upgrade does
//! not re-key allowlists.

use crate::finding::MODULE_ANCHOR;
use oxc_ast::AstKind;
use oxc_ast::ast::BindingPattern;
use oxc_semantic::{NodeId, Semantic, SymbolId};
use xxhash_rust::xxh3::Xxh3;

/// The chain of named declarations around `node`, itself included: `Store.load`, `<module>`.
pub fn anchor(semantic: &Semantic, node: NodeId) -> String {
    let nodes = semantic.nodes();
    let mut names: Vec<String> = std::iter::once(node)
        .chain(nodes.ancestor_ids(node))
        .filter_map(|id| declared_name(nodes.kind(id)))
        .collect();
    if names.is_empty() {
        return MODULE_ANCHOR.to_string();
    }
    names.reverse();
    names.join(".")
}

fn declared_name(kind: AstKind) -> Option<String> {
    match kind {
        AstKind::Function(f) => f.id.as_ref().map(|id| id.name.to_string()),
        AstKind::Class(c) => c.id.as_ref().map(|id| id.name.to_string()),
        AstKind::MethodDefinition(m) => m.key.static_name().and_then(|n| n.as_str().map(String::from)),
        AstKind::PropertyDefinition(p) => p.key.static_name().and_then(|n| n.as_str().map(String::from)),
        AstKind::ObjectProperty(p) => p.key.static_name().and_then(|n| n.as_str().map(String::from)),
        AstKind::VariableDeclarator(d) => match &d.id {
            BindingPattern::BindingIdentifier(id) => Some(id.name.to_string()),
            _ => None,
        },
        AstKind::TSInterfaceDeclaration(d) => Some(d.id.name.to_string()),
        AstKind::TSTypeAliasDeclaration(d) => Some(d.id.name.to_string()),
        AstKind::TSEnumDeclaration(d) => Some(d.id.name.to_string()),
        AstKind::ExportDefaultDeclaration(_) => Some("default".to_string()),
        _ => None,
    }
}

/// Hash of the subtree at `root` in pre-order with depths: names declared inside it are numbered
/// in first-seen order, everything else (properties, callees, literals, operators) is kept.
pub fn content(semantic: &Semantic, root: NodeId) -> u64 {
    let nodes = semantic.nodes();
    let scoping = semantic.scoping();
    let first = root.index();
    let mut depths: Vec<u32> = Vec::new();
    let mut locals: Vec<SymbolId> = Vec::new();
    let mut hasher = Xxh3::new();
    let declared_inside = |symbol: SymbolId| {
        let decl = scoping.symbol_declaration(symbol);
        decl == root || nodes.ancestor_ids(decl).take_while(|a| a.index() >= first).any(|a| a == root)
    };
    for index in first..nodes.len() {
        let id = NodeId::from_usize(index);
        let depth = if index == first {
            0
        } else {
            let parent = nodes.parent_id(id).index();
            if parent < first {
                break;
            }
            depths[parent - first] + 1
        };
        depths.push(depth);
        let kind = nodes.kind(id);
        hasher.update(&depth.to_le_bytes());
        hasher.update(&[tag(&kind)]);
        let mut local = |symbol: SymbolId, hasher: &mut Xxh3| {
            let n = locals.iter().position(|s| *s == symbol).unwrap_or_else(|| {
                locals.push(symbol);
                locals.len() - 1
            });
            hasher.update(&(n as u32).to_le_bytes());
        };
        match kind {
            AstKind::IdentifierReference(r) => {
                let symbol = r.reference_id.get().and_then(|rid| scoping.get_reference(rid).symbol_id());
                match symbol.filter(|s| declared_inside(*s)) {
                    Some(symbol) => local(symbol, &mut hasher),
                    None => text(&mut hasher, r.name.as_str()),
                }
            }
            AstKind::BindingIdentifier(b) => match b.symbol_id.get() {
                Some(symbol) => local(symbol, &mut hasher),
                None => text(&mut hasher, b.name.as_str()),
            },
            AstKind::IdentifierName(n) => text(&mut hasher, n.name.as_str()),
            AstKind::PrivateIdentifier(n) => text(&mut hasher, n.name.as_str()),
            AstKind::LabelIdentifier(n) => text(&mut hasher, n.name.as_str()),
            AstKind::JSXIdentifier(n) => text(&mut hasher, n.name.as_str()),
            AstKind::StringLiteral(s) => text(&mut hasher, s.value.as_str().unwrap_or("\u{fffd}")),
            AstKind::NumericLiteral(n) => hasher.update(&n.value.to_le_bytes()),
            AstKind::BooleanLiteral(b) => hasher.update(&[u8::from(b.value)]),
            AstKind::BigIntLiteral(b) => text(&mut hasher, b.value.as_str()),
            AstKind::RegExpLiteral(r) => text(&mut hasher, r.regex.pattern.text.as_str()),
            AstKind::TemplateElement(t) => text(&mut hasher, t.value.raw.as_str()),
            AstKind::JSXText(t) => text(&mut hasher, t.value.trim()),
            AstKind::BinaryExpression(e) => text(&mut hasher, e.operator.as_str()),
            AstKind::LogicalExpression(e) => text(&mut hasher, e.operator.as_str()),
            AstKind::UnaryExpression(e) => text(&mut hasher, e.operator.as_str()),
            AstKind::AssignmentExpression(e) => text(&mut hasher, e.operator.as_str()),
            AstKind::UpdateExpression(e) => {
                text(&mut hasher, e.operator.as_str());
                hasher.update(&[u8::from(e.prefix)]);
            }
            _ => {}
        }
    }
    hasher.digest()
}

/// One element of the clone engine: the subtree at `root` without the subtrees at `skip`. Like
/// `content`, except that names declared in `unit` are blinded, which `locals` numbers in the order
/// the unit first reads them, and literals keep only their kind.
pub struct Element {
    pub hash: u64,
    /// The unit's names it reads, in order, by their number in `locals`.
    pub locals: Vec<u32>,
    /// It branches, loops, calls or assigns.
    pub weighted: bool,
}

pub fn element(semantic: &Semantic, root: NodeId, unit: NodeId, skip: &[NodeId], locals: &mut Vec<SymbolId>) -> Element {
    let nodes = semantic.nodes();
    let scoping = semantic.scoping();
    let first = root.index();
    let declared_in_unit = |symbol: SymbolId| {
        let decl = scoping.symbol_declaration(symbol);
        decl == unit || nodes.ancestor_ids(decl).take_while(|a| a.index() >= unit.index()).any(|a| a == unit)
    };
    let mut depths: Vec<u32> = Vec::new();
    let mut skipping: Option<u32> = None;
    let mut out = Element { hash: 0, locals: Vec::new(), weighted: false };
    let mut hasher = Xxh3::new();
    for index in first..nodes.len() {
        let id = NodeId::from_usize(index);
        let depth = if index == first {
            0
        } else {
            let parent = nodes.parent_id(id).index();
            if parent < first {
                break;
            }
            depths[parent - first] + 1
        };
        depths.push(depth);
        match skipping {
            Some(d) if depth > d => continue,
            _ => skipping = None,
        }
        if index != first && skip.contains(&id) {
            skipping = Some(depth);
            continue;
        }
        let kind = nodes.kind(id);
        hasher.update(&depth.to_le_bytes());
        hasher.update(&[tag(&kind)]);
        let mut local = |symbol: SymbolId, out: &mut Element| {
            let n = locals.iter().position(|s| *s == symbol).unwrap_or_else(|| {
                locals.push(symbol);
                locals.len() - 1
            });
            out.locals.push(n as u32);
        };
        out.weighted |= match &kind {
            AstKind::VariableDeclarator(d) => d.init.is_some(),
            kind => is_weighted(kind),
        };
        match kind {
            AstKind::IdentifierReference(r) => {
                let symbol = r.reference_id.get().and_then(|rid| scoping.get_reference(rid).symbol_id());
                match symbol.filter(|s| declared_in_unit(*s)) {
                    Some(symbol) => local(symbol, &mut out),
                    None => text(&mut hasher, r.name.as_str()),
                }
            }
            AstKind::BindingIdentifier(b) => match b.symbol_id.get().filter(|s| declared_in_unit(*s)) {
                Some(symbol) => local(symbol, &mut out),
                None => text(&mut hasher, b.name.as_str()),
            },
            AstKind::IdentifierName(n) => text(&mut hasher, n.name.as_str()),
            AstKind::PrivateIdentifier(n) => text(&mut hasher, n.name.as_str()),
            AstKind::JSXIdentifier(n) => text(&mut hasher, n.name.as_str()),
            AstKind::BinaryExpression(e) => text(&mut hasher, e.operator.as_str()),
            AstKind::LogicalExpression(e) => text(&mut hasher, e.operator.as_str()),
            AstKind::UnaryExpression(e) => text(&mut hasher, e.operator.as_str()),
            AstKind::AssignmentExpression(e) => text(&mut hasher, e.operator.as_str()),
            AstKind::UpdateExpression(e) => {
                text(&mut hasher, e.operator.as_str());
                hasher.update(&[u8::from(e.prefix)]);
            }
            _ => {}
        }
    }
    out.hash = hasher.digest();
    out
}

fn is_weighted(kind: &AstKind) -> bool {
    matches!(
        kind,
        AstKind::CallExpression(_)
            | AstKind::NewExpression(_)
            | AstKind::AssignmentExpression(_)
            | AstKind::UpdateExpression(_)
            | AstKind::ConditionalExpression(_)
            | AstKind::IfStatement(_)
            | AstKind::SwitchStatement(_)
            | AstKind::ForStatement(_)
            | AstKind::ForInStatement(_)
            | AstKind::ForOfStatement(_)
            | AstKind::WhileStatement(_)
            | AstKind::DoWhileStatement(_)
    )
}

/// The hash of an element that marks a place in a compound statement: its end, `else`, `catch`.
pub fn marker(kind: &AstKind, place: u8) -> u64 {
    xxhash_rust::xxh3::xxh3_64(&[tag(kind), place])
}

fn text(hasher: &mut Xxh3, s: &str) {
    hasher.update(s.as_bytes());
    hasher.update(&[0xff]);
}

/// zeroslop's own numbering of node kinds. Kinds not listed share tag 0; their structure still counts.
fn tag(kind: &AstKind) -> u8 {
    match kind {
        AstKind::IdentifierName(_) => 1,
        AstKind::IdentifierReference(_) => 2,
        AstKind::BindingIdentifier(_) => 3,
        AstKind::LabelIdentifier(_) => 4,
        AstKind::ThisExpression(_) => 5,
        AstKind::ArrayExpression(_) => 6,
        AstKind::ObjectExpression(_) => 7,
        AstKind::ObjectProperty(_) => 8,
        AstKind::ObjectMethodProperty(_) => 9,
        AstKind::TemplateLiteral(_) => 10,
        AstKind::TaggedTemplateExpression(_) => 11,
        AstKind::TemplateElement(_) => 12,
        AstKind::ComputedMemberExpression(_) => 13,
        AstKind::StaticMemberExpression(_) => 14,
        AstKind::PrivateFieldExpression(_) => 15,
        AstKind::CallExpression(_) => 16,
        AstKind::NewExpression(_) => 17,
        AstKind::ImportMeta(_) => 18,
        AstKind::SpreadElement(_) => 19,
        AstKind::UpdateExpression(_) => 20,
        AstKind::UnaryExpression(_) => 21,
        AstKind::BinaryExpression(_) => 22,
        AstKind::LogicalExpression(_) => 23,
        AstKind::ConditionalExpression(_) => 24,
        AstKind::AssignmentExpression(_) => 25,
        AstKind::SequenceExpression(_) => 26,
        AstKind::Super(_) => 27,
        AstKind::AwaitExpression(_) => 28,
        AstKind::ChainExpression(_) => 29,
        AstKind::BlockStatement(_) => 30,
        AstKind::VariableDeclaration(_) => 31,
        AstKind::VariableDeclarator(_) => 32,
        AstKind::ExpressionStatement(_) => 33,
        AstKind::IfStatement(_) => 34,
        AstKind::DoWhileStatement(_) => 35,
        AstKind::WhileStatement(_) => 36,
        AstKind::ForStatement(_) => 37,
        AstKind::ForInStatement(_) => 38,
        AstKind::ForOfStatement(_) => 39,
        AstKind::ContinueStatement(_) => 40,
        AstKind::BreakStatement(_) => 41,
        AstKind::ReturnStatement(_) => 42,
        AstKind::SwitchStatement(_) => 43,
        AstKind::SwitchCase(_) => 44,
        AstKind::LabeledStatement(_) => 45,
        AstKind::ThrowStatement(_) => 46,
        AstKind::TryStatement(_) => 47,
        AstKind::CatchClause(_) => 48,
        AstKind::CatchParameter(_) => 49,
        AstKind::AssignmentPattern(_) => 50,
        AstKind::ObjectPattern(_) => 51,
        AstKind::BindingProperty(_) => 52,
        AstKind::ArrayPattern(_) => 53,
        AstKind::BindingRestElement(_) => 54,
        AstKind::Function(_) => 55,
        AstKind::FormalParameters(_) => 56,
        AstKind::FormalParameter(_) => 57,
        AstKind::FunctionBody(_) => 58,
        AstKind::ArrowFunctionExpression(_) => 59,
        AstKind::YieldExpression(_) => 60,
        AstKind::Class(_) => 61,
        AstKind::ClassBody(_) => 62,
        AstKind::MethodDefinition(_) => 63,
        AstKind::PropertyDefinition(_) => 64,
        AstKind::PrivateIdentifier(_) => 65,
        AstKind::StaticBlock(_) => 66,
        AstKind::ImportExpression(_) => 67,
        AstKind::BooleanLiteral(_) => 68,
        AstKind::NullLiteral(_) => 69,
        AstKind::NumericLiteral(_) => 70,
        AstKind::StringLiteral(_) => 71,
        AstKind::BigIntLiteral(_) => 72,
        AstKind::RegExpLiteral(_) => 73,
        AstKind::JSXElement(_) => 74,
        AstKind::JSXOpeningElement(_) => 75,
        AstKind::JSXFragment(_) => 76,
        AstKind::JSXExpressionContainer(_) => 77,
        AstKind::JSXAttribute(_) => 78,
        AstKind::JSXSpreadAttribute(_) => 79,
        AstKind::JSXIdentifier(_) => 80,
        AstKind::JSXText(_) => 81,
        AstKind::JSXMemberExpression(_) => 82,
        AstKind::TSAsExpression(_) => 83,
        AstKind::TSSatisfiesExpression(_) => 84,
        AstKind::TSNonNullExpression(_) => 85,
        AstKind::TSTypeAssertion(_) => 86,
        AstKind::TSTypeReference(_) => 87,
        AstKind::TSAnyKeyword(_) => 88,
        AstKind::TSUnknownKeyword(_) => 89,
        AstKind::TSStringKeyword(_) => 90,
        AstKind::TSNumberKeyword(_) => 91,
        AstKind::TSBooleanKeyword(_) => 92,
        AstKind::TSUnionType(_) => 93,
        AstKind::TSArrayType(_) => 94,
        AstKind::TSTypeLiteral(_) => 95,
        AstKind::TSPropertySignature(_) => 96,
        _ => 0,
    }
}
