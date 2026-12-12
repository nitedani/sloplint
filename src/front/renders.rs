//! The JSX elements of one file that name a component, with the attributes each passes. A use
//! that passes a function on instead of calling or rendering it (`onClick={save}`,
//! `items.map(format)`) is recorded too, as an open site: whoever receives it chooses what it gets.

use super::extract::ImportBindings;
use super::local::Cx;
use crate::model::{Callee, Function, Render};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Expression, IdentifierReference, JSXAttributeItem, JSXAttributeName, JSXChild, JSXElement, JSXElementName, JSXExpression,
};
use oxc_semantic::{NodeId, SymbolId};
use oxc_span::{GetSpan, Span};
use std::collections::BTreeMap;

pub fn renders(cx: &Cx, bindings: &ImportBindings, functions: &[Function]) -> Vec<Render> {
    let sites = Sites { cx, bindings, functions, by_start: functions.iter().enumerate().map(|(i, f)| (f.span.start, i)).collect() };
    let mut out: Vec<Render> = cx
        .nodes()
        .filter_map(|node| match node.kind() {
            AstKind::JSXElement(element) => sites.element(element),
            _ => None,
        })
        .collect();
    sites.passed_on(&mut out);
    out.sort_by_key(|r| (r.span.start, r.open));
    out
}

struct Sites<'r, 's, 'a> {
    cx: &'r Cx<'s, 'a>,
    bindings: &'r ImportBindings,
    functions: &'r [Function],
    /// Each function's index, by where it starts.
    by_start: BTreeMap<u32, usize>,
}

impl Sites<'_, '_, '_> {
    /// `<Name …>` where `Name` is a function of this file or an import.
    fn element(&self, element: &JSXElement) -> Option<Render> {
        let opening = &element.opening_element;
        let JSXElementName::IdentifierReference(id) = &opening.name else { return None };
        let component = self.callee(id)?;
        let mut attrs = Vec::new();
        let mut open = false;
        for item in &opening.attributes {
            match item {
                JSXAttributeItem::Attribute(attribute) => attrs.push(match &attribute.name {
                    JSXAttributeName::Identifier(id) => id.name.to_string(),
                    JSXAttributeName::NamespacedName(n) => format!("{}:{}", n.namespace.name, n.name.name),
                }),
                JSXAttributeItem::SpreadAttribute(_) => open = true,
            }
        }
        Some(Render {
            function: self.enclosing(opening.span),
            component,
            attrs,
            open,
            children: element.children.iter().any(passes_child),
            span: self.cx.span(opening.span.start, opening.span.end),
        })
    }

    /// Records each use of a module-level function or an imported name that neither calls nor
    /// renders it.
    fn passed_on(&self, out: &mut Vec<Render>) {
        let scoping = self.cx.semantic.scoping();
        for symbol in scoping.iter_bindings_in(scoping.root_scope_id()) {
            if let Some(index) = self.bound_function(symbol) {
                self.escapes(symbol, &Callee::Local(index), out);
            }
        }
        for (symbol, (import, name)) in self.bindings {
            if name != "*" {
                self.escapes(*symbol, &Callee::Import { import: *import, name: name.clone() }, out);
                continue;
            }
            for reference in self.value_references(*symbol) {
                let at = reference.node_id();
                let (member, AstKind::StaticMemberExpression(m)) = self.cx.parent(at) else { continue };
                if self.passes_on(member, m.span) {
                    let component = Callee::Import { import: *import, name: m.property.name.to_string() };
                    out.push(self.open_site(component, m.span));
                }
            }
        }
    }

    fn escapes(&self, symbol: SymbolId, component: &Callee, out: &mut Vec<Render>) {
        for reference in self.value_references(symbol) {
            let span = self.cx.semantic.nodes().kind(reference.node_id()).span();
            if self.passes_on(reference.node_id(), span) {
                out.push(self.open_site(component.clone(), span));
            }
        }
    }

    fn value_references(&self, symbol: SymbolId) -> impl Iterator<Item = &oxc_semantic::Reference> + '_ {
        let scoping = self.cx.semantic.scoping();
        scoping.get_resolved_references(symbol).filter(|r| r.flags().is_value() && !r.flags().is_value_as_type())
    }

    /// The use at `node` hands the function on, or calls it where no function's calls record it.
    fn passes_on(&self, node: NodeId, span: Span) -> bool {
        match self.cx.parent(node).1 {
            // A call outside any function belongs to no function's calls, so its arguments go unread.
            AstKind::CallExpression(call) => call.callee.get_inner_expression().span() != span || self.enclosing(span).is_none(),
            AstKind::StaticMemberExpression(m) if m.object.span() == span => matches!(m.property.name.as_str(), "call" | "apply" | "bind"),
            AstKind::JSXOpeningElement(_)
            | AstKind::JSXClosingElement(_)
            | AstKind::JSXMemberExpression(_)
            | AstKind::ExportSpecifier(_)
            | AstKind::ExportDefaultDeclaration(_)
            | AstKind::ComputedMemberExpression(_)
            | AstKind::UnaryExpression(_) => false,
            _ => true,
        }
    }

    fn open_site(&self, component: Callee, span: Span) -> Render {
        let at = self.cx.span(span.start, span.end);
        Render { function: self.enclosing(span), component, attrs: Vec::new(), open: true, children: false, span: at }
    }

    /// A component a JSX tag names: a function of this file or an imported name.
    fn callee(&self, id: &IdentifierReference) -> Option<Callee> {
        let symbol = self.symbol(id)?;
        match self.bindings.get(&symbol) {
            Some((_, name)) if name == "*" => None,
            Some((import, name)) => Some(Callee::Import { import: *import, name: name.clone() }),
            None => self.bound_function(symbol).map(Callee::Local),
        }
    }

    /// The function `symbol` is declared as: `function f`, or `const f = () => …`.
    fn bound_function(&self, symbol: SymbolId) -> Option<usize> {
        let nodes = self.cx.semantic.nodes();
        let start = match nodes.kind(self.cx.semantic.scoping().symbol_declaration(symbol)) {
            AstKind::Function(f) if f.body.is_some() => f.span.start,
            AstKind::VariableDeclarator(d) => match d.init.as_ref()?.get_inner_expression() {
                Expression::ArrowFunctionExpression(f) => f.span.start,
                Expression::FunctionExpression(f) => f.span.start,
                _ => return None,
            },
            _ => return None,
        };
        self.by_start.get(&start).copied()
    }

    fn symbol(&self, id: &IdentifierReference) -> Option<SymbolId> {
        id.reference_id.get().and_then(|r| self.cx.semantic.scoping().get_reference(r).symbol_id())
    }

    /// The innermost function around `span`, by index.
    fn enclosing(&self, span: Span) -> Option<usize> {
        self.functions.iter().rposition(|f| f.span.start <= span.start && span.end <= f.span.end)
    }
}

/// Whether a child reaches the component as `children`: JSX drops whitespace that holds a line
/// break, and an empty `{}` or comment.
fn passes_child(child: &JSXChild) -> bool {
    match child {
        JSXChild::Text(text) => !text.value.trim().is_empty() || !text.value.contains('\n'),
        JSXChild::ExpressionContainer(container) => !matches!(container.expression, JSXExpression::EmptyExpression(_)),
        _ => true,
    }
}
