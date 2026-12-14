//! Front-end Oxc extractor for repeated constructor object-literal projections
//! (`duplicate-constructor-projection`).

use super::extract::ImportBindings;
use super::local::Cx;
use crate::model::{
    ConstructorCalleeOrigin, ConstructorClassFact, ConstructorObjectPropFact, ConstructorParamFact, ConstructorProjectionFacts,
    ConstructorProjectionSite, FileKind, Import, ImportKind,
};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, BindingPattern, Class, ClassElement, Declaration, ExportDefaultDeclarationKind, Expression, FormalParameter,
    ImportOrExportKind, MethodDefinitionKind, ModuleExportName, NewExpression, ObjectPropertyKind, PropertyKey, Statement, TSSignature,
    TSType, TSTypeName,
};
use oxc_semantic::{Semantic, SymbolId};
use oxc_span::GetSpan;
use std::collections::{BTreeMap, BTreeSet};

const MIN_OBJECT_KEYS: usize = 2;

pub fn extract(cx: &Cx, imports: &[Import], bindings: &ImportBindings) -> ConstructorProjectionFacts {
    if cx.kind != FileKind::Source {
        return ConstructorProjectionFacts::default();
    }

    let ast = cx.semantic.nodes().program();
    let text = cx.text();

    let local_types = collect_local_object_types(&ast.body, text);
    let mut out = ConstructorProjectionFacts {
        local_value_exports: collect_local_value_exports(&ast.body),
        namespace_enumerated_imports: collect_enumerated_namespaces(cx, bindings),
        has_reflection_hazard: detect_reflection_hazard(cx),
        ..Default::default()
    };

    let mut local_class_symbols: BTreeMap<SymbolId, String> = BTreeMap::new();
    for stmt in &ast.body {
        match stmt {
            Statement::ClassDeclaration(cls) => {
                if let Some(fact) = extract_class_fact(cx, cls, (cls.span.start, cls.span.end), &local_types) {
                    if let Some(id) = &cls.id
                        && let Some(sym) = id.symbol_id.get()
                    {
                        local_class_symbols.insert(sym, fact.name.clone());
                    }
                    out.classes.push(fact);
                }
            }
            Statement::ExportDeclaration(exp) => {
                if let Declaration::ClassDeclaration(cls) = &exp.declaration
                    && let Some(fact) = extract_class_fact(cx, cls, (exp.span.start, exp.span.end), &local_types)
                {
                    if let Some(id) = &cls.id
                        && let Some(sym) = id.symbol_id.get()
                    {
                        local_class_symbols.insert(sym, fact.name.clone());
                    }
                    out.classes.push(fact);
                }
            }
            Statement::ExportDefaultDeclaration(exp) => {
                if let ExportDefaultDeclarationKind::ClassDeclaration(cls) = &exp.declaration
                    && let Some(fact) = extract_class_fact(cx, cls, (exp.span.start, exp.span.end), &local_types)
                {
                    if let Some(id) = &cls.id
                        && let Some(sym) = id.symbol_id.get()
                    {
                        local_class_symbols.insert(sym, fact.name.clone());
                    }
                    out.local_value_exports.push(("default".to_string(), fact.name.clone()));
                    out.classes.push(fact);
                }
            }
            _ => {}
        }
    }

    for node in cx.nodes() {
        let AstKind::NewExpression(new_expr) = node.kind() else { continue };
        if let Some(site) = extract_site(cx, node.id(), new_expr, imports, bindings, &local_class_symbols) {
            out.sites.push(site);
        }
    }

    out
}

fn collect_local_value_exports(body: &[Statement<'_>]) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for stmt in body {
        match stmt {
            Statement::ExportDeclaration(exp) => {
                if let Declaration::ClassDeclaration(cls) = &exp.declaration
                    && let Some(id) = &cls.id
                {
                    out.push((id.name.to_string(), id.name.to_string()));
                }
            }
            Statement::ExportNamedDeclaration(exp) => {
                if exp.export_kind == ImportOrExportKind::Type {
                    continue;
                }
                for spec in &exp.specifiers {
                    if spec.export_kind == ImportOrExportKind::Type {
                        continue;
                    }
                    let (Some(local), Some(exported)) = (module_export_name(&spec.local), module_export_name(&spec.exported)) else {
                        continue;
                    };
                    out.push((exported, local));
                }
            }
            _ => {}
        }
    }
    out
}

fn module_export_name(name: &ModuleExportName<'_>) -> Option<String> {
    match name {
        ModuleExportName::IdentifierName(id) => Some(id.name.to_string()),
        ModuleExportName::IdentifierReference(id) => Some(id.name.to_string()),
        ModuleExportName::StringLiteral(s) => s.value.as_str().map(str::to_owned),
    }
}

/// Collect property definitions from non-generic top-level `interface` and object-literal `type`
/// declarations in the same file so constructor options types resolve to clean readable signatures.
fn collect_local_object_types(body: &[Statement<'_>], text: &str) -> BTreeMap<String, Vec<ConstructorObjectPropFact>> {
    let mut out = BTreeMap::new();
    for stmt in body {
        match stmt {
            Statement::TSInterfaceDeclaration(iface) => {
                if iface.type_parameters.is_none()
                    && iface.extends.is_empty()
                    && let Some(props) = extract_ts_signatures(&iface.body.body, text)
                {
                    out.insert(iface.id.name.to_string(), props);
                }
            }
            Statement::TSTypeAliasDeclaration(alias) => {
                if alias.type_parameters.is_none()
                    && let Some(props) = extract_inline_object_props(&alias.type_annotation, text)
                {
                    out.insert(alias.id.name.to_string(), props);
                }
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::TSInterfaceDeclaration(iface) if iface.type_parameters.is_none() && iface.extends.is_empty() => {
                    if let Some(props) = extract_ts_signatures(&iface.body.body, text) {
                        out.insert(iface.id.name.to_string(), props);
                    }
                }
                Declaration::TSTypeAliasDeclaration(alias) if alias.type_parameters.is_none() => {
                    if let Some(props) = extract_inline_object_props(&alias.type_annotation, text) {
                        out.insert(alias.id.name.to_string(), props);
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }
    out
}

fn extract_inline_object_props(ty: &TSType<'_>, text: &str) -> Option<Vec<ConstructorObjectPropFact>> {
    match ty {
        TSType::TSParenthesizedType(p) => extract_inline_object_props(&p.type_annotation, text),
        TSType::TSTypeLiteral(lit) => extract_ts_signatures(&lit.members, text),
        _ => None,
    }
}

fn extract_ts_signatures(members: &[TSSignature<'_>], text: &str) -> Option<Vec<ConstructorObjectPropFact>> {
    let mut props = Vec::new();
    for member in members {
        let TSSignature::TSPropertySignature(prop) = member else { continue };
        let Some(key) = static_property_key(&prop.key) else { continue };
        let Some(ann) = &prop.type_annotation else { continue };
        let sp = ann.type_annotation.span();
        let Some(slice) = text.get(sp.start as usize..sp.end as usize) else { continue };
        let type_text = slice.trim().to_string();
        if type_text.is_empty() {
            continue;
        }
        props.push(ConstructorObjectPropFact { key, type_text, optional: prop.optional });
    }
    if props.is_empty() { None } else { Some(props) }
}

fn extract_class_fact(
    cx: &Cx,
    cls: &Class<'_>,
    decl_span: (u32, u32),
    local_types: &BTreeMap<String, Vec<ConstructorObjectPropFact>>,
) -> Option<ConstructorClassFact> {
    if cls.declare {
        return None;
    }
    let id = cls.id.as_ref()?;
    let name = id.name.to_string();
    let is_reassigned = is_symbol_reassigned(cx.semantic, id.symbol_id.get());

    let mut ctor_count = 0usize;
    let mut impl_ctor = None;
    for elem in &cls.body.body {
        if let ClassElement::MethodDefinition(method) = elem
            && method.kind == MethodDefinitionKind::Constructor
        {
            ctor_count += 1;
            if method.value.body.is_some() {
                impl_ctor = Some(method);
            }
        }
    }

    let mut constructor_params = Vec::new();
    if let Some(ctor) = impl_ctor {
        let text = cx.text();
        for param in &ctor.value.params.items {
            constructor_params.push(extract_formal_param(param, text, local_types));
        }
        if let Some(rest) = &ctor.value.params.rest {
            let name = rest.rest.argument.get_binding_identifier().map(|bid| bid.name.to_string());
            let type_text = rest.type_annotation.as_ref().and_then(|ann| {
                let sp = ann.type_annotation.span();
                text.get(sp.start as usize..sp.end as usize).map(|s| s.trim().to_string())
            });
            constructor_params.push(ConstructorParamFact { name, type_text, optional: false, is_rest: true, inline_props: Vec::new() });
        }
    }

    Some(ConstructorClassFact {
        name,
        decl_span,
        decorated: !cls.decorators.is_empty(),
        is_abstract: cls.r#abstract,
        has_type_params: cls.type_parameters.is_some(),
        is_reassigned,
        has_constructor_overloads: ctor_count > 1,
        constructor_params,
    })
}

fn extract_formal_param(
    param: &FormalParameter<'_>,
    text: &str,
    local_types: &BTreeMap<String, Vec<ConstructorObjectPropFact>>,
) -> ConstructorParamFact {
    let name = param.pattern.get_binding_identifier().map(|bid| bid.name.to_string());
    let optional = param.optional || param.initializer.is_some();

    let (type_text, inline_props) = match param.type_annotation.as_ref() {
        Some(ann) => {
            let sp = ann.type_annotation.span();
            let raw = text.get(sp.start as usize..sp.end as usize).map(|s| s.trim().to_string());
            let props = extract_inline_object_props(&ann.type_annotation, text).or_else(|| {
                let TSType::TSTypeReference(r) = unwrap_parens_type(&ann.type_annotation) else {
                    return None;
                };
                if r.type_arguments.is_some() {
                    return None;
                }
                let TSTypeName::IdentifierReference(id) = &r.type_name else {
                    return None;
                };
                local_types.get(id.name.as_str()).cloned()
            });
            (raw, props.unwrap_or_default())
        }
        None => (None, Vec::new()),
    };

    ConstructorParamFact { name, type_text, optional, is_rest: false, inline_props }
}

fn extract_site(
    cx: &Cx,
    node_id: oxc_semantic::NodeId,
    new_expr: &NewExpression<'_>,
    imports: &[Import],
    bindings: &ImportBindings,
    local_class_symbols: &BTreeMap<SymbolId, String>,
) -> Option<ConstructorProjectionSite> {
    if new_expr.type_arguments.is_some() {
        return None;
    }

    let Expression::Identifier(callee_id) = &new_expr.callee else {
        return None;
    };
    let ref_id = callee_id.reference_id.get()?;
    let sym_id = cx.semantic.scoping().get_reference(ref_id).symbol_id()?;
    if is_symbol_reassigned(cx.semantic, Some(sym_id)) {
        return None;
    }

    let callee_origin = if let Some(&(import_index, ref imported_name)) = bindings.get(&sym_id) {
        if imported_name == "*" {
            return None;
        }
        let imp = imports.get(import_index)?;
        if imp.kind != ImportKind::Static || imp.type_only {
            return None;
        }
        ConstructorCalleeOrigin::Imported { import_index, imported_name: imported_name.clone() }
    } else {
        let class_name = local_class_symbols.get(&sym_id)?;
        ConstructorCalleeOrigin::LocalClass { class_name: class_name.clone() }
    };

    // First argument must be an object literal with >= 2 ordinary non-computed keys, no spreads,
    // no `__proto__`, no getters/setters/methods, and no duplicate keys.
    let first_arg = new_expr.arguments.first()?;
    let Argument::ObjectExpression(obj) = first_arg else {
        return None;
    };
    if obj.properties.len() < MIN_OBJECT_KEYS {
        return None;
    }

    let mut keys = Vec::with_capacity(obj.properties.len());
    let mut key_exprs = Vec::with_capacity(obj.properties.len());
    let mut seen_keys = BTreeSet::new();
    for prop_kind in &obj.properties {
        let ObjectPropertyKind::ObjectProperty(prop) = prop_kind else {
            return None;
        };
        let key = static_property_key(&prop.key)?;
        if key == "__proto__" || !seen_keys.insert(key.clone()) {
            return None;
        }
        let v_span = prop.value.span();
        keys.push(key);
        key_exprs.push((v_span.start, v_span.end));
    }

    let mut extra_args = Vec::with_capacity(new_expr.arguments.len().saturating_sub(1));
    for arg in new_expr.arguments.iter().skip(1) {
        if matches!(arg, Argument::SpreadElement(_)) {
            return None;
        }
        let expr = arg.as_expression()?;
        let sp = expr.span();
        extra_args.push((sp.start, sp.end));
    }

    let anchor = enclosing_anchor(cx, node_id).unwrap_or_else(|| callee_id.name.to_string());
    Some(ConstructorProjectionSite {
        span: cx.span(new_expr.span.start, new_expr.span.end),
        new_span: (new_expr.span.start, new_expr.span.end),
        anchor,
        callee_local: callee_id.name.to_string(),
        callee_origin,
        keys,
        key_exprs,
        extra_args,
    })
}

fn static_property_key(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.to_string()),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(str::to_owned),
        _ => None,
    }
}

fn is_symbol_reassigned(semantic: &Semantic<'_>, sym: Option<SymbolId>) -> bool {
    let Some(sym_id) = sym else { return false };
    semantic.scoping().get_resolved_references(sym_id).any(|r| r.is_write())
}

fn unwrap_parens_type<'a>(mut ty: &'a TSType<'a>) -> &'a TSType<'a> {
    while let TSType::TSParenthesizedType(p) = ty {
        ty = &p.type_annotation;
    }
    ty
}

fn enclosing_anchor(cx: &Cx, node_id: oxc_semantic::NodeId) -> Option<String> {
    let nodes = cx.semantic.nodes();
    let mut cur = node_id;
    loop {
        let parent = nodes.parent_node(cur);
        if parent.id() == cur {
            break;
        }
        match parent.kind() {
            AstKind::MethodDefinition(m) => {
                if let Some(name) = static_property_key(&m.key) {
                    return Some(name);
                }
            }
            AstKind::Function(f) => {
                if let Some(id) = &f.id {
                    return Some(id.name.to_string());
                }
            }
            AstKind::VariableDeclarator(d) => {
                if let BindingPattern::BindingIdentifier(id) = &d.id {
                    return Some(id.name.to_string());
                }
            }
            _ => {}
        }
        cur = parent.id();
    }
    None
}

/// Record import indices whose namespace binding (`import * as ns`) is enumerated, spread,
/// dynamically indexed, or otherwise escapes as a value.
fn collect_enumerated_namespaces(cx: &Cx, bindings: &ImportBindings) -> Vec<usize> {
    let mut enumerated = BTreeSet::new();
    let scoping = cx.semantic.scoping();
    let nodes = cx.semantic.nodes();
    for (&sym_id, &(import_index, ref imported_name)) in bindings {
        if imported_name != "*" {
            continue;
        }
        for reference in scoping.get_resolved_references(sym_id) {
            if reference.is_type() {
                continue;
            }
            let parent_id = nodes.parent_id(reference.node_id());
            let safe_static_read = match nodes.get_node(parent_id).kind() {
                AstKind::StaticMemberExpression(mem) => mem.object.span() == nodes.get_node(reference.node_id()).span(),
                _ => false,
            };
            if !safe_static_read {
                enumerated.insert(import_index);
                break;
            }
        }
    }
    enumerated.into_iter().collect()
}

/// Detect dynamic reflection or stack-inspection constructs in this file that could observe
/// an extra helper stack frame or function source string.
fn detect_reflection_hazard(cx: &Cx) -> bool {
    for node in cx.nodes() {
        match node.kind() {
            AstKind::WithStatement(_) => return true,
            AstKind::CallExpression(call) => {
                if let Expression::Identifier(id) = call.callee.get_inner_expression()
                    && id.name.as_str() == "eval"
                {
                    return true;
                }
                if let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression()
                    && mem.property.name.as_str() == "captureStackTrace"
                    && matches!(mem.object.get_inner_expression(), Expression::Identifier(id) if id.name.as_str() == "Error")
                {
                    return true;
                }
            }
            AstKind::StaticMemberExpression(mem)
                if mem.property.name.as_str() == "stack"
                    && matches!(
                        mem.object.get_inner_expression(),
                        Expression::NewExpression(ne)
                            if matches!(ne.callee.get_inner_expression(), Expression::Identifier(id) if id.name.as_str() == "Error")
                    ) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}
