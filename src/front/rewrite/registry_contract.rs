//! Multi-file paired registry contract extractor, uniqueness prover, and zero-runtime-change AST synthesizer.
//!
//! Detects paired sender/receiver (or replacer/reviver, encoder/decoder, serializer/deserializer)
//! handler registries across files whose tag/prefix property is widened to `string`, proves a unique
//! bipartite matching per direction, and synthesizes a type-only `Builtins` / `Sequences` `satisfies`
//! contract with zero runtime changes and verified exact array element ordering.

use super::{RewriteCandidate, TextReplacement, apply_edits, fresh_ident, header_insert_offset, newline, with_semantic};
use crate::finding::Span;
use crate::front::oracle::projects::{Answers, Request, with_projects};
use crate::front::typecheck;
use crate::model::{FileId, FileKind, ImportKind, Program, RepoPath, Resolution};
use oxc_ast::ast::{
    ArrayExpressionElement, BindingPattern, Declaration, Expression, ImportDeclarationSpecifier, ImportOrExportKind, ModuleExportName,
    ObjectPropertyKind, Program as AstProgram, PropertyKey, Statement, TSInterfaceDeclaration, TSType, TSTypeName, VariableDeclarationKind,
};
use oxc_semantic::Semantic;
use oxc_span::GetSpan;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex};
use tsrs_compiler::Context as TsContext;

const MIN_PAIRS: usize = 3;
const TAG_PROPS: &[&str] = &["prefix", "tag", "kind", "type", "id", "code"];
const MUTATING_ARRAY_METHODS: &[&str] = &["push", "pop", "splice", "shift", "unshift", "reverse", "sort", "fill", "copyWithin"];
const SEND_TOKENS: &[&str] = &["replacer", "sender", "encoder", "serializer", "writer", "marshal", "pack", "emitter", "producer"];
const READ_TOKENS: &[&str] = &["reviver", "receiver", "decoder", "deserializer", "reader", "unmarshal", "unpack", "parser", "consumer"];
const ROLE_SUFFIXES: &[&str] = &[
    "StreamingReplacer",
    "Deserializer",
    "Serializer",
    "Replacer",
    "Reviver",
    "Encoder",
    "Decoder",
    "Sender",
    "Receiver",
    "Writer",
    "Reader",
    "Handler",
    "Codec",
    "Type",
];

#[derive(Clone, Debug)]
pub struct RegistryWitness {
    pub file: FileId,
    pub span: Span,
    pub var_name: String,
    pub direction: String,
    pub role: &'static str,
    pub pair_count: usize,
}

#[derive(Clone, Debug)]
pub struct RegistryContractReport {
    pub types_file: FileId,
    pub primary_registry_file: FileId,
    pub primary_span: Span,
    pub primary_anchor: String,
    pub tag_prop: String,
    pub total_pairs: usize,
    pub registries: Vec<RegistryWitness>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum TagSource {
    InlineLiteral(String),
    ImportedConst { const_file: FileId, export_name: String, member: Option<String> },
}

#[derive(Clone, Debug)]
struct ResolvedTypeArg {
    raw: String,
    canonical: Option<(FileId, String)>,
}

#[derive(Clone, Debug)]
struct HandlerInfo {
    file: FileId,
    var_name: String,
    ann_start: u32,
    ann_end: u32,
    types_file: FileId,
    base_type_name: String,
    type_args: Vec<ResolvedTypeArg>,
    tag_prop: String,
    tag_literal: String,
    tag_source: TagSource,
}

#[derive(Clone, Debug)]
struct RawRegistry {
    file: FileId,
    var_name: String,
    var_span: Span,
    array_end: u32,
    elem_idents: Vec<String>,
    handlers: Vec<HandlerInfo>,
    types_file: FileId,
    tag_prop: String,
}

#[derive(Clone, Debug)]
struct MatchedPair {
    entry_key: String,
    send_idx: usize,
    read_idx: usize,
}

#[derive(Clone, Debug)]
struct MatchedDirection {
    dir_key: String,
    send: RawRegistry,
    read: RawRegistry,
    send_seq_key: String,
    read_seq_key: String,
    pairs: Vec<MatchedPair>,
    send_order: Vec<String>,
    read_order: Vec<String>,
}

#[derive(Clone, Debug)]
struct ContractSystem {
    types_file: FileId,
    tag_prop: String,
    directions: Vec<MatchedDirection>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum TagPropDecl {
    WidenedString,
    Narrowed,
    Absent,
}

/// Detect all unverified paired registry contract systems across `program`.
pub fn detect_registry_contracts(program: &Program) -> Vec<RegistryContractReport> {
    build_systems(program)
        .into_iter()
        .map(|sys| {
            let mut registries = Vec::with_capacity(sys.directions.len() * 2);
            let mut total_pairs = 0usize;
            for dir in &sys.directions {
                total_pairs += dir.pairs.len();
                registries.push(RegistryWitness {
                    file: dir.send.file,
                    span: dir.send.var_span,
                    var_name: dir.send.var_name.clone(),
                    direction: dir.dir_key.clone(),
                    role: "send",
                    pair_count: dir.pairs.len(),
                });
                registries.push(RegistryWitness {
                    file: dir.read.file,
                    span: dir.read.var_span,
                    var_name: dir.read.var_name.clone(),
                    direction: dir.dir_key.clone(),
                    role: "read",
                    pair_count: dir.pairs.len(),
                });
            }
            let primary = &sys.directions[0].send;
            RegistryContractReport {
                types_file: sys.types_file,
                primary_registry_file: primary.file,
                primary_span: primary.var_span,
                primary_anchor: primary.var_name.clone(),
                tag_prop: sys.tag_prop,
                total_pairs,
                registries,
            }
        })
        .collect()
}

/// Synthesize one atomic multi-file `Builtins` / `Sequences` `satisfies` refactor for `types_file`,
/// verifying zero runtime changes, exact array order preservation, and zero new TS 7.1 diagnostics.
pub fn synthesize_registry_contract(program: &Program, types_file: FileId) -> Option<RewriteCandidate> {
    let sys = build_systems(program).into_iter().find(|s| s.types_file == types_file)?;
    synthesize_system(program, &sys)
}

fn is_ts_source(program: &Program, file: FileId) -> bool {
    let facts = &program.files[file];
    if facts.kind != FileKind::Source || !facts.parsed {
        return false;
    }
    let path = facts.path.as_str();
    [".ts", ".tsx", ".mts", ".cts"].iter().any(|ext| path.ends_with(ext))
}

fn byte_span(text: &str, start: u32, end: u32) -> Span {
    let start_u = (start as usize).min(text.len());
    let line = text[..start_u].bytes().filter(|&b| b == b'\n').count() as u32 + 1;
    let col = text[..start_u].rfind('\n').map_or(start_u, |i| start_u - i - 1) as u32 + 1;
    Span { start, end, line, column: col }
}

/// Follow static imports & re-exports to locate `(defining_file, exported_name)`.
fn resolve_imported_symbol(program: &Program, from_file: FileId, local_name: &str) -> Option<(FileId, String)> {
    let text = program.snapshot.text(&program.files[from_file].path)?;
    let (target_file, mut exported_name) = find_import_binding(program, from_file, text, local_name)?;
    let mut current = target_file;
    let mut visited = BTreeSet::new();
    for _ in 0..4 {
        if !visited.insert((current, exported_name.clone())) {
            break;
        }
        let facts = &program.files[current];
        let export = facts.exports.iter().find(|e| e.name == exported_name);
        match export.map(|e| &e.source) {
            Some(crate::model::ExportSource::Local { .. }) => return Some((current, exported_name)),
            Some(crate::model::ExportSource::Reexport { import, name }) => {
                let next = program.imports.target(current, *import)?;
                current = next;
                exported_name = name.clone();
            }
            None => {
                // Follow `export * from '...'` barrels.
                let mut next_hop = None;
                for &star_idx in &facts.stars {
                    if let Some(target) = program.imports.target(current, star_idx)
                        && program.files[target].exports.iter().any(|e| e.name == exported_name)
                    {
                        next_hop = Some(target);
                        break;
                    }
                }
                if let Some(next) = next_hop {
                    current = next;
                } else {
                    return Some((current, exported_name));
                }
            }
            _ => return Some((current, exported_name)),
        }
    }
    Some((current, exported_name))
}

fn resolve_specifier(program: &Program, from_file: FileId, specifier: &str) -> Option<FileId> {
    let facts = &program.files[from_file];
    for (idx, imp) in facts.imports.iter().enumerate() {
        if imp.specifier == specifier
            && let Resolution::File(path) = &program.resolutions[from_file][idx]
        {
            return program.file(path);
        }
    }
    None
}

fn find_import_binding(program: &Program, from_file: FileId, text: &str, local_name: &str) -> Option<(FileId, String)> {
    let path = &program.files[from_file].path;
    with_semantic(path, text, |ast, _| {
        for stmt in &ast.body {
            let Statement::ImportDeclaration(decl) = stmt else { continue };
            let Some(specs) = &decl.specifiers else { continue };
            for spec in specs {
                match spec {
                    ImportDeclarationSpecifier::ImportSpecifier(s) if s.local.name.as_str() == local_name => {
                        let target = resolve_specifier(program, from_file, decl.source.value.as_str()?)?;
                        return Some((target, module_export_name(&s.imported)?));
                    }
                    ImportDeclarationSpecifier::ImportDefaultSpecifier(s) if s.local.name.as_str() == local_name => {
                        let target = resolve_specifier(program, from_file, decl.source.value.as_str()?)?;
                        return Some((target, "default".to_string()));
                    }
                    _ => {}
                }
            }
        }
        None
    })?
}

fn module_export_name(name: &ModuleExportName<'_>) -> Option<String> {
    match name {
        ModuleExportName::IdentifierName(id) => Some(id.name.to_string()),
        ModuleExportName::IdentifierReference(id) => Some(id.name.to_string()),
        ModuleExportName::StringLiteral(s) => s.value.as_str().map(str::to_owned),
    }
}

fn extract_candidate_registries(program: &Program) -> Vec<RawRegistry> {
    let mut out = Vec::new();
    for file in 0..program.files.len() {
        if !is_ts_source(program, file) {
            continue;
        }
        let facts = &program.files[file];
        let Some(text) = program.snapshot.text(&facts.path) else { continue };
        if !text.contains('[') {
            continue;
        }
        // Quick pre-filter: a registry file imports at least MIN_PAIRS internal value bindings.
        let internal_value_imports: usize = facts
            .imports
            .iter()
            .enumerate()
            .filter(|(idx, imp)| {
                imp.kind == ImportKind::Static && !imp.type_only && matches!(program.resolutions[file][*idx], Resolution::File(_))
            })
            .map(|(_, imp)| match &imp.uses {
                crate::model::Uses::Names(names) => names.iter().filter(|n| n.value).count(),
                crate::model::Uses::All { type_only: false } => MIN_PAIRS,
                _ => 0,
            })
            .sum();
        if internal_value_imports < MIN_PAIRS {
            continue;
        }

        let Some(candidates) = extract_file_arrays(program, file, text) else { continue };
        for cand in candidates {
            let mut handlers = Vec::with_capacity(cand.elem_targets.len());
            let mut valid = true;
            for (h_file, h_export) in &cand.elem_targets {
                let Some(info) = extract_handler(program, *h_file, h_export) else {
                    valid = false;
                    break;
                };
                handlers.push(info);
            }
            if !valid || handlers.len() < MIN_PAIRS {
                continue;
            }
            let types_file = handlers[0].types_file;
            let tag_prop = handlers[0].tag_prop.clone();
            if program.roots.contains(&types_file) || !handlers.iter().all(|h| h.types_file == types_file && h.tag_prop == tag_prop) {
                continue;
            }
            out.push(RawRegistry {
                file,
                var_name: cand.var_name,
                var_span: cand.var_span,
                array_end: cand.array_end,
                elem_idents: cand.elem_idents,
                handlers,
                types_file,
                tag_prop,
            });
        }
    }
    out
}

struct FileArrayCandidate {
    var_name: String,
    var_span: Span,
    array_end: u32,
    elem_idents: Vec<String>,
    elem_targets: Vec<(FileId, String)>,
}

fn extract_file_arrays(program: &Program, file: FileId, text: &str) -> Option<Vec<FileArrayCandidate>> {
    let path = &program.files[file].path;
    with_semantic(path, text, |ast, semantic| {
        // Map local imported value names to `(target_file, exported_name)`.
        let mut imports: BTreeMap<String, (FileId, String)> = BTreeMap::new();
        for stmt in &ast.body {
            let Statement::ImportDeclaration(decl) = stmt else { continue };
            if decl.import_kind == ImportOrExportKind::Type {
                continue;
            }
            let Some(src_spec) = decl.source.value.as_str() else { continue };
            let Some(target) = resolve_specifier(program, file, src_spec) else { continue };
            let Some(specs) = &decl.specifiers else { continue };
            for spec in specs {
                match spec {
                    ImportDeclarationSpecifier::ImportSpecifier(s) if s.import_kind != ImportOrExportKind::Type => {
                        if let Some(imported) = module_export_name(&s.imported) {
                            imports.insert(s.local.name.to_string(), (target, imported));
                        }
                    }
                    ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                        imports.insert(s.local.name.to_string(), (target, "default".to_string()));
                    }
                    _ => {}
                }
            }
        }
        if imports.len() < MIN_PAIRS {
            return Vec::new();
        }

        let mut results = Vec::new();
        for stmt in &ast.body {
            let var_decl = match stmt {
                Statement::VariableDeclaration(v) => v.as_ref(),
                Statement::ExportDeclaration(e) => match &e.declaration {
                    Declaration::VariableDeclaration(v) => v.as_ref(),
                    _ => continue,
                },
                _ => continue,
            };
            if var_decl.kind != VariableDeclarationKind::Const {
                continue;
            }
            for declarator in &var_decl.declarations {
                let BindingPattern::BindingIdentifier(id) = &declarator.id else { continue };
                if let Some(ann) = &declarator.type_annotation
                    && is_tuple_annotation(&ann.type_annotation)
                {
                    continue;
                }
                let Some(init) = &declarator.init else { continue };
                // Skip arrays already verified via `satisfies` or narrowed via `as const` / tuple cast.
                if matches!(init, Expression::TSSatisfiesExpression(_) | Expression::TSAsExpression(_)) {
                    continue;
                }
                let Expression::ArrayExpression(arr) = init else { continue };
                if arr.elements.len() < MIN_PAIRS {
                    continue;
                }
                let mut elem_idents = Vec::with_capacity(arr.elements.len());
                let mut elem_targets = Vec::with_capacity(arr.elements.len());
                let mut seen_elems = BTreeSet::new();
                let mut ok = true;
                for elem in &arr.elements {
                    let ArrayExpressionElement::Identifier(ident) = elem else {
                        ok = false;
                        break;
                    };
                    let name = ident.name.as_str();
                    if !seen_elems.insert(name.to_string()) {
                        ok = false;
                        break;
                    }
                    let Some((raw_target, raw_export)) = imports.get(name) else {
                        ok = false;
                        break;
                    };
                    let resolved = follow_reexports(program, *raw_target, raw_export);
                    elem_idents.push(name.to_string());
                    elem_targets.push(resolved);
                }
                if !ok {
                    continue;
                }
                if is_binding_mutated(semantic, id.symbol_id.get()) {
                    continue;
                }
                results.push(FileArrayCandidate {
                    var_name: id.name.to_string(),
                    var_span: byte_span(text, id.span.start, id.span.end),
                    array_end: arr.span.end,
                    elem_idents,
                    elem_targets,
                });
            }
        }
        results
    })
}

fn is_tuple_annotation(ty: &TSType<'_>) -> bool {
    match ty {
        TSType::TSTupleType(_) => true,
        TSType::TSTypeOperatorType(op) => is_tuple_annotation(&op.type_annotation),
        TSType::TSParenthesizedType(p) => is_tuple_annotation(&p.type_annotation),
        _ => false,
    }
}

fn is_binding_mutated(semantic: &Semantic<'_>, sym: Option<oxc_semantic::SymbolId>) -> bool {
    let Some(sym_id) = sym else { return false };
    let scoping = semantic.scoping();
    let nodes = semantic.nodes();
    for reference in scoping.get_resolved_references(sym_id) {
        if reference.is_write() {
            return true;
        }
        let parent_id = nodes.parent_id(reference.node_id());
        match nodes.get_node(parent_id).kind() {
            oxc_ast::AstKind::StaticMemberExpression(mem) => {
                if MUTATING_ARRAY_METHODS.contains(&mem.property.name.as_str()) {
                    return true;
                }
                let gp = nodes.parent_id(parent_id);
                if matches!(nodes.get_node(gp).kind(), oxc_ast::AstKind::AssignmentExpression(_)) {
                    return true;
                }
            }
            oxc_ast::AstKind::ComputedMemberExpression(_) => {
                let gp = nodes.parent_id(parent_id);
                if matches!(nodes.get_node(gp).kind(), oxc_ast::AstKind::AssignmentExpression(_)) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn follow_reexports(program: &Program, mut file: FileId, name: &str) -> (FileId, String) {
    let mut exported = name.to_string();
    let mut visited = BTreeSet::new();
    for _ in 0..4 {
        if !visited.insert((file, exported.clone())) {
            break;
        }
        let facts = &program.files[file];
        match facts.exports.iter().find(|e| e.name == exported).map(|e| &e.source) {
            Some(crate::model::ExportSource::Local { .. }) => return (file, exported),
            Some(crate::model::ExportSource::Reexport { import, name }) => {
                let Some(next) = program.imports.target(file, *import) else { break };
                file = next;
                exported = name.clone();
            }
            _ => break,
        }
    }
    (file, exported)
}

fn extract_handler(program: &Program, file: FileId, export_name: &str) -> Option<HandlerInfo> {
    if !is_ts_source(program, file) {
        return None;
    }
    let text = program.snapshot.text(&program.files[file].path)?;
    let path = &program.files[file].path;

    let raw = with_semantic(path, text, |ast, semantic| {
        // Resolve local variable name corresponding to `export_name`.
        let local_name = find_local_export_name(ast, export_name)?;

        for stmt in &ast.body {
            let var_decl = match stmt {
                Statement::VariableDeclaration(v) => v.as_ref(),
                Statement::ExportDeclaration(e) => match &e.declaration {
                    Declaration::VariableDeclaration(v) => v.as_ref(),
                    _ => continue,
                },
                _ => continue,
            };
            if var_decl.kind != VariableDeclarationKind::Const {
                continue;
            }
            for declarator in &var_decl.declarations {
                let BindingPattern::BindingIdentifier(id) = &declarator.id else { continue };
                if id.name.as_str() != local_name {
                    continue;
                }
                let ann = declarator.type_annotation.as_ref()?;
                let TSType::TSTypeReference(type_ref) = &ann.type_annotation else { return None };
                let TSTypeName::IdentifierReference(base_id) = &type_ref.type_name else { return None };
                let base_local = base_id.name.to_string();
                let ann_start = ann.type_annotation.span().start;
                let ann_end = ann.type_annotation.span().end;

                // Must be a plain object literal initializer (not already narrowed by `satisfies`).
                let Expression::ObjectExpression(obj) = declarator.init.as_ref()? else { return None };

                let mut type_args_raw: Vec<(String, Option<String>)> = Vec::new();
                if let Some(params) = &type_ref.type_arguments {
                    for arg in &params.params {
                        let sp = arg.span();
                        let slice = text.get(sp.start as usize..sp.end as usize)?.trim().to_string();
                        let ident_name = match arg {
                            TSType::TSTypeReference(r) => match &r.type_name {
                                TSTypeName::IdentifierReference(id) if r.type_arguments.is_none() => Some(id.name.to_string()),
                                _ => None,
                            },
                            _ => None,
                        };
                        type_args_raw.push((slice, ident_name));
                    }
                }

                // Collect candidate tag properties on the object literal.
                let mut prop_candidates = Vec::new();
                for prop in &obj.properties {
                    let ObjectPropertyKind::ObjectProperty(p) = prop else { continue };
                    let key = match &p.key {
                        PropertyKey::StaticIdentifier(id) => id.name.as_str(),
                        PropertyKey::StringLiteral(s) => match s.value.as_str() {
                            Some(v) => v,
                            None => continue,
                        },
                        _ => continue,
                    };
                    if !TAG_PROPS.contains(&key) {
                        continue;
                    }
                    // Reject if handler.<key> is ever mutated in this file.
                    if is_property_mutated(semantic, id.symbol_id.get(), key) {
                        return None;
                    }
                    let val_expr = match &p.value {
                        Expression::StringLiteral(s) => RawTagExpr::Literal(s.value.as_str()?.to_owned()),
                        Expression::TemplateLiteral(t) if t.expressions.is_empty() && t.quasis.len() == 1 => {
                            let val = t.quasis[0].value.cooked.as_ref().and_then(|c| c.as_str()).map(str::to_owned)?;
                            RawTagExpr::Literal(val)
                        }
                        Expression::Identifier(ref_id) => RawTagExpr::Ident(ref_id.name.to_string()),
                        Expression::StaticMemberExpression(mem) => {
                            let Expression::Identifier(obj_id) = &mem.object else { continue };
                            RawTagExpr::Member(obj_id.name.to_string(), mem.property.name.to_string())
                        }
                        _ => continue,
                    };
                    prop_candidates.push((key.to_string(), val_expr));
                }

                return Some((local_name, base_local, ann_start, ann_end, type_args_raw, prop_candidates));
            }
        }
        None
    })??;

    let (var_name, base_local, ann_start, ann_end, type_args_raw, prop_candidates) = raw;
    let (types_file, base_type_name) = resolve_imported_symbol(program, file, &base_local).unwrap_or_else(|| (file, base_local.clone()));

    // Pick the first tag property whose declared type on `(types_file, base_type_name)` is widened `string`.
    let mut chosen: Option<(String, String, TagSource)> = None;
    for (prop_name, raw_expr) in prop_candidates {
        if check_tag_prop_decl(program, types_file, &base_type_name, &prop_name, &mut BTreeSet::new()) != TagPropDecl::WidenedString {
            continue;
        }
        let Some((literal, source)) = resolve_tag_expr(program, file, &raw_expr) else {
            // A widened tag property whose value is mutable or non-constant disqualifies this handler!
            return None;
        };
        chosen = Some((prop_name, literal, source));
        break;
    }
    let (tag_prop, tag_literal, tag_source) = chosen?;

    let mut type_args = Vec::with_capacity(type_args_raw.len());
    for (raw_text, ident_name) in type_args_raw {
        let canonical = ident_name.and_then(|n| {
            resolve_imported_symbol(program, file, &n).or_else(|| has_local_type_decl(program, file, &n).then_some((file, n)))
        });
        type_args.push(ResolvedTypeArg { raw: raw_text, canonical });
    }

    Some(HandlerInfo { file, var_name, ann_start, ann_end, types_file, base_type_name, type_args, tag_prop, tag_literal, tag_source })
}

enum RawTagExpr {
    Literal(String),
    Ident(String),
    Member(String, String),
}

fn find_local_export_name(ast: &AstProgram<'_>, export_name: &str) -> Option<String> {
    for stmt in &ast.body {
        match stmt {
            Statement::ExportDeclaration(e) => {
                if let Declaration::VariableDeclaration(v) = &e.declaration {
                    for d in &v.declarations {
                        if let BindingPattern::BindingIdentifier(id) = &d.id
                            && id.name.as_str() == export_name
                        {
                            return Some(id.name.to_string());
                        }
                    }
                }
            }
            Statement::ExportNamedDeclaration(e) => {
                for spec in &e.specifiers {
                    if module_export_name(&spec.exported).as_deref() == Some(export_name) {
                        return module_export_name(&spec.local);
                    }
                }
            }
            Statement::ExportDefaultDeclaration(e) if export_name == "default" => {
                if let oxc_ast::ast::ExportDefaultDeclarationKind::Identifier(id) = &e.declaration {
                    return Some(id.name.to_string());
                }
            }
            _ => {}
        }
    }
    None
}

fn is_property_mutated(semantic: &Semantic<'_>, sym: Option<oxc_semantic::SymbolId>, prop_name: &str) -> bool {
    let Some(sym_id) = sym else { return false };
    let scoping = semantic.scoping();
    let nodes = semantic.nodes();
    for reference in scoping.get_resolved_references(sym_id) {
        if reference.is_write() {
            return true;
        }
        let parent_id = nodes.parent_id(reference.node_id());
        if let oxc_ast::AstKind::StaticMemberExpression(mem) = nodes.get_node(parent_id).kind()
            && mem.property.name.as_str() == prop_name
        {
            let gp = nodes.parent_id(parent_id);
            if matches!(nodes.get_node(gp).kind(), oxc_ast::AstKind::AssignmentExpression(_) | oxc_ast::AstKind::UpdateExpression(_)) {
                return true;
            }
        }
    }
    false
}

fn has_local_type_decl(program: &Program, file: FileId, name: &str) -> bool {
    let Some(text) = program.snapshot.text(&program.files[file].path) else { return false };
    with_semantic(&program.files[file].path, text, |ast, _| {
        ast.body.iter().any(|stmt| match stmt {
            Statement::TSTypeAliasDeclaration(t) => t.id.name.as_str() == name,
            Statement::TSInterfaceDeclaration(i) => i.id.name.as_str() == name,
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::TSTypeAliasDeclaration(t) => t.id.name.as_str() == name,
                Declaration::TSInterfaceDeclaration(i) => i.id.name.as_str() == name,
                _ => false,
            },
            _ => false,
        })
    })
    .unwrap_or(false)
}

/// Inspect `(file, type_name)` to determine whether `prop_name` is declared as widened `string`.
fn check_tag_prop_decl(
    program: &Program,
    file: FileId,
    type_name: &str,
    prop_name: &str,
    visited: &mut BTreeSet<(FileId, String)>,
) -> TagPropDecl {
    if !visited.insert((file, type_name.to_string())) {
        return TagPropDecl::Absent;
    }
    let Some(text) = program.snapshot.text(&program.files[file].path) else {
        return TagPropDecl::Absent;
    };
    let path = &program.files[file].path;
    let found = with_semantic(path, text, |ast, _| {
        for stmt in &ast.body {
            match stmt {
                Statement::TSTypeAliasDeclaration(t) if t.id.name.as_str() == type_name => {
                    return Some(inspect_ts_type_for_prop(&t.type_annotation, prop_name));
                }
                Statement::TSInterfaceDeclaration(i) if i.id.name.as_str() == type_name => {
                    return Some(inspect_interface_for_prop(i, prop_name));
                }
                Statement::ExportDeclaration(e) => match &e.declaration {
                    Declaration::TSTypeAliasDeclaration(t) if t.id.name.as_str() == type_name => {
                        return Some(inspect_ts_type_for_prop(&t.type_annotation, prop_name));
                    }
                    Declaration::TSInterfaceDeclaration(i) if i.id.name.as_str() == type_name => {
                        return Some(inspect_interface_for_prop(i, prop_name));
                    }
                    _ => {}
                },
                _ => {}
            }
        }
        None
    })
    .flatten();

    let Some((direct, refs)) = found else {
        return TagPropDecl::Absent;
    };
    if direct == TagPropDecl::Narrowed {
        return TagPropDecl::Narrowed;
    }
    let mut best = direct;
    for ref_name in refs {
        let (target_file, target_name) = resolve_imported_symbol(program, file, &ref_name).unwrap_or((file, ref_name));
        let sub = check_tag_prop_decl(program, target_file, &target_name, prop_name, visited);
        if sub == TagPropDecl::Narrowed {
            return TagPropDecl::Narrowed;
        }
        if sub == TagPropDecl::WidenedString {
            best = TagPropDecl::WidenedString;
        }
    }
    best
}

fn inspect_interface_for_prop(iface: &TSInterfaceDeclaration<'_>, prop_name: &str) -> (TagPropDecl, Vec<String>) {
    let mut direct = TagPropDecl::Absent;
    for sig in &iface.body.body {
        if let oxc_ast::ast::TSSignature::TSPropertySignature(p) = sig
            && prop_key_matches(&p.key, prop_name)
            && let Some(ann) = &p.type_annotation
        {
            direct =
                if matches!(ann.type_annotation, TSType::TSStringKeyword(_)) { TagPropDecl::WidenedString } else { TagPropDecl::Narrowed };
        }
    }
    let mut refs = Vec::new();
    for heritage in &iface.extends {
        if let TSTypeName::IdentifierReference(id) = &heritage.type_name {
            refs.push(id.name.to_string());
        }
    }
    (direct, refs)
}

fn inspect_ts_type_for_prop(ty: &TSType<'_>, prop_name: &str) -> (TagPropDecl, Vec<String>) {
    match ty {
        TSType::TSParenthesizedType(p) => inspect_ts_type_for_prop(&p.type_annotation, prop_name),
        TSType::TSTypeLiteral(lit) => {
            for sig in &lit.members {
                if let oxc_ast::ast::TSSignature::TSPropertySignature(p) = sig
                    && prop_key_matches(&p.key, prop_name)
                    && let Some(ann) = &p.type_annotation
                {
                    let decl = if matches!(ann.type_annotation, TSType::TSStringKeyword(_)) {
                        TagPropDecl::WidenedString
                    } else {
                        TagPropDecl::Narrowed
                    };
                    return (decl, Vec::new());
                }
            }
            (TagPropDecl::Absent, Vec::new())
        }
        TSType::TSTypeReference(r) => {
            if let TSTypeName::IdentifierReference(id) = &r.type_name {
                (TagPropDecl::Absent, vec![id.name.to_string()])
            } else {
                (TagPropDecl::Absent, Vec::new())
            }
        }
        TSType::TSIntersectionType(inter) => {
            let mut best = TagPropDecl::Absent;
            let mut refs = Vec::new();
            for branch in &inter.types {
                let (d, r) = inspect_ts_type_for_prop(branch, prop_name);
                if d == TagPropDecl::Narrowed {
                    return (TagPropDecl::Narrowed, Vec::new());
                }
                if d == TagPropDecl::WidenedString {
                    best = TagPropDecl::WidenedString;
                }
                refs.extend(r);
            }
            (best, refs)
        }
        _ => (TagPropDecl::Absent, Vec::new()),
    }
}

fn prop_key_matches(key: &PropertyKey<'_>, expected: &str) -> bool {
    match key {
        PropertyKey::StaticIdentifier(id) => id.name.as_str() == expected,
        PropertyKey::StringLiteral(s) => s.value.as_str() == Some(expected),
        _ => false,
    }
}

fn resolve_tag_expr(program: &Program, from_file: FileId, expr: &RawTagExpr) -> Option<(String, TagSource)> {
    match expr {
        RawTagExpr::Literal(s) => Some((s.clone(), TagSource::InlineLiteral(s.clone()))),
        RawTagExpr::Ident(name) => {
            if let Some((const_file, export_name)) = resolve_imported_symbol(program, from_file, name) {
                let lit = resolve_const_string_export(program, const_file, &export_name, None)?;
                Some((lit, TagSource::ImportedConst { const_file, export_name, member: None }))
            } else {
                // Local const in handler file: inline its literal in `types_file`.
                let lit = resolve_local_const_string(program, from_file, name, None)?;
                Some((lit.clone(), TagSource::InlineLiteral(lit)))
            }
        }
        RawTagExpr::Member(obj_name, prop) => {
            if let Some((const_file, export_name)) = resolve_imported_symbol(program, from_file, obj_name) {
                let lit = resolve_const_string_export(program, const_file, &export_name, Some(prop))?;
                Some((lit, TagSource::ImportedConst { const_file, export_name, member: Some(prop.clone()) }))
            } else {
                let lit = resolve_local_const_string(program, from_file, obj_name, Some(prop))?;
                Some((lit.clone(), TagSource::InlineLiteral(lit)))
            }
        }
    }
}

fn resolve_const_string_export(program: &Program, file: FileId, export_name: &str, member: Option<&str>) -> Option<String> {
    let text = program.snapshot.text(&program.files[file].path)?;
    let local = with_semantic(&program.files[file].path, text, |ast, _| find_local_export_name(ast, export_name))??;
    resolve_local_const_string(program, file, &local, member)
}

/// Resolve a `const` string literal binding (rejecting `let`/`var` and widened `: string` annotations).
fn resolve_local_const_string(program: &Program, file: FileId, local_name: &str, member: Option<&str>) -> Option<String> {
    let text = program.snapshot.text(&program.files[file].path)?;
    with_semantic(&program.files[file].path, text, |ast, semantic| {
        for stmt in &ast.body {
            let var_decl = match stmt {
                Statement::VariableDeclaration(v) => v.as_ref(),
                Statement::ExportDeclaration(e) => match &e.declaration {
                    Declaration::VariableDeclaration(v) => v.as_ref(),
                    _ => continue,
                },
                _ => continue,
            };
            for declarator in &var_decl.declarations {
                let BindingPattern::BindingIdentifier(id) = &declarator.id else { continue };
                if id.name.as_str() != local_name {
                    continue;
                }
                // Reject mutable `let`/`var` or any mutation.
                if var_decl.kind != VariableDeclarationKind::Const || is_binding_mutated(semantic, id.symbol_id.get()) {
                    return None;
                }
                // Reject explicit widened `: string` annotation (which breaks literal `typeof`).
                if let Some(ann) = &declarator.type_annotation
                    && matches!(ann.type_annotation, TSType::TSStringKeyword(_))
                {
                    return None;
                }
                let init = declarator.init.as_ref()?;
                return match member {
                    None => extract_const_string_expr(init),
                    Some(prop) => {
                        // Object member must be `as const` so `typeof OBJ.PROP` keeps literal type.
                        let Expression::TSAsExpression(as_expr) = init else { return None };
                        let TSType::TSTypeReference(r) = &as_expr.type_annotation else { return None };
                        let TSTypeName::IdentifierReference(tn) = &r.type_name else { return None };
                        if tn.name.as_str() != "const" {
                            return None;
                        }
                        let Expression::ObjectExpression(obj) = &as_expr.expression else { return None };
                        for p in &obj.properties {
                            let ObjectPropertyKind::ObjectProperty(op) = p else { continue };
                            if prop_key_matches(&op.key, prop) {
                                return extract_const_string_expr(&op.value);
                            }
                        }
                        None
                    }
                };
            }
        }
        None
    })?
}

fn extract_const_string_expr(expr: &Expression<'_>) -> Option<String> {
    match expr {
        Expression::StringLiteral(s) => s.value.as_str().map(str::to_owned),
        Expression::TemplateLiteral(t) if t.expressions.is_empty() && t.quasis.len() == 1 => {
            t.quasis[0].value.cooked.as_ref().and_then(|c| c.as_str()).map(str::to_owned)
        }
        Expression::TSAsExpression(as_expr) => {
            if let TSType::TSTypeReference(r) = &as_expr.type_annotation
                && let TSTypeName::IdentifierReference(tn) = &r.type_name
                && tn.name.as_str() == "const"
            {
                return extract_const_string_expr(&as_expr.expression);
            }
            None
        }
        Expression::ParenthesizedExpression(p) => extract_const_string_expr(&p.expression),
        _ => None,
    }
}

/// Build all uniquely-matched paired registry contract systems grouped by shared `types_file`.
fn build_systems(program: &Program) -> Vec<ContractSystem> {
    let registries = extract_candidate_registries(program);
    if registries.len() < 2 {
        return Vec::new();
    }

    // Group candidate registries by `(types_file, tag_prop)`.
    let mut groups: BTreeMap<(FileId, String), Vec<usize>> = BTreeMap::new();
    for (idx, reg) in registries.iter().enumerate() {
        groups.entry((reg.types_file, reg.tag_prop.clone())).or_default().push(idx);
    }

    let mut systems = Vec::new();
    for ((types_file, tag_prop), indices) in groups {
        if indices.len() < 2 {
            continue;
        }
        // Compute all valid uniquely-matched registry pairs `(i, j)`.
        let mut valid_pairs: Vec<(usize, usize, Vec<usize>)> = Vec::new();
        for a_pos in 0..indices.len() {
            for b_pos in (a_pos + 1)..indices.len() {
                let i = indices[a_pos];
                let j = indices[b_pos];
                if let Some(matching) = match_registry_pair(&registries[i], &registries[j]) {
                    valid_pairs.push((i, j, matching));
                }
            }
        }
        if valid_pairs.is_empty() {
            continue;
        }
        // Each registry may participate in at most one paired direction (reject ambiguous pairings).
        let mut degree: BTreeMap<usize, usize> = BTreeMap::new();
        for &(i, j, _) in &valid_pairs {
            *degree.entry(i).or_default() += 1;
            *degree.entry(j).or_default() += 1;
        }
        let mut raw_dirs: Vec<(RawRegistry, RawRegistry, Vec<usize>)> = Vec::new();
        for (i, j, matching) in valid_pairs {
            if degree[&i] != 1 || degree[&j] != 1 {
                continue;
            }
            let (send, read, send_to_read) = orient_direction(program, &registries[i], &registries[j], matching);
            raw_dirs.push((send, read, send_to_read));
        }
        if raw_dirs.is_empty() {
            continue;
        }
        raw_dirs.sort_by(|a, b| {
            (program.files[a.0.file].path.as_str(), a.0.var_name.as_str())
                .cmp(&(program.files[b.0.file].path.as_str(), b.0.var_name.as_str()))
        });
        let directions = finalize_directions(program, raw_dirs);
        systems.push(ContractSystem { types_file, tag_prop, directions });
    }
    systems
}

/// Prove a unique perfect bipartite matching between `a` and `b`, returning `match_a[i] = j`.
fn match_registry_pair(a: &RawRegistry, b: &RawRegistry) -> Option<Vec<usize>> {
    let n = a.handlers.len();
    if n < MIN_PAIRS || b.handlers.len() != n {
        return None;
    }
    // Base handler role types must be disjoint (sender/replacer vs receiver/reviver).
    let a_bases: BTreeSet<&str> = a.handlers.iter().map(|h| h.base_type_name.as_str()).collect();
    let b_bases: BTreeSet<&str> = b.handlers.iter().map(|h| h.base_type_name.as_str()).collect();
    if !a_bases.is_disjoint(&b_bases) {
        return None;
    }
    // Handlers must not share the exact same underlying handler declaration.
    let a_decls: BTreeSet<(FileId, &str)> = a.handlers.iter().map(|h| (h.file, h.var_name.as_str())).collect();
    let b_decls: BTreeSet<(FileId, &str)> = b.handlers.iter().map(|h| (h.file, h.var_name.as_str())).collect();
    if !a_decls.is_disjoint(&b_decls) {
        return None;
    }

    let contract_arg_a = detect_contract_arg_index(&a.handlers);
    let contract_arg_b = detect_contract_arg_index(&b.handlers);

    let mut adj = vec![vec![false; n]; n];
    for (i, ha) in a.handlers.iter().enumerate() {
        for (j, hb) in b.handlers.iter().enumerate() {
            if ha.tag_literal != hb.tag_literal {
                continue;
            }
            if let (Some(ka), Some(kb)) = (contract_arg_a, contract_arg_b) {
                let (Some(ta), Some(tb)) = (ha.type_args.get(ka), hb.type_args.get(kb)) else { continue };
                if !type_args_compatible(ta, tb) {
                    continue;
                }
            }
            adj[i][j] = true;
        }
    }
    unique_perfect_matching(&adj)
}

/// Find the generic type-argument position representing the per-handler payload/contract type
/// (distinct from any registry-wide context type that stays constant across all handlers).
fn detect_contract_arg_index(handlers: &[HandlerInfo]) -> Option<usize> {
    let min_args = handlers.iter().map(|h| h.type_args.len()).min().unwrap_or(0);
    if min_args == 0 {
        return None;
    }
    for pos in 0..min_args {
        let distinct: BTreeSet<String> = handlers
            .iter()
            .map(|h| match &h.type_args[pos].canonical {
                Some((f, name)) => format!("{f}:{name}"),
                None => h.type_args[pos].raw.clone(),
            })
            .collect();
        if distinct.len() > 1 {
            return Some(pos);
        }
    }
    Some(0)
}

fn type_args_compatible(a: &ResolvedTypeArg, b: &ResolvedTypeArg) -> bool {
    match (&a.canonical, &b.canonical) {
        (Some(ca), Some(cb)) => ca == cb,
        _ => a.raw == b.raw,
    }
}

/// Kuhn's augmenting-path bipartite matching + uniqueness proof:
/// finds a perfect matching of size `n`, then removes each matched edge in turn and confirms
/// no alternate perfect matching exists.
pub(crate) fn unique_perfect_matching(adj: &[Vec<bool>]) -> Option<Vec<usize>> {
    let n = adj.len();
    if n == 0 || adj.iter().any(|row| row.len() != n) {
        return None;
    }
    let matching = find_perfect_matching(adj, None)?;
    // Uniqueness proof: forbid each matched edge `(i, matching[i])` in turn.
    for (i, &j) in matching.iter().enumerate() {
        if find_perfect_matching(adj, Some((i, j))).is_some() {
            return None;
        }
    }
    Some(matching)
}

fn find_perfect_matching(adj: &[Vec<bool>], forbidden: Option<(usize, usize)>) -> Option<Vec<usize>> {
    let n = adj.len();
    let mut match_right: Vec<Option<usize>> = vec![None; n];
    for left in 0..n {
        let mut seen = vec![false; n];
        if !augment(left, adj, forbidden, &mut seen, &mut match_right) {
            return None;
        }
    }
    let mut match_left = vec![0usize; n];
    for (right, slot) in match_right.into_iter().enumerate() {
        match_left[slot?] = right;
    }
    Some(match_left)
}

fn augment(
    left: usize,
    adj: &[Vec<bool>],
    forbidden: Option<(usize, usize)>,
    seen: &mut [bool],
    match_right: &mut [Option<usize>],
) -> bool {
    for right in 0..adj.len() {
        if !adj[left][right] || seen[right] || forbidden == Some((left, right)) {
            continue;
        }
        seen[right] = true;
        if match_right[right].is_none() || augment(match_right[right].unwrap(), adj, forbidden, seen, match_right) {
            match_right[right] = Some(left);
            return true;
        }
    }
    false
}

fn role_score(reg: &RawRegistry) -> i32 {
    let mut score = 0i32;
    let check = |s: &str, sc: &mut i32| {
        let lower = s.to_ascii_lowercase();
        if SEND_TOKENS.iter().any(|t| lower.contains(t)) {
            *sc += 2;
        }
        if READ_TOKENS.iter().any(|t| lower.contains(t)) {
            *sc -= 2;
        }
    };
    check(&reg.var_name, &mut score);
    for h in &reg.handlers {
        check(&h.base_type_name, &mut score);
        check(&h.var_name, &mut score);
    }
    score
}

fn orient_direction(program: &Program, a: &RawRegistry, b: &RawRegistry, a_to_b: Vec<usize>) -> (RawRegistry, RawRegistry, Vec<usize>) {
    let sa = role_score(a);
    let sb = role_score(b);
    let a_is_send = if sa != sb {
        sa > sb
    } else {
        (program.files[a.file].path.as_str(), a.var_name.as_str()) <= (program.files[b.file].path.as_str(), b.var_name.as_str())
    };
    if a_is_send {
        (a.clone(), b.clone(), a_to_b)
    } else {
        let mut b_to_a = vec![0usize; a_to_b.len()];
        for (ai, bi) in a_to_b.into_iter().enumerate() {
            b_to_a[bi] = ai;
        }
        (b.clone(), a.clone(), b_to_a)
    }
}

fn finalize_directions(program: &Program, raw_dirs: Vec<(RawRegistry, RawRegistry, Vec<usize>)>) -> Vec<MatchedDirection> {
    let mut used_dir_keys = BTreeSet::new();
    let mut var_name_counts: BTreeMap<String, usize> = BTreeMap::new();
    for (s, r, _) in &raw_dirs {
        *var_name_counts.entry(s.var_name.clone()).or_default() += 1;
        *var_name_counts.entry(r.var_name.clone()).or_default() += 1;
    }
    let mut used_seq_keys = BTreeSet::new();
    let mut out = Vec::with_capacity(raw_dirs.len());

    for (dir_idx, (send, read, send_to_read)) in raw_dirs.into_iter().enumerate() {
        let base_dir = derive_direction_key(program.files[send.file].path.as_str(), program.files[read.file].path.as_str(), dir_idx);
        let dir_key = unique_key(&mut used_dir_keys, &base_dir);

        let mut used_entries = BTreeSet::new();
        let mut pairs = Vec::with_capacity(send.handlers.len());
        let mut send_order = vec![String::new(); send.handlers.len()];
        let mut read_order = vec![String::new(); read.handlers.len()];
        for (si, &ri) in send_to_read.iter().enumerate() {
            let stem = derive_entry_key(&send.handlers[si], &read.handlers[ri], si);
            let entry_key = unique_key(&mut used_entries, &stem);
            send_order[si] = entry_key.clone();
            read_order[ri] = entry_key.clone();
            pairs.push(MatchedPair { entry_key, send_idx: si, read_idx: ri });
        }

        let send_seq_base =
            if var_name_counts.get(&send.var_name).copied().unwrap_or(0) == 1 { send.var_name.clone() } else { format!("{dir_key}Send") };
        let read_seq_base =
            if var_name_counts.get(&read.var_name).copied().unwrap_or(0) == 1 { read.var_name.clone() } else { format!("{dir_key}Read") };
        let send_seq_key = unique_key(&mut used_seq_keys, &send_seq_base);
        let read_seq_key = unique_key(&mut used_seq_keys, &read_seq_base);

        out.push(MatchedDirection { dir_key, send, read, send_seq_key, read_seq_key, pairs, send_order, read_order });
    }
    out
}

fn derive_direction_key(send_path: &str, read_path: &str, index: usize) -> String {
    fn segs(p: &str) -> Vec<&str> {
        let mut parts: Vec<&str> = p.split('/').collect();
        parts.pop(); // drop filename
        parts
    }
    let a = segs(send_path);
    let b = segs(read_path);
    // Prefer the deepest shared directory name (e.g. `request`, `response`) that differs from generic `src`.
    if let (Some(la), Some(lb)) = (a.last(), b.last())
        && la == lb
        && !matches!(*la, "src" | "lib" | "values" | "handlers" | "registry" | "registries")
    {
        return sanitize_ident(la, "direction");
    }
    for seg in a.iter().rev() {
        if b.contains(seg) && !matches!(*seg, "src" | "lib" | "packages" | "values") {
            return sanitize_ident(seg, "direction");
        }
    }
    format!("direction{}", index + 1)
}

fn derive_entry_key(send: &HandlerInfo, read: &HandlerInfo, index: usize) -> String {
    for name in [&send.var_name, &read.var_name] {
        for suffix in ROLE_SUFFIXES {
            if let Some(stem) = name.strip_suffix(suffix)
                && !stem.is_empty()
            {
                return sanitize_ident(stem, &format!("entry{}", index + 1));
            }
        }
    }
    sanitize_ident(&send.var_name, &format!("entry{}", index + 1))
}

fn sanitize_ident(raw: &str, fallback: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut cap_next = false;
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' || ch == '$' {
            if out.is_empty() && ch.is_ascii_digit() {
                out.push('_');
            }
            if cap_next {
                out.push(ch.to_ascii_uppercase());
                cap_next = false;
            } else {
                out.push(ch);
            }
        } else if !out.is_empty() {
            cap_next = true;
        }
    }
    if out.is_empty() { fallback.to_string() } else { out }
}

fn unique_key(used: &mut BTreeSet<String>, base: &str) -> String {
    if used.insert(base.to_string()) {
        return base.to_string();
    }
    for n in 2..=999 {
        let cand = format!("{base}{n}");
        if used.insert(cand.clone()) {
            return cand;
        }
    }
    let cand = format!("{base}_contract");
    used.insert(cand.clone());
    cand
}

/// Synthesize edits across `types_file`, all handler modules, and all registry modules, then
/// verify zero runtime AST changes, exact element order preservation, and 0 new TS 7.1 errors.
fn synthesize_system(program: &Program, sys: &ContractSystem) -> Option<RewriteCandidate> {
    let types_text = program.snapshot.text(&program.files[sys.types_file].path)?;
    let nl = newline(types_text);

    let mut used_types_idents = BTreeSet::new();
    let builtins_name = fresh_ident(&used_types_idents, types_text, "Builtins");
    used_types_idents.insert(builtins_name.clone());
    let sequences_name = fresh_ident(&used_types_idents, types_text, "Sequences");
    used_types_idents.insert(sequences_name.clone());
    let order_helper = fresh_ident(&used_types_idents, types_text, "RegistryOrder");
    used_types_idents.insert(order_helper.clone());
    let seq_helper = fresh_ident(&used_types_idents, types_text, "RegistrySequence");
    used_types_idents.insert(seq_helper.clone());

    // Collect external constant files and external type-argument declarations to `import type` into `types_file`.
    let mut const_ns: BTreeMap<FileId, String> = BTreeMap::new();
    let mut extra_type_imports: BTreeMap<FileId, BTreeSet<String>> = BTreeMap::new();
    for dir in &sys.directions {
        for pair in &dir.pairs {
            for handler in [&dir.send.handlers[pair.send_idx], &dir.read.handlers[pair.read_idx]] {
                if let TagSource::ImportedConst { const_file, .. } = &handler.tag_source
                    && *const_file != sys.types_file
                    && !const_ns.contains_key(const_file)
                {
                    let ns = fresh_ident(&used_types_idents, types_text, "P");
                    used_types_idents.insert(ns.clone());
                    const_ns.insert(*const_file, ns);
                }
                for arg in &handler.type_args {
                    if let Some((decl_file, decl_name)) = &arg.canonical
                        && *decl_file != sys.types_file
                        && !is_type_already_imported(program, sys.types_file, *decl_file, decl_name)
                    {
                        extra_type_imports.entry(*decl_file).or_default().insert(decl_name.clone());
                    }
                }
            }
        }
    }

    let mut edits_by_file: BTreeMap<FileId, Vec<(u32, u32, String)>> = BTreeMap::new();

    // 1. Edits for `types_file`: type-only imports + `RegistryOrder` / `RegistrySequence` + `Builtins` + `Sequences`.
    let mut header_imports = String::new();
    for (&const_file, ns) in &const_ns {
        let spec = relative_spec(program, sys.types_file, const_file);
        header_imports.push_str(&format!("import type * as {ns} from '{spec}'{nl}"));
    }
    for (&decl_file, names) in &extra_type_imports {
        let spec = relative_spec(program, sys.types_file, decl_file);
        let list: Vec<&str> = names.iter().map(String::as_str).collect();
        header_imports.push_str(&format!("import type {{ {} }} from '{spec}'{nl}", list.join(", ")));
    }
    if !header_imports.is_empty() {
        let ins = import_insert_offset(program, sys.types_file, types_text);
        let prefix = if ins > 0 && !types_text[..ins].ends_with('\n') { nl } else { "" };
        edits_by_file.entry(sys.types_file).or_default().push((ins as u32, ins as u32, format!("{prefix}{header_imports}")));
    }

    let multi_dir = sys.directions.len() > 1;
    let contract_block =
        build_types_contract_block(sys, &builtins_name, &sequences_name, &order_helper, &seq_helper, &const_ns, multi_dir, nl);
    let end_offset = types_text.len() as u32;
    let leading_nl = if types_text.ends_with("\n\n") || types_text.ends_with("\r\n\r\n") {
        ""
    } else if types_text.ends_with('\n') {
        nl
    } else {
        // Ensure a blank line before the contract block.
        if nl == "\r\n" { "\r\n\r\n" } else { "\n\n" }
    };
    edits_by_file.entry(sys.types_file).or_default().push((end_offset, end_offset, format!("{leading_nl}{contract_block}")));

    // 2. Edits for every handler file: replace type annotation + prune now-unused type imports + add `Builtins`.
    let mut handler_replacements_by_file: BTreeMap<FileId, Vec<(u32, u32, String)>> = BTreeMap::new();
    for dir in &sys.directions {
        for pair in &dir.pairs {
            for (handler, role) in [(&dir.send.handlers[pair.send_idx], "send"), (&dir.read.handlers[pair.read_idx], "read")] {
                let target_type = if multi_dir {
                    format!("{builtins_name}['{}']['{}']['{role}']", dir.dir_key, pair.entry_key)
                } else {
                    format!("{builtins_name}['{}']['{role}']", pair.entry_key)
                };
                handler_replacements_by_file.entry(handler.file).or_default().push((handler.ann_start, handler.ann_end, target_type));
            }
        }
    }
    for (h_file, reps) in handler_replacements_by_file {
        let spans: Vec<(u32, u32)> = reps.iter().map(|&(s, e, _)| (s, e)).collect();
        edits_by_file.entry(h_file).or_default().extend(reps);
        if h_file != sys.types_file {
            let import_edit = update_handler_type_import(program, h_file, sys.types_file, &builtins_name, &spans)?;
            if let Some(ed) = import_edit {
                edits_by_file.entry(h_file).or_default().push(ed);
            }
        }
    }

    // 3. Edits for every registry file: append ` satisfies Sequences['<key>']` + add `import type { Sequences }`.
    let mut registries_by_file: BTreeMap<FileId, Vec<(u32, String)>> = BTreeMap::new();
    for dir in &sys.directions {
        registries_by_file.entry(dir.send.file).or_default().push((dir.send.array_end, dir.send_seq_key.clone()));
        registries_by_file.entry(dir.read.file).or_default().push((dir.read.array_end, dir.read_seq_key.clone()));
    }
    for (r_file, items) in registries_by_file {
        for (arr_end, seq_key) in items {
            edits_by_file.entry(r_file).or_default().push((arr_end, arr_end, format!(" satisfies {sequences_name}['{seq_key}']")));
        }
        if r_file != sys.types_file
            && let Some(ed) = add_type_import(program, r_file, sys.types_file, &sequences_name)
        {
            edits_by_file.entry(r_file).or_default().push(ed);
        }
    }

    // 4. Materialize per-file texts and run post-synthesis soundness verification:
    //    (a) Oxc parse + exact array order preservation + stripped runtime AST equivalence
    //    (b) TS 7.1 (`tsrs`) zero new diagnostics proof across edited files & direct importers.
    let mut after_texts: BTreeMap<FileId, Arc<str>> = BTreeMap::new();
    let mut flat_edits: Vec<TextReplacement> = Vec::new();
    for (file, mut file_edits) in edits_by_file {
        file_edits.sort_by_key(|(s, e, _)| (*s, *e));
        let src = program.snapshot.text(&program.files[file].path)?;
        let slices: Vec<(u32, u32, &str)> = file_edits.iter().map(|(s, e, t)| (*s, *e, t.as_str())).collect();
        let after = apply_edits(src, &slices)?;
        if after.as_str() == src.as_ref() {
            continue;
        }
        after_texts.insert(file, Arc::<str>::from(after));
        for (start, end, text) in file_edits {
            flat_edits.push(TextReplacement { file, start, end, text });
        }
    }
    if flat_edits.is_empty() {
        return None;
    }

    if !verify_ast_runtime_equivalence_and_order(program, sys, &after_texts) {
        return None;
    }
    if !verify_tsrs_zero_new_errors(program, &after_texts) {
        return None;
    }

    // Place the primary registry's edits first so `Step.at` points at the finding's registry.
    let primary_file = sys.directions[0].send.file;
    flat_edits.sort_by_key(|e| (e.file != primary_file, e.file, e.start, e.end));

    let total_pairs: usize = sys.directions.iter().map(|d| d.pairs.len()).sum();
    let reg_count = sys.directions.len() * 2;
    let step = format!(
        "Pin {total_pairs} paired `{}` handlers across {reg_count} registries with `{builtins_name}` and `{sequences_name}` `satisfies` contracts (zero runtime changes)",
        sys.tag_prop
    );

    Some(RewriteCandidate {
        strategy: "registry-contract-satisfies",
        step,
        edits: flat_edits,
        text: Some(contract_block),
        cascading: false,
    })
}

#[allow(clippy::too_many_arguments)]
fn build_types_contract_block(
    sys: &ContractSystem,
    builtins_name: &str,
    sequences_name: &str,
    order_helper: &str,
    seq_helper: &str,
    const_ns: &BTreeMap<FileId, String>,
    multi_dir: bool,
    nl: &str,
) -> String {
    let mut out = String::new();
    out.push_str(&format!(
        "type {order_helper}<{nl}\
         \x20\x20Keys extends PropertyKey,{nl}\
         \x20\x20Order extends readonly Keys[],{nl}\
         \x20\x20Seen extends PropertyKey = never,{nl}\
         > = [Exclude<Keys, Order[number] | Seen>] extends [never]{nl}\
         \x20\x20? Order extends readonly [infer Head extends Keys, ...infer Tail extends readonly Keys[]]{nl}\
         \x20\x20\x20\x20? Head extends Seen{nl}\
         \x20\x20\x20\x20\x20\x20? never{nl}\
         \x20\x20\x20\x20\x20\x20: {order_helper}<Keys, Tail, Seen | Head> extends never{nl}\
         \x20\x20\x20\x20\x20\x20\x20\x20? never{nl}\
         \x20\x20\x20\x20\x20\x20\x20\x20: Order{nl}\
         \x20\x20\x20\x20: Order{nl}\
         \x20\x20: never{nl}{nl}"
    ));
    out.push_str(&format!(
        "type {seq_helper}<{nl}\
         \x20\x20Dir extends Record<string, {{ send: unknown; read: unknown }}>,{nl}\
         \x20\x20Role extends 'send' | 'read',{nl}\
         \x20\x20Order extends readonly (keyof Dir)[],{nl}\
         > = {order_helper}<keyof Dir, Order> extends never{nl}\
         \x20\x20? never{nl}\
         \x20\x20: {{ readonly [I in keyof Order]: Order[I] extends keyof Dir ? Dir[Order[I]][Role] : never }}{nl}{nl}"
    ));

    out.push_str(&format!("export type {builtins_name} = {{{nl}"));
    for dir in &sys.directions {
        let indent = if multi_dir {
            out.push_str(&format!("  {}: {{{nl}", dir.dir_key));
            "    "
        } else {
            "  "
        };
        for pair in &dir.pairs {
            let send_h = &dir.send.handlers[pair.send_idx];
            let read_h = &dir.read.handlers[pair.read_idx];
            let send_base = format_handler_base_type(send_h);
            let read_base = format_handler_base_type(read_h);
            let send_tag = format_tag_type(&send_h.tag_source, sys.types_file, const_ns);
            let read_tag = format_tag_type(&read_h.tag_source, sys.types_file, const_ns);
            let prop = &sys.tag_prop;
            out.push_str(&format!(
                "{indent}{}: {{{nl}\
                 {indent}  send: {send_base} & {{ {prop}: {send_tag} }}{nl}\
                 {indent}  read: {read_base} & {{ {prop}: {read_tag} }}{nl}\
                 {indent}}}{nl}",
                pair.entry_key
            ));
        }
        if multi_dir {
            out.push_str(&format!("  }}{nl}"));
        }
    }
    out.push_str(&format!("}}{nl}{nl}"));

    out.push_str(&format!("export type {sequences_name} = {{{nl}"));
    for dir in &sys.directions {
        let dir_ref = if multi_dir { format!("{builtins_name}['{}']", dir.dir_key) } else { builtins_name.to_string() };
        let send_tuple = format_key_tuple(&dir.send_order);
        let read_tuple = format_key_tuple(&dir.read_order);
        out.push_str(&format!("  {}: {seq_helper}<{dir_ref}, 'send', {send_tuple}>{nl}", dir.send_seq_key));
        out.push_str(&format!("  {}: {seq_helper}<{dir_ref}, 'read', {read_tuple}>{nl}", dir.read_seq_key));
    }
    out.push_str(&format!("}}{nl}"));
    out
}

fn format_handler_base_type(handler: &HandlerInfo) -> String {
    if handler.type_args.is_empty() {
        return handler.base_type_name.clone();
    }
    let args: Vec<String> = handler
        .type_args
        .iter()
        .map(|arg| match &arg.canonical {
            Some((_, name)) => name.clone(),
            None => arg.raw.clone(),
        })
        .collect();
    format!("{}<{}>", handler.base_type_name, args.join(", "))
}

fn format_tag_type(source: &TagSource, types_file: FileId, const_ns: &BTreeMap<FileId, String>) -> String {
    match source {
        TagSource::InlineLiteral(lit) => quote_ts_string(lit),
        TagSource::ImportedConst { const_file, export_name, member } => {
            let base = if *const_file == types_file {
                export_name.clone()
            } else if let Some(ns) = const_ns.get(const_file) {
                format!("{ns}.{export_name}")
            } else {
                return quote_ts_string(export_name);
            };
            match member {
                Some(m) => format!("typeof {base}.{m}"),
                None => format!("typeof {base}"),
            }
        }
    }
}

fn quote_ts_string(s: &str) -> String {
    let escaped = s.replace('\\', "\\\\").replace('\'', "\\'");
    format!("'{escaped}'")
}

fn format_key_tuple(keys: &[String]) -> String {
    let items: Vec<String> = keys.iter().map(|k| quote_ts_string(k)).collect();
    format!("readonly [{}]", items.join(", "))
}

fn relative_spec(program: &Program, from: FileId, to: FileId) -> String {
    let from_facts = &program.files[from];
    let style = from_facts
        .imports
        .iter()
        .find(|i| i.specifier.starts_with('.'))
        .or_else(|| {
            // If `from` has no relative imports yet, infer the package's extension convention from an importer.
            program
                .files
                .iter()
                .enumerate()
                .filter(|(idx, _)| program.imports.of(*idx).any(|(_, target, _)| target == from))
                .flat_map(|(_, facts)| facts.imports.iter())
                .find(|i| i.specifier.starts_with('.'))
        })
        .map_or("", |i| i.specifier.as_str());
    relative_path(&from_facts.path, &program.files[to].path, style)
}

fn relative_path(from: &RepoPath, to: &RepoPath, style: &str) -> String {
    let mut a: Vec<_> = from.as_str().split('/').collect();
    a.pop();
    let b: Vec<_> = to.as_str().split('/').collect();
    let same = a.iter().zip(&b).take_while(|(x, y)| x == y).count();
    let mut path = if same == a.len() { "./".into() } else { "../".repeat(a.len() - same) };
    path.push_str(&b[same..].join("/"));
    if let Some((stem, ext)) = path.rsplit_once('.')
        && matches!(ext, "ts" | "tsx" | "mts" | "cts" | "js" | "jsx" | "mjs" | "cjs")
    {
        if style.ends_with(".ts") || style.ends_with(".tsx") || style.ends_with(".mts") || style.ends_with(".cts") {
            return path;
        }
        let suffix = if style.ends_with(".js") || style.ends_with(".mjs") || style.ends_with(".cjs") {
            match ext {
                "mts" | "mjs" => ".mjs",
                "cts" | "cjs" => ".cjs",
                _ => ".js",
            }
        } else {
            ""
        };
        return format!("{stem}{suffix}");
    }
    path
}

fn is_type_already_imported(program: &Program, file: FileId, target_file: FileId, name: &str) -> bool {
    let Some(text) = program.snapshot.text(&program.files[file].path) else { return false };
    with_semantic(&program.files[file].path, text, |ast, _| {
        for stmt in &ast.body {
            let Statement::ImportDeclaration(decl) = stmt else { continue };
            let Some(src_spec) = decl.source.value.as_str() else { continue };
            if resolve_specifier(program, file, src_spec) != Some(target_file) {
                continue;
            }
            let Some(specs) = &decl.specifiers else { continue };
            for spec in specs {
                if let ImportDeclarationSpecifier::ImportSpecifier(s) = spec
                    && module_export_name(&s.imported).as_deref() == Some(name)
                    && s.local.name.as_str() == name
                {
                    return true;
                }
            }
        }
        false
    })
    .unwrap_or(false)
}

fn import_insert_offset(program: &Program, file: FileId, text: &str) -> usize {
    let path = &program.files[file].path;
    let last_import_end = with_semantic(path, text, |ast, _| {
        ast.body
            .iter()
            .filter_map(|stmt| match stmt {
                Statement::ImportDeclaration(d) => Some(d.span.end as usize),
                _ => None,
            })
            .max()
    })
    .flatten();
    if let Some(end) = last_import_end {
        // Advance past optional `;` and trailing newline on the import line.
        let rest = &text[end..];
        let mut advance = 0usize;
        for b in rest.bytes() {
            advance += 1;
            if b == b'\n' {
                break;
            }
            if !matches!(b, b' ' | b'\t' | b';' | b'\r') {
                return end;
            }
        }
        return end + advance;
    }
    header_insert_offset(text)
}

/// Update `h_file`'s import from `types_file`: remove type specifiers used ONLY inside `replaced_spans`
/// and ensure `builtins_name` is imported as type-only.
fn update_handler_type_import(
    program: &Program,
    h_file: FileId,
    types_file: FileId,
    builtins_name: &str,
    replaced_spans: &[(u32, u32)],
) -> Option<Option<(u32, u32, String)>> {
    let text = program.snapshot.text(&program.files[h_file].path)?;
    let path = &program.files[h_file].path;
    let nl = newline(text);

    let edit = with_semantic(path, text, |ast, semantic| {
        let scoping = semantic.scoping();
        let nodes = semantic.nodes();

        for stmt in &ast.body {
            let Statement::ImportDeclaration(decl) = stmt else { continue };
            let Some(src_spec) = decl.source.value.as_str() else { continue };
            if resolve_specifier(program, h_file, src_spec) != Some(types_file) {
                continue;
            }
            let Some(specs) = &decl.specifiers else { continue };
            let is_type_decl = decl.import_kind == ImportOrExportKind::Type;
            let mut kept: Vec<String> = Vec::new();
            let mut has_builtins = false;

            for spec in specs {
                let ImportDeclarationSpecifier::ImportSpecifier(s) = spec else {
                    // Preserve default or namespace specifier untouched.
                    let sp = spec.span();
                    kept.push(text[sp.start as usize..sp.end as usize].to_string());
                    continue;
                };
                if s.local.name.as_str() == builtins_name {
                    has_builtins = true;
                }
                let used_outside = s.local.symbol_id.get().is_some_and(|sym_id| {
                    scoping.get_resolved_references(sym_id).any(|r| {
                        let sp = nodes.get_node(r.node_id()).span();
                        !replaced_spans.iter().any(|&(rs, re)| sp.start >= rs && sp.end <= re)
                    })
                });
                let is_type_spec = is_type_decl || s.import_kind == ImportOrExportKind::Type;
                if used_outside || (!is_type_spec && !all_refs_in_spans(semantic, s.local.symbol_id.get(), replaced_spans)) {
                    let sp = s.span();
                    kept.push(text[sp.start as usize..sp.end as usize].to_string());
                }
            }

            if !has_builtins {
                if is_type_decl {
                    kept.push(builtins_name.to_string());
                } else {
                    kept.push(format!("type {builtins_name}"));
                }
            }
            let src_raw = &text[decl.source.span.start as usize..decl.source.span.end as usize];
            let semi = if text[decl.span.start as usize..decl.span.end as usize].trim_end().ends_with(';') { ";" } else { "" };
            let replacement = if is_type_decl {
                format!("import type {{ {} }} from {src_raw}{semi}", kept.join(", "))
            } else if kept.len() == 1 && kept[0] == format!("type {builtins_name}") {
                format!("import type {{ {builtins_name} }} from {src_raw}{semi}")
            } else {
                format!("import {{ {} }} from {src_raw}{semi}", kept.join(", "))
            };
            return Some((decl.span.start, decl.span.end, replacement));
        }

        // No existing import from `types_file`: insert a fresh `import type`.
        let ins = import_insert_offset(program, h_file, text);
        let spec = relative_spec(program, h_file, types_file);
        let prefix = if ins > 0 && !text[..ins].ends_with('\n') { nl } else { "" };
        Some((ins as u32, ins as u32, format!("{prefix}import type {{ {builtins_name} }} from '{spec}'{nl}")))
    })?;
    Some(edit)
}

fn all_refs_in_spans(semantic: &Semantic<'_>, sym: Option<oxc_semantic::SymbolId>, spans: &[(u32, u32)]) -> bool {
    let Some(sym_id) = sym else { return false };
    let scoping = semantic.scoping();
    let nodes = semantic.nodes();
    let mut saw_any = false;
    for r in scoping.get_resolved_references(sym_id) {
        saw_any = true;
        let sp = nodes.get_node(r.node_id()).span();
        if !spans.iter().any(|&(rs, re)| sp.start >= rs && sp.end <= re) {
            return false;
        }
    }
    saw_any
}

/// Add `type_name` to an existing `import type` from `types_file` or insert a fresh `import type` line.
fn add_type_import(program: &Program, file: FileId, types_file: FileId, type_name: &str) -> Option<(u32, u32, String)> {
    let text = program.snapshot.text(&program.files[file].path)?;
    let path = &program.files[file].path;
    let nl = newline(text);

    with_semantic(path, text, |ast, _| {
        for stmt in &ast.body {
            let Statement::ImportDeclaration(decl) = stmt else { continue };
            if decl.import_kind != ImportOrExportKind::Type {
                continue;
            }
            let Some(src_spec) = decl.source.value.as_str() else { continue };
            if resolve_specifier(program, file, src_spec) != Some(types_file) {
                continue;
            }
            let Some(specs) = &decl.specifiers else { continue };
            let mut names = Vec::new();
            let mut has_named = false;
            for spec in specs {
                if let ImportDeclarationSpecifier::ImportSpecifier(s) = spec {
                    has_named = true;
                    if s.local.name.as_str() == type_name {
                        return None;
                    }
                    let sp = s.span();
                    names.push(text[sp.start as usize..sp.end as usize].to_string());
                } else {
                    return None;
                }
            }
            if !has_named {
                continue;
            }
            names.push(type_name.to_string());
            let src_raw = &text[decl.source.span.start as usize..decl.source.span.end as usize];
            let semi = if text[decl.span.start as usize..decl.span.end as usize].trim_end().ends_with(';') { ";" } else { "" };
            return Some((decl.span.start, decl.span.end, format!("import type {{ {} }} from {src_raw}{semi}", names.join(", "))));
        }

        let ins = import_insert_offset(program, file, text);
        let spec = relative_spec(program, file, types_file);
        let prefix = if ins > 0 && !text[..ins].ends_with('\n') { nl } else { "" };
        Some((ins as u32, ins as u32, format!("{prefix}import type {{ {type_name} }} from '{spec}'{nl}")))
    })?
}

/// Verify on the parsed Oxc ASTs that:
/// 1. Every edited file parses with 0 errors.
/// 2. Every registry array keeps the exact same element identifiers in exact position-by-position order.
/// 3. Stripping TypeScript type-only declarations/annotations/imports/`satisfies` produces identical runtime AST skeletons.
fn verify_ast_runtime_equivalence_and_order(program: &Program, sys: &ContractSystem, after_texts: &BTreeMap<FileId, Arc<str>>) -> bool {
    for (&file, after) in after_texts {
        let path = &program.files[file].path;
        let Some(before) = program.snapshot.text(path) else { return false };
        let Some(before_skel) = runtime_ast_skeleton(path, before) else { return false };
        let Some(after_skel) = runtime_ast_skeleton(path, after) else { return false };
        if before_skel != after_skel {
            return false;
        }
    }
    for dir in &sys.directions {
        for reg in [&dir.send, &dir.read] {
            let path = &program.files[reg.file].path;
            let Some(after) = after_texts.get(&reg.file) else { return false };
            let Some(after_elems) = extract_array_elems_by_name(path, after, &reg.var_name) else {
                return false;
            };
            if after_elems != reg.elem_idents {
                return false;
            }
        }
    }
    true
}

fn extract_array_elems_by_name(path: &RepoPath, text: &str, var_name: &str) -> Option<Vec<String>> {
    with_semantic(path, text, |ast, _| {
        for stmt in &ast.body {
            let var_decl = match stmt {
                Statement::VariableDeclaration(v) => v.as_ref(),
                Statement::ExportDeclaration(e) => match &e.declaration {
                    Declaration::VariableDeclaration(v) => v.as_ref(),
                    _ => continue,
                },
                _ => continue,
            };
            for d in &var_decl.declarations {
                let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
                if id.name.as_str() != var_name {
                    continue;
                }
                let init = match d.init.as_ref()? {
                    Expression::TSSatisfiesExpression(s) => &s.expression,
                    other => other,
                };
                let Expression::ArrayExpression(arr) = init else { return None };
                let mut out = Vec::with_capacity(arr.elements.len());
                for elem in &arr.elements {
                    let ArrayExpressionElement::Identifier(ident) = elem else { return None };
                    out.push(ident.name.to_string());
                }
                return Some(out);
            }
        }
        None
    })?
}

/// Canonical runtime skeleton of a file after erasing type-only imports, type-only exports,
/// type declarations, variable type annotations, and `satisfies` wrappers.
fn runtime_ast_skeleton(path: &RepoPath, text: &str) -> Option<Vec<String>> {
    with_semantic(path, text, |ast, _| {
        let mut items = Vec::new();
        for stmt in &ast.body {
            match stmt {
                Statement::ImportDeclaration(decl) => {
                    if decl.import_kind == ImportOrExportKind::Type {
                        continue;
                    }
                    let mut runtime_specs = Vec::new();
                    if let Some(specs) = &decl.specifiers {
                        for spec in specs {
                            match spec {
                                ImportDeclarationSpecifier::ImportSpecifier(s) => {
                                    if s.import_kind != ImportOrExportKind::Type {
                                        let imp_name = module_export_name(&s.imported).unwrap_or_default();
                                        runtime_specs.push(format!("{imp_name}=>{}", s.local.name));
                                    }
                                }
                                ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                                    runtime_specs.push(format!("default=>{}", s.local.name));
                                }
                                ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => {
                                    runtime_specs.push(format!("*=>{}", s.local.name));
                                }
                            }
                        }
                    } else {
                        runtime_specs.push("side-effect".to_string());
                    }
                    if !runtime_specs.is_empty() {
                        let src_s = decl.source.value.as_str().unwrap_or("");
                        items.push(format!("import:{src_s}:{}", runtime_specs.join(",")));
                    }
                }
                Statement::TSTypeAliasDeclaration(_) | Statement::TSInterfaceDeclaration(_) => {}
                Statement::ExportDeclaration(e) => match &e.declaration {
                    Declaration::TSTypeAliasDeclaration(_) | Declaration::TSInterfaceDeclaration(_) => continue,
                    Declaration::VariableDeclaration(v) => {
                        items.push(format!("export:{}", runtime_var_decl_sig(text, v)));
                    }
                    _ => {
                        let sp = e.span;
                        items.push(format!("stmt:{}", normalize_ws(&text[sp.start as usize..sp.end as usize])));
                    }
                },
                Statement::ExportNamedDeclaration(e) => {
                    if e.export_kind == ImportOrExportKind::Type {
                        continue;
                    }
                    let runtime_specs: Vec<String> = e
                        .specifiers
                        .iter()
                        .filter(|s| s.export_kind != ImportOrExportKind::Type)
                        .map(|s| {
                            format!(
                                "{}=>{}",
                                module_export_name(&s.local).unwrap_or_default(),
                                module_export_name(&s.exported).unwrap_or_default()
                            )
                        })
                        .collect();
                    if !runtime_specs.is_empty() {
                        items.push(format!("export-list::{}", runtime_specs.join(",")));
                    }
                }
                Statement::ExportAllDeclaration(e) => {
                    if e.export_kind != ImportOrExportKind::Type {
                        let src_s = e.source.value.as_str().unwrap_or("");
                        items.push(format!("export-all:{src_s}"));
                    }
                }
                Statement::VariableDeclaration(v) => {
                    items.push(runtime_var_decl_sig(text, v));
                }
                other => {
                    let sp = other.span();
                    items.push(format!("stmt:{}", normalize_ws(&text[sp.start as usize..sp.end as usize])));
                }
            }
        }
        items
    })
}

fn runtime_var_decl_sig(text: &str, v: &oxc_ast::ast::VariableDeclaration<'_>) -> String {
    let mut parts = Vec::with_capacity(v.declarations.len());
    for d in &v.declarations {
        let id_sp = d.id.span();
        let id_text = normalize_ws(&text[id_sp.start as usize..id_sp.end as usize]);
        let init_text = match &d.init {
            Some(Expression::TSSatisfiesExpression(s)) => {
                let sp = s.expression.span();
                normalize_ws(&text[sp.start as usize..sp.end as usize])
            }
            Some(expr) => {
                let sp = expr.span();
                normalize_ws(&text[sp.start as usize..sp.end as usize])
            }
            None => String::new(),
        };
        parts.push(format!("{id_text}={init_text}"));
    }
    format!("var:{:?}:{}", v.kind, parts.join(","))
}

fn normalize_ws(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

type DiagCounts = BTreeMap<(i32, String), usize>;
type FileDiags = BTreeMap<FileId, DiagCounts>;

/// Prove via in-process TS 7.1 (`tsrs`) that applying `after_texts` introduces zero new
/// syntactic or semantic diagnostics on all edited files (and bounded same-package importers).
fn verify_tsrs_zero_new_errors(program: &Program, after_texts: &BTreeMap<FileId, Arc<str>>) -> bool {
    let edited_pkgs: BTreeSet<Option<&str>> =
        after_texts.keys().map(|&f| program.workspace.package_of(&program.files[f].path).map(|p| p.dir.as_str())).collect();
    let mut check_set: BTreeSet<FileId> = after_texts.keys().copied().collect();
    let mut extra_importers = 0usize;
    for from in 0..program.files.len() {
        if extra_importers >= 16 || check_set.contains(&from) || !is_ts_source(program, from) {
            continue;
        }
        let pkg = program.workspace.package_of(&program.files[from].path).map(|p| p.dir.as_str());
        if edited_pkgs.contains(&pkg) && program.imports.of(from).any(|(_, to, _)| after_texts.contains_key(&to)) {
            check_set.insert(from);
            extra_importers += 1;
        }
    }
    let check_files: Vec<FileId> = check_set.into_iter().collect();
    let Some(before) = run_tsrs_diagnostics(program, &BTreeMap::new(), &check_files) else {
        return false;
    };
    let Some(after) = run_tsrs_diagnostics(program, after_texts, &check_files) else {
        return false;
    };
    for file in &check_files {
        let Some(after_map) = after.get(file) else { return false };
        let before_map = before.get(file);
        for (key, &after_n) in after_map {
            let before_n = before_map.and_then(|m| m.get(key)).copied().unwrap_or(0);
            if after_n > before_n {
                return false;
            }
        }
    }
    true
}

fn run_tsrs_diagnostics(program: &Program, overrides: &BTreeMap<FileId, Arc<str>>, check_files: &[FileId]) -> Option<FileDiags> {
    if check_files.is_empty() {
        return Some(BTreeMap::new());
    }
    let mut files_map = (*typecheck::sources(program)).clone();
    for (&fid, text) in overrides {
        files_map.insert(program.files[fid].path.as_str().to_owned(), Arc::clone(text));
    }
    let empty_queries = BTreeMap::new();
    let req = Request {
        program,
        files: check_files.to_vec(),
        lint_only: false,
        disk_cache: false,
        checks: None,
        lint_files: None,
        queries: &empty_queries,
        snapshot_files: Arc::new(files_map),
    };
    let out = Mutex::new(BTreeMap::new());
    with_projects(req, None, |tsrs, sources, _| {
        tsrs.bind_source_files();
        let list: Vec<_> = sources.iter().map(|&(_, s)| s).collect();
        let ctx = TsContext::default();
        let per_source: Vec<Mutex<DiagCounts>> = sources.iter().map(|_| Mutex::default()).collect();
        let pooled = tsrs.for_each_checker_group(&ctx, &list, |checker, idx, sf| {
            let mut counts = per_source[idx].lock().unwrap_or_else(|e| e.into_inner());
            for diag in tsrs
                .get_syntactic_diagnostics(&ctx, Some(sf))
                .into_iter()
                .chain(tsrs.get_semantic_diagnostics_with_checker(&ctx, checker, sf))
            {
                if diag.file() == Some(sf) {
                    *counts.entry((diag.code(), diag.message_text().to_owned())).or_default() += 1;
                }
            }
        });
        if !pooled {
            return Err("checker pool unavailable".to_string());
        }
        let mut map = out.lock().unwrap_or_else(|e| e.into_inner());
        for ((file_id, _), counts) in sources.iter().zip(per_source) {
            map.insert(*file_id, counts.into_inner().unwrap_or_else(|e| e.into_inner()));
        }
        Ok(Answers::default())
    })
    .ok()?;
    Some(out.into_inner().unwrap_or_else(|e| e.into_inner()))
}
