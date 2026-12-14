//! Front-end Oxc AST extractor for `--study hydration` (SSR Hydration
//! Comment-Nesting & Marker-Depth Prover).
//!
//! Extracts cross-file marker constants, server-side paired HTML comment-marker
//! emitters (`<!--...-->` around child rendering), and client-side depth-counting
//! comment-node DOM walkers as parser-free plain data. All Oxc AST inspection
//! stays inside `src/front/`.

use crate::front::local::LineIndex;
use crate::model::{ExportSource, FileId, FileKind, Program, Resolution};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrayExpressionElement, ArrowFunctionBody, AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern,
    CallExpression, Class, ClassElement, Declaration, ExportDefaultDeclarationKind, Expression, FormalParameters, FunctionBody,
    ImportDeclarationSpecifier, LogicalOperator, MethodDefinitionKind, PropertyKey, SimpleAssignmentTarget, Statement, TSType,
    UnaryOperator, UpdateOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_MARKER_CLASSES: usize = 32;
pub const MAX_PRODUCT_STATES: usize = 1_024;
pub const MAX_REPLAY_SIBLINGS: usize = 128;

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];

// ---------------------------------------------------------------------------
// Parser-free IR exported to `src/study/hydration.rs`
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HydrationSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum MarkerPattern {
    /// Exact HTML comment inner data string (e.g. `"["`, `"[!"`, `"]"`).
    Exact(String),
    /// Constant prefix followed by a signed numeric suffix (e.g. `"[2"`, `"[-1"`).
    PrefixNumeric { prefix: String },
    /// Constant prefix followed by serialized/arbitrary payload (e.g. `"[?0"`, `"[?\"E\""`).
    PrefixPayload { prefix: String },
}

impl MarkerPattern {
    pub fn describe(&self) -> String {
        match self {
            Self::Exact(s) => format!("exact `{s}`"),
            Self::PrefixNumeric { prefix } => format!("numeric `{prefix}<int>`"),
            Self::PrefixPayload { prefix } => format!("payload `{prefix}<data>`"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EmittedMarkerIr {
    pub pattern: MarkerPattern,
    /// True when the dynamic suffix was an untyped plain JS parameter with no
    /// local numeric or string/serializer evidence.
    pub ambiguous_param_kind: bool,
    pub site: HydrationSite,
    pub emitter_fn: String,
    pub source_digest: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ServerEmitterGroupIr {
    pub package: String,
    pub close_marker: Option<String>,
    pub close_site: Option<HydrationSite>,
    pub openings: Vec<EmittedMarkerIr>,
    pub source_digests: Vec<(String, String)>,
    pub unknown_reasons: Vec<(String, HydrationSite)>,
    pub const_origins: Vec<(usize, String)>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LenCmpOp {
    Eq,
    Neq,
    Gt,
    Ge,
    Lt,
    Le,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MarkerPred {
    Eq(String),
    Neq(String),
    StartsWith(String),
    EndsWith(String),
    CharAtEq { index: usize, ch: char },
    SliceNumeric { offset: usize, parse_int: bool, signed_int_only: bool },
    LengthCmp { op: LenCmpOp, value: usize },
    RegexPrefixNumeric { prefix: String, allow_negative: bool },
    Or(Box<MarkerPred>, Box<MarkerPred>),
    And(Box<MarkerPred>, Box<MarkerPred>),
    Not(Box<MarkerPred>),
    Bool(bool),
    Opaque(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BranchOrder {
    CloseFirst,
    OpenFirst,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClientWalkerIr {
    pub package: String,
    pub path: String,
    pub fn_name: String,
    pub source_digest: String,
    pub walker_site: HydrationSite,
    pub close_branch_site: Option<HydrationSite>,
    pub open_branch_site: Option<HydrationSite>,
    pub close_pred: MarkerPred,
    pub open_pred: MarkerPred,
    pub branch_order: BranchOrder,
    pub removes_siblings: bool,
    pub unknown_reasons: Vec<(String, HydrationSite)>,
    pub const_origins: Vec<(usize, String)>,
    pub extra_digests: Vec<(String, String)>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct HydrationProgramIr {
    pub server_groups: Vec<ServerEmitterGroupIr>,
    pub client_walkers: Vec<ClientWalkerIr>,
}

// ---------------------------------------------------------------------------
// Internal Constant & Template Environment
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum ConstVal {
    Str(String),
    Int(i64),
}

#[derive(Debug, Clone)]
struct ResolvedConst {
    val: ConstVal,
    origin: Option<(FileId, String)>,
    origin_file: Option<(String, String)>,
}

#[derive(Debug, Clone)]
enum ExprTemplatePart {
    Lit(String),
    Ident(String),
    Member(String, String),
}

#[derive(Debug, Clone)]
struct RawConstDecl {
    name: String,
    expr: RawConstExpr,
}

#[derive(Debug, Clone)]
enum RawConstExpr {
    Val(ConstVal),
    Concat(Vec<ExprTemplatePart>),
    Unresolved,
}

#[derive(Debug, Clone)]
enum ImportBinding {
    Named { target: FileId, exported_name: String },
    Namespace { target: FileId },
    External,
}

type ResolvedString = (String, Option<(FileId, String)>, Option<(String, String)>);

#[derive(Debug, Clone, Default)]
struct FileConstSummary {
    path: String,
    digest: String,
    package: String,
    raw_decls: Vec<RawConstDecl>,
    /// export_name -> local_name
    local_exports: BTreeMap<String, String>,
    /// local_name -> ImportBinding
    imports: BTreeMap<String, ImportBinding>,
    /// local_name -> ResolvedConst
    resolved: BTreeMap<String, ResolvedConst>,
    /// local_name -> export_name -> ResolvedConst (for `import * as ns`)
    resolved_ns: BTreeMap<String, BTreeMap<String, ResolvedConst>>,
    /// local_name -> explicit unresolved reason (e.g. external import or non-constant init)
    unresolved_names: BTreeSet<String>,
}

// ---------------------------------------------------------------------------
// Top-level Program Extraction
// ---------------------------------------------------------------------------

/// Extracts all paired server hydration comment emitters and client depth-walker loops from
/// `program` deterministically.
pub fn extract_program(program: &Program) -> HydrationProgramIr {
    let mut path_to_id: BTreeMap<&str, FileId> = BTreeMap::new();
    for (idx, file) in program.files.iter().enumerate() {
        path_to_id.insert(file.path.as_str(), idx);
    }

    let const_envs = resolve_program_constants(program, &path_to_id);

    // Phase 2: Extract server paired comment-marker emitters across production files.
    let mut grouped_servers: BTreeMap<(String, Option<String>), ServerEmitterGroupIr> = BTreeMap::new();
    // Phase 3: Extract client hydration depth-walker loops.
    let mut client_walkers = Vec::new();

    for (file_id, file) in program.files.iter().enumerate() {
        if file.kind != FileKind::Source || !file.parsed || is_non_prod_path(file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        let env = &const_envs[file_id];

        let may_be_server = text.contains("<!--") || file_imports_html_comment_const(env);
        let may_be_client =
            text.contains("nodeType") || text.contains("COMMENT_NODE") || (text.contains(".data") && text.contains("while"));

        if !may_be_server && !may_be_client {
            continue;
        }

        let allocator = Allocator::default();
        let source_type = SourceType::from_path(file.path.as_str()).unwrap_or_default();
        let parsed = Parser::new(&allocator, text, source_type).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let lines = LineIndex::new(text);

        if may_be_server {
            let pairs = extract_server_pairs(&parsed.program.body, file.path.as_str(), text, &lines, env);
            for pair in pairs {
                let key = (env.package.clone(), pair.close_marker.clone());
                let group = grouped_servers.entry(key).or_insert_with(|| ServerEmitterGroupIr {
                    package: env.package.clone(),
                    close_marker: pair.close_marker.clone(),
                    close_site: pair.close_site.clone(),
                    openings: Vec::new(),
                    source_digests: Vec::new(),
                    unknown_reasons: Vec::new(),
                    const_origins: Vec::new(),
                });
                if group.close_site.is_none() {
                    group.close_site = pair.close_site.clone();
                }
                push_unique_digest(&mut group.source_digests, &env.path, &env.digest);
                for (dp, dd) in &pair.extra_digests {
                    push_unique_digest(&mut group.source_digests, dp, dd);
                }
                for orig in &pair.const_origins {
                    if !group.const_origins.contains(orig) {
                        group.const_origins.push(orig.clone());
                    }
                }
                for (reason, site) in pair.unknown_reasons {
                    if !group.unknown_reasons.iter().any(|(r, _)| r == &reason) {
                        group.unknown_reasons.push((reason, site));
                    }
                }
                for opening in pair.openings {
                    if let Some(existing) = group.openings.iter_mut().find(|e| e.pattern == opening.pattern) {
                        // Prefer non-ambiguous evidence if another emitter proves the kind.
                        if existing.ambiguous_param_kind && !opening.ambiguous_param_kind {
                            *existing = opening;
                        }
                    } else {
                        group.openings.push(opening);
                    }
                }
            }
        }

        if may_be_client {
            let walkers = extract_client_walkers(&parsed.program.body, file.path.as_str(), text, &lines, env);
            client_walkers.extend(walkers);
        }
    }

    let mut server_groups: Vec<ServerEmitterGroupIr> = grouped_servers
        .into_values()
        .filter(|g| !g.openings.is_empty() || !g.unknown_reasons.is_empty())
        .map(|mut g| {
            g.source_digests.sort();
            g.source_digests.dedup();
            g.const_origins.sort();
            g.const_origins.dedup();
            g
        })
        .collect();

    server_groups.sort_by(|a, b| a.package.cmp(&b.package).then_with(|| a.close_marker.cmp(&b.close_marker)));
    client_walkers.sort_by(|a, b| {
        a.path
            .cmp(&b.path)
            .then_with(|| a.walker_site.line.cmp(&b.walker_site.line))
            .then_with(|| a.walker_site.column.cmp(&b.walker_site.column))
            .then_with(|| a.fn_name.cmp(&b.fn_name))
    });

    HydrationProgramIr { server_groups, client_walkers }
}

fn is_non_prod_path(path: &str) -> bool {
    path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn file_imports_html_comment_const(env: &FileConstSummary) -> bool {
    env.resolved.values().any(|c| matches!(&c.val, ConstVal::Str(s) if s.contains("<!--")))
        || env.resolved_ns.values().any(|m| m.values().any(|c| matches!(&c.val, ConstVal::Str(s) if s.contains("<!--"))))
}

fn push_unique_digest(list: &mut Vec<(String, String)>, path: &str, digest: &str) {
    if !list.iter().any(|(p, _)| p == path) {
        list.push((path.to_string(), digest.to_string()));
    }
}

// ---------------------------------------------------------------------------
// Phase 1: Cross-File Constant & Import Resolution
// ---------------------------------------------------------------------------

fn resolve_program_constants(program: &Program, path_to_id: &BTreeMap<&str, FileId>) -> Vec<FileConstSummary> {
    let mut envs = vec![FileConstSummary::default(); program.files.len()];

    for (file_id, file) in program.files.iter().enumerate() {
        let package = program.workspace.package_of(&file.path).map(|w| w.dir.as_str().to_string()).unwrap_or_default();
        envs[file_id].path = file.path.as_str().to_string();
        envs[file_id].package = package;

        if file.kind != FileKind::Source || !file.parsed || is_non_prod_path(file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        envs[file_id].digest = source_digest(text);

        // Quick pre-check: only parse files that declare constants, exports, or imports relevant
        // to string/number constants or hydration code.
        if !text.contains("const ")
            && !text.contains("var ")
            && !text.contains("let ")
            && !text.contains("import")
            && !text.contains("export")
        {
            continue;
        }

        let allocator = Allocator::default();
        let source_type = SourceType::from_path(file.path.as_str()).unwrap_or_default();
        let parsed = Parser::new(&allocator, text, source_type).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }

        // Map specifier -> target FileId from Program's resolutions.
        let mut spec_to_target: BTreeMap<&str, Option<FileId>> = BTreeMap::new();
        for (imp, res) in file.imports.iter().zip(program.resolutions[file_id].iter()) {
            if imp.type_only {
                continue;
            }
            let target = match res {
                Resolution::File(p) => path_to_id.get(p.as_str()).copied(),
                _ => None,
            };
            spec_to_target.insert(imp.specifier.as_str(), target);
        }

        let env = &mut envs[file_id];
        for stmt in &parsed.program.body {
            match stmt {
                Statement::ImportDeclaration(imp) => {
                    let spec = imp.source.value.as_str().unwrap_or("");
                    let target = spec_to_target.get(spec).copied().flatten();
                    if let Some(specifiers) = &imp.specifiers {
                        for s in specifiers {
                            match s {
                                ImportDeclarationSpecifier::ImportSpecifier(named) => {
                                    let local = named.local.name.as_str().to_string();
                                    let imported = named.imported.name().as_str().to_string();
                                    match target {
                                        Some(tid) => {
                                            env.imports.insert(local, ImportBinding::Named { target: tid, exported_name: imported });
                                        }
                                        None => {
                                            env.imports.insert(local.clone(), ImportBinding::External);
                                            env.unresolved_names.insert(local);
                                        }
                                    }
                                }
                                ImportDeclarationSpecifier::ImportDefaultSpecifier(def) => {
                                    let local = def.local.name.as_str().to_string();
                                    match target {
                                        Some(tid) => {
                                            env.imports
                                                .insert(local, ImportBinding::Named { target: tid, exported_name: "default".to_string() });
                                        }
                                        None => {
                                            env.imports.insert(local.clone(), ImportBinding::External);
                                            env.unresolved_names.insert(local);
                                        }
                                    }
                                }
                                ImportDeclarationSpecifier::ImportNamespaceSpecifier(ns) => {
                                    let local = ns.local.name.as_str().to_string();
                                    if let Some(tid) = target {
                                        env.imports.insert(local, ImportBinding::Namespace { target: tid });
                                    } else {
                                        env.imports.insert(local.clone(), ImportBinding::External);
                                        env.unresolved_names.insert(local);
                                    }
                                }
                            }
                        }
                    }
                }
                Statement::VariableDeclaration(var) => {
                    collect_var_const_decls(var, false, env);
                }
                Statement::ExportDeclaration(exp) => {
                    if let Declaration::VariableDeclaration(var) = &exp.declaration {
                        collect_var_const_decls(var, true, env);
                    }
                }
                Statement::ExportNamedDeclaration(exp) => {
                    for spec in &exp.specifiers {
                        let local = spec.local.name().as_str().to_string();
                        let exported = spec.exported.name().as_str().to_string();
                        env.local_exports.insert(exported, local);
                    }
                }
                _ => {}
            }
        }
    }

    // Seed direct literal constants first.
    for (file_id, env) in envs.iter_mut().enumerate() {
        let file_meta = (env.path.clone(), env.digest.clone());
        let exported_locals: BTreeMap<String, String> = env.local_exports.iter().map(|(e, l)| (l.clone(), e.clone())).collect();
        for decl in &env.raw_decls {
            if let RawConstExpr::Val(val) = &decl.expr {
                let origin = exported_locals.get(&decl.name).map(|exp| (file_id, exp.clone()));
                env.resolved.insert(decl.name.clone(), ResolvedConst { val: val.clone(), origin, origin_file: Some(file_meta.clone()) });
            } else if matches!(decl.expr, RawConstExpr::Unresolved) {
                env.unresolved_names.insert(decl.name.clone());
            }
        }
    }

    // Fixpoint propagate imports, re-exports, and derived string templates across files.
    for _ in 0..6 {
        let mut changed = false;

        // Step A: resolve imported bindings from already-resolved exports.
        let mut import_updates: Vec<(FileId, String, ResolvedConst)> = Vec::new();
        let mut ns_updates: Vec<(FileId, String, String, ResolvedConst)> = Vec::new();

        for file_id in 0..envs.len() {
            for (local_name, binding) in &envs[file_id].imports {
                match binding {
                    ImportBinding::Named { target, exported_name } => {
                        if envs[file_id].resolved.contains_key(local_name) {
                            continue;
                        }
                        if let Some(rc) = resolve_export_const(program, path_to_id, &envs, *target, exported_name, 4) {
                            import_updates.push((file_id, local_name.clone(), rc));
                        }
                    }
                    ImportBinding::Namespace { target } => {
                        let target_file = &program.files[*target];
                        for exp in &target_file.exports {
                            if envs[file_id].resolved_ns.get(local_name).is_some_and(|m| m.contains_key(&exp.name)) {
                                continue;
                            }
                            if let Some(rc) = resolve_export_const(program, path_to_id, &envs, *target, &exp.name, 4) {
                                ns_updates.push((file_id, local_name.clone(), exp.name.clone(), rc));
                            }
                        }
                    }
                    ImportBinding::External => {}
                }
            }
        }

        for (fid, local, rc) in import_updates {
            envs[fid].resolved.insert(local.clone(), rc);
            envs[fid].unresolved_names.remove(&local);
            changed = true;
        }
        for (fid, ns, exp, rc) in ns_updates {
            envs[fid].resolved_ns.entry(ns).or_default().insert(exp, rc);
            changed = true;
        }

        // Step B: evaluate derived template/concat constants within each file.
        for (file_id, env) in envs.iter_mut().enumerate() {
            let file_meta = (env.path.clone(), env.digest.clone());
            let exported_locals: BTreeMap<String, String> = env.local_exports.iter().map(|(e, l)| (l.clone(), e.clone())).collect();
            let mut local_updates = Vec::new();
            for decl in &env.raw_decls {
                if env.resolved.contains_key(&decl.name) {
                    continue;
                }
                let RawConstExpr::Concat(parts) = &decl.expr else { continue };
                let mut acc = String::new();
                let mut first_origin: Option<(FileId, String)> = None;
                let mut first_file: Option<(String, String)> = None;
                let mut all_ok = true;
                for part in parts {
                    match part {
                        ExprTemplatePart::Lit(s) => acc.push_str(s),
                        ExprTemplatePart::Ident(name) => {
                            if let Some(rc) = env.resolved.get(name) {
                                match &rc.val {
                                    ConstVal::Str(s) => acc.push_str(s),
                                    ConstVal::Int(n) => acc.push_str(&n.to_string()),
                                }
                                if first_origin.is_none() {
                                    first_origin = rc.origin.clone();
                                    first_file = rc.origin_file.clone();
                                }
                            } else {
                                all_ok = false;
                                break;
                            }
                        }
                        ExprTemplatePart::Member(obj, prop) => {
                            if let Some(rc) = env.resolved_ns.get(obj).and_then(|m| m.get(prop)) {
                                match &rc.val {
                                    ConstVal::Str(s) => acc.push_str(s),
                                    ConstVal::Int(n) => acc.push_str(&n.to_string()),
                                }
                                if first_origin.is_none() {
                                    first_origin = rc.origin.clone();
                                    first_file = rc.origin_file.clone();
                                }
                            } else {
                                all_ok = false;
                                break;
                            }
                        }
                    }
                }
                if all_ok {
                    let origin = exported_locals.get(&decl.name).map(|exp| (file_id, exp.clone())).or(first_origin);
                    let origin_file = first_file.or(Some(file_meta.clone()));
                    local_updates.push((decl.name.clone(), ResolvedConst { val: ConstVal::Str(acc), origin, origin_file }));
                }
            }
            for (name, rc) in local_updates {
                env.resolved.insert(name.clone(), rc);
                env.unresolved_names.remove(&name);
                changed = true;
            }
        }

        if !changed {
            break;
        }
    }

    // Mark any still-unresolved imports or derived decls explicitly.
    for env in &mut envs {
        for decl in &env.raw_decls {
            if !env.resolved.contains_key(&decl.name) {
                env.unresolved_names.insert(decl.name.clone());
            }
        }
        for local in env.imports.keys() {
            if !env.resolved.contains_key(local) && !env.resolved_ns.contains_key(local) {
                env.unresolved_names.insert(local.clone());
            }
        }
    }

    envs
}

fn resolve_export_const(
    program: &Program,
    path_to_id: &BTreeMap<&str, FileId>,
    envs: &[FileConstSummary],
    file_id: FileId,
    export_name: &str,
    depth: u8,
) -> Option<ResolvedConst> {
    let env = &envs[file_id];
    if let Some(local) = env.local_exports.get(export_name)
        && let Some(rc) = env.resolved.get(local)
    {
        let mut out = rc.clone();
        if out.origin.is_none() {
            out.origin = Some((file_id, export_name.to_string()));
        }
        if out.origin_file.is_none() && !env.digest.is_empty() {
            out.origin_file = Some((env.path.clone(), env.digest.clone()));
        }
        return Some(out);
    }
    if depth == 0 {
        return None;
    }
    let file = &program.files[file_id];
    let resolutions = &program.resolutions[file_id];
    for exp in &file.exports {
        if exp.name != export_name {
            continue;
        }
        if let ExportSource::Reexport { import, name } = &exp.source
            && let Some(Resolution::File(target_path)) = resolutions.get(*import)
            && let Some(&tid) = path_to_id.get(target_path.as_str())
        {
            return resolve_export_const(program, path_to_id, envs, tid, name.as_str(), depth - 1);
        }
    }
    // Follow `export * from '...'` barrels.
    for &star_import in &file.stars {
        if let Some(Resolution::File(target_path)) = resolutions.get(star_import)
            && let Some(&tid) = path_to_id.get(target_path.as_str())
            && let Some(rc) = resolve_export_const(program, path_to_id, envs, tid, export_name, depth - 1)
        {
            return Some(rc);
        }
    }
    None
}

fn collect_var_const_decls(var: &VariableDeclaration<'_>, exported: bool, env: &mut FileConstSummary) {
    for decl in &var.declarations {
        let BindingPattern::BindingIdentifier(id) = &decl.id else { continue };
        let name = id.name.as_str().to_string();
        if exported {
            env.local_exports.insert(name.clone(), name.clone());
        }
        let Some(init) = &decl.init else { continue };
        let raw_expr = parse_raw_const_expr(init);
        env.raw_decls.push(RawConstDecl { name, expr: raw_expr });
    }
}

fn parse_raw_const_expr(expr: &Expression<'_>) -> RawConstExpr {
    match unwrap_expr(expr) {
        Expression::StringLiteral(s) => RawConstExpr::Val(ConstVal::Str(s.value.as_str().unwrap_or("").to_string())),
        Expression::NumericLiteral(n) if n.value.fract() == 0.0 && n.value >= (i64::MIN as f64) && n.value <= (i64::MAX as f64) => {
            RawConstExpr::Val(ConstVal::Int(n.value as i64))
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation => {
            if let Expression::NumericLiteral(n) = unwrap_expr(&u.argument)
                && n.value.fract() == 0.0
            {
                RawConstExpr::Val(ConstVal::Int(-(n.value as i64)))
            } else {
                RawConstExpr::Unresolved
            }
        }
        Expression::TemplateLiteral(t) if t.expressions.is_empty() => {
            let s = t.quasis.first().and_then(|q| q.value.cooked.as_ref().and_then(|c| c.as_str())).unwrap_or("");
            RawConstExpr::Val(ConstVal::Str(s.to_string()))
        }
        Expression::TemplateLiteral(t) => {
            let mut parts = Vec::new();
            for (i, q) in t.quasis.iter().enumerate() {
                let s = q.value.cooked.as_ref().and_then(|c| c.as_str()).unwrap_or("");
                if !s.is_empty() {
                    parts.push(ExprTemplatePart::Lit(s.to_string()));
                }
                if let Some(e) = t.expressions.get(i) {
                    let Some(p) = expr_to_template_part(e) else { return RawConstExpr::Unresolved };
                    parts.push(p);
                }
            }
            RawConstExpr::Concat(parts)
        }
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
            let mut parts = Vec::new();
            if flatten_add_parts(expr, &mut parts) { RawConstExpr::Concat(parts) } else { RawConstExpr::Unresolved }
        }
        Expression::Identifier(id) => RawConstExpr::Concat(vec![ExprTemplatePart::Ident(id.name.as_str().to_string())]),
        _ => RawConstExpr::Unresolved,
    }
}

fn expr_to_template_part(expr: &Expression<'_>) -> Option<ExprTemplatePart> {
    match unwrap_expr(expr) {
        Expression::StringLiteral(s) => Some(ExprTemplatePart::Lit(s.value.as_str().unwrap_or("").to_string())),
        Expression::Identifier(id) => Some(ExprTemplatePart::Ident(id.name.as_str().to_string())),
        Expression::StaticMemberExpression(m) => {
            if let Expression::Identifier(obj) = unwrap_expr(&m.object) {
                Some(ExprTemplatePart::Member(obj.name.as_str().to_string(), m.property.name.as_str().to_string()))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn flatten_add_parts(expr: &Expression<'_>, out: &mut Vec<ExprTemplatePart>) -> bool {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
            flatten_add_parts(&b.left, out) && flatten_add_parts(&b.right, out)
        }
        other => {
            let Some(p) = expr_to_template_part(other) else { return false };
            out.push(p);
            true
        }
    }
}

// ---------------------------------------------------------------------------
// Phase 2: Server-Side Paired Comment-Marker Emitter Extraction
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum CommentTemplate {
    Exact { value: String, origins: Vec<(FileId, String)>, digests: Vec<(String, String)> },
    PrefixNumeric { prefix: String, ambiguous: bool, origins: Vec<(FileId, String)>, digests: Vec<(String, String)> },
    PrefixPayload { prefix: String, ambiguous: bool, origins: Vec<(FileId, String)>, digests: Vec<(String, String)> },
    Unresolved { reason: String },
}

#[derive(Debug, Clone)]
struct ExtractedServerPair {
    close_marker: Option<String>,
    close_site: Option<HydrationSite>,
    openings: Vec<EmittedMarkerIr>,
    unknown_reasons: Vec<(String, HydrationSite)>,
    const_origins: Vec<(FileId, String)>,
    extra_digests: Vec<(String, String)>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LocalVarKind {
    Numeric,
    SerializedPayload,
    DynamicEscapeCallback,
    UnknownParam,
}

#[derive(Debug, Clone)]
enum HelperSummary {
    ReturnsComment(Vec<CommentTemplate>),
    EmitsComment(Vec<CommentTemplate>),
}

#[derive(Debug, Clone)]
enum SeqEvent {
    Emit { templates: Vec<CommentTemplate>, site: HydrationSite },
    ChildWork,
    PairedTemplate { open: CommentTemplate, close: CommentTemplate, site: HydrationSite },
}

struct ServerExtractor<'a> {
    path: &'a str,
    text: &'a str,
    lines: &'a LineIndex<'a>,
    env: &'a FileConstSummary,
    helpers: BTreeMap<String, HelperSummary>,
    /// Tracks call sites passing numeric literals to functions/methods (e.g. `branch(2, fn)`).
    numeric_param_hints: BTreeMap<(String, usize), bool>,
}

fn extract_server_pairs(
    body: &[Statement<'_>],
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    env: &FileConstSummary,
) -> Vec<ExtractedServerPair> {
    let mut ext = ServerExtractor { path, text, lines, env, helpers: BTreeMap::new(), numeric_param_hints: BTreeMap::new() };

    // Pre-pass 1: collect numeric call-site hints and comment-returning helper functions/methods.
    for stmt in body {
        ext.collect_numeric_call_hints_stmt(stmt);
    }
    for stmt in body {
        ext.collect_helpers_stmt(stmt);
    }

    // Main pass: extract paired comment emissions from every function/method/arrow.
    let mut out = Vec::new();
    for stmt in body {
        ext.visit_top_stmt(stmt, &mut out);
    }
    out
}

impl<'a> ServerExtractor<'a> {
    fn collect_numeric_call_hints_stmt(&mut self, stmt: &Statement<'_>) {
        match stmt {
            Statement::ExpressionStatement(e) => self.collect_numeric_call_hints_expr(&e.expression),
            Statement::BlockStatement(b) => {
                for s in &b.body {
                    self.collect_numeric_call_hints_stmt(s);
                }
            }
            Statement::IfStatement(i) => {
                self.collect_numeric_call_hints_expr(&i.test);
                self.collect_numeric_call_hints_stmt(&i.consequent);
                if let Some(alt) = &i.alternate {
                    self.collect_numeric_call_hints_stmt(alt);
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    self.collect_numeric_call_hints_expr(arg);
                }
            }
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(init) = &d.init {
                        self.collect_numeric_call_hints_expr(init);
                    }
                }
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(b) = &f.body {
                    for s in &b.statements {
                        self.collect_numeric_call_hints_stmt(s);
                    }
                }
            }
            Statement::ClassDeclaration(c) => self.collect_numeric_call_hints_class(c),
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(b) = &f.body {
                        for s in &b.statements {
                            self.collect_numeric_call_hints_stmt(s);
                        }
                    }
                }
                Declaration::ClassDeclaration(c) => self.collect_numeric_call_hints_class(c),
                Declaration::VariableDeclaration(v) => {
                    for d in &v.declarations {
                        if let Some(init) = &d.init {
                            self.collect_numeric_call_hints_expr(init);
                        }
                    }
                }
                _ => {}
            },
            Statement::ExportDefaultDeclaration(e) => match &e.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    if let Some(b) = &f.body {
                        for s in &b.statements {
                            self.collect_numeric_call_hints_stmt(s);
                        }
                    }
                }
                ExportDefaultDeclarationKind::ClassDeclaration(c) => self.collect_numeric_call_hints_class(c),
                _ => {}
            },
            Statement::TryStatement(t) => {
                for s in &t.block.body {
                    self.collect_numeric_call_hints_stmt(s);
                }
                if let Some(h) = &t.handler {
                    for s in &h.body.body {
                        self.collect_numeric_call_hints_stmt(s);
                    }
                }
                if let Some(f) = &t.finalizer {
                    for s in &f.body {
                        self.collect_numeric_call_hints_stmt(s);
                    }
                }
            }
            Statement::WhileStatement(w) => self.collect_numeric_call_hints_stmt(&w.body),
            Statement::ForStatement(f) => self.collect_numeric_call_hints_stmt(&f.body),
            Statement::ForOfStatement(f) => self.collect_numeric_call_hints_stmt(&f.body),
            _ => {}
        }
    }

    fn collect_numeric_call_hints_class(&mut self, c: &Class<'_>) {
        for elem in &c.body.body {
            if let ClassElement::MethodDefinition(m) = elem
                && let Some(b) = &m.value.body
            {
                for s in &b.statements {
                    self.collect_numeric_call_hints_stmt(s);
                }
            }
        }
    }

    fn collect_numeric_call_hints_expr(&mut self, expr: &Expression<'_>) {
        match unwrap_expr(expr) {
            Expression::CallExpression(call) => {
                if let Some(name) = callee_helper_name(&call.callee) {
                    for (idx, arg) in call.arguments.iter().enumerate() {
                        if let Some(e) = arg.as_expression()
                            && is_obvious_numeric_expr(e)
                        {
                            self.numeric_param_hints.insert((name.clone(), idx), true);
                        }
                    }
                }
                for arg in &call.arguments {
                    if let Some(e) = arg.as_expression() {
                        self.collect_numeric_call_hints_expr(e);
                    }
                }
            }
            Expression::ArrowFunctionExpression(a) => match &a.body {
                ArrowFunctionBody::FunctionBody(body) => {
                    for s in &body.statements {
                        self.collect_numeric_call_hints_stmt(s);
                    }
                }
                other => {
                    if let Some(e) = other.as_expression() {
                        self.collect_numeric_call_hints_expr(e);
                    }
                }
            },
            Expression::FunctionExpression(f) => {
                if let Some(b) = &f.body {
                    for s in &b.statements {
                        self.collect_numeric_call_hints_stmt(s);
                    }
                }
            }
            _ => {}
        }
    }

    fn collect_helpers_stmt(&mut self, stmt: &Statement<'_>) {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id
                    && let Some(body) = &f.body
                {
                    self.summarize_helper(id.name.as_str(), &f.params, body);
                }
            }
            Statement::VariableDeclaration(v) => {
                for decl in &v.declarations {
                    let BindingPattern::BindingIdentifier(id) = &decl.id else { continue };
                    let Some(init) = &decl.init else { continue };
                    match unwrap_expr(init) {
                        Expression::ArrowFunctionExpression(a) => {
                            self.summarize_arrow_helper(id.name.as_str(), &a.params, &a.body);
                        }
                        Expression::FunctionExpression(f) => {
                            if let Some(body) = &f.body {
                                self.summarize_helper(id.name.as_str(), &f.params, body);
                            }
                        }
                        _ => {}
                    }
                }
            }
            Statement::ClassDeclaration(c) => self.collect_helpers_class(c),
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id
                        && let Some(body) = &f.body
                    {
                        self.summarize_helper(id.name.as_str(), &f.params, body);
                    }
                }
                Declaration::VariableDeclaration(v) => {
                    for decl in &v.declarations {
                        let BindingPattern::BindingIdentifier(id) = &decl.id else { continue };
                        let Some(init) = &decl.init else { continue };
                        if let Expression::ArrowFunctionExpression(a) = unwrap_expr(init) {
                            self.summarize_arrow_helper(id.name.as_str(), &a.params, &a.body);
                        }
                    }
                }
                Declaration::ClassDeclaration(c) => self.collect_helpers_class(c),
                _ => {}
            },
            Statement::ExportDefaultDeclaration(e) => match &e.declaration {
                ExportDefaultDeclarationKind::ClassDeclaration(c) => self.collect_helpers_class(c),
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id
                        && let Some(body) = &f.body
                    {
                        self.summarize_helper(id.name.as_str(), &f.params, body);
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }

    fn collect_helpers_class(&mut self, c: &Class<'_>) {
        let class_name = c.id.as_ref().map(|id| id.name.as_str()).unwrap_or("");
        for elem in &c.body.body {
            let ClassElement::MethodDefinition(m) = elem else { continue };
            if m.kind != MethodDefinitionKind::Method {
                continue;
            }
            let Some(mname) = prop_key_name(&m.key) else { continue };
            let Some(body) = &m.value.body else { continue };
            self.summarize_helper(&mname, &m.value.params, body);
            if !class_name.is_empty() {
                self.summarize_helper(&format!("{class_name}.{mname}"), &m.value.params, body);
            }
        }
    }

    fn summarize_arrow_helper(&mut self, name: &str, params: &FormalParameters<'_>, body: &ArrowFunctionBody<'_>) {
        let param_names = collect_param_names(params);
        match body {
            ArrowFunctionBody::FunctionBody(fb) => {
                let locals = self.infer_local_var_kinds(name, params, &fb.statements);
                self.summarize_helper_stmts(name, &fb.statements, &locals, &param_names);
            }
            other => {
                if let Some(expr) = other.as_expression() {
                    let locals = self.infer_local_var_kinds(name, params, &[]);
                    let templates = self.extract_comment_templates(expr, &locals, &param_names);
                    if !templates.is_empty() {
                        self.helpers.insert(name.to_string(), HelperSummary::ReturnsComment(templates));
                    }
                }
            }
        }
    }

    fn summarize_helper(&mut self, name: &str, params: &FormalParameters<'_>, body: &FunctionBody<'_>) {
        let locals = self.infer_local_var_kinds(name, params, &body.statements);
        let param_names = collect_param_names(params);
        self.summarize_helper_stmts(name, &body.statements, &locals, &param_names);
    }

    fn summarize_helper_stmts(
        &mut self,
        name: &str,
        stmts: &[Statement<'_>],
        locals: &BTreeMap<String, LocalVarKind>,
        param_names: &BTreeSet<String>,
    ) {
        let mut returned = Vec::new();
        let mut emitted = Vec::new();
        for stmt in stmts {
            match stmt {
                Statement::ReturnStatement(r) => {
                    if let Some(arg) = &r.argument {
                        returned.extend(self.extract_comment_templates(arg, locals, param_names));
                    }
                }
                Statement::ExpressionStatement(e) => {
                    if let Some(ts) = self.extract_write_expr_comments(&e.expression, locals, param_names) {
                        emitted.extend(ts);
                    }
                }
                _ => {}
            }
        }
        if !returned.is_empty() {
            self.helpers.insert(name.to_string(), HelperSummary::ReturnsComment(returned));
        } else if !emitted.is_empty() && stmts.len() <= 3 {
            self.helpers.insert(name.to_string(), HelperSummary::EmitsComment(emitted));
        }
    }

    fn visit_top_stmt(&self, stmt: &Statement<'_>, out: &mut Vec<ExtractedServerPair>) {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                let name = f.id.as_ref().map(|i| i.name.as_str()).unwrap_or("<anonymous>");
                if let Some(body) = &f.body {
                    self.analyze_fn_body(name, &f.params, &body.statements, out);
                }
            }
            Statement::VariableDeclaration(v) => {
                for decl in &v.declarations {
                    let name = match &decl.id {
                        BindingPattern::BindingIdentifier(id) => id.name.as_str(),
                        _ => "<anonymous>",
                    };
                    let Some(init) = &decl.init else { continue };
                    match unwrap_expr(init) {
                        Expression::ArrowFunctionExpression(a) => {
                            self.analyze_arrow_body(name, &a.params, &a.body, out);
                        }
                        Expression::FunctionExpression(f) => {
                            if let Some(body) = &f.body {
                                self.analyze_fn_body(name, &f.params, &body.statements, out);
                            }
                        }
                        _ => {}
                    }
                }
            }
            Statement::ClassDeclaration(c) => self.visit_class(c, out),
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::FunctionDeclaration(f) => {
                    let name = f.id.as_ref().map(|i| i.name.as_str()).unwrap_or("<anonymous>");
                    if let Some(body) = &f.body {
                        self.analyze_fn_body(name, &f.params, &body.statements, out);
                    }
                }
                Declaration::VariableDeclaration(v) => {
                    for decl in &v.declarations {
                        let name = match &decl.id {
                            BindingPattern::BindingIdentifier(id) => id.name.as_str(),
                            _ => "<anonymous>",
                        };
                        let Some(init) = &decl.init else { continue };
                        if let Expression::ArrowFunctionExpression(a) = unwrap_expr(init) {
                            self.analyze_arrow_body(name, &a.params, &a.body, out);
                        } else if let Expression::FunctionExpression(f) = unwrap_expr(init)
                            && let Some(body) = &f.body
                        {
                            self.analyze_fn_body(name, &f.params, &body.statements, out);
                        }
                    }
                }
                Declaration::ClassDeclaration(c) => self.visit_class(c, out),
                _ => {}
            },
            Statement::ExportDefaultDeclaration(e) => match &e.declaration {
                ExportDefaultDeclarationKind::ClassDeclaration(c) => self.visit_class(c, out),
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    let name = f.id.as_ref().map(|i| i.name.as_str()).unwrap_or("default");
                    if let Some(body) = &f.body {
                        self.analyze_fn_body(name, &f.params, &body.statements, out);
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }

    fn visit_class(&self, c: &Class<'_>, out: &mut Vec<ExtractedServerPair>) {
        let class_name = c.id.as_ref().map(|id| id.name.as_str()).unwrap_or("");
        for elem in &c.body.body {
            let ClassElement::MethodDefinition(m) = elem else { continue };
            let Some(mname) = prop_key_name(&m.key) else { continue };
            let fn_name = if class_name.is_empty() { mname } else { format!("{class_name}.{mname}") };
            if let Some(body) = &m.value.body {
                self.analyze_fn_body(&fn_name, &m.value.params, &body.statements, out);
            }
        }
    }

    fn analyze_arrow_body(
        &self,
        fn_name: &str,
        params: &FormalParameters<'_>,
        body: &ArrowFunctionBody<'_>,
        out: &mut Vec<ExtractedServerPair>,
    ) {
        match body {
            ArrowFunctionBody::FunctionBody(fb) => self.analyze_fn_body(fn_name, params, &fb.statements, out),
            other => {
                if let Some(expr) = other.as_expression() {
                    let locals = self.infer_local_var_kinds(fn_name, params, &[]);
                    let param_names = collect_param_names(params);
                    if let Some((open, close)) = self.extract_paired_template_expr(expr, &locals, &param_names) {
                        let site = make_site(self.path, self.text, self.lines, expr.span(), &format!("paired server arrow `{fn_name}`"));
                        out.push(self.build_pair(fn_name, &[open], &site, &[close], &site));
                    }
                }
            }
        }
    }

    fn analyze_fn_body(&self, fn_name: &str, params: &FormalParameters<'_>, stmts: &[Statement<'_>], out: &mut Vec<ExtractedServerPair>) {
        let locals = self.infer_local_var_kinds(fn_name, params, stmts);
        let param_names = collect_param_names(params);
        self.scan_block_for_pairs(fn_name, stmts, &locals, &param_names, out);
    }

    fn scan_block_for_pairs(
        &self,
        fn_name: &str,
        stmts: &[Statement<'_>],
        locals: &BTreeMap<String, LocalVarKind>,
        param_names: &BTreeSet<String>,
        out: &mut Vec<ExtractedServerPair>,
    ) {
        let mut events: Vec<SeqEvent> = Vec::new();

        for stmt in stmts {
            match stmt {
                Statement::ExpressionStatement(e) => {
                    if let Some((open, close)) = self.extract_paired_template_expr(&e.expression, locals, param_names) {
                        events.push(SeqEvent::PairedTemplate {
                            open,
                            close,
                            site: make_site(self.path, self.text, self.lines, stmt.span(), &format!("paired server emitter `{fn_name}`")),
                        });
                    } else if let Some(templates) = self.extract_write_expr_comments(&e.expression, locals, param_names) {
                        events.push(SeqEvent::Emit {
                            templates,
                            site: make_site(self.path, self.text, self.lines, stmt.span(), &format!("comment emit in `{fn_name}`")),
                        });
                    } else {
                        events.push(SeqEvent::ChildWork);
                    }
                }
                Statement::ReturnStatement(r) => {
                    if let Some(arg) = &r.argument
                        && let Some((open, close)) = self.extract_paired_template_expr(arg, locals, param_names)
                    {
                        events.push(SeqEvent::PairedTemplate {
                            open,
                            close,
                            site: make_site(self.path, self.text, self.lines, stmt.span(), &format!("paired server return `{fn_name}`")),
                        });
                    }
                }
                Statement::IfStatement(i) => {
                    // Check if the `if` statement branches purely to choose an opening marker,
                    // while also recursing into each arm for nested pairs.
                    let branch_emits = self.collect_direct_if_emits(i, locals, param_names);
                    if !branch_emits.is_empty() && !self.if_contains_paired_events(i, locals, param_names) {
                        events.push(SeqEvent::Emit {
                            templates: branch_emits,
                            site: make_site(self.path, self.text, self.lines, i.span, &format!("conditional comment emit in `{fn_name}`")),
                        });
                    } else {
                        events.push(SeqEvent::ChildWork);
                    }
                    self.scan_stmt_as_subblock(fn_name, &i.consequent, locals, param_names, out);
                    if let Some(alt) = &i.alternate {
                        self.scan_stmt_as_subblock(fn_name, alt, locals, param_names, out);
                    }
                }
                Statement::TryStatement(t) => {
                    self.scan_block_for_pairs(fn_name, &t.block.body, locals, param_names, out);
                    if let Some(h) = &t.handler {
                        self.scan_block_for_pairs(fn_name, &h.body.body, locals, param_names, out);
                    }
                    if let Some(f) = &t.finalizer {
                        self.scan_block_for_pairs(fn_name, &f.body, locals, param_names, out);
                        // Also surface a `finally { out.push(CLOSE) }` to the enclosing block!
                        for fs in &f.body {
                            if let Statement::ExpressionStatement(e) = fs
                                && let Some(ts) = self.extract_write_expr_comments(&e.expression, locals, param_names)
                            {
                                events.push(SeqEvent::Emit {
                                    templates: ts,
                                    site: make_site(self.path, self.text, self.lines, fs.span(), &format!("finally close in `{fn_name}`")),
                                });
                            }
                        }
                    }
                    events.push(SeqEvent::ChildWork);
                }
                Statement::BlockStatement(b) => {
                    self.scan_block_for_pairs(fn_name, &b.body, locals, param_names, out);
                    events.push(SeqEvent::ChildWork);
                }
                Statement::WhileStatement(w) => {
                    self.scan_stmt_as_subblock(fn_name, &w.body, locals, param_names, out);
                    events.push(SeqEvent::ChildWork);
                }
                Statement::ForStatement(f) => {
                    self.scan_stmt_as_subblock(fn_name, &f.body, locals, param_names, out);
                    events.push(SeqEvent::ChildWork);
                }
                Statement::ForOfStatement(f) => {
                    self.scan_stmt_as_subblock(fn_name, &f.body, locals, param_names, out);
                    events.push(SeqEvent::ChildWork);
                }
                Statement::VariableDeclaration(v) => {
                    for d in &v.declarations {
                        if let Some(init) = &d.init
                            && let Some((open, close)) = self.extract_paired_template_expr(init, locals, param_names)
                        {
                            events.push(SeqEvent::PairedTemplate {
                                open,
                                close,
                                site: make_site(self.path, self.text, self.lines, stmt.span(), &format!("paired template in `{fn_name}`")),
                            });
                        }
                    }
                    events.push(SeqEvent::ChildWork);
                }
                _ => {
                    events.push(SeqEvent::ChildWork);
                }
            }
        }

        self.pair_events_in_block(fn_name, &events, out);
    }

    fn scan_stmt_as_subblock(
        &self,
        fn_name: &str,
        stmt: &Statement<'_>,
        locals: &BTreeMap<String, LocalVarKind>,
        param_names: &BTreeSet<String>,
        out: &mut Vec<ExtractedServerPair>,
    ) {
        match stmt {
            Statement::BlockStatement(b) => self.scan_block_for_pairs(fn_name, &b.body, locals, param_names, out),
            other => self.scan_block_for_pairs(fn_name, std::slice::from_ref(other), locals, param_names, out),
        }
    }

    fn collect_direct_if_emits(
        &self,
        stmt: &oxc_ast::ast::IfStatement<'_>,
        locals: &BTreeMap<String, LocalVarKind>,
        param_names: &BTreeSet<String>,
    ) -> Vec<CommentTemplate> {
        let mut out = Vec::new();
        self.collect_branch_emits_only(&stmt.consequent, locals, param_names, &mut out);
        if let Some(alt) = &stmt.alternate {
            self.collect_branch_emits_only(alt, locals, param_names, &mut out);
        }
        out
    }

    fn collect_branch_emits_only(
        &self,
        stmt: &Statement<'_>,
        locals: &BTreeMap<String, LocalVarKind>,
        param_names: &BTreeSet<String>,
        out: &mut Vec<CommentTemplate>,
    ) {
        match stmt {
            Statement::ExpressionStatement(e) => {
                if let Some(ts) = self.extract_write_expr_comments(&e.expression, locals, param_names) {
                    out.extend(ts);
                }
            }
            Statement::BlockStatement(b) if b.body.len() == 1 => {
                self.collect_branch_emits_only(&b.body[0], locals, param_names, out);
            }
            Statement::IfStatement(i) => {
                self.collect_branch_emits_only(&i.consequent, locals, param_names, out);
                if let Some(alt) = &i.alternate {
                    self.collect_branch_emits_only(alt, locals, param_names, out);
                }
            }
            _ => {}
        }
    }

    fn if_contains_paired_events(
        &self,
        stmt: &oxc_ast::ast::IfStatement<'_>,
        locals: &BTreeMap<String, LocalVarKind>,
        param_names: &BTreeSet<String>,
    ) -> bool {
        let check_branch = |s: &Statement<'_>| match s {
            Statement::BlockStatement(b) => {
                let emit_count = b
                    .body
                    .iter()
                    .filter(|st| {
                        matches!(st, Statement::ExpressionStatement(e) if self.extract_write_expr_comments(&e.expression, locals, param_names).is_some())
                    })
                    .count();
                emit_count >= 2
            }
            _ => false,
        };
        check_branch(&stmt.consequent) || stmt.alternate.as_ref().is_some_and(check_branch)
    }

    fn pair_events_in_block(&self, fn_name: &str, events: &[SeqEvent], out: &mut Vec<ExtractedServerPair>) {
        // First emit any single-template paired events directly.
        for ev in events {
            if let SeqEvent::PairedTemplate { open, close, site } = ev {
                out.push(self.build_pair(fn_name, std::slice::from_ref(open), site, std::slice::from_ref(close), site));
            }
        }

        // Now pair sequential `Emit(open) -> ChildWork -> Emit(close)` within the block.
        let emit_positions: Vec<usize> =
            events.iter().enumerate().filter_map(|(i, e)| matches!(e, SeqEvent::Emit { .. }).then_some(i)).collect();
        if emit_positions.len() < 2 {
            return;
        }
        let first_idx = emit_positions[0];
        let last_idx = *emit_positions.last().unwrap();
        let has_work_between = events[first_idx + 1..last_idx].iter().any(|e| matches!(e, SeqEvent::ChildWork));
        if !has_work_between {
            return;
        }

        let SeqEvent::Emit { templates: close_templates, site: close_site } = &events[last_idx] else { return };

        // Pair every earlier emit (before the closing emit) with the closing emit when they differ
        // or when an earlier emit is unresolved.
        for &pos in &emit_positions[..emit_positions.len() - 1] {
            let SeqEvent::Emit { templates: open_templates, site: open_site } = &events[pos] else { continue };
            out.push(self.build_pair(fn_name, open_templates, open_site, close_templates, close_site));
        }
    }

    fn build_pair(
        &self,
        fn_name: &str,
        open_templates: &[CommentTemplate],
        open_site: &HydrationSite,
        close_templates: &[CommentTemplate],
        close_site: &HydrationSite,
    ) -> ExtractedServerPair {
        let mut pair = ExtractedServerPair {
            close_marker: None,
            close_site: Some(close_site.clone()),
            openings: Vec::new(),
            unknown_reasons: Vec::new(),
            const_origins: Vec::new(),
            extra_digests: Vec::new(),
        };

        for ct in close_templates {
            match ct {
                CommentTemplate::Exact { value, origins, digests } => {
                    pair.close_marker = Some(value.clone());
                    pair.const_origins.extend(origins.iter().cloned());
                    pair.extra_digests.extend(digests.iter().cloned());
                }
                CommentTemplate::Unresolved { reason } => {
                    pair.unknown_reasons.push((format!("closing marker: {reason}"), close_site.clone()));
                }
                CommentTemplate::PrefixNumeric { prefix, .. } | CommentTemplate::PrefixPayload { prefix, .. } => {
                    pair.unknown_reasons
                        .push((format!("dynamic closing marker with prefix `{prefix}` is outside exact-close scope"), close_site.clone()));
                }
            }
        }

        for ot in open_templates {
            match ot {
                CommentTemplate::Exact { value, origins, digests } => {
                    pair.const_origins.extend(origins.iter().cloned());
                    pair.extra_digests.extend(digests.iter().cloned());
                    pair.openings.push(EmittedMarkerIr {
                        pattern: MarkerPattern::Exact(value.clone()),
                        ambiguous_param_kind: false,
                        site: open_site.clone(),
                        emitter_fn: fn_name.to_string(),
                        source_digest: self.env.digest.clone(),
                    });
                }
                CommentTemplate::PrefixNumeric { prefix, ambiguous, origins, digests } => {
                    pair.const_origins.extend(origins.iter().cloned());
                    pair.extra_digests.extend(digests.iter().cloned());
                    pair.openings.push(EmittedMarkerIr {
                        pattern: MarkerPattern::PrefixNumeric { prefix: prefix.clone() },
                        ambiguous_param_kind: *ambiguous,
                        site: open_site.clone(),
                        emitter_fn: fn_name.to_string(),
                        source_digest: self.env.digest.clone(),
                    });
                }
                CommentTemplate::PrefixPayload { prefix, ambiguous, origins, digests } => {
                    pair.const_origins.extend(origins.iter().cloned());
                    pair.extra_digests.extend(digests.iter().cloned());
                    pair.openings.push(EmittedMarkerIr {
                        pattern: MarkerPattern::PrefixPayload { prefix: prefix.clone() },
                        ambiguous_param_kind: *ambiguous,
                        site: open_site.clone(),
                        emitter_fn: fn_name.to_string(),
                        source_digest: self.env.digest.clone(),
                    });
                }
                CommentTemplate::Unresolved { reason } => {
                    pair.unknown_reasons.push((reason.clone(), open_site.clone()));
                }
            }
        }

        pair
    }

    fn extract_write_expr_comments(
        &self,
        expr: &Expression<'_>,
        locals: &BTreeMap<String, LocalVarKind>,
        param_names: &BTreeSet<String>,
    ) -> Option<Vec<CommentTemplate>> {
        match unwrap_expr(expr) {
            Expression::CallExpression(call) => {
                // Direct helper call that itself emits a comment (e.g. `emitOpen(out)`).
                if let Some(name) = callee_helper_name(&call.callee)
                    && let Some(HelperSummary::EmitsComment(ts)) = self.helpers.get(&name)
                {
                    return Some(ts.clone());
                }
                // Buffer/stream write calls: `*.push(x)`, `*.write(x)`, `*.append(x)`.
                let method = member_method_name(&call.callee)?;
                if matches!(method, "push" | "write" | "append") && !call.arguments.is_empty() {
                    let mut all = Vec::new();
                    for arg in &call.arguments {
                        if let Some(e) = arg.as_expression() {
                            all.extend(self.extract_comment_templates(e, locals, param_names));
                        }
                    }
                    if !all.is_empty() {
                        return Some(all);
                    }
                }
                None
            }
            Expression::AssignmentExpression(a) if a.operator == AssignmentOperator::Addition => {
                let ts = self.extract_comment_templates(&a.right, locals, param_names);
                (!ts.is_empty()).then_some(ts)
            }
            _ => None,
        }
    }

    /// Recognizes a single template expression containing both an opening comment before a
    /// dynamic body expression and a closing comment after it, e.g.:
    /// `` `<!--${OPEN}-->${body}<!--${CLOSE}-->` `` or `` `${BLOCK_OPEN}${body}${BLOCK_CLOSE}` ``.
    fn extract_paired_template_expr(
        &self,
        expr: &Expression<'_>,
        locals: &BTreeMap<String, LocalVarKind>,
        param_names: &BTreeSet<String>,
    ) -> Option<(CommentTemplate, CommentTemplate)> {
        let Expression::TemplateLiteral(tpl) = unwrap_expr(expr) else { return None };
        if tpl.expressions.is_empty() {
            return None;
        }
        // Check `${BLOCK_OPEN}${body}${BLOCK_CLOSE}` pattern.
        if tpl.expressions.len() >= 3
            && let Some(first_expr) = tpl.expressions.first()
            && let Some(last_expr) = tpl.expressions.last()
        {
            let opens = self.extract_comment_templates(first_expr, locals, param_names);
            let closes = self.extract_comment_templates(last_expr, locals, param_names);
            if opens.len() == 1 && closes.len() == 1 {
                return Some((opens[0].clone(), closes[0].clone()));
            }
        }
        // Check `<!--...-->${body}<!--...-->` pattern where the template itself has two comments.
        let mut raw_open_prefix = String::new();
        let mut saw_open_start = false;
        let mut open_end_idx = None;
        for (i, q) in tpl.quasis.iter().enumerate() {
            let s = q.value.cooked.as_ref().and_then(|c| c.as_str()).unwrap_or("");
            if !saw_open_start {
                if let Some((_, rest)) = s.split_once("<!--") {
                    saw_open_start = true;
                    if let Some((inner, _)) = rest.split_once("-->") {
                        raw_open_prefix.push_str(inner);
                        open_end_idx = Some(i);
                        break;
                    }
                    raw_open_prefix.push_str(rest);
                }
            } else if let Some((inner, _)) = s.split_once("-->") {
                raw_open_prefix.push_str(inner);
                open_end_idx = Some(i);
                break;
            }
        }
        let open_end = open_end_idx?;
        // Find a second `<!--...-->` near the end of the template.
        let last_q = tpl.quasis.last()?.value.cooked.as_ref().and_then(|c| c.as_str())?;
        if !last_q.contains("-->") {
            return None;
        }
        let mut close_start_idx = None;
        for i in (open_end..tpl.quasis.len()).rev() {
            let s = tpl.quasis[i].value.cooked.as_ref().and_then(|c| c.as_str()).unwrap_or("");
            let search = if i == open_end { s.split_once("-->").map_or("", |(_, after)| after) } else { s };
            if search.contains("<!--") {
                close_start_idx = Some(i);
                break;
            }
        }
        let close_start = close_start_idx?;
        if close_start == open_end && tpl.expressions.len() <= open_end {
            return None;
        }
        // Must have at least one body expression between open_end and close_start.
        if open_end >= close_start {
            return None;
        }
        let open_tpl = self.eval_comment_slice(tpl, 0, open_end, locals, param_names)?;
        let close_tpl = self.eval_comment_slice(tpl, close_start, tpl.quasis.len() - 1, locals, param_names)?;
        Some((open_tpl, close_tpl))
    }

    fn eval_comment_slice(
        &self,
        tpl: &oxc_ast::ast::TemplateLiteral<'_>,
        start_q: usize,
        end_q: usize,
        locals: &BTreeMap<String, LocalVarKind>,
        param_names: &BTreeSet<String>,
    ) -> Option<CommentTemplate> {
        let mut pieces: Vec<CommentPiece> = Vec::new();
        for i in start_q..=end_q {
            let s = tpl.quasis[i].value.cooked.as_ref().and_then(|c| c.as_str()).unwrap_or("");
            let part = if i == start_q && i == end_q {
                let (_, after) = s.split_once("<!--")?;
                let (inner, _) = after.split_once("-->")?;
                inner
            } else if i == start_q {
                let (_, after) = s.split_once("<!--")?;
                after
            } else if i == end_q {
                let (inner, _) = s.split_once("-->")?;
                inner
            } else {
                s
            };
            if !part.is_empty() {
                pieces.push(CommentPiece::Const { text: part.to_string(), origin: None, digest: None });
            }
            if i < end_q
                && let Some(e) = tpl.expressions.get(i)
            {
                pieces.push(self.classify_comment_piece(e, locals, param_names));
            }
        }
        Some(collapse_comment_pieces(pieces))
    }

    fn extract_comment_templates(
        &self,
        expr: &Expression<'_>,
        locals: &BTreeMap<String, LocalVarKind>,
        param_names: &BTreeSet<String>,
    ) -> Vec<CommentTemplate> {
        match unwrap_expr(expr) {
            Expression::ConditionalExpression(c) => {
                let mut out = self.extract_comment_templates(&c.consequent, locals, param_names);
                out.extend(self.extract_comment_templates(&c.alternate, locals, param_names));
                out
            }
            Expression::StringLiteral(s) => {
                let raw = s.value.as_str().unwrap_or("");
                extract_literal_html_comment(raw).into_iter().collect()
            }
            Expression::Identifier(id) => {
                let name = id.name.as_str();
                if let Some(rc) = self.env.resolved.get(name)
                    && let ConstVal::Str(s) = &rc.val
                    && let Some(inner) = strip_html_comment(s)
                {
                    return vec![CommentTemplate::Exact {
                        value: inner.to_string(),
                        origins: rc.origin.iter().cloned().collect(),
                        digests: rc.origin_file.iter().cloned().collect(),
                    }];
                }
                Vec::new()
            }
            Expression::StaticMemberExpression(m) => {
                if let Expression::Identifier(obj) = unwrap_expr(&m.object)
                    && let Some(rc) = self.env.resolved_ns.get(obj.name.as_str()).and_then(|ns| ns.get(m.property.name.as_str()))
                    && let ConstVal::Str(s) = &rc.val
                    && let Some(inner) = strip_html_comment(s)
                {
                    return vec![CommentTemplate::Exact {
                        value: inner.to_string(),
                        origins: rc.origin.iter().cloned().collect(),
                        digests: rc.origin_file.iter().cloned().collect(),
                    }];
                }
                Vec::new()
            }
            Expression::CallExpression(call) => {
                if let Some(name) = callee_helper_name(&call.callee)
                    && let Some(HelperSummary::ReturnsComment(ts)) = self.helpers.get(&name)
                {
                    return ts.clone();
                }
                Vec::new()
            }
            Expression::TemplateLiteral(tpl) => {
                let first_q = tpl.quasis.first().and_then(|q| q.value.cooked.as_ref().and_then(|c| c.as_str())).unwrap_or("");
                let last_q = tpl.quasis.last().and_then(|q| q.value.cooked.as_ref().and_then(|c| c.as_str())).unwrap_or("");
                if !first_q.trim_start().starts_with("<!--") || !last_q.trim_end().ends_with("-->") {
                    return Vec::new();
                }
                if let Some(ct) = self.eval_comment_slice(tpl, 0, tpl.quasis.len() - 1, locals, param_names) {
                    return vec![ct];
                }
                Vec::new()
            }
            Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
                let mut exprs = Vec::new();
                collect_add_operands(expr, &mut exprs);
                let pieces: Vec<CommentPiece> = exprs.into_iter().map(|e| self.classify_comment_piece(e, locals, param_names)).collect();
                if let Some(ct) = comment_from_concat_pieces(pieces) {
                    return vec![ct];
                }
                Vec::new()
            }
            _ => Vec::new(),
        }
    }

    fn classify_comment_piece(
        &self,
        expr: &Expression<'_>,
        locals: &BTreeMap<String, LocalVarKind>,
        param_names: &BTreeSet<String>,
    ) -> CommentPiece {
        match unwrap_expr(expr) {
            Expression::StringLiteral(s) => {
                CommentPiece::Const { text: s.value.as_str().unwrap_or("").to_string(), origin: None, digest: None }
            }
            Expression::NumericLiteral(n) => CommentPiece::Const { text: n.value.to_string(), origin: None, digest: None },
            Expression::Identifier(id) => {
                let name = id.name.as_str();
                if let Some(rc) = self.env.resolved.get(name) {
                    let text = match &rc.val {
                        ConstVal::Str(s) => s.clone(),
                        ConstVal::Int(n) => n.to_string(),
                    };
                    return CommentPiece::Const { text, origin: rc.origin.clone(), digest: rc.origin_file.clone() };
                }
                if self.env.unresolved_names.contains(name) {
                    return CommentPiece::Unresolved { reason: format!("unresolved delimiter constant `{name}`") };
                }
                match locals.get(name).copied() {
                    Some(LocalVarKind::Numeric) => CommentPiece::DynamicNumeric { ambiguous: false },
                    Some(LocalVarKind::SerializedPayload) => CommentPiece::DynamicPayload { ambiguous: false },
                    Some(LocalVarKind::DynamicEscapeCallback) => {
                        CommentPiece::Unresolved { reason: format!("unknown escaping: dynamic escape callback used for `{name}`") }
                    }
                    Some(LocalVarKind::UnknownParam) | None => CommentPiece::DynamicPayload { ambiguous: true },
                }
            }
            Expression::StaticMemberExpression(m) => {
                if let Expression::Identifier(obj) = unwrap_expr(&m.object)
                    && let Some(rc) = self.env.resolved_ns.get(obj.name.as_str()).and_then(|ns| ns.get(m.property.name.as_str()))
                {
                    let text = match &rc.val {
                        ConstVal::Str(s) => s.clone(),
                        ConstVal::Int(n) => n.to_string(),
                    };
                    return CommentPiece::Const { text, origin: rc.origin.clone(), digest: rc.origin_file.clone() };
                }
                if is_obvious_numeric_expr(expr) {
                    CommentPiece::DynamicNumeric { ambiguous: false }
                } else {
                    CommentPiece::DynamicPayload { ambiguous: false }
                }
            }
            Expression::CallExpression(call) => {
                // If calling a parameter callback (e.g. `escapeFn(payload)`), escaping is unknown!
                if let Expression::Identifier(callee_id) = unwrap_expr(&call.callee)
                    && param_names.contains(callee_id.name.as_str())
                {
                    return CommentPiece::Unresolved {
                        reason: format!("unknown escaping: dynamic escape callback `{}`", callee_id.name.as_str()),
                    };
                }
                if is_obvious_numeric_expr(expr) {
                    CommentPiece::DynamicNumeric { ambiguous: false }
                } else {
                    CommentPiece::DynamicPayload { ambiguous: false }
                }
            }
            other => {
                if is_obvious_numeric_expr(other) {
                    CommentPiece::DynamicNumeric { ambiguous: false }
                } else {
                    CommentPiece::DynamicPayload { ambiguous: false }
                }
            }
        }
    }

    fn infer_local_var_kinds(
        &self,
        fn_name: &str,
        params: &FormalParameters<'_>,
        stmts: &[Statement<'_>],
    ) -> BTreeMap<String, LocalVarKind> {
        let mut kinds = BTreeMap::new();
        let param_names = collect_param_names(params);
        let short_name = fn_name.rsplit('.').next().unwrap_or(fn_name);

        for (idx, param) in params.items.iter().enumerate() {
            let BindingPattern::BindingIdentifier(id) = &param.pattern else { continue };
            let name = id.name.as_str().to_string();
            if let Some(ann) = &param.type_annotation {
                match &ann.type_annotation {
                    TSType::TSNumberKeyword(_) => {
                        kinds.insert(name, LocalVarKind::Numeric);
                        continue;
                    }
                    TSType::TSStringKeyword(_) => {
                        kinds.insert(name, LocalVarKind::SerializedPayload);
                        continue;
                    }
                    _ => {}
                }
            }
            if self.numeric_param_hints.get(&(fn_name.to_string(), idx)).copied().unwrap_or(false)
                || self.numeric_param_hints.get(&(short_name.to_string(), idx)).copied().unwrap_or(false)
            {
                kinds.insert(name, LocalVarKind::Numeric);
            } else {
                kinds.insert(name, LocalVarKind::UnknownParam);
            }
        }

        // Scan body statements for local variable initializers & numeric comparisons.
        for stmt in stmts {
            infer_stmt_var_kinds(stmt, &param_names, &mut kinds);
        }
        kinds
    }
}

fn infer_stmt_var_kinds(stmt: &Statement<'_>, param_names: &BTreeSet<String>, kinds: &mut BTreeMap<String, LocalVarKind>) {
    match stmt {
        Statement::VariableDeclaration(v) => {
            for decl in &v.declarations {
                let BindingPattern::BindingIdentifier(id) = &decl.id else { continue };
                let name = id.name.as_str().to_string();
                let Some(init) = &decl.init else { continue };
                if let Expression::CallExpression(call) = unwrap_expr(init)
                    && let Expression::Identifier(callee_id) = unwrap_expr(&call.callee)
                    && param_names.contains(callee_id.name.as_str())
                {
                    kinds.insert(name, LocalVarKind::DynamicEscapeCallback);
                    continue;
                }
                if is_obvious_numeric_expr(init) {
                    kinds.insert(name, LocalVarKind::Numeric);
                } else {
                    kinds.insert(name, LocalVarKind::SerializedPayload);
                }
            }
        }
        Statement::IfStatement(i) => {
            infer_numeric_test_hints(&i.test, kinds);
            infer_stmt_var_kinds(&i.consequent, param_names, kinds);
            if let Some(alt) = &i.alternate {
                infer_stmt_var_kinds(alt, param_names, kinds);
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                infer_stmt_var_kinds(s, param_names, kinds);
            }
        }
        Statement::TryStatement(t) => {
            for s in &t.block.body {
                infer_stmt_var_kinds(s, param_names, kinds);
            }
            if let Some(h) = &t.handler {
                for s in &h.body.body {
                    infer_stmt_var_kinds(s, param_names, kinds);
                }
            }
            if let Some(f) = &t.finalizer {
                for s in &f.body {
                    infer_stmt_var_kinds(s, param_names, kinds);
                }
            }
        }
        _ => {}
    }
}

fn infer_numeric_test_hints(expr: &Expression<'_>, kinds: &mut BTreeMap<String, LocalVarKind>) {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b) => {
            if matches!(
                b.operator,
                BinaryOperator::GreaterThan | BinaryOperator::GreaterEqualThan | BinaryOperator::LessThan | BinaryOperator::LessEqualThan
            ) {
                if let Expression::Identifier(id) = unwrap_expr(&b.left)
                    && is_obvious_numeric_expr(&b.right)
                {
                    kinds.insert(id.name.as_str().to_string(), LocalVarKind::Numeric);
                }
                if let Expression::Identifier(id) = unwrap_expr(&b.right)
                    && is_obvious_numeric_expr(&b.left)
                {
                    kinds.insert(id.name.as_str().to_string(), LocalVarKind::Numeric);
                }
            }
            if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality)
                && let Expression::UnaryExpression(u) = unwrap_expr(&b.left)
                && u.operator == UnaryOperator::Typeof
                && let Expression::Identifier(id) = unwrap_expr(&u.argument)
                && string_literal(&b.right) == Some("number")
            {
                kinds.insert(id.name.as_str().to_string(), LocalVarKind::Numeric);
            }
        }
        Expression::LogicalExpression(l) => {
            infer_numeric_test_hints(&l.left, kinds);
            infer_numeric_test_hints(&l.right, kinds);
        }
        _ => {}
    }
}

#[derive(Debug, Clone)]
enum CommentPiece {
    Const { text: String, origin: Option<(FileId, String)>, digest: Option<(String, String)> },
    DynamicNumeric { ambiguous: bool },
    DynamicPayload { ambiguous: bool },
    Unresolved { reason: String },
}

fn collapse_comment_pieces(pieces: Vec<CommentPiece>) -> CommentTemplate {
    let mut prefix = String::new();
    let mut origins = Vec::new();
    let mut digests = Vec::new();
    let mut saw_numeric = false;
    let mut saw_payload = false;
    let mut ambiguous = true;

    for piece in pieces {
        match piece {
            CommentPiece::Unresolved { reason } => return CommentTemplate::Unresolved { reason },
            CommentPiece::Const { text, origin, digest } => {
                if !saw_numeric && !saw_payload {
                    prefix.push_str(&text);
                }
                if let Some(o) = origin {
                    origins.push(o);
                }
                if let Some(d) = digest {
                    digests.push(d);
                }
            }
            CommentPiece::DynamicNumeric { ambiguous: amb } => {
                if prefix.is_empty() {
                    return CommentTemplate::Unresolved { reason: "dynamic comment marker has no constant prefix".to_string() };
                }
                saw_numeric = true;
                ambiguous &= amb;
            }
            CommentPiece::DynamicPayload { ambiguous: amb } => {
                if prefix.is_empty() {
                    return CommentTemplate::Unresolved { reason: "dynamic comment marker has no constant prefix".to_string() };
                }
                saw_payload = true;
                ambiguous &= amb;
            }
        }
    }

    if saw_payload {
        CommentTemplate::PrefixPayload { prefix, ambiguous, origins, digests }
    } else if saw_numeric {
        CommentTemplate::PrefixNumeric { prefix, ambiguous, origins, digests }
    } else {
        CommentTemplate::Exact { value: prefix, origins, digests }
    }
}

fn comment_from_concat_pieces(mut pieces: Vec<CommentPiece>) -> Option<CommentTemplate> {
    let first_is_open = matches!(pieces.first(), Some(CommentPiece::Const { text, .. }) if text.trim_start().starts_with("<!--"));
    let last_is_close = matches!(pieces.last(), Some(CommentPiece::Const { text, .. }) if text.trim_end().ends_with("-->"));
    if !first_is_open || !last_is_close {
        return None;
    }
    if let Some(CommentPiece::Const { text, .. }) = pieces.first_mut()
        && let Some((_, after)) = text.split_once("<!--")
    {
        *text = after.to_string();
    }
    if let Some(CommentPiece::Const { text, .. }) = pieces.last_mut()
        && let Some((before, _)) = text.rsplit_once("-->")
    {
        *text = before.to_string();
    }
    Some(collapse_comment_pieces(pieces))
}

fn extract_literal_html_comment(raw: &str) -> Option<CommentTemplate> {
    let inner = strip_html_comment(raw)?;
    Some(CommentTemplate::Exact { value: inner.to_string(), origins: Vec::new(), digests: Vec::new() })
}

fn strip_html_comment(raw: &str) -> Option<&str> {
    let trimmed = raw.trim();
    trimmed.strip_prefix("<!--")?.strip_suffix("-->")
}

// ---------------------------------------------------------------------------
// Phase 3: Client-Side Hydration Depth-Walker Extraction
// ---------------------------------------------------------------------------

struct ClientExtractor<'a> {
    path: &'a str,
    text: &'a str,
    lines: &'a LineIndex<'a>,
    env: &'a FileConstSummary,
    /// Single-return boolean helper functions in the same file: name -> (param_name, body_expr_pred).
    pred_helpers: BTreeMap<String, MarkerPred>,
    /// Local string `Set` / `Array` constants: name -> list of resolved strings.
    string_collections: BTreeMap<String, Vec<String>>,
}

fn extract_client_walkers(
    body: &[Statement<'_>],
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    env: &FileConstSummary,
) -> Vec<ClientWalkerIr> {
    let mut ext = ClientExtractor { path, text, lines, env, pred_helpers: BTreeMap::new(), string_collections: BTreeMap::new() };

    for stmt in body {
        ext.collect_local_collections(stmt);
    }
    for stmt in body {
        ext.collect_pred_helpers(stmt);
    }

    let mut out = Vec::new();
    for stmt in body {
        ext.visit_top_stmt(stmt, &mut out);
    }
    out
}

impl<'a> ClientExtractor<'a> {
    fn collect_local_collections(&mut self, stmt: &Statement<'_>) {
        let var: &VariableDeclaration<'_> = match stmt {
            Statement::VariableDeclaration(v) => v,
            Statement::ExportDeclaration(e) => {
                if let Declaration::VariableDeclaration(v) = &e.declaration {
                    v
                } else {
                    return;
                }
            }
            _ => return,
        };
        for decl in &var.declarations {
            let BindingPattern::BindingIdentifier(id) = &decl.id else { continue };
            let Some(init) = &decl.init else { continue };
            if let Some(items) = self.extract_string_collection(init) {
                self.string_collections.insert(id.name.as_str().to_string(), items);
            }
        }
    }

    fn extract_string_collection(&self, expr: &Expression<'_>) -> Option<Vec<String>> {
        let arr = match unwrap_expr(expr) {
            Expression::ArrayExpression(a) => a,
            Expression::NewExpression(n)
                if matches!(unwrap_expr(&n.callee), Expression::Identifier(i) if i.name.as_str() == "Set") && n.arguments.len() == 1 =>
            {
                let Expression::ArrayExpression(a) = unwrap_expr(n.arguments[0].as_expression()?) else { return None };
                a
            }
            _ => return None,
        };
        let mut out = Vec::new();
        for elem in &arr.elements {
            let ArrayExpressionElement::SpreadElement(_) = elem else {
                if let Some(e) = elem.as_expression()
                    && let Some((s, _, _)) = self.resolve_string_expr(e)
                {
                    out.push(s);
                } else {
                    return None;
                }
                continue;
            };
            return None;
        }
        (!out.is_empty()).then_some(out)
    }

    fn collect_pred_helpers(&mut self, stmt: &Statement<'_>) {
        let (name, params, stmts) = match stmt {
            Statement::FunctionDeclaration(f) => {
                let Some(id) = &f.id else { return };
                let Some(b) = &f.body else { return };
                (id.name.as_str(), &f.params, b.statements.as_slice())
            }
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::FunctionDeclaration(f) => {
                    let Some(id) = &f.id else { return };
                    let Some(b) = &f.body else { return };
                    (id.name.as_str(), &f.params, b.statements.as_slice())
                }
                _ => return,
            },
            _ => return,
        };
        if params.items.len() != 1 || stmts.len() != 1 {
            return;
        }
        let BindingPattern::BindingIdentifier(param_id) = &params.items[0].pattern else { return };
        let Statement::ReturnStatement(ret) = &stmts[0] else { return };
        let Some(arg) = &ret.argument else { return };
        let mut origins = Vec::new();
        let mut digests = Vec::new();
        let pred = self.extract_pred(arg, Some(param_id.name.as_str()), None, &mut origins, &mut digests, 0);
        if !matches!(pred, MarkerPred::Opaque(_)) {
            self.pred_helpers.insert(name.to_string(), pred);
        }
    }

    fn visit_top_stmt(&self, stmt: &Statement<'_>, out: &mut Vec<ClientWalkerIr>) {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                let name = f.id.as_ref().map(|i| i.name.as_str()).unwrap_or("<anonymous>");
                if let Some(body) = &f.body {
                    self.analyze_fn(name, &body.statements, out);
                }
            }
            Statement::VariableDeclaration(v) => {
                for decl in &v.declarations {
                    let name = match &decl.id {
                        BindingPattern::BindingIdentifier(id) => id.name.as_str(),
                        _ => "<anonymous>",
                    };
                    let Some(init) = &decl.init else { continue };
                    match unwrap_expr(init) {
                        Expression::ArrowFunctionExpression(a) => {
                            if let ArrowFunctionBody::FunctionBody(b) = &a.body {
                                self.analyze_fn(name, &b.statements, out);
                            }
                        }
                        Expression::FunctionExpression(f) => {
                            if let Some(b) = &f.body {
                                self.analyze_fn(name, &b.statements, out);
                            }
                        }
                        _ => {}
                    }
                }
            }
            Statement::ClassDeclaration(c) => self.visit_class(c, out),
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::FunctionDeclaration(f) => {
                    let name = f.id.as_ref().map(|i| i.name.as_str()).unwrap_or("<anonymous>");
                    if let Some(b) = &f.body {
                        self.analyze_fn(name, &b.statements, out);
                    }
                }
                Declaration::VariableDeclaration(v) => {
                    for decl in &v.declarations {
                        let name = match &decl.id {
                            BindingPattern::BindingIdentifier(id) => id.name.as_str(),
                            _ => "<anonymous>",
                        };
                        let Some(init) = &decl.init else { continue };
                        if let Expression::ArrowFunctionExpression(a) = unwrap_expr(init)
                            && let ArrowFunctionBody::FunctionBody(b) = &a.body
                        {
                            self.analyze_fn(name, &b.statements, out);
                        }
                    }
                }
                Declaration::ClassDeclaration(c) => self.visit_class(c, out),
                _ => {}
            },
            Statement::ExportDefaultDeclaration(e) => match &e.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    let name = f.id.as_ref().map(|i| i.name.as_str()).unwrap_or("default");
                    if let Some(b) = &f.body {
                        self.analyze_fn(name, &b.statements, out);
                    }
                }
                ExportDefaultDeclarationKind::ClassDeclaration(c) => self.visit_class(c, out),
                _ => {}
            },
            _ => {}
        }
    }

    fn visit_class(&self, c: &Class<'_>, out: &mut Vec<ClientWalkerIr>) {
        let cname = c.id.as_ref().map(|id| id.name.as_str()).unwrap_or("");
        for elem in &c.body.body {
            let ClassElement::MethodDefinition(m) = elem else { continue };
            let Some(mname) = prop_key_name(&m.key) else { continue };
            let full = if cname.is_empty() { mname } else { format!("{cname}.{mname}") };
            if let Some(b) = &m.value.body {
                self.analyze_fn(&full, &b.statements, out);
            }
        }
    }

    fn analyze_fn(&self, fn_name: &str, stmts: &[Statement<'_>], out: &mut Vec<ClientWalkerIr>) {
        // Track numeric variables initialized to 0 (candidate depth counters) before loops.
        let mut zero_vars: BTreeSet<String> = BTreeSet::new();
        for stmt in stmts {
            match stmt {
                Statement::VariableDeclaration(v) => {
                    for decl in &v.declarations {
                        let BindingPattern::BindingIdentifier(id) = &decl.id else { continue };
                        if let Some(init) = &decl.init
                            && matches!(unwrap_expr(init), Expression::NumericLiteral(n) if n.value == 0.0)
                        {
                            zero_vars.insert(id.name.as_str().to_string());
                        }
                    }
                }
                Statement::WhileStatement(w) => {
                    if let Some(walker) = self.try_extract_loop_walker(fn_name, w.span, &w.body, &zero_vars) {
                        out.push(walker);
                    }
                }
                Statement::ForStatement(f) => {
                    let mut loop_zeros = zero_vars.clone();
                    if let Some(oxc_ast::ast::ForStatementInit::VariableDeclaration(v)) = &f.init {
                        for decl in &v.declarations {
                            let BindingPattern::BindingIdentifier(id) = &decl.id else { continue };
                            if let Some(init) = &decl.init
                                && matches!(unwrap_expr(init), Expression::NumericLiteral(n) if n.value == 0.0)
                            {
                                loop_zeros.insert(id.name.as_str().to_string());
                            }
                        }
                    }
                    if let Some(walker) = self.try_extract_loop_walker(fn_name, f.span, &f.body, &loop_zeros) {
                        out.push(walker);
                    }
                }
                _ => {}
            }
        }
    }

    fn try_extract_loop_walker(
        &self,
        fn_name: &str,
        loop_span: Span,
        loop_body: &Statement<'_>,
        zero_vars: &BTreeSet<String>,
    ) -> Option<ClientWalkerIr> {
        let body_stmts = match loop_body {
            Statement::BlockStatement(b) => b.body.as_slice(),
            other => std::slice::from_ref(other),
        };

        // Locate the comment-node guard inside the loop body (either `if (node.nodeType === 8) { ... }`
        // or `if (node.nodeType !== 8) { ... continue; }` followed by the rest of the loop body).
        let (node_var, comment_stmts) = self.find_comment_guarded_stmts(body_stmts)?;

        // Check whether the loop removes skipped siblings and ensure forward sibling advancement.
        let removes_siblings = stmts_remove_node(body_stmts, &node_var);
        let mut unknown_reasons = Vec::new();
        if stmts_mutate_sibling_order(body_stmts) {
            unknown_reasons.push((
                "walker mutates sibling order during traversal".to_string(),
                make_site(self.path, self.text, self.lines, loop_span, "unstable sibling order"),
            ));
        }

        // Identify optional local `data` variable initialized from `node.data` / `node.nodeValue`.
        let mut data_var: Option<String> = None;
        for s in comment_stmts {
            if let Statement::VariableDeclaration(v) = s {
                for decl in &v.declarations {
                    let BindingPattern::BindingIdentifier(id) = &decl.id else { continue };
                    if let Some(init) = &decl.init
                        && is_node_comment_data_expr(init, &node_var)
                    {
                        data_var = Some(id.name.as_str().to_string());
                    }
                }
            }
        }

        // Extract depth-changing branches inside the comment-guarded block.
        let mut close_preds: Vec<MarkerPred> = Vec::new();
        let mut open_preds: Vec<MarkerPred> = Vec::new();
        let mut close_branch_site: Option<HydrationSite> = None;
        let mut open_branch_site: Option<HydrationSite> = None;
        let mut first_seen: Option<BranchOrder> = None;
        let mut const_origins: Vec<(FileId, String)> = Vec::new();
        let mut extra_digests: Vec<(String, String)> = Vec::new();
        let mut depth_var_used: Option<String> = None;

        for s in comment_stmts {
            match s {
                Statement::IfStatement(i) => {
                    self.extract_depth_if_chain(
                        i,
                        zero_vars,
                        data_var.as_deref(),
                        Some(node_var.as_str()),
                        &mut depth_var_used,
                        &mut close_preds,
                        &mut open_preds,
                        &mut close_branch_site,
                        &mut open_branch_site,
                        &mut first_seen,
                        &mut const_origins,
                        &mut extra_digests,
                    );
                }
                Statement::SwitchStatement(sw) if is_data_ref(&sw.discriminant, data_var.as_deref(), Some(node_var.as_str())) => {
                    self.extract_depth_switch(
                        sw,
                        zero_vars,
                        &mut depth_var_used,
                        &mut close_preds,
                        &mut open_preds,
                        &mut close_branch_site,
                        &mut open_branch_site,
                        &mut first_seen,
                        &mut const_origins,
                        &mut extra_digests,
                    );
                }
                _ => {}
            }
        }

        // Require BOTH a closing depth-stop/decrement branch AND an opening depth-increment branch
        // so non-hydration comment loops (e.g. removing all comments or counting comments) are ignored.
        if close_preds.is_empty() || open_preds.is_empty() || depth_var_used.is_none() {
            return None;
        }

        let close_pred = combine_or(close_preds);
        let open_pred = combine_or(open_preds);

        // Collect any opaque predicate reasons as unknown_reasons.
        collect_opaque_reasons(
            &close_pred,
            close_branch_site.as_ref().unwrap_or(&make_site(self.path, self.text, self.lines, loop_span, "close branch")),
            &mut unknown_reasons,
        );
        collect_opaque_reasons(
            &open_pred,
            open_branch_site.as_ref().unwrap_or(&make_site(self.path, self.text, self.lines, loop_span, "open branch")),
            &mut unknown_reasons,
        );

        const_origins.sort();
        const_origins.dedup();
        extra_digests.sort();
        extra_digests.dedup();

        Some(ClientWalkerIr {
            package: self.env.package.clone(),
            path: self.path.to_string(),
            fn_name: fn_name.to_string(),
            source_digest: self.env.digest.clone(),
            walker_site: make_site(self.path, self.text, self.lines, loop_span, &format!("client depth walker `{fn_name}`")),
            close_branch_site,
            open_branch_site,
            close_pred,
            open_pred,
            branch_order: first_seen.unwrap_or(BranchOrder::CloseFirst),
            removes_siblings,
            unknown_reasons,
            const_origins,
            extra_digests,
        })
    }

    fn find_comment_guarded_stmts<'b>(&self, stmts: &'b [Statement<'b>]) -> Option<(String, &'b [Statement<'b>])> {
        for (idx, s) in stmts.iter().enumerate() {
            let Statement::IfStatement(i) = s else { continue };
            if let Some((node_var, is_positive)) = self.match_comment_node_guard(&i.test) {
                if is_positive {
                    let inner = match &i.consequent {
                        Statement::BlockStatement(b) => b.body.as_slice(),
                        other => std::slice::from_ref(other),
                    };
                    return Some((node_var, inner));
                } else if stmt_ends_with_continue(&i.consequent) && idx + 1 < stmts.len() {
                    return Some((node_var, &stmts[idx + 1..]));
                }
            }
        }
        None
    }

    /// Matches `node.nodeType === 8`, `node.nodeType === Node.COMMENT_NODE`, `node.nodeType === COMMENT_NODE`
    /// (where `COMMENT_NODE` resolves to `8`), or the `!==` / `!=` negation.
    fn match_comment_node_guard(&self, expr: &Expression<'_>) -> Option<(String, bool)> {
        match unwrap_expr(expr) {
            Expression::BinaryExpression(b) => {
                let positive = match b.operator {
                    BinaryOperator::StrictEquality | BinaryOperator::Equality => true,
                    BinaryOperator::StrictInequality | BinaryOperator::Inequality => false,
                    _ => return None,
                };
                if let Some(nv) = node_type_subject(&b.left)
                    && self.is_comment_node_const(&b.right)
                {
                    return Some((nv, positive));
                }
                if let Some(nv) = node_type_subject(&b.right)
                    && self.is_comment_node_const(&b.left)
                {
                    return Some((nv, positive));
                }
                None
            }
            Expression::LogicalExpression(l) if l.operator == LogicalOperator::And => {
                self.match_comment_node_guard(&l.left).or_else(|| self.match_comment_node_guard(&l.right))
            }
            _ => None,
        }
    }

    fn is_comment_node_const(&self, expr: &Expression<'_>) -> bool {
        match unwrap_expr(expr) {
            Expression::NumericLiteral(n) => n.value == 8.0,
            Expression::StaticMemberExpression(m) => m.property.name.as_str() == "COMMENT_NODE",
            Expression::Identifier(id) => {
                matches!(self.env.resolved.get(id.name.as_str()).map(|c| &c.val), Some(ConstVal::Int(8)))
            }
            _ => false,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn extract_depth_if_chain(
        &self,
        stmt: &oxc_ast::ast::IfStatement<'_>,
        zero_vars: &BTreeSet<String>,
        data_var: Option<&str>,
        node_var: Option<&str>,
        depth_var_used: &mut Option<String>,
        close_preds: &mut Vec<MarkerPred>,
        open_preds: &mut Vec<MarkerPred>,
        close_branch_site: &mut Option<HydrationSite>,
        open_branch_site: &mut Option<HydrationSite>,
        first_seen: &mut Option<BranchOrder>,
        const_origins: &mut Vec<(FileId, String)>,
        extra_digests: &mut Vec<(String, String)>,
    ) {
        let mut cur = Some(stmt);
        while let Some(if_stmt) = cur {
            let role = classify_depth_arm(&if_stmt.consequent, zero_vars);
            match role {
                Some(DepthArmRole::Close(dvar)) => {
                    *depth_var_used = Some(dvar);
                    if first_seen.is_none() {
                        *first_seen = Some(BranchOrder::CloseFirst);
                    }
                    let pred = self.extract_pred(&if_stmt.test, data_var, node_var, const_origins, extra_digests, 0);
                    close_preds.push(pred);
                    if close_branch_site.is_none() {
                        *close_branch_site = Some(make_site(self.path, self.text, self.lines, if_stmt.test.span(), "close-marker check"));
                    }
                }
                Some(DepthArmRole::Open(dvar)) => {
                    *depth_var_used = Some(dvar);
                    if first_seen.is_none() {
                        *first_seen = Some(BranchOrder::OpenFirst);
                    }
                    let pred = self.extract_pred(&if_stmt.test, data_var, node_var, const_origins, extra_digests, 0);
                    open_preds.push(pred);
                    if open_branch_site.is_none() {
                        *open_branch_site = Some(make_site(self.path, self.text, self.lines, if_stmt.test.span(), "open-marker check"));
                    }
                }
                None => {}
            }
            cur = match &if_stmt.alternate {
                Some(Statement::IfStatement(next_if)) => Some(next_if),
                _ => None,
            };
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn extract_depth_switch(
        &self,
        sw: &oxc_ast::ast::SwitchStatement<'_>,
        zero_vars: &BTreeSet<String>,
        depth_var_used: &mut Option<String>,
        close_preds: &mut Vec<MarkerPred>,
        open_preds: &mut Vec<MarkerPred>,
        close_branch_site: &mut Option<HydrationSite>,
        open_branch_site: &mut Option<HydrationSite>,
        first_seen: &mut Option<BranchOrder>,
        const_origins: &mut Vec<(FileId, String)>,
        extra_digests: &mut Vec<(String, String)>,
    ) {
        let mut pending_lits: Vec<String> = Vec::new();
        for case in &sw.cases {
            if let Some(test) = &case.test
                && let Some((s, origin, digest)) = self.resolve_string_expr(test)
            {
                pending_lits.push(s);
                if let Some(o) = origin {
                    const_origins.push(o);
                }
                if let Some(d) = digest {
                    extra_digests.push(d);
                }
            }
            if case.consequent.is_empty() {
                continue;
            }
            if let Some(role) = classify_depth_stmts(&case.consequent, zero_vars) {
                let preds: Vec<MarkerPred> = pending_lits.drain(..).map(MarkerPred::Eq).collect();
                if preds.is_empty() {
                    continue;
                }
                match role {
                    DepthArmRole::Close(dvar) => {
                        *depth_var_used = Some(dvar);
                        if first_seen.is_none() {
                            *first_seen = Some(BranchOrder::CloseFirst);
                        }
                        close_preds.extend(preds);
                        if close_branch_site.is_none() {
                            *close_branch_site = Some(make_site(self.path, self.text, self.lines, case.span, "close-marker case"));
                        }
                    }
                    DepthArmRole::Open(dvar) => {
                        *depth_var_used = Some(dvar);
                        if first_seen.is_none() {
                            *first_seen = Some(BranchOrder::OpenFirst);
                        }
                        open_preds.extend(preds);
                        if open_branch_site.is_none() {
                            *open_branch_site = Some(make_site(self.path, self.text, self.lines, case.span, "open-marker case"));
                        }
                    }
                }
            } else {
                pending_lits.clear();
            }
        }
    }

    fn extract_pred(
        &self,
        expr: &Expression<'_>,
        data_var: Option<&str>,
        node_var: Option<&str>,
        const_origins: &mut Vec<(FileId, String)>,
        extra_digests: &mut Vec<(String, String)>,
        depth: u8,
    ) -> MarkerPred {
        if depth > 12 {
            return MarkerPred::Opaque("predicate nesting depth exceeded".to_string());
        }
        match unwrap_expr(expr) {
            Expression::BooleanLiteral(b) => MarkerPred::Bool(b.value),
            Expression::LogicalExpression(l) => {
                let left = self.extract_pred(&l.left, data_var, node_var, const_origins, extra_digests, depth + 1);
                let right = self.extract_pred(&l.right, data_var, node_var, const_origins, extra_digests, depth + 1);
                match l.operator {
                    LogicalOperator::Or => MarkerPred::Or(Box::new(left), Box::new(right)),
                    LogicalOperator::And => MarkerPred::And(Box::new(left), Box::new(right)),
                    LogicalOperator::Coalesce => MarkerPred::Opaque("nullish coalescing in marker predicate".to_string()),
                }
            }
            Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
                // Recognize `!isNaN(Number(data.slice(k)))` / `!Number.isNaN(Number(data.slice(k)))`
                // / `!isNaN(parseInt(data.slice(k)))`.
                if let Some(pred) = self.match_is_nan_numeric_slice(&u.argument, data_var, node_var) {
                    return pred;
                }
                let inner = self.extract_pred(&u.argument, data_var, node_var, const_origins, extra_digests, depth + 1);
                MarkerPred::Not(Box::new(inner))
            }
            Expression::BinaryExpression(b) => self.extract_binary_pred(b, data_var, node_var, const_origins, extra_digests),
            Expression::CallExpression(call) => self.extract_call_pred(call, data_var, node_var, const_origins, extra_digests),
            _ => MarkerPred::Opaque(format!("unmodeled marker predicate `{}`", slice_span(self.text, expr.span()))),
        }
    }

    fn extract_binary_pred(
        &self,
        b: &oxc_ast::ast::BinaryExpression<'_>,
        data_var: Option<&str>,
        node_var: Option<&str>,
        const_origins: &mut Vec<(FileId, String)>,
        extra_digests: &mut Vec<(String, String)>,
    ) -> MarkerPred {
        let is_eq = matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality);
        let is_neq = matches!(b.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality);

        if is_eq || is_neq {
            // 1. `data === CONST` or `CONST === data`
            if is_data_ref(&b.left, data_var, node_var) {
                return self.resolve_eq_rhs(&b.right, is_eq, const_origins, extra_digests);
            }
            if is_data_ref(&b.right, data_var, node_var) {
                return self.resolve_eq_rhs(&b.left, is_eq, const_origins, extra_digests);
            }

            // 2. `data[i] === '['` or `data.charAt(i) === '['` or `data.charCodeAt(i) === 91`
            if let Some(pred) = self.match_char_at_eq(&b.left, &b.right, is_eq, data_var, node_var, const_origins, extra_digests) {
                return pred;
            }
            if let Some(pred) = self.match_char_at_eq(&b.right, &b.left, is_eq, data_var, node_var, const_origins, extra_digests) {
                return pred;
            }

            // 3. `data.slice(0, k) === prefix` / `data.substring(0, k) === prefix`
            if let Some(pred) = self.match_prefix_slice_eq(&b.left, &b.right, is_eq, data_var, node_var, const_origins, extra_digests) {
                return pred;
            }
            if let Some(pred) = self.match_prefix_slice_eq(&b.right, &b.left, is_eq, data_var, node_var, const_origins, extra_digests) {
                return pred;
            }

            // 4. `data.indexOf(prefix) === 0`
            if let Some(pred) = self.match_index_of_zero(&b.left, &b.right, is_eq, data_var, node_var, const_origins, extra_digests) {
                return pred;
            }
            if let Some(pred) = self.match_index_of_zero(&b.right, &b.left, is_eq, data_var, node_var, const_origins, extra_digests) {
                return pred;
            }
        }

        // 5. `data.length <op> n`
        if let Some(op) = binary_to_len_op(b.operator) {
            if is_data_length(&b.left, data_var, node_var)
                && let Some(n) = nonneg_int_literal(&b.right)
            {
                return MarkerPred::LengthCmp { op, value: n };
            }
            if is_data_length(&b.right, data_var, node_var)
                && let Some(n) = nonneg_int_literal(&b.left)
            {
                return MarkerPred::LengthCmp { op: flip_len_op(op), value: n };
            }
        }

        MarkerPred::Opaque(format!("unmodeled comparison `{}`", slice_span(self.text, b.span)))
    }

    fn resolve_eq_rhs(
        &self,
        rhs: &Expression<'_>,
        is_eq: bool,
        const_origins: &mut Vec<(FileId, String)>,
        extra_digests: &mut Vec<(String, String)>,
    ) -> MarkerPred {
        if let Some((s, origin, digest)) = self.resolve_string_expr(rhs) {
            if let Some(o) = origin {
                const_origins.push(o);
            }
            if let Some(d) = digest {
                extra_digests.push(d);
            }
            return if is_eq { MarkerPred::Eq(s) } else { MarkerPred::Neq(s) };
        }
        if let Expression::Identifier(id) = unwrap_expr(rhs) {
            return MarkerPred::Opaque(format!("unresolved delimiter constant `{}`", id.name.as_str()));
        }
        MarkerPred::Opaque(format!("unresolved marker value `{}`", slice_span(self.text, rhs.span())))
    }

    #[allow(clippy::too_many_arguments)]
    fn match_char_at_eq(
        &self,
        lhs: &Expression<'_>,
        rhs: &Expression<'_>,
        is_eq: bool,
        data_var: Option<&str>,
        node_var: Option<&str>,
        const_origins: &mut Vec<(FileId, String)>,
        extra_digests: &mut Vec<(String, String)>,
    ) -> Option<MarkerPred> {
        match unwrap_expr(lhs) {
            Expression::ComputedMemberExpression(m) if is_data_ref(&m.object, data_var, node_var) => {
                let idx = nonneg_int_literal(&m.expression)?;
                let (s, origin, digest) = self.resolve_string_expr(rhs)?;
                if let Some(o) = origin {
                    const_origins.push(o);
                }
                if let Some(d) = digest {
                    extra_digests.push(d);
                }
                let mut chars = s.chars();
                let ch = chars.next()?;
                if chars.next().is_some() {
                    return Some(MarkerPred::Bool(!is_eq));
                }
                let p = MarkerPred::CharAtEq { index: idx, ch };
                Some(if is_eq { p } else { MarkerPred::Not(Box::new(p)) })
            }
            Expression::CallExpression(call) if call.arguments.len() == 1 => {
                let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) else { return None };
                if !is_data_ref(&m.object, data_var, node_var) {
                    return None;
                }
                let idx = nonneg_int_literal(call.arguments[0].as_expression()?)?;
                match m.property.name.as_str() {
                    "charAt" => {
                        let (s, origin, digest) = self.resolve_string_expr(rhs)?;
                        if let Some(o) = origin {
                            const_origins.push(o);
                        }
                        if let Some(d) = digest {
                            extra_digests.push(d);
                        }
                        let mut chars = s.chars();
                        let ch = chars.next()?;
                        if chars.next().is_some() {
                            return Some(MarkerPred::Bool(!is_eq));
                        }
                        let p = MarkerPred::CharAtEq { index: idx, ch };
                        Some(if is_eq { p } else { MarkerPred::Not(Box::new(p)) })
                    }
                    "charCodeAt" => {
                        let code = nonneg_int_literal(rhs)?;
                        let ch = char::from_u32(code as u32)?;
                        let p = MarkerPred::CharAtEq { index: idx, ch };
                        Some(if is_eq { p } else { MarkerPred::Not(Box::new(p)) })
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn match_prefix_slice_eq(
        &self,
        lhs: &Expression<'_>,
        rhs: &Expression<'_>,
        is_eq: bool,
        data_var: Option<&str>,
        node_var: Option<&str>,
        const_origins: &mut Vec<(FileId, String)>,
        extra_digests: &mut Vec<(String, String)>,
    ) -> Option<MarkerPred> {
        let Expression::CallExpression(call) = unwrap_expr(lhs) else { return None };
        let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) else { return None };
        if !is_data_ref(&m.object, data_var, node_var) || !matches!(m.property.name.as_str(), "slice" | "substring") {
            return None;
        }
        if call.arguments.len() != 2 || nonneg_int_literal(call.arguments[0].as_expression()?) != Some(0) {
            return None;
        }
        let end = nonneg_int_literal(call.arguments[1].as_expression()?)?;
        let (s, origin, digest) = self.resolve_string_expr(rhs)?;
        if let Some(o) = origin {
            const_origins.push(o);
        }
        if let Some(d) = digest {
            extra_digests.push(d);
        }
        if s.chars().count() != end {
            return Some(MarkerPred::Bool(!is_eq));
        }
        let p = MarkerPred::StartsWith(s);
        Some(if is_eq { p } else { MarkerPred::Not(Box::new(p)) })
    }

    #[allow(clippy::too_many_arguments)]
    fn match_index_of_zero(
        &self,
        lhs: &Expression<'_>,
        rhs: &Expression<'_>,
        is_eq: bool,
        data_var: Option<&str>,
        node_var: Option<&str>,
        const_origins: &mut Vec<(FileId, String)>,
        extra_digests: &mut Vec<(String, String)>,
    ) -> Option<MarkerPred> {
        if nonneg_int_literal(rhs) != Some(0) {
            return None;
        }
        let Expression::CallExpression(call) = unwrap_expr(lhs) else { return None };
        let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) else { return None };
        if !is_data_ref(&m.object, data_var, node_var) || m.property.name.as_str() != "indexOf" || call.arguments.len() != 1 {
            return None;
        }
        let (s, origin, digest) = self.resolve_string_expr(call.arguments[0].as_expression()?)?;
        if let Some(o) = origin {
            const_origins.push(o);
        }
        if let Some(d) = digest {
            extra_digests.push(d);
        }
        let p = MarkerPred::StartsWith(s);
        Some(if is_eq { p } else { MarkerPred::Not(Box::new(p)) })
    }

    fn extract_call_pred(
        &self,
        call: &CallExpression<'_>,
        data_var: Option<&str>,
        node_var: Option<&str>,
        const_origins: &mut Vec<(FileId, String)>,
        extra_digests: &mut Vec<(String, String)>,
    ) -> MarkerPred {
        // 1. `data.startsWith(prefix)` / `data.endsWith(suffix)`
        if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) {
            let method = m.property.name.as_str();
            if is_data_ref(&m.object, data_var, node_var) && call.arguments.len() == 1 {
                let arg = call.arguments[0].as_expression();
                if matches!(method, "startsWith" | "endsWith") {
                    let Some(arg_expr) = arg else {
                        return MarkerPred::Opaque(format!("missing argument to `.{method}`"));
                    };
                    if let Some((s, origin, digest)) = self.resolve_string_expr(arg_expr) {
                        if let Some(o) = origin {
                            const_origins.push(o);
                        }
                        if let Some(d) = digest {
                            extra_digests.push(d);
                        }
                        return if method == "startsWith" { MarkerPred::StartsWith(s) } else { MarkerPred::EndsWith(s) };
                    }
                    if let Expression::Identifier(id) = unwrap_expr(arg_expr) {
                        return MarkerPred::Opaque(format!("unresolved delimiter constant `{}`", id.name.as_str()));
                    }
                    return MarkerPred::Opaque(format!("unresolved argument to `.{method}`"));
                }
            }

            // 2. `Number.isFinite(Number(data.slice(k)))`
            if method == "isFinite"
                && matches!(unwrap_expr(&m.object), Expression::Identifier(i) if i.name.as_str() == "Number")
                && call.arguments.len() == 1
                && let Some(arg) = call.arguments[0].as_expression()
                && let Some(offset) = match_numeric_parse_of_data_slice(arg, data_var, node_var).map(|(o, _)| o)
            {
                return MarkerPred::SliceNumeric { offset, parse_int: false, signed_int_only: false };
            }

            // 3. `SET.has(data)` or `ARR.includes(data)`
            if matches!(method, "has" | "includes")
                && call.arguments.len() == 1
                && call.arguments[0].as_expression().is_some_and(|a| is_data_ref(a, data_var, node_var))
            {
                if let Expression::Identifier(obj) = unwrap_expr(&m.object)
                    && let Some(items) = self.string_collections.get(obj.name.as_str())
                {
                    return combine_or(items.iter().cloned().map(MarkerPred::Eq).collect());
                }
                if let Some(items) = self.extract_string_collection(&m.object) {
                    return combine_or(items.into_iter().map(MarkerPred::Eq).collect());
                }
            }

            // 4. `/regex/.test(data)` or `/regex/.test(data.slice(k))`
            if method == "test"
                && call.arguments.len() == 1
                && let Expression::RegExpLiteral(re) = unwrap_expr(&m.object)
                && let Some(arg) = call.arguments[0].as_expression()
            {
                let pat = re.regex.pattern.text.as_str();
                if is_data_ref(arg, data_var, node_var)
                    && let Some(pred) = parse_simple_marker_regex(pat)
                {
                    return pred;
                }
                if let Some(offset) = match_data_slice_offset(arg, data_var, node_var)
                    && matches!(pat, r"^-?\d+$" | r"^[+-]?\d+$")
                {
                    return MarkerPred::SliceNumeric { offset, parse_int: false, signed_int_only: true };
                }
            }
        }

        // 5. `isFinite(Number(data.slice(k)))`
        if let Expression::Identifier(id) = unwrap_expr(&call.callee) {
            let name = id.name.as_str();
            if name == "isFinite"
                && call.arguments.len() == 1
                && let Some(arg) = call.arguments[0].as_expression()
                && let Some((offset, parse_int)) = match_numeric_parse_of_data_slice(arg, data_var, node_var)
            {
                return MarkerPred::SliceNumeric { offset, parse_int, signed_int_only: false };
            }
            if call.arguments.len() == 1
                && call.arguments[0].as_expression().is_some_and(|a| is_data_ref(a, data_var, node_var))
                && let Some(inlined) = self.pred_helpers.get(name)
            {
                return inlined.clone();
            }
        }

        MarkerPred::Opaque(format!("unmodeled call `{}` in marker predicate", slice_span(self.text, call.span)))
    }

    fn match_is_nan_numeric_slice(&self, expr: &Expression<'_>, data_var: Option<&str>, node_var: Option<&str>) -> Option<MarkerPred> {
        let Expression::CallExpression(call) = unwrap_expr(expr) else { return None };
        if call.arguments.len() != 1 {
            return None;
        }
        let is_nan_call = match unwrap_expr(&call.callee) {
            Expression::Identifier(id) => id.name.as_str() == "isNaN",
            Expression::StaticMemberExpression(m) => {
                matches!(unwrap_expr(&m.object), Expression::Identifier(i) if i.name.as_str() == "Number")
                    && m.property.name.as_str() == "isNaN"
            }
            _ => false,
        };
        if !is_nan_call {
            return None;
        }
        let arg = call.arguments[0].as_expression()?;
        let (offset, parse_int) = match_numeric_parse_of_data_slice(arg, data_var, node_var)?;
        Some(MarkerPred::SliceNumeric { offset, parse_int, signed_int_only: false })
    }

    fn resolve_string_expr(&self, expr: &Expression<'_>) -> Option<ResolvedString> {
        match unwrap_expr(expr) {
            Expression::StringLiteral(s) => Some((s.value.as_str()?.to_string(), None, None)),
            Expression::TemplateLiteral(t) if t.expressions.is_empty() => {
                let s = t.quasis.first()?.value.cooked.as_ref()?.as_str()?;
                Some((s.to_string(), None, None))
            }
            Expression::Identifier(id) => {
                let rc = self.env.resolved.get(id.name.as_str())?;
                let ConstVal::Str(s) = &rc.val else { return None };
                Some((s.clone(), rc.origin.clone(), rc.origin_file.clone()))
            }
            Expression::StaticMemberExpression(m) => {
                let Expression::Identifier(obj) = unwrap_expr(&m.object) else { return None };
                let rc = self.env.resolved_ns.get(obj.name.as_str())?.get(m.property.name.as_str())?;
                let ConstVal::Str(s) = &rc.val else { return None };
                Some((s.clone(), rc.origin.clone(), rc.origin_file.clone()))
            }
            _ => None,
        }
    }
}

#[derive(Debug, Clone)]
enum DepthArmRole {
    Close(String),
    Open(String),
}

fn classify_depth_arm(stmt: &Statement<'_>, zero_vars: &BTreeSet<String>) -> Option<DepthArmRole> {
    match stmt {
        Statement::BlockStatement(b) => classify_depth_stmts(&b.body, zero_vars),
        other => classify_depth_stmts(std::slice::from_ref(other), zero_vars),
    }
}

fn classify_depth_stmts(stmts: &[Statement<'_>], zero_vars: &BTreeSet<String>) -> Option<DepthArmRole> {
    let mut dec_var: Option<String> = None;
    let mut inc_var: Option<String> = None;
    let mut has_zero_exit = false;

    for s in stmts {
        match s {
            Statement::ExpressionStatement(e) => {
                if let Some((v, delta)) = match_depth_update(&e.expression, zero_vars) {
                    if delta > 0 {
                        inc_var = Some(v);
                    } else if delta < 0 {
                        dec_var = Some(v);
                    }
                }
            }
            Statement::IfStatement(i) => {
                if let Some((v, dec_in_test)) = match_zero_depth_test(&i.test, zero_vars)
                    && stmt_exits_loop(&i.consequent)
                {
                    has_zero_exit = true;
                    if dec_in_test || dec_var.is_none() {
                        dec_var = Some(v);
                    }
                }
            }
            _ => {}
        }
    }

    if has_zero_exit && let Some(v) = dec_var {
        return Some(DepthArmRole::Close(v));
    }
    if let Some(v) = inc_var {
        return Some(DepthArmRole::Open(v));
    }
    None
}

fn match_depth_update(expr: &Expression<'_>, zero_vars: &BTreeSet<String>) -> Option<(String, i32)> {
    match unwrap_expr(expr) {
        Expression::UpdateExpression(u) => {
            let SimpleAssignmentTarget::AssignmentTargetIdentifier(id) = &u.argument else { return None };
            let name = id.name.as_str();
            if !zero_vars.contains(name) {
                return None;
            }
            let delta = match u.operator {
                UpdateOperator::Increment => 1,
                UpdateOperator::Decrement => -1,
            };
            Some((name.to_string(), delta))
        }
        Expression::AssignmentExpression(a) => {
            let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left else { return None };
            let name = id.name.as_str();
            if !zero_vars.contains(name) {
                return None;
            }
            match a.operator {
                AssignmentOperator::Addition if nonneg_int_literal(&a.right) == Some(1) => Some((name.to_string(), 1)),
                AssignmentOperator::Subtraction if nonneg_int_literal(&a.right) == Some(1) => Some((name.to_string(), -1)),
                AssignmentOperator::Assign => {
                    let Expression::BinaryExpression(b) = unwrap_expr(&a.right) else { return None };
                    let matches_lhs = matches!(unwrap_expr(&b.left), Expression::Identifier(i) if i.name.as_str() == name);
                    if !matches_lhs || nonneg_int_literal(&b.right) != Some(1) {
                        return None;
                    }
                    match b.operator {
                        BinaryOperator::Addition => Some((name.to_string(), 1)),
                        BinaryOperator::Subtraction => Some((name.to_string(), -1)),
                        _ => None,
                    }
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn match_zero_depth_test(expr: &Expression<'_>, zero_vars: &BTreeSet<String>) -> Option<(String, bool)> {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b) => {
            let zero_cmp = matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality | BinaryOperator::LessEqualThan);
            let neg_cmp = matches!(b.operator, BinaryOperator::LessThan);
            if zero_cmp {
                if let Expression::Identifier(id) = unwrap_expr(&b.left)
                    && zero_vars.contains(id.name.as_str())
                    && nonneg_int_literal(&b.right) == Some(0)
                {
                    return Some((id.name.as_str().to_string(), false));
                }
                if let Expression::Identifier(id) = unwrap_expr(&b.right)
                    && zero_vars.contains(id.name.as_str())
                    && nonneg_int_literal(&b.left) == Some(0)
                {
                    return Some((id.name.as_str().to_string(), false));
                }
                if let Some((v, -1)) = match_depth_update(&b.left, zero_vars)
                    && nonneg_int_literal(&b.right) == Some(0)
                {
                    return Some((v, true));
                }
            }
            if neg_cmp
                && let Some((v, -1)) = match_depth_update(&b.left, zero_vars)
                && nonneg_int_literal(&b.right) == Some(0)
            {
                return Some((v, true));
            }
            None
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            if let Expression::Identifier(id) = unwrap_expr(&u.argument)
                && zero_vars.contains(id.name.as_str())
            {
                return Some((id.name.as_str().to_string(), false));
            }
            None
        }
        _ => None,
    }
}

fn stmt_exits_loop(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ReturnStatement(_) | Statement::BreakStatement(_) => true,
        Statement::BlockStatement(b) => b.body.iter().any(stmt_exits_loop),
        _ => false,
    }
}

fn stmt_ends_with_continue(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ContinueStatement(_) => true,
        Statement::BlockStatement(b) => b.body.last().is_some_and(stmt_ends_with_continue),
        _ => false,
    }
}

fn stmts_remove_node(stmts: &[Statement<'_>], node_var: &str) -> bool {
    stmts.iter().any(|s| stmt_removes_node(s, node_var))
}

fn stmt_removes_node(stmt: &Statement<'_>, node_var: &str) -> bool {
    match stmt {
        Statement::ExpressionStatement(e) => expr_removes_node(&e.expression, node_var),
        Statement::IfStatement(i) => {
            stmt_removes_node(&i.consequent, node_var) || i.alternate.as_ref().is_some_and(|a| stmt_removes_node(a, node_var))
        }
        Statement::BlockStatement(b) => stmts_remove_node(&b.body, node_var),
        _ => false,
    }
}

fn expr_removes_node(expr: &Expression<'_>, node_var: &str) -> bool {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) {
                let prop = m.property.name.as_str();
                if prop == "remove" && matches!(unwrap_expr(&m.object), Expression::Identifier(i) if i.name.as_str() == node_var) {
                    return true;
                }
                if prop == "removeChild"
                    && call
                        .arguments
                        .first()
                        .and_then(Argument::as_expression)
                        .is_some_and(|a| matches!(unwrap_expr(a), Expression::Identifier(i) if i.name.as_str() == node_var))
                {
                    return true;
                }
            }
            false
        }
        _ => false,
    }
}

fn stmts_mutate_sibling_order(stmts: &[Statement<'_>]) -> bool {
    stmts.iter().any(stmt_mutates_sibling_order)
}

fn stmt_mutates_sibling_order(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ExpressionStatement(e) => {
            matches!(
                unwrap_expr(&e.expression),
                Expression::CallExpression(call)
                    if member_method_name(&call.callee).is_some_and(|m| matches!(m, "insertBefore" | "appendChild" | "replaceChild" | "before" | "after"))
            )
        }
        Statement::IfStatement(i) => {
            stmt_mutates_sibling_order(&i.consequent) || i.alternate.as_ref().is_some_and(stmt_mutates_sibling_order)
        }
        Statement::BlockStatement(b) => stmts_mutate_sibling_order(&b.body),
        _ => false,
    }
}

fn node_type_subject(expr: &Expression<'_>) -> Option<String> {
    let Expression::StaticMemberExpression(m) = unwrap_expr(expr) else { return None };
    if m.property.name.as_str() != "nodeType" {
        return None;
    }
    match unwrap_expr(&m.object) {
        Expression::Identifier(id) => Some(id.name.as_str().to_string()),
        _ => None,
    }
}

fn is_node_comment_data_expr(expr: &Expression<'_>, node_var: &str) -> bool {
    let Expression::StaticMemberExpression(m) = unwrap_expr(expr) else { return false };
    matches!(m.property.name.as_str(), "data" | "nodeValue" | "textContent")
        && matches!(unwrap_expr(&m.object), Expression::Identifier(i) if i.name.as_str() == node_var)
}

fn is_data_ref(expr: &Expression<'_>, data_var: Option<&str>, node_var: Option<&str>) -> bool {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => data_var.is_some_and(|dv| id.name.as_str() == dv),
        other => node_var.is_some_and(|nv| is_node_comment_data_expr(other, nv)),
    }
}

fn is_data_length(expr: &Expression<'_>, data_var: Option<&str>, node_var: Option<&str>) -> bool {
    let Expression::StaticMemberExpression(m) = unwrap_expr(expr) else { return false };
    m.property.name.as_str() == "length" && is_data_ref(&m.object, data_var, node_var)
}

fn match_numeric_parse_of_data_slice(expr: &Expression<'_>, data_var: Option<&str>, node_var: Option<&str>) -> Option<(usize, bool)> {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            let is_number = matches!(unwrap_expr(&call.callee), Expression::Identifier(i) if i.name.as_str() == "Number");
            let is_parse_int = match unwrap_expr(&call.callee) {
                Expression::Identifier(i) => i.name.as_str() == "parseInt",
                Expression::StaticMemberExpression(m) => {
                    matches!(unwrap_expr(&m.object), Expression::Identifier(i) if i.name.as_str() == "Number")
                        && m.property.name.as_str() == "parseInt"
                }
                _ => false,
            };
            if (!is_number && !is_parse_int) || call.arguments.is_empty() {
                return None;
            }
            let arg = call.arguments[0].as_expression()?;
            let offset = match_data_slice_offset(arg, data_var, node_var)?;
            Some((offset, is_parse_int))
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryPlus => {
            let offset = match_data_slice_offset(&u.argument, data_var, node_var)?;
            Some((offset, false))
        }
        other => {
            let offset = match_data_slice_offset(other, data_var, node_var)?;
            Some((offset, false))
        }
    }
}

fn match_data_slice_offset(expr: &Expression<'_>, data_var: Option<&str>, node_var: Option<&str>) -> Option<usize> {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return None };
    let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) else { return None };
    if !is_data_ref(&m.object, data_var, node_var) || !matches!(m.property.name.as_str(), "slice" | "substring") {
        return None;
    }
    if call.arguments.len() != 1 {
        return None;
    }
    nonneg_int_literal(call.arguments[0].as_expression()?)
}

fn parse_simple_marker_regex(pat: &str) -> Option<MarkerPred> {
    let body = pat.strip_prefix('^')?;
    // Match `^<escaped-prefix>-?\d+$` or `^<escaped-prefix>[+-]?\d+$`
    if let Some(pref_raw) = body.strip_suffix(r"-?\d+$").or_else(|| body.strip_suffix(r"[+-]?\d+$")) {
        let prefix = unescape_simple_regex_literal(pref_raw)?;
        return Some(MarkerPred::RegexPrefixNumeric { prefix, allow_negative: true });
    }
    if let Some(pref_raw) = body.strip_suffix(r"\d+$") {
        let prefix = unescape_simple_regex_literal(pref_raw)?;
        return Some(MarkerPred::RegexPrefixNumeric { prefix, allow_negative: false });
    }
    // Match `^<escaped-prefix>` (prefix check)
    if let Some(exact_raw) = body.strip_suffix('$') {
        let exact = unescape_simple_regex_literal(exact_raw)?;
        return Some(MarkerPred::Eq(exact));
    }
    let prefix = unescape_simple_regex_literal(body)?;
    Some(MarkerPred::StartsWith(prefix))
}

fn unescape_simple_regex_literal(raw: &str) -> Option<String> {
    let mut out = String::new();
    let mut chars = raw.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            let next = chars.next()?;
            if matches!(next, '[' | ']' | '?' | '!' | '.' | '+' | '*' | '(' | ')' | '{' | '}' | '^' | '$' | '|' | '/' | '\\' | '-') {
                out.push(next);
            } else {
                return None;
            }
        } else if matches!(c, '[' | ']' | '?' | '+' | '*' | '(' | ')' | '{' | '}' | '^' | '$' | '|' | '.') {
            return None;
        } else {
            out.push(c);
        }
    }
    (!out.is_empty()).then_some(out)
}

fn combine_or(preds: Vec<MarkerPred>) -> MarkerPred {
    let mut iter = preds.into_iter();
    let Some(first) = iter.next() else { return MarkerPred::Bool(false) };
    iter.fold(first, |acc, p| MarkerPred::Or(Box::new(acc), Box::new(p)))
}

fn collect_opaque_reasons(pred: &MarkerPred, site: &HydrationSite, out: &mut Vec<(String, HydrationSite)>) {
    match pred {
        MarkerPred::Opaque(reason) => {
            if !out.iter().any(|(r, _)| r == reason) {
                out.push((reason.clone(), site.clone()));
            }
        }
        MarkerPred::Or(a, b) | MarkerPred::And(a, b) => {
            collect_opaque_reasons(a, site, out);
            collect_opaque_reasons(b, site, out);
        }
        MarkerPred::Not(inner) => collect_opaque_reasons(inner, site, out),
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Small AST Utilities
// ---------------------------------------------------------------------------

fn unwrap_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(a) => expr = &a.expression,
            Expression::TSSatisfiesExpression(s) => expr = &s.expression,
            Expression::TSNonNullExpression(n) => expr = &n.expression,
            Expression::TSTypeAssertion(t) => expr = &t.expression,
            _ => return expr,
        }
    }
}

fn prop_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str().to_string()),
        PropertyKey::PrivateIdentifier(id) => Some(format!("#{}", id.name.as_str())),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(str::to_string),
        _ => None,
    }
}

fn member_method_name<'a>(callee: &'a Expression<'a>) -> Option<&'a str> {
    match unwrap_expr(callee) {
        Expression::StaticMemberExpression(m) => Some(m.property.name.as_str()),
        _ => None,
    }
}

fn callee_helper_name(callee: &Expression<'_>) -> Option<String> {
    match unwrap_expr(callee) {
        Expression::Identifier(id) => Some(id.name.as_str().to_string()),
        Expression::StaticMemberExpression(m) => match unwrap_expr(&m.object) {
            Expression::Identifier(obj) => Some(format!("{}.{}", obj.name.as_str(), m.property.name.as_str())),
            Expression::ThisExpression(_) => Some(m.property.name.as_str().to_string()),
            _ => None,
        },
        Expression::PrivateFieldExpression(pf) => match unwrap_expr(&pf.object) {
            Expression::Identifier(obj) => Some(format!("{}.#{}", obj.name.as_str(), pf.field.name.as_str())),
            Expression::ThisExpression(_) => Some(format!("#{}", pf.field.name.as_str())),
            _ => None,
        },
        _ => None,
    }
}

fn collect_param_names(params: &FormalParameters<'_>) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for p in &params.items {
        if let BindingPattern::BindingIdentifier(id) = &p.pattern {
            out.insert(id.name.as_str().to_string());
        }
    }
    out
}

fn collect_add_operands<'a>(expr: &'a Expression<'a>, out: &mut Vec<&'a Expression<'a>>) {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
            collect_add_operands(&b.left, out);
            collect_add_operands(&b.right, out);
        }
        other => out.push(other),
    }
}

fn is_obvious_numeric_expr(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::NumericLiteral(_) => true,
        Expression::UnaryExpression(u) => {
            matches!(u.operator, UnaryOperator::UnaryNegation | UnaryOperator::UnaryPlus | UnaryOperator::BitwiseNot)
        }
        Expression::BinaryExpression(b) => matches!(
            b.operator,
            BinaryOperator::Subtraction
                | BinaryOperator::Multiplication
                | BinaryOperator::Division
                | BinaryOperator::Remainder
                | BinaryOperator::BitwiseOR
                | BinaryOperator::BitwiseAnd
                | BinaryOperator::BitwiseXOR
                | BinaryOperator::ShiftLeft
                | BinaryOperator::ShiftRight
                | BinaryOperator::ShiftRightZeroFill
        ),
        Expression::ConditionalExpression(c) => is_obvious_numeric_expr(&c.consequent) && is_obvious_numeric_expr(&c.alternate),
        Expression::CallExpression(call) => match unwrap_expr(&call.callee) {
            Expression::Identifier(i) => matches!(i.name.as_str(), "Number" | "parseInt" | "parseFloat"),
            Expression::StaticMemberExpression(m) => {
                matches!(unwrap_expr(&m.object), Expression::Identifier(i) if i.name.as_str() == "Math" || i.name.as_str() == "Number")
                    || matches!(m.property.name.as_str(), "indexOf" | "lastIndexOf" | "findIndex")
            }
            _ => false,
        },
        Expression::StaticMemberExpression(m) => m.property.name.as_str() == "length",
        _ => false,
    }
}

fn string_literal<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match unwrap_expr(expr) {
        Expression::StringLiteral(s) => s.value.as_str(),
        _ => None,
    }
}

fn nonneg_int_literal(expr: &Expression<'_>) -> Option<usize> {
    match unwrap_expr(expr) {
        Expression::NumericLiteral(n) if n.value.fract() == 0.0 && n.value >= 0.0 && n.value <= (usize::MAX as f64) => {
            Some(n.value as usize)
        }
        _ => None,
    }
}

fn binary_to_len_op(op: BinaryOperator) -> Option<LenCmpOp> {
    match op {
        BinaryOperator::StrictEquality | BinaryOperator::Equality => Some(LenCmpOp::Eq),
        BinaryOperator::StrictInequality | BinaryOperator::Inequality => Some(LenCmpOp::Neq),
        BinaryOperator::GreaterThan => Some(LenCmpOp::Gt),
        BinaryOperator::GreaterEqualThan => Some(LenCmpOp::Ge),
        BinaryOperator::LessThan => Some(LenCmpOp::Lt),
        BinaryOperator::LessEqualThan => Some(LenCmpOp::Le),
        _ => None,
    }
}

fn flip_len_op(op: LenCmpOp) -> LenCmpOp {
    match op {
        LenCmpOp::Eq => LenCmpOp::Eq,
        LenCmpOp::Neq => LenCmpOp::Neq,
        LenCmpOp::Gt => LenCmpOp::Lt,
        LenCmpOp::Ge => LenCmpOp::Le,
        LenCmpOp::Lt => LenCmpOp::Gt,
        LenCmpOp::Le => LenCmpOp::Ge,
    }
}

fn source_digest(text: &str) -> String {
    format!("xxh3:{:016x}", xxhash_rust::xxh3::xxh3_64(text.as_bytes()))
}

fn make_site(path: &str, text: &str, lines: &LineIndex<'_>, span: Span, label: &str) -> HydrationSite {
    let sp = lines.span(span.start, span.end);
    HydrationSite { path: path.to_string(), line: sp.line, column: sp.column, label: label.to_string(), excerpt: slice_span(text, span) }
}

fn slice_span(text: &str, span: Span) -> String {
    let raw = text.get(span.start as usize..span.end as usize).unwrap_or("");
    let compact: String = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    if compact.chars().count() <= 160 {
        compact
    } else {
        let mut s: String = compact.chars().take(157).collect();
        s.push_str("...");
        s
    }
}
