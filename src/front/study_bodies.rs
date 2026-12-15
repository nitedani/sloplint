//! Front-end Oxc AST extractor for `--study bodies` (HTTP Response-Body Ownership & Cancellation
//! Prover). Lowers fetch-producing functions and their interprocedural helpers into a parser-free
//! control-flow and ownership IR (`BodyProgramIr`). All Oxc types stay strictly inside `src/front/`.

use crate::front::local::{LineIndex, callee_name, key_name};
use crate::model::{FileId, FileKind, Program};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrayExpressionElement, ArrowFunctionBody, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, ChainElement,
    Class, ClassElement, Declaration, ExportDefaultDeclarationKind, Expression, FormalParameter, Function, ImportDeclarationSpecifier,
    LogicalOperator, ObjectPropertyKind, Statement, TSType, UnaryOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];

const CONSUME_METHODS: &[&str] = &["text", "json", "arrayBuffer", "blob", "bytes", "formData"];

const REDIRECT_STATUSES: &[u64] = &[301, 302, 303, 307, 308];

const BENIGN_EXTERNAL_CALLEES: &[&str] = &["console", "log", "warn", "error", "info", "debug", "trace", "assert", "inspect"];

/// Unique identifier for an extracted function within `BodyProgramIr`.
pub type FuncId = usize;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BodySpan {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub excerpt: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ParamShape {
    Ident(String),
    ObjectDestructure(Vec<(String, String)>),
    ArrayDestructure(Vec<(usize, String)>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AliasKind {
    Response,
    Body,
    HeaderLocation,
    HeaderContentLength,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OpaqueKind {
    Tee,
    Clone,
    PipeThrough,
    PipeTo,
    ExternalCall(String),
}

impl OpaqueKind {
    pub fn describe(&self) -> String {
        match self {
            Self::Tee => "ReadableStream.tee() branches ownership across two streams".to_string(),
            Self::Clone => "Response.clone() shares underlying body ownership across clones".to_string(),
            Self::PipeThrough => "ReadableStream.pipeThrough() delegates body ownership to a transform stream".to_string(),
            Self::PipeTo => "ReadableStream.pipeTo() delegates body ownership to an external writable sink".to_string(),
            Self::ExternalCall(name) => format!("unresolved external helper `{name}` receives response or body ownership"),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LoopKind {
    RedirectFor,
    RedirectWhile,
    ReaderLoop,
    General,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BodyPred {
    ResponseNotOk(String),
    ResponseOk(String),
    ResponseRedirect(String),
    ResponseOpaqueRedirect(String),
    ContentLengthPresent(String),
    ContentLengthExceeded(String),
    BodyAbsent(String),
    BodyPresent(String),
    ChunkDone,
    ChunkSizeExceeded,
    FlagFalse(String),
    FlagTrue(String),
    Other,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CallArg {
    Positional { index: usize, var: String },
    ObjectProp { index: usize, key: String, var: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BodyOp {
    Fetch { target: Option<String>, is_custom_fetch: bool, custom_fetch_name: Option<String>, redirect_manual: bool, span: BodySpan },
    Alias { target: String, source: String, kind: AliasKind, span: BodySpan },
    SetFlag { var: String, value: bool },
    ConsumeBody { var: String, method: String, span: BodySpan },
    Cancel { var: String, on_reader: bool, swallows_rejection: bool, span: BodySpan },
    AcquireReader { reader_var: Option<String>, source_var: String, span: BodySpan },
    ReleaseReaderLock { reader_var: String, span: BodySpan },
    ReaderRead { reader_var: String, span: BodySpan },
    OpaqueStreamOp { var: String, kind: OpaqueKind, span: BodySpan },
    Call { callee: FuncId, target_var: Option<String>, args: Vec<CallArg>, span: BodySpan },
    If { pred: BodyPred, then_ops: Vec<BodyOp>, else_ops: Vec<BodyOp>, span: BodySpan },
    Loop { kind: LoopKind, cond: Option<BodyPred>, body: Vec<BodyOp>, span: BodySpan },
    Try { try_ops: Vec<BodyOp>, catch_ops: Option<Vec<BodyOp>>, finally_ops: Option<Vec<BodyOp>>, swallows_error: bool, span: BodySpan },
    Continue { span: BodySpan },
    Break { span: BodySpan },
    Return { vars: Vec<String>, span: BodySpan },
    Throw { span: BodySpan },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BodyFuncIr {
    pub id: FuncId,
    pub file_id: FileId,
    pub path: String,
    pub source_digest: String,
    pub name: String,
    pub line: u32,
    pub column: u32,
    pub params: Vec<ParamShape>,
    pub ops: Vec<BodyOp>,
    pub direct_fetch: bool,
    pub returns_response: bool,
    pub exported: bool,
}

#[derive(Debug, Clone, Default)]
pub struct BodyProgramIr {
    pub functions: Vec<BodyFuncIr>,
}

// ---------------------------------------------------------------------------
// Public entry point
// ---------------------------------------------------------------------------

/// Extracts all fetch-related functions and their statically resolved helper call graph from
/// `program` deterministically.
pub fn extract_program(program: &Program) -> BodyProgramIr {
    let mut source_files: Vec<(FileId, &str, &str)> = Vec::new();
    for (id, file) in program.files.iter().enumerate() {
        if file.kind != FileKind::Source || !file.parsed || is_non_prod_path(file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        source_files.push((id, file.path.as_str(), text));
    }

    let seed_ids: BTreeSet<FileId> = source_files.iter().filter(|(_, _, text)| contains_fetch_token(text)).map(|(id, _, _)| *id).collect();
    if seed_ids.is_empty() {
        return BodyProgramIr::default();
    }

    // Build reverse import adjacency so callers of fetch helpers are included alongside callees.
    let mut importers_of: BTreeMap<FileId, Vec<FileId>> = BTreeMap::new();
    for &(fid, _, _) in &source_files {
        for (_, target, _) in program.imports.of(fid) {
            importers_of.entry(target).or_default().push(fid);
        }
    }

    let mut scope_ids = seed_ids;
    for _ in 0..4 {
        let current: Vec<FileId> = scope_ids.iter().copied().collect();
        let mut added = false;
        for fid in current {
            for (_, target, _) in program.imports.of(fid) {
                if scope_ids.insert(target) {
                    added = true;
                }
            }
            if let Some(callers) = importers_of.get(&fid) {
                for &caller in callers {
                    if scope_ids.insert(caller) {
                        added = true;
                    }
                }
            }
        }
        if !added {
            break;
        }
    }

    let scoped: Vec<(FileId, &str, &str)> = source_files.into_iter().filter(|(id, _, _)| scope_ids.contains(id)).collect();

    // Pass 1: discover function declarations, local names, and exported symbols per file.
    let mut file_tables: BTreeMap<FileId, FileFuncTable> = BTreeMap::new();
    let mut next_id: FuncId = 0;
    for &(fid, path, text) in &scoped {
        let table = discover_file_functions(fid, path, text, &mut next_id);
        file_tables.insert(fid, table);
    }

    // Resolve re-exports (`export { a } from './x'`, `export * from './x'`) across scoped files.
    resolve_reexports(program, &scoped, &mut file_tables);

    // Pass 2: build per-file call resolution maps and lower function bodies into `BodyOp` IR.
    let mut functions = Vec::new();
    for &(fid, path, text) in &scoped {
        let Some(table) = file_tables.get(&fid) else { continue };
        let call_env = build_call_env(program, fid, text, table, &file_tables);
        lower_file_functions(fid, path, text, table, &call_env, &mut functions);
    }

    functions.sort_by_key(|f| f.id);
    propagate_response_return_flags(&mut functions);
    BodyProgramIr { functions }
}

fn is_non_prod_path(path: &str) -> bool {
    path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn contains_fetch_token(text: &str) -> bool {
    let bytes = text.as_bytes();
    let needle = b"fetch";
    let mut pos = 0usize;
    while let Some(idx) = text[pos..].find("fetch") {
        let start = pos + idx;
        let end = start + needle.len();
        let left_ok = start == 0 || !is_ident_byte(bytes[start - 1]);
        let right_ok = end == bytes.len() || !is_ident_byte(bytes[end]);
        if left_ok && right_ok {
            return true;
        }
        pos = start + 1;
    }
    false
}

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'$'
}

// ---------------------------------------------------------------------------
// Pass 1: function discovery & export/import symbol resolution
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct FuncHeader {
    id: FuncId,
    name: String,
    exported: bool,
}

#[derive(Debug, Default)]
struct FileFuncTable {
    headers: Vec<FuncHeader>,
    by_span: BTreeMap<u32, FuncId>,
    locals: BTreeMap<String, FuncId>,
    exports: BTreeMap<String, FuncId>,
    class_methods: BTreeMap<(String, String), FuncId>,
}

fn discover_file_functions(fid: FileId, path: &str, text: &str, next_id: &mut FuncId) -> FileFuncTable {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    let mut table = FileFuncTable::default();
    if !parsed.diagnostics.is_empty() {
        return table;
    }

    let _ = fid;
    for stmt in &parsed.program.body {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id {
                    register_func(&mut table, id.name.as_str(), f.span.start, false, next_id);
                }
            }
            Statement::VariableDeclaration(vd) => {
                discover_var_decl(vd, false, &mut table, next_id);
            }
            Statement::ClassDeclaration(cls) => {
                discover_class(cls, false, &mut table, next_id);
            }
            Statement::ExportDeclaration(ed) => match &ed.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id {
                        register_func(&mut table, id.name.as_str(), f.span.start, true, next_id);
                    }
                }
                Declaration::VariableDeclaration(vd) => {
                    discover_var_decl(vd, true, &mut table, next_id);
                }
                Declaration::ClassDeclaration(cls) => {
                    discover_class(cls, true, &mut table, next_id);
                }
                _ => {}
            },
            Statement::ExportDefaultDeclaration(ed) => match &ed.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    let name = f.id.as_ref().map_or("default", |i| i.name.as_str());
                    let id = register_func(&mut table, name, f.span.start, true, next_id);
                    table.exports.insert("default".to_string(), id);
                }
                ExportDefaultDeclarationKind::ClassDeclaration(cls) => {
                    discover_class(cls, true, &mut table, next_id);
                }
                ExportDefaultDeclarationKind::Identifier(ident) => {
                    if let Some(&id) = table.locals.get(ident.name.as_str()) {
                        table.exports.insert("default".to_string(), id);
                    }
                }
                ExportDefaultDeclarationKind::ArrowFunctionExpression(a) => {
                    let id = register_func(&mut table, "default", a.span.start, true, next_id);
                    table.exports.insert("default".to_string(), id);
                }
                ExportDefaultDeclarationKind::FunctionExpression(f) => {
                    let name = f.id.as_ref().map_or("default", |i| i.name.as_str());
                    let id = register_func(&mut table, name, f.span.start, true, next_id);
                    table.exports.insert("default".to_string(), id);
                }
                _ => {}
            },
            Statement::ExportNamedDeclaration(ed) => {
                for spec in &ed.specifiers {
                    let local = spec.local.name().as_str();
                    let exported = spec.exported.name().as_str();
                    if let Some(&id) = table.locals.get(local) {
                        table.exports.insert(exported.to_string(), id);
                    }
                }
            }
            _ => {}
        }
    }

    table
}

fn discover_var_decl(vd: &VariableDeclaration<'_>, exported: bool, table: &mut FileFuncTable, next_id: &mut FuncId) {
    for decl in &vd.declarations {
        let BindingPattern::BindingIdentifier(id) = &decl.id else { continue };
        let Some(init) = &decl.init else { continue };
        match init.get_inner_expression() {
            Expression::ArrowFunctionExpression(a) => {
                register_func(table, id.name.as_str(), a.span.start, exported, next_id);
            }
            Expression::FunctionExpression(f) => {
                register_func(table, id.name.as_str(), f.span.start, exported, next_id);
            }
            Expression::ClassExpression(cls) => {
                discover_class_named(cls, id.name.as_str(), exported, table, next_id);
            }
            _ => {}
        }
    }
}

fn discover_class(cls: &Class<'_>, exported: bool, table: &mut FileFuncTable, next_id: &mut FuncId) {
    let class_name = cls.id.as_ref().map_or("AnonymousClass", |i| i.name.as_str());
    discover_class_named(cls, class_name, exported, table, next_id);
}

fn discover_class_named(cls: &Class<'_>, class_name: &str, exported: bool, table: &mut FileFuncTable, next_id: &mut FuncId) {
    for elem in &cls.body.body {
        match elem {
            ClassElement::MethodDefinition(m) => {
                let Some(method_name) = key_name(&m.key) else { continue };
                let full_name = format!("{class_name}.{method_name}");
                let id = register_func(table, &full_name, m.value.span.start, exported, next_id);
                table.class_methods.insert((class_name.to_string(), method_name.to_string()), id);
            }
            ClassElement::PropertyDefinition(p) => {
                let Some(prop_name) = key_name(&p.key) else { continue };
                let Some(val) = &p.value else { continue };
                let span_start = match val.get_inner_expression() {
                    Expression::ArrowFunctionExpression(a) => a.span.start,
                    Expression::FunctionExpression(f) => f.span.start,
                    _ => continue,
                };
                let full_name = format!("{class_name}.{prop_name}");
                let id = register_func(table, &full_name, span_start, exported, next_id);
                table.class_methods.insert((class_name.to_string(), prop_name.to_string()), id);
            }
            _ => {}
        }
    }
}

fn register_func(table: &mut FileFuncTable, name: &str, span_start: u32, exported: bool, next_id: &mut FuncId) -> FuncId {
    let id = *next_id;
    *next_id += 1;
    table.headers.push(FuncHeader { id, name: name.to_string(), exported });
    table.by_span.insert(span_start, id);
    table.locals.insert(name.to_string(), id);
    if exported {
        table.exports.insert(name.to_string(), id);
    }
    id
}

fn resolve_reexports(program: &Program, scoped: &[(FileId, &str, &str)], tables: &mut BTreeMap<FileId, FileFuncTable>) {
    for _ in 0..4 {
        let mut changed = false;
        for &(fid, path, text) in scoped {
            let import_map = build_specifier_map(program, fid);
            if import_map.is_empty() {
                continue;
            }
            let allocator = Allocator::default();
            let parsed = Parser::new(&allocator, text, SourceType::from_path(path).unwrap_or_default()).parse();
            if !parsed.diagnostics.is_empty() {
                continue;
            }

            let mut additions: Vec<(String, FuncId)> = Vec::new();
            for stmt in &parsed.program.body {
                match stmt {
                    Statement::ExportFromDeclaration(ef) => {
                        if let Some(src) = ef.source.value.as_str()
                            && let Some(&target_fid) = import_map.get(src)
                            && let Some(target_table) = tables.get(&target_fid)
                        {
                            for spec in &ef.specifiers {
                                let from_name = spec.local.name().as_str();
                                let to_name = spec.exported.name().as_str();
                                if let Some(&func_id) = target_table.exports.get(from_name) {
                                    additions.push((to_name.to_string(), func_id));
                                }
                            }
                        }
                    }
                    Statement::ExportAllDeclaration(ea) => {
                        if let Some(src) = ea.source.value.as_str()
                            && let Some(&target_fid) = import_map.get(src)
                            && let Some(target_table) = tables.get(&target_fid)
                        {
                            for (name, &func_id) in &target_table.exports {
                                additions.push((name.clone(), func_id));
                            }
                        }
                    }
                    _ => {}
                }
            }

            if let Some(cur) = tables.get_mut(&fid) {
                for (name, func_id) in additions {
                    if cur.exports.insert(name, func_id) != Some(func_id) {
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
}

fn build_specifier_map(program: &Program, fid: FileId) -> BTreeMap<String, FileId> {
    let mut map = BTreeMap::new();
    for (imp_idx, target_fid, _) in program.imports.of(fid) {
        if let Some(imp) = program.files[fid].imports.get(imp_idx) {
            map.insert(imp.specifier.clone(), target_fid);
        }
    }
    map
}

#[derive(Debug, Default)]
struct CallEnv {
    direct: BTreeMap<String, FuncId>,
    namespace: BTreeMap<(String, String), FuncId>,
    class_methods: BTreeMap<(String, String), FuncId>,
}

fn build_call_env(
    program: &Program,
    fid: FileId,
    text: &str,
    table: &FileFuncTable,
    all_tables: &BTreeMap<FileId, FileFuncTable>,
) -> CallEnv {
    let mut env = CallEnv { direct: table.locals.clone(), namespace: BTreeMap::new(), class_methods: table.class_methods.clone() };
    let import_map = build_specifier_map(program, fid);
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, text, SourceType::from_path(program.files[fid].path.as_str()).unwrap_or_default()).parse();
    if !parsed.diagnostics.is_empty() {
        return env;
    }

    for stmt in &parsed.program.body {
        if let Statement::ImportDeclaration(imp) = stmt
            && let Some(src) = imp.source.value.as_str()
            && let Some(&target_fid) = import_map.get(src)
            && let Some(target_table) = all_tables.get(&target_fid)
            && let Some(specs) = &imp.specifiers
        {
            for spec in specs {
                match spec {
                    ImportDeclarationSpecifier::ImportSpecifier(s) => {
                        let imported = s.imported.name().as_str();
                        let local = s.local.name.as_str();
                        if let Some(&func_id) = target_table.exports.get(imported) {
                            env.direct.insert(local.to_string(), func_id);
                        }
                    }
                    ImportDeclarationSpecifier::ImportDefaultSpecifier(d) => {
                        let local = d.local.name.as_str();
                        if let Some(&func_id) = target_table.exports.get("default") {
                            env.direct.insert(local.to_string(), func_id);
                        }
                    }
                    ImportDeclarationSpecifier::ImportNamespaceSpecifier(ns) => {
                        let ns_name = ns.local.name.as_str();
                        for (exp_name, &func_id) in &target_table.exports {
                            env.namespace.insert((ns_name.to_string(), exp_name.clone()), func_id);
                        }
                    }
                }
            }
        }
    }

    env
}

// ---------------------------------------------------------------------------
// Pass 2: lowering function bodies into `BodyOp` IR
// ---------------------------------------------------------------------------

fn lower_file_functions(fid: FileId, path: &str, text: &str, table: &FileFuncTable, call_env: &CallEnv, out: &mut Vec<BodyFuncIr>) {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, text, SourceType::from_path(path).unwrap_or_default()).parse();
    if !parsed.diagnostics.is_empty() {
        return;
    }
    let lines = LineIndex::new(text);
    let source_digest = format!("xxh3:{:016x}", xxhash_rust::xxh3::xxh3_64(text.as_bytes()));
    let ctx = FileLowerCtx { fid, path, text, lines: &lines, source_digest: &source_digest, table, call_env };

    for stmt in &parsed.program.body {
        match stmt {
            Statement::FunctionDeclaration(f) => lower_function_decl(&ctx, f, None, out),
            Statement::VariableDeclaration(vd) => lower_var_decl_funcs(&ctx, vd, out),
            Statement::ClassDeclaration(cls) => lower_class_methods(&ctx, cls, None, out),
            Statement::ExportDeclaration(ed) => match &ed.declaration {
                Declaration::FunctionDeclaration(f) => lower_function_decl(&ctx, f, None, out),
                Declaration::VariableDeclaration(vd) => lower_var_decl_funcs(&ctx, vd, out),
                Declaration::ClassDeclaration(cls) => lower_class_methods(&ctx, cls, None, out),
                _ => {}
            },
            Statement::ExportDefaultDeclaration(ed) => match &ed.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => lower_function_decl(&ctx, f, None, out),
                ExportDefaultDeclarationKind::ClassDeclaration(cls) => lower_class_methods(&ctx, cls, None, out),
                ExportDefaultDeclarationKind::ArrowFunctionExpression(a) => {
                    lower_arrow_fn(&ctx, a.span, &a.params.items, &a.body, None, out);
                }
                ExportDefaultDeclarationKind::FunctionExpression(f) => lower_function_decl(&ctx, f, None, out),
                _ => {}
            },
            _ => {}
        }
    }
}

struct FileLowerCtx<'a> {
    fid: FileId,
    path: &'a str,
    text: &'a str,
    lines: &'a LineIndex<'a>,
    source_digest: &'a str,
    table: &'a FileFuncTable,
    call_env: &'a CallEnv,
}

impl<'a> FileLowerCtx<'a> {
    fn span(&self, span: Span) -> BodySpan {
        let loc = self.lines.span(span.start, span.end);
        let raw = self.text.get(span.start as usize..span.end as usize).unwrap_or("");
        let excerpt = compact_excerpt(raw, 120);
        BodySpan { path: self.path.to_string(), line: loc.line, column: loc.column, excerpt }
    }
}

fn compact_excerpt(raw: &str, max_len: usize) -> String {
    let first_line = raw.lines().next().unwrap_or("").trim();
    if first_line.len() <= max_len {
        return first_line.to_string();
    }
    let mut end = max_len.saturating_sub(1);
    while end > 0 && !first_line.is_char_boundary(end) {
        end -= 1;
    }
    format!("{}…", &first_line[..end])
}

fn lower_var_decl_funcs(ctx: &FileLowerCtx<'_>, vd: &VariableDeclaration<'_>, out: &mut Vec<BodyFuncIr>) {
    for decl in &vd.declarations {
        let BindingPattern::BindingIdentifier(id) = &decl.id else { continue };
        let Some(init) = &decl.init else { continue };
        match init.get_inner_expression() {
            Expression::ArrowFunctionExpression(a) => lower_arrow_fn(ctx, a.span, &a.params.items, &a.body, None, out),
            Expression::FunctionExpression(f) => lower_function_decl(ctx, f, None, out),
            Expression::ClassExpression(cls) => lower_class_methods(ctx, cls, Some(id.name.as_str()), out),
            _ => {}
        }
    }
}

fn lower_class_methods(ctx: &FileLowerCtx<'_>, cls: &Class<'_>, override_name: Option<&str>, out: &mut Vec<BodyFuncIr>) {
    let class_name = override_name.or_else(|| cls.id.as_ref().map(|i| i.name.as_str())).unwrap_or("AnonymousClass");
    for elem in &cls.body.body {
        match elem {
            ClassElement::MethodDefinition(m) => {
                lower_function_decl(ctx, &m.value, Some(class_name), out);
            }
            ClassElement::PropertyDefinition(p) => {
                let Some(val) = &p.value else { continue };
                match val.get_inner_expression() {
                    Expression::ArrowFunctionExpression(a) => {
                        lower_arrow_fn(ctx, a.span, &a.params.items, &a.body, Some(class_name), out);
                    }
                    Expression::FunctionExpression(f) => lower_function_decl(ctx, f, Some(class_name), out),
                    _ => {}
                }
            }
            _ => {}
        }
    }
}

fn lower_function_decl(ctx: &FileLowerCtx<'_>, f: &Function<'_>, class_name: Option<&str>, out: &mut Vec<BodyFuncIr>) {
    let Some(&func_id) = ctx.table.by_span.get(&f.span.start) else { return };
    let Some(body) = &f.body else { return };
    let Some(header) = ctx.table.headers.iter().find(|h| h.id == func_id) else { return };
    let mut lowerer = FnLowerer::new(ctx, class_name);
    let params = lowerer.extract_params(&f.params.items);
    let ops = lowerer.lower_stmts(&body.statements);
    finalize_func(ctx, header, f.span, params, ops, out);
}

fn lower_arrow_fn(
    ctx: &FileLowerCtx<'_>,
    span: Span,
    param_items: &[FormalParameter<'_>],
    body: &ArrowFunctionBody<'_>,
    class_name: Option<&str>,
    out: &mut Vec<BodyFuncIr>,
) {
    let Some(&func_id) = ctx.table.by_span.get(&span.start) else { return };
    let Some(header) = ctx.table.headers.iter().find(|h| h.id == func_id) else { return };
    let mut lowerer = FnLowerer::new(ctx, class_name);
    let params = lowerer.extract_params(param_items);
    let ops = if let ArrowFunctionBody::FunctionBody(b) = body {
        lowerer.lower_stmts(&b.statements)
    } else if let Some(expr) = body.as_expression() {
        let mut ops = Vec::new();
        let ret_vars = lowerer.lower_return_vars(expr, &mut ops);
        ops.push(BodyOp::Return { vars: ret_vars, span: ctx.span(expr.span()) });
        ops
    } else {
        Vec::new()
    };
    finalize_func(ctx, header, span, params, ops, out);
}

fn finalize_func(
    ctx: &FileLowerCtx<'_>,
    header: &FuncHeader,
    span: Span,
    params: Vec<ParamShape>,
    ops: Vec<BodyOp>,
    out: &mut Vec<BodyFuncIr>,
) {
    let loc = ctx.lines.span(span.start, span.end);
    let direct_fetch = ops_contain_fetch(&ops);
    let returns_response = direct_fetch && ops_may_return_var(&ops);
    out.push(BodyFuncIr {
        id: header.id,
        file_id: ctx.fid,
        path: ctx.path.to_string(),
        source_digest: ctx.source_digest.to_string(),
        name: header.name.clone(),
        line: loc.line,
        column: loc.column,
        params,
        ops,
        direct_fetch,
        returns_response,
        exported: header.exported,
    });
}

fn ops_contain_fetch(ops: &[BodyOp]) -> bool {
    ops.iter().any(|op| match op {
        BodyOp::Fetch { .. } => true,
        BodyOp::If { then_ops, else_ops, .. } => ops_contain_fetch(then_ops) || ops_contain_fetch(else_ops),
        BodyOp::Loop { body, .. } => ops_contain_fetch(body),
        BodyOp::Try { try_ops, catch_ops, finally_ops, .. } => {
            ops_contain_fetch(try_ops)
                || catch_ops.as_deref().is_some_and(ops_contain_fetch)
                || finally_ops.as_deref().is_some_and(ops_contain_fetch)
        }
        _ => false,
    })
}

fn ops_may_return_var(ops: &[BodyOp]) -> bool {
    ops.iter().any(|op| match op {
        BodyOp::Return { vars, .. } => !vars.is_empty(),
        BodyOp::If { then_ops, else_ops, .. } => ops_may_return_var(then_ops) || ops_may_return_var(else_ops),
        BodyOp::Loop { body, .. } => ops_may_return_var(body),
        BodyOp::Try { try_ops, catch_ops, finally_ops, .. } => {
            ops_may_return_var(try_ops)
                || catch_ops.as_deref().is_some_and(ops_may_return_var)
                || finally_ops.as_deref().is_some_and(ops_may_return_var)
        }
        _ => false,
    })
}

fn propagate_response_return_flags(functions: &mut [BodyFuncIr]) {
    for _ in 0..8 {
        let returns_set: BTreeSet<FuncId> = functions.iter().filter(|f| f.returns_response).map(|f| f.id).collect();
        let mut changed = false;
        for f in functions.iter_mut() {
            if !f.returns_response && ops_return_from_producers(&f.ops, &returns_set) {
                f.returns_response = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
}

fn ops_return_from_producers(ops: &[BodyOp], producers: &BTreeSet<FuncId>) -> bool {
    let mut response_vars: BTreeSet<String> = BTreeSet::new();
    collect_producer_vars(ops, producers, &mut response_vars);
    ops_return_any_of(ops, &response_vars)
}

fn collect_producer_vars(ops: &[BodyOp], producers: &BTreeSet<FuncId>, out: &mut BTreeSet<String>) {
    for op in ops {
        match op {
            BodyOp::Fetch { target: Some(v), .. } => {
                out.insert(v.clone());
            }
            BodyOp::Call { callee, target_var: Some(v), .. } if producers.contains(callee) => {
                out.insert(v.clone());
            }
            BodyOp::Alias { target, source, kind: AliasKind::Response, .. } if out.contains(source) => {
                out.insert(target.clone());
            }
            BodyOp::If { then_ops, else_ops, .. } => {
                collect_producer_vars(then_ops, producers, out);
                collect_producer_vars(else_ops, producers, out);
            }
            BodyOp::Loop { body, .. } => collect_producer_vars(body, producers, out),
            BodyOp::Try { try_ops, catch_ops, finally_ops, .. } => {
                collect_producer_vars(try_ops, producers, out);
                if let Some(c) = catch_ops {
                    collect_producer_vars(c, producers, out);
                }
                if let Some(f) = finally_ops {
                    collect_producer_vars(f, producers, out);
                }
            }
            _ => {}
        }
    }
}

fn ops_return_any_of(ops: &[BodyOp], vars: &BTreeSet<String>) -> bool {
    ops.iter().any(|op| match op {
        BodyOp::Return { vars: ret_vars, .. } => ret_vars.iter().any(|v| vars.contains(v)),
        BodyOp::If { then_ops, else_ops, .. } => ops_return_any_of(then_ops, vars) || ops_return_any_of(else_ops, vars),
        BodyOp::Loop { body, .. } => ops_return_any_of(body, vars),
        BodyOp::Try { try_ops, catch_ops, finally_ops, .. } => {
            ops_return_any_of(try_ops, vars)
                || catch_ops.as_deref().is_some_and(|c| ops_return_any_of(c, vars))
                || finally_ops.as_deref().is_some_and(|f| ops_return_any_of(f, vars))
        }
        _ => false,
    })
}

// ---------------------------------------------------------------------------
// Per-function AST -> BodyOp lowerer
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum VarRole {
    Response,
    Body(String),
    Reader(String),
    Headers(String),
    LocationHeader(String),
    ContentLengthHeader(String),
    ContentLengthNumber(String),
    OkFlag(String),
    StatusCode(String),
    ChunkDone,
    ChunkValue,
    ChunkTotal,
    CustomFetch(String),
    BoolFlag,
}

struct FnLowerer<'a> {
    ctx: &'a FileLowerCtx<'a>,
    class_name: Option<&'a str>,
    roles: BTreeMap<String, VarRole>,
    temp_counter: usize,
}

impl<'a> FnLowerer<'a> {
    fn new(ctx: &'a FileLowerCtx<'a>, class_name: Option<&'a str>) -> Self {
        Self { ctx, class_name, roles: BTreeMap::new(), temp_counter: 0 }
    }

    fn fresh_temp(&mut self) -> String {
        let n = self.temp_counter;
        self.temp_counter += 1;
        format!("$t{n}")
    }

    fn extract_params(&mut self, items: &[FormalParameter<'_>]) -> Vec<ParamShape> {
        items
            .iter()
            .map(|p| {
                let is_custom_fetch_type = p.type_annotation.as_ref().is_some_and(|ta| is_fetch_fn_type(&ta.type_annotation));
                let shape = extract_param_pattern(&p.pattern, is_custom_fetch_type, &mut self.roles);
                if let Some(ta) = &p.type_annotation {
                    mark_typed_param_roles(&p.pattern, &ta.type_annotation, &mut self.roles);
                }
                shape
            })
            .collect()
    }

    fn lower_stmts(&mut self, stmts: &[Statement<'_>]) -> Vec<BodyOp> {
        let mut ops = Vec::new();
        for stmt in stmts {
            self.lower_stmt(stmt, &mut ops);
        }
        ops
    }

    fn lower_stmt(&mut self, stmt: &Statement<'_>, ops: &mut Vec<BodyOp>) {
        match stmt {
            Statement::BlockStatement(b) => {
                for s in &b.body {
                    self.lower_stmt(s, ops);
                }
            }
            Statement::VariableDeclaration(vd) => self.lower_var_decl(vd, ops),
            Statement::ExpressionStatement(es) => {
                self.lower_effect_expr(&es.expression, ops);
            }
            Statement::IfStatement(if_stmt) => {
                let pred = self.classify_pred(&if_stmt.test);
                let mut then_ops = Vec::new();
                self.lower_stmt(&if_stmt.consequent, &mut then_ops);
                let mut else_ops = Vec::new();
                if let Some(alt) = &if_stmt.alternate {
                    self.lower_stmt(alt, &mut else_ops);
                }
                ops.push(BodyOp::If { pred, then_ops, else_ops, span: self.ctx.span(if_stmt.span) });
            }
            Statement::ForStatement(for_stmt) => {
                let mut body = Vec::new();
                self.lower_stmt(&for_stmt.body, &mut body);
                let kind = classify_loop_kind(&body, None);
                ops.push(BodyOp::Loop { kind, cond: None, body, span: self.ctx.span(for_stmt.span) });
            }
            Statement::WhileStatement(w) => {
                let cond_pred = self.classify_pred(&w.test);
                let mut body = Vec::new();
                self.lower_stmt(&w.body, &mut body);
                let kind = classify_loop_kind(&body, Some(&cond_pred));
                let cond = if matches!(cond_pred, BodyPred::Other) { None } else { Some(cond_pred) };
                ops.push(BodyOp::Loop { kind, cond, body, span: self.ctx.span(w.span) });
            }
            Statement::DoWhileStatement(dw) => {
                let cond_pred = self.classify_pred(&dw.test);
                let mut body = Vec::new();
                self.lower_stmt(&dw.body, &mut body);
                let kind = classify_loop_kind(&body, Some(&cond_pred));
                let cond = if matches!(cond_pred, BodyPred::Other) { None } else { Some(cond_pred) };
                ops.push(BodyOp::Loop { kind, cond, body, span: self.ctx.span(dw.span) });
            }
            Statement::ForOfStatement(f) => {
                if f.r#await
                    && let Some(resp_var) = self.resolve_body_owner(&f.right)
                {
                    ops.push(BodyOp::ConsumeBody { var: resp_var, method: "for-await".to_string(), span: self.ctx.span(f.span) });
                } else {
                    let mut body = Vec::new();
                    self.lower_stmt(&f.body, &mut body);
                    ops.extend(body);
                }
            }
            Statement::TryStatement(t) => {
                let try_ops = self.lower_stmts(&t.block.body);
                let catch_ops = t.handler.as_ref().map(|h| self.lower_stmts(&h.body.body));
                let finally_ops = t.finalizer.as_ref().map(|f| self.lower_stmts(&f.body));
                let swallows_error = catch_ops.as_deref().is_some_and(|c| !ops_unconditionally_throw(c));
                ops.push(BodyOp::Try { try_ops, catch_ops, finally_ops, swallows_error, span: self.ctx.span(t.span) });
            }
            Statement::ReturnStatement(r) => {
                let vars = r.argument.as_ref().map_or_else(Vec::new, |arg| self.lower_return_vars(arg, ops));
                ops.push(BodyOp::Return { vars, span: self.ctx.span(r.span) });
            }
            Statement::ThrowStatement(t) => {
                ops.push(BodyOp::Throw { span: self.ctx.span(t.span) });
            }
            Statement::ContinueStatement(c) => {
                ops.push(BodyOp::Continue { span: self.ctx.span(c.span) });
            }
            Statement::BreakStatement(b) => {
                ops.push(BodyOp::Break { span: self.ctx.span(b.span) });
            }
            _ => {}
        }
    }

    fn lower_var_decl(&mut self, vd: &VariableDeclaration<'_>, ops: &mut Vec<BodyOp>) {
        for decl in &vd.declarations {
            let Some(init) = &decl.init else { continue };
            match &decl.id {
                BindingPattern::BindingIdentifier(id) => {
                    let name = id.name.as_str().to_string();
                    self.lower_binding_init(&name, init, ops);
                }
                BindingPattern::ObjectPattern(obj) => {
                    // Check `const { done, value } = await reader.read()`
                    if let Some(reader_var) = self.match_reader_read(init) {
                        ops.push(BodyOp::ReaderRead { reader_var, span: self.ctx.span(init.span()) });
                        for prop in &obj.properties {
                            let Some(key) = key_name(&prop.key) else { continue };
                            let Some(local) = prop.value.get_binding_identifier() else { continue };
                            if key == "done" {
                                self.roles.insert(local.name.as_str().to_string(), VarRole::ChunkDone);
                            } else if key == "value" {
                                self.roles.insert(local.name.as_str().to_string(), VarRole::ChunkValue);
                            }
                        }
                        continue;
                    }
                    // Destructuring a Response: `const { ok, status, body, headers } = await fetch(...)` or `= response`
                    let tmp = self.fresh_temp();
                    if let Some(src_var) = self.lower_value_expr(init, Some(&tmp), ops) {
                        for prop in &obj.properties {
                            let Some(key) = key_name(&prop.key) else { continue };
                            let Some(local) = prop.value.get_binding_identifier() else { continue };
                            let local_name = local.name.as_str().to_string();
                            match key {
                                "body" => {
                                    self.roles.insert(local_name.clone(), VarRole::Body(src_var.clone()));
                                    ops.push(BodyOp::Alias {
                                        target: local_name,
                                        source: src_var.clone(),
                                        kind: AliasKind::Body,
                                        span: self.ctx.span(prop.span),
                                    });
                                }
                                "headers" => {
                                    self.roles.insert(local_name, VarRole::Headers(src_var.clone()));
                                }
                                "ok" => {
                                    self.roles.insert(local_name, VarRole::OkFlag(src_var.clone()));
                                }
                                "status" => {
                                    self.roles.insert(local_name, VarRole::StatusCode(src_var.clone()));
                                }
                                _ => {}
                            }
                        }
                    }
                }
                BindingPattern::ArrayPattern(arr) => {
                    // Check `const [b1, b2] = body.tee()`
                    if let Some(owner) = self.match_tee_call(init) {
                        ops.push(BodyOp::OpaqueStreamOp { var: owner, kind: OpaqueKind::Tee, span: self.ctx.span(init.span()) });
                    } else if let Some(array_init) = match_array_or_promise_all(init) {
                        for (idx, elem) in array_init.elements.iter().enumerate() {
                            let Some(e) = elem.as_expression() else { continue };
                            if let Some(id) = arr
                                .elements
                                .get(idx)
                                .and_then(|el| el.as_binding_pattern())
                                .and_then(BindingPattern::get_binding_identifier)
                            {
                                let name = id.name.as_str().to_string();
                                self.lower_binding_init(&name, e, ops);
                            } else {
                                self.lower_effect_expr(e, ops);
                            }
                        }
                    } else {
                        self.lower_effect_expr(init, ops);
                    }
                }
                _ => {
                    self.lower_effect_expr(init, ops);
                }
            }
        }
    }

    fn lower_binding_init(&mut self, name: &str, init: &Expression<'_>, ops: &mut Vec<BodyOp>) {
        let inner = unwrap_await_and_parens(init);
        if let Expression::BooleanLiteral(b) = inner {
            self.roles.insert(name.to_string(), VarRole::BoolFlag);
            ops.push(BodyOp::SetFlag { var: name.to_string(), value: b.value });
            return;
        }
        if let Some(resp_var) = self.match_header_get(inner, "location") {
            self.roles.insert(name.to_string(), VarRole::LocationHeader(resp_var.clone()));
            ops.push(BodyOp::Alias {
                target: name.to_string(),
                source: resp_var,
                kind: AliasKind::HeaderLocation,
                span: self.ctx.span(init.span()),
            });
            return;
        }
        if let Some(resp_var) = self.match_header_get(inner, "content-length") {
            self.roles.insert(name.to_string(), VarRole::ContentLengthHeader(resp_var.clone()));
            ops.push(BodyOp::Alias {
                target: name.to_string(),
                source: resp_var,
                kind: AliasKind::HeaderContentLength,
                span: self.ctx.span(init.span()),
            });
            return;
        }
        if let Some(resp_var) = self.match_content_length_parse(inner) {
            self.roles.insert(name.to_string(), VarRole::ContentLengthNumber(resp_var));
            return;
        }
        if let Some(resp_var) = self.match_prop_of_response(inner, "body") {
            self.roles.insert(name.to_string(), VarRole::Body(resp_var.clone()));
            ops.push(BodyOp::Alias { target: name.to_string(), source: resp_var, kind: AliasKind::Body, span: self.ctx.span(init.span()) });
            return;
        }
        if let Some(resp_var) = self.match_prop_of_response(inner, "headers") {
            self.roles.insert(name.to_string(), VarRole::Headers(resp_var));
            return;
        }
        if let Some(resp_var) = self.match_prop_of_response(inner, "ok") {
            self.roles.insert(name.to_string(), VarRole::OkFlag(resp_var));
            return;
        }
        if let Some(resp_var) = self.match_prop_of_response(inner, "status") {
            self.roles.insert(name.to_string(), VarRole::StatusCode(resp_var));
            return;
        }
        if let Some(source_var) = self.match_get_reader(inner) {
            let owner = self.canonical_owner(&source_var);
            self.roles.insert(name.to_string(), VarRole::Reader(owner));
            ops.push(BodyOp::AcquireReader { reader_var: Some(name.to_string()), source_var, span: self.ctx.span(init.span()) });
            return;
        }
        if let Some(reader_var) = self.match_reader_read(init) {
            ops.push(BodyOp::ReaderRead { reader_var, span: self.ctx.span(init.span()) });
            self.roles.insert(name.to_string(), VarRole::ChunkDone);
            return;
        }
        // Fallback: evaluate fetch, helper call, consume, cancel, alias, or opaque op.
        let _ = self.lower_value_expr(init, Some(name), ops);
    }

    fn lower_effect_expr(&mut self, expr: &Expression<'_>, ops: &mut Vec<BodyOp>) {
        let inner = unwrap_await_and_parens(expr);
        match inner {
            Expression::UnaryExpression(u) if u.operator == UnaryOperator::Void => {
                self.lower_effect_expr(&u.argument, ops);
            }
            Expression::AssignmentExpression(assign) => {
                if let AssignmentTarget::AssignmentTargetIdentifier(lhs) = &assign.left {
                    let target = lhs.name.as_str().to_string();
                    if self.expr_mentions_chunk_value(&assign.right) {
                        self.roles.insert(target, VarRole::ChunkTotal);
                        return;
                    }
                    if let Expression::BooleanLiteral(b) = unwrap_await_and_parens(&assign.right) {
                        self.roles.insert(target.clone(), VarRole::BoolFlag);
                        ops.push(BodyOp::SetFlag { var: target, value: b.value });
                        return;
                    }
                    self.lower_binding_init(&target, &assign.right, ops);
                    return;
                }
                self.lower_effect_expr(&assign.right, ops);
            }
            Expression::LogicalExpression(log) if log.operator == LogicalOperator::And => {
                let pred = self.classify_pred(&log.left);
                self.lower_effect_expr(&log.left, ops);
                let mut then_ops = Vec::new();
                self.lower_effect_expr(&log.right, &mut then_ops);
                if !then_ops.is_empty() {
                    ops.push(BodyOp::If { pred, then_ops, else_ops: Vec::new(), span: self.ctx.span(log.span) });
                }
            }
            Expression::LogicalExpression(log) => {
                self.lower_effect_expr(&log.left, ops);
                let mut right_ops = Vec::new();
                self.lower_effect_expr(&log.right, &mut right_ops);
                if !right_ops.is_empty() {
                    ops.push(BodyOp::If {
                        pred: BodyPred::Other,
                        then_ops: right_ops,
                        else_ops: Vec::new(),
                        span: self.ctx.span(log.span),
                    });
                }
            }
            Expression::ConditionalExpression(cond) => {
                let pred = self.classify_pred(&cond.test);
                self.lower_effect_expr(&cond.test, ops);
                let mut then_ops = Vec::new();
                let mut else_ops = Vec::new();
                self.lower_effect_expr(&cond.consequent, &mut then_ops);
                self.lower_effect_expr(&cond.alternate, &mut else_ops);
                if !then_ops.is_empty() || !else_ops.is_empty() {
                    ops.push(BodyOp::If { pred, then_ops, else_ops, span: self.ctx.span(cond.span) });
                }
            }
            _ => {
                let _ = self.lower_value_expr(expr, None, ops);
            }
        }
    }

    fn lower_return_vars(&mut self, expr: &Expression<'_>, ops: &mut Vec<BodyOp>) -> Vec<String> {
        let inner = unwrap_await_and_parens(expr);
        match inner {
            Expression::ArrayExpression(arr) => {
                let mut vars = Vec::new();
                for elem in &arr.elements {
                    match elem {
                        ArrayExpressionElement::SpreadElement(s) => vars.extend(self.lower_return_vars(&s.argument, ops)),
                        ArrayExpressionElement::Elision(_) => {}
                        _ => {
                            if let Some(e) = elem.as_expression() {
                                vars.extend(self.lower_return_vars(e, ops));
                            }
                        }
                    }
                }
                vars
            }
            Expression::ObjectExpression(obj) => {
                let mut vars = Vec::new();
                for prop in &obj.properties {
                    match prop {
                        ObjectPropertyKind::ObjectProperty(p) => vars.extend(self.lower_return_vars(&p.value, ops)),
                        ObjectPropertyKind::SpreadProperty(s) => vars.extend(self.lower_return_vars(&s.argument, ops)),
                        ObjectPropertyKind::MethodProperty(_) => {}
                    }
                }
                vars
            }
            _ => self.lower_value_expr(expr, None, ops).into_iter().collect(),
        }
    }

    /// Lowers an expression that may produce or act on a Response/Body/Reader, returning the
    /// variable name holding the resulting value if any.
    fn lower_value_expr(&mut self, expr: &Expression<'_>, target: Option<&str>, ops: &mut Vec<BodyOp>) -> Option<String> {
        let inner = unwrap_await_and_parens(expr);
        match inner {
            Expression::Identifier(id) => {
                let src = id.name.as_str().to_string();
                if let Some(dst) = target
                    && dst != src
                    && self.is_response_or_body_or_reader(&src)
                {
                    let kind = match self.roles.get(&src) {
                        Some(VarRole::Body(_)) => AliasKind::Body,
                        _ => AliasKind::Response,
                    };
                    if let Some(role) = self.roles.get(&src).cloned() {
                        self.roles.insert(dst.to_string(), role);
                    }
                    ops.push(BodyOp::Alias { target: dst.to_string(), source: src.clone(), kind, span: self.ctx.span(id.span) });
                    return Some(dst.to_string());
                }
                Some(src)
            }
            Expression::ChainExpression(chain) => {
                match &chain.expression {
                    ChainElement::CallExpression(call) => return self.lower_call_expr(call, target, false, ops),
                    ChainElement::StaticMemberExpression(m) => self.lower_effect_expr(&m.object, ops),
                    ChainElement::ComputedMemberExpression(m) => {
                        self.lower_effect_expr(&m.object, ops);
                        self.lower_effect_expr(&m.expression, ops);
                    }
                    _ => {}
                }
                None
            }
            Expression::CallExpression(call) => self.lower_call_expr(call, target, false, ops),
            Expression::UnaryExpression(u) => {
                if u.operator == UnaryOperator::Void {
                    return self.lower_value_expr(&u.argument, target, ops);
                }
                self.lower_effect_expr(&u.argument, ops);
                None
            }
            Expression::StaticMemberExpression(m) => {
                self.lower_effect_expr(&m.object, ops);
                None
            }
            Expression::ComputedMemberExpression(m) => {
                self.lower_effect_expr(&m.object, ops);
                self.lower_effect_expr(&m.expression, ops);
                None
            }
            Expression::BinaryExpression(b) => {
                self.lower_effect_expr(&b.left, ops);
                self.lower_effect_expr(&b.right, ops);
                None
            }
            Expression::LogicalExpression(_) | Expression::ConditionalExpression(_) => {
                self.lower_effect_expr(inner, ops);
                None
            }
            Expression::ObjectExpression(obj) => {
                for prop in &obj.properties {
                    match prop {
                        ObjectPropertyKind::ObjectProperty(p) => self.lower_effect_expr(&p.value, ops),
                        ObjectPropertyKind::SpreadProperty(s) => self.lower_effect_expr(&s.argument, ops),
                        ObjectPropertyKind::MethodProperty(_) => {}
                    }
                }
                None
            }
            Expression::ArrayExpression(arr) => {
                for elem in &arr.elements {
                    match elem {
                        ArrayExpressionElement::SpreadElement(s) => self.lower_effect_expr(&s.argument, ops),
                        ArrayExpressionElement::Elision(_) => {}
                        _ => {
                            if let Some(e) = elem.as_expression() {
                                self.lower_effect_expr(e, ops);
                            }
                        }
                    }
                }
                None
            }
            Expression::TemplateLiteral(t) => {
                for e in &t.expressions {
                    self.lower_effect_expr(e, ops);
                }
                None
            }
            Expression::SequenceExpression(seq) => {
                for e in &seq.expressions {
                    self.lower_effect_expr(e, ops);
                }
                None
            }
            Expression::NewExpression(ne) => {
                for arg in &ne.arguments {
                    if let Some(e) = arg.as_expression() {
                        self.lower_effect_expr(e, ops);
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn lower_call_expr(
        &mut self,
        call: &CallExpression<'_>,
        target: Option<&str>,
        swallows_rejection: bool,
        ops: &mut Vec<BodyOp>,
    ) -> Option<String> {
        // 1. Handle `.catch(...)` wrapper around a cancel or fetch call!
        if let Some((inner_call, is_catch)) = unwrap_promise_catch(call)
            && is_catch
        {
            return self.lower_call_expr(inner_call, target, true, ops);
        }
        // Handle `Promise.resolve(expr).catch(...)`
        if swallows_rejection
            && is_promise_resolve(call)
            && let Some(first_arg) = call.arguments.first().and_then(Argument::as_expression)
        {
            return self.lower_expr_with_catch(first_arg, target, ops);
        }

        // 2. Direct `fetch(...)` or custom fetch invocation.
        if let Some((is_custom, custom_name)) = self.match_fetch_callee(&call.callee) {
            let redirect_manual = call.arguments.get(1).and_then(Argument::as_expression).is_some_and(has_redirect_manual);
            let bind_name = target.map(str::to_string).or_else(|| Some(self.fresh_temp()));
            if let Some(name) = &bind_name {
                self.roles.insert(name.clone(), VarRole::Response);
            }
            ops.push(BodyOp::Fetch {
                target: bind_name.clone(),
                is_custom_fetch: is_custom,
                custom_fetch_name: custom_name,
                redirect_manual,
                span: self.ctx.span(call.span),
            });
            return bind_name;
        }

        // 3. `.cancel()` on `res.body?.cancel()`, `body.cancel()`, `reader.cancel()`.
        if callee_name(&call.callee) == Some("cancel")
            && let Some((var, on_reader)) = self.match_cancel_receiver(&call.callee)
        {
            ops.push(BodyOp::Cancel { var, on_reader, swallows_rejection, span: self.ctx.span(call.span) });
            return None;
        }

        // 4. `reader.releaseLock()`.
        if callee_name(&call.callee) == Some("releaseLock")
            && let Some(reader_var) = self.extract_receiver_ident(&call.callee)
        {
            ops.push(BodyOp::ReleaseReaderLock { reader_var, span: self.ctx.span(call.span) });
            return None;
        }

        // 5. `body.getReader()` / `res.body.getReader()`.
        if callee_name(&call.callee) == Some("getReader")
            && let Some(source_var) = self.resolve_member_object_var(&call.callee)
        {
            let reader_var = target.map(str::to_string);
            if let Some(rv) = &reader_var {
                self.roles.insert(rv.clone(), VarRole::Reader(self.canonical_owner(&source_var)));
            }
            ops.push(BodyOp::AcquireReader { reader_var: reader_var.clone(), source_var, span: self.ctx.span(call.span) });
            return reader_var;
        }

        // 6. `reader.read()`.
        if callee_name(&call.callee) == Some("read")
            && let Some(reader_var) = self.extract_receiver_ident(&call.callee)
            && matches!(self.roles.get(&reader_var), Some(VarRole::Reader(_)))
        {
            ops.push(BodyOp::ReaderRead { reader_var, span: self.ctx.span(call.span) });
            return None;
        }

        // 7. Consumption methods: `res.text()`, `.json()`, `.arrayBuffer()`, `.blob()`, `.bytes()`, `.formData()`,
        // including inline chained `(await fetch(url)).text()` / `.json()`.
        if let Some(method) = callee_name(&call.callee)
            && CONSUME_METHODS.contains(&method)
        {
            let receiver_var = self.extract_receiver_ident(&call.callee).or_else(|| {
                let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return None };
                self.lower_value_expr(&m.object, None, ops)
            });
            if let Some(var) = receiver_var {
                ops.push(BodyOp::ConsumeBody { var, method: method.to_string(), span: self.ctx.span(call.span) });
                return None;
            }
        }

        // 7b. Promise `.then(cb)` chained on a fetch/response expression (e.g. `fetch(url).then(r => r.json())`).
        if callee_name(&call.callee) == Some("then")
            && let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
        {
            let obj_var = self.lower_value_expr(&m.object, None, ops);
            if let Some(cb) = call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression) {
                match cb {
                    Expression::ArrowFunctionExpression(arrow) => {
                        if let Some(resp_var) = &obj_var
                            && self.is_response_or_body_or_reader(resp_var)
                            && let Some(first_param) = arrow.params.items.first()
                            && let Some(id) = first_param.pattern.get_binding_identifier()
                        {
                            let param_name = id.name.as_str().to_string();
                            self.roles.insert(param_name.clone(), VarRole::Response);
                            ops.push(BodyOp::Alias {
                                target: param_name,
                                source: resp_var.clone(),
                                kind: AliasKind::Response,
                                span: self.ctx.span(first_param.span),
                            });
                        }
                        if let ArrowFunctionBody::FunctionBody(b) = &arrow.body {
                            for s in &b.statements {
                                self.lower_stmt(s, ops);
                            }
                        } else if let Some(expr) = arrow.body.as_expression() {
                            self.lower_effect_expr(expr, ops);
                        }
                    }
                    Expression::FunctionExpression(func) => {
                        if let Some(resp_var) = &obj_var
                            && self.is_response_or_body_or_reader(resp_var)
                            && let Some(first_param) = func.params.items.first()
                            && let Some(id) = first_param.pattern.get_binding_identifier()
                        {
                            let param_name = id.name.as_str().to_string();
                            self.roles.insert(param_name.clone(), VarRole::Response);
                            ops.push(BodyOp::Alias {
                                target: param_name,
                                source: resp_var.clone(),
                                kind: AliasKind::Response,
                                span: self.ctx.span(first_param.span),
                            });
                        }
                        if let Some(body) = &func.body {
                            for s in &body.statements {
                                self.lower_stmt(s, ops);
                            }
                        }
                    }
                    other => self.lower_effect_expr(other, ops),
                }
            }
            for arg in call.arguments.iter().skip(1) {
                if let Some(e) = arg.as_expression() {
                    self.lower_effect_expr(e, ops);
                }
            }
            return None;
        }

        // 8. Opaque stream operations: `.tee()`, `.clone()`, `.pipeThrough()`, `.pipeTo()`.
        // The solver only triggers an opaque block if `var` holds a live Response/Body/Reader.
        if let Some(method) = callee_name(&call.callee) {
            let opaque_kind = match method {
                "tee" => Some(OpaqueKind::Tee),
                "clone" => Some(OpaqueKind::Clone),
                "pipeThrough" => Some(OpaqueKind::PipeThrough),
                "pipeTo" => Some(OpaqueKind::PipeTo),
                _ => None,
            };
            if let Some(kind) = opaque_kind
                && let Some(var) = self.resolve_member_object_var(&call.callee)
            {
                ops.push(BodyOp::OpaqueStreamOp { var, kind, span: self.ctx.span(call.span) });
                return None;
            }
        }

        // 9. Statically resolved helper call in `Program`.
        if let Some(callee_id) = self.resolve_callee(&call.callee) {
            let args = self.lower_call_args(&call.arguments, ops);
            let bind_name = target.map(str::to_string).or_else(|| Some(self.fresh_temp()));
            ops.push(BodyOp::Call { callee: callee_id, target_var: bind_name.clone(), args, span: self.ctx.span(call.span) });
            return bind_name;
        }

        // 9b. Immediately invoked arrow/function expression (`void (async () => { ... })()`).
        match call.callee.get_inner_expression() {
            Expression::ArrowFunctionExpression(arrow) => {
                if let ArrowFunctionBody::FunctionBody(b) = &arrow.body {
                    for s in &b.statements {
                        self.lower_stmt(s, ops);
                    }
                } else if let Some(expr) = arrow.body.as_expression() {
                    self.lower_effect_expr(expr, ops);
                }
                return None;
            }
            Expression::FunctionExpression(func) => {
                if let Some(body) = &func.body {
                    for s in &body.statements {
                        self.lower_stmt(s, ops);
                    }
                }
                return None;
            }
            _ => {}
        }

        // 10. Lower any nested consumption/fetch effects in chained callee receiver or arguments
        // (e.g. `(await res.text()).trim()`, `JSON.parse(await res.text())`), and flag unresolved
        // external calls that receive a live Response/Body/Reader directly.
        if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() {
            self.lower_effect_expr(&m.object, ops);
        } else if let Expression::ComputedMemberExpression(m) = call.callee.get_inner_expression() {
            self.lower_effect_expr(&m.object, ops);
            self.lower_effect_expr(&m.expression, ops);
        }
        for arg in &call.arguments {
            if let Some(e) = arg.as_expression() {
                self.lower_effect_expr(e, ops);
            }
        }
        if let Some(ext_name) = callee_name(&call.callee)
            && !BENIGN_EXTERNAL_CALLEES.contains(&ext_name)
            && !is_benign_member_call(&call.callee)
        {
            for var in self.collect_candidate_arg_vars(&call.arguments) {
                ops.push(BodyOp::OpaqueStreamOp {
                    var,
                    kind: OpaqueKind::ExternalCall(ext_name.to_string()),
                    span: self.ctx.span(call.span),
                });
            }
        }

        None
    }

    fn lower_expr_with_catch(&mut self, expr: &Expression<'_>, target: Option<&str>, ops: &mut Vec<BodyOp>) -> Option<String> {
        match unwrap_await_and_parens(expr) {
            Expression::CallExpression(c) => self.lower_call_expr(c, target, true, ops),
            Expression::ChainExpression(ch) => {
                if let ChainElement::CallExpression(c) = &ch.expression {
                    self.lower_call_expr(c, target, true, ops)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn lower_call_args(&mut self, arguments: &[Argument<'_>], ops: &mut Vec<BodyOp>) -> Vec<CallArg> {
        let mut out = Vec::new();
        for (index, arg) in arguments.iter().enumerate() {
            let Some(expr) = arg.as_expression() else { continue };
            let inner = unwrap_await_and_parens(expr);
            match inner {
                Expression::Identifier(id) => {
                    out.push(CallArg::Positional { index, var: id.name.as_str().to_string() });
                }
                Expression::ObjectExpression(obj) => {
                    for prop in &obj.properties {
                        if let ObjectPropertyKind::ObjectProperty(p) = prop
                            && let Some(key) = key_name(&p.key)
                        {
                            let val_inner = unwrap_await_and_parens(&p.value);
                            if let Expression::Identifier(id) = val_inner {
                                out.push(CallArg::ObjectProp { index, key: key.to_string(), var: id.name.as_str().to_string() });
                            } else if let Some(var) = self.resolve_body_owner(val_inner) {
                                out.push(CallArg::ObjectProp { index, key: key.to_string(), var });
                            }
                        }
                    }
                }
                _ => {
                    if let Some(var) = self.resolve_body_owner(inner) {
                        out.push(CallArg::Positional { index, var });
                    } else if matches!(inner, Expression::CallExpression(_) | Expression::ChainExpression(_)) {
                        let tmp = self.fresh_temp();
                        if let Some(v) = self.lower_value_expr(inner, Some(&tmp), ops) {
                            out.push(CallArg::Positional { index, var: v });
                        }
                    }
                }
            }
        }
        out
    }

    fn collect_candidate_arg_vars(&self, arguments: &[Argument<'_>]) -> Vec<String> {
        let mut vars = Vec::new();
        for arg in arguments {
            let Some(expr) = arg.as_expression() else { continue };
            let inner = unwrap_await_and_parens(expr);
            if let Expression::Identifier(id) = inner {
                vars.push(id.name.as_str().to_string());
            } else if let Some(owner) = self.resolve_body_owner(inner) {
                vars.push(owner);
            } else if let Expression::ObjectExpression(obj) = inner {
                for prop in &obj.properties {
                    if let ObjectPropertyKind::ObjectProperty(p) = prop {
                        let v_inner = unwrap_await_and_parens(&p.value);
                        if let Expression::Identifier(id) = v_inner {
                            vars.push(id.name.as_str().to_string());
                        } else if let Some(owner) = self.resolve_body_owner(v_inner) {
                            vars.push(owner);
                        }
                    }
                }
            }
        }
        vars
    }

    fn resolve_callee(&self, callee: &Expression<'_>) -> Option<FuncId> {
        match callee.get_inner_expression() {
            Expression::Identifier(id) => self.ctx.call_env.direct.get(id.name.as_str()).copied(),
            Expression::StaticMemberExpression(m) => match m.object.get_inner_expression() {
                Expression::ThisExpression(_) => {
                    let cls = self.class_name?;
                    self.ctx.call_env.class_methods.get(&(cls.to_string(), m.property.name.as_str().to_string())).copied()
                }
                Expression::Identifier(ns) => {
                    self.ctx.call_env.namespace.get(&(ns.name.as_str().to_string(), m.property.name.as_str().to_string())).copied()
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn match_fetch_callee(&self, callee: &Expression<'_>) -> Option<(bool, Option<String>)> {
        match callee.get_inner_expression() {
            Expression::Identifier(id) => {
                let name = id.name.as_str();
                if name == "fetch" && !self.ctx.call_env.direct.contains_key("fetch") {
                    return Some((false, None));
                }
                if let Some(VarRole::CustomFetch(label)) = self.roles.get(name) {
                    return Some((true, Some(label.clone())));
                }
                None
            }
            Expression::StaticMemberExpression(m) if m.property.name == "fetch" => {
                if let Expression::Identifier(obj) = m.object.get_inner_expression() {
                    if matches!(obj.name.as_str(), "globalThis" | "window" | "self") {
                        return Some((false, None));
                    }
                    return Some((true, Some(format!("{}.fetch", obj.name))));
                }
                None
            }
            _ => None,
        }
    }

    fn match_cancel_receiver(&self, callee: &Expression<'_>) -> Option<(String, bool)> {
        let Expression::StaticMemberExpression(m) = callee.get_inner_expression() else { return None };
        let obj = m.object.get_inner_expression();
        match obj {
            Expression::Identifier(id) => {
                let name = id.name.as_str().to_string();
                let on_reader = matches!(self.roles.get(&name), Some(VarRole::Reader(_)));
                Some((name, on_reader))
            }
            Expression::StaticMemberExpression(inner) if inner.property.name == "body" => {
                if let Expression::Identifier(resp) = inner.object.get_inner_expression() {
                    return Some((resp.name.as_str().to_string(), false));
                }
                None
            }
            Expression::ChainExpression(ch) => {
                if let ChainElement::StaticMemberExpression(inner) = &ch.expression
                    && inner.property.name == "body"
                    && let Expression::Identifier(resp) = inner.object.get_inner_expression()
                {
                    return Some((resp.name.as_str().to_string(), false));
                }
                None
            }
            _ => None,
        }
    }

    fn extract_receiver_ident(&self, callee: &Expression<'_>) -> Option<String> {
        let Expression::StaticMemberExpression(m) = callee.get_inner_expression() else { return None };
        if let Expression::Identifier(id) = m.object.get_inner_expression() {
            return Some(id.name.as_str().to_string());
        }
        None
    }

    fn resolve_member_object_var(&self, callee: &Expression<'_>) -> Option<String> {
        let Expression::StaticMemberExpression(m) = callee.get_inner_expression() else { return None };
        let obj = m.object.get_inner_expression();
        if let Expression::Identifier(id) = obj {
            return Some(id.name.as_str().to_string());
        }
        self.resolve_body_owner(obj)
    }

    fn resolve_body_owner(&self, expr: &Expression<'_>) -> Option<String> {
        let inner = unwrap_await_and_parens(expr);
        match inner {
            Expression::StaticMemberExpression(m) if m.property.name == "body" => {
                if let Expression::Identifier(id) = m.object.get_inner_expression() {
                    return Some(id.name.as_str().to_string());
                }
                None
            }
            Expression::Identifier(id) if matches!(self.roles.get(id.name.as_str()), Some(VarRole::Body(_))) => {
                Some(id.name.as_str().to_string())
            }
            _ => None,
        }
    }

    fn match_prop_of_response(&self, expr: &Expression<'_>, prop: &str) -> Option<String> {
        let Expression::StaticMemberExpression(m) = expr.get_inner_expression() else { return None };
        if m.property.name != prop {
            return None;
        }
        let Expression::Identifier(id) = m.object.get_inner_expression() else { return None };
        Some(id.name.as_str().to_string())
    }

    fn match_header_get(&self, expr: &Expression<'_>, header_lower: &str) -> Option<String> {
        let call = match expr.get_inner_expression() {
            Expression::CallExpression(c) => c,
            Expression::ChainExpression(ch) => {
                let ChainElement::CallExpression(c) = &ch.expression else { return None };
                c
            }
            _ => return None,
        };
        let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return None };
        if m.property.name != "get" {
            return None;
        }
        let first_str = call.arguments.first().and_then(Argument::as_expression).and_then(string_literal_value)?;
        if !first_str.eq_ignore_ascii_case(header_lower) {
            return None;
        }
        match m.object.get_inner_expression() {
            Expression::StaticMemberExpression(hm) if hm.property.name == "headers" => {
                if let Expression::Identifier(resp) = hm.object.get_inner_expression() {
                    return Some(resp.name.as_str().to_string());
                }
                None
            }
            Expression::Identifier(h) => {
                if let Some(VarRole::Headers(resp)) = self.roles.get(h.name.as_str()) {
                    return Some(resp.clone());
                }
                None
            }
            _ => None,
        }
    }

    fn match_content_length_parse(&self, expr: &Expression<'_>) -> Option<String> {
        match expr.get_inner_expression() {
            Expression::CallExpression(c) if matches!(callee_name(&c.callee), Some("parseInt" | "Number")) => {
                let arg = c.arguments.first().and_then(Argument::as_expression)?;
                self.expr_content_length_owner(arg)
            }
            Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryPlus => self.expr_content_length_owner(&u.argument),
            _ => None,
        }
    }

    fn expr_content_length_owner(&self, expr: &Expression<'_>) -> Option<String> {
        let inner = unwrap_await_and_parens(expr);
        if let Expression::Identifier(id) = inner {
            return match self.roles.get(id.name.as_str()) {
                Some(VarRole::ContentLengthHeader(r) | VarRole::ContentLengthNumber(r)) => Some(r.clone()),
                _ => None,
            };
        }
        if let Some(r) = self.match_header_get(inner, "content-length") {
            return Some(r);
        }
        self.match_content_length_parse(inner)
    }

    fn match_get_reader(&self, expr: &Expression<'_>) -> Option<String> {
        let call = match expr.get_inner_expression() {
            Expression::CallExpression(c) => c,
            Expression::ChainExpression(ch) => {
                let ChainElement::CallExpression(c) = &ch.expression else { return None };
                c
            }
            _ => return None,
        };
        if callee_name(&call.callee) != Some("getReader") {
            return None;
        }
        self.resolve_member_object_var(&call.callee)
    }

    fn match_reader_read(&self, expr: &Expression<'_>) -> Option<String> {
        let inner = unwrap_await_and_parens(expr);
        let call = match inner {
            Expression::CallExpression(c) => c,
            Expression::ChainExpression(ch) => {
                let ChainElement::CallExpression(c) = &ch.expression else { return None };
                c
            }
            _ => return None,
        };
        if callee_name(&call.callee) != Some("read") {
            return None;
        }
        let rv = self.extract_receiver_ident(&call.callee)?;
        matches!(self.roles.get(&rv), Some(VarRole::Reader(_))).then_some(rv)
    }

    fn match_tee_call(&self, expr: &Expression<'_>) -> Option<String> {
        let inner = unwrap_await_and_parens(expr);
        let call = match inner {
            Expression::CallExpression(c) => c,
            Expression::ChainExpression(ch) => {
                let ChainElement::CallExpression(c) = &ch.expression else { return None };
                c
            }
            _ => return None,
        };
        if callee_name(&call.callee) != Some("tee") {
            return None;
        }
        self.resolve_member_object_var(&call.callee)
    }

    fn canonical_owner(&self, var: &str) -> String {
        match self.roles.get(var) {
            Some(VarRole::Body(r) | VarRole::Reader(r)) => r.clone(),
            _ => var.to_string(),
        }
    }

    fn is_response_or_body_or_reader(&self, var: &str) -> bool {
        matches!(self.roles.get(var), Some(VarRole::Response | VarRole::Body(_) | VarRole::Reader(_)))
    }

    fn expr_mentions_chunk_value(&self, expr: &Expression<'_>) -> bool {
        match expr.get_inner_expression() {
            Expression::Identifier(id) => matches!(self.roles.get(id.name.as_str()), Some(VarRole::ChunkValue)),
            Expression::StaticMemberExpression(m) => self.expr_mentions_chunk_value(&m.object),
            Expression::BinaryExpression(b) => self.expr_mentions_chunk_value(&b.left) || self.expr_mentions_chunk_value(&b.right),
            _ => false,
        }
    }

    // -----------------------------------------------------------------------
    // Predicate classification (first-principles, variable-role-based)
    // -----------------------------------------------------------------------

    fn classify_pred(&self, expr: &Expression<'_>) -> BodyPred {
        let inner = expr.get_inner_expression();

        // Check redirect predicates first (e.g. `res.status >= 300 && res.status < 400 && location`).
        if let Some(resp) = self.match_redirect_pred(inner) {
            return BodyPred::ResponseRedirect(resp);
        }

        // Check `res.type === 'opaqueredirect'`.
        if let Some(resp) = self.match_opaque_redirect_pred(inner) {
            return BodyPred::ResponseOpaqueRedirect(resp);
        }

        // Check `contentLength > max` (including `!isNaN(length) && length > maxBytes`).
        if let Some(resp) = self.match_content_length_exceeded(inner) {
            return BodyPred::ContentLengthExceeded(resp);
        }

        // Check `contentLength != null` / `contentLength`.
        if let Some(resp) = self.match_content_length_present(inner) {
            return BodyPred::ContentLengthPresent(resp);
        }

        // Check `!res.ok` / `res.ok` / `res.status >= 400`.
        if let Some(pred) = self.match_status_ok_pred(inner) {
            return pred;
        }

        // Check `body == null` / `!body` / `res.body == null` / `body != null`.
        if let Some(pred) = self.match_body_null_pred(inner) {
            return pred;
        }

        // Check `done` or `res.done` from `reader.read()`.
        if self.match_chunk_done(inner) {
            return BodyPred::ChunkDone;
        }

        // Check `totalBytes > maxBytes`.
        if self.match_chunk_size_exceeded(inner) {
            return BodyPred::ChunkSizeExceeded;
        }

        // Check local boolean flag (`!consumed` / `consumed`).
        match inner {
            Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
                if let Expression::Identifier(id) = u.argument.get_inner_expression()
                    && matches!(self.roles.get(id.name.as_str()), Some(VarRole::BoolFlag))
                {
                    return BodyPred::FlagFalse(id.name.as_str().to_string());
                }
            }
            Expression::Identifier(id) if matches!(self.roles.get(id.name.as_str()), Some(VarRole::BoolFlag)) => {
                return BodyPred::FlagTrue(id.name.as_str().to_string());
            }
            _ => {}
        }

        BodyPred::Other
    }

    fn match_redirect_pred(&self, expr: &Expression<'_>) -> Option<String> {
        match expr.get_inner_expression() {
            Expression::LogicalExpression(log) if log.operator == LogicalOperator::And => {
                // `res.status >= 300 && res.status < 400` possibly conjoined with `&& location`.
                if let Some(resp) = self.match_redirect_range(expr) {
                    return Some(resp);
                }
                self.match_redirect_pred(&log.left).or_else(|| self.match_redirect_pred(&log.right))
            }
            Expression::LogicalExpression(log) if log.operator == LogicalOperator::Or => {
                self.match_redirect_eq(&log.left).or_else(|| self.match_redirect_eq(&log.right))
            }
            Expression::CallExpression(call) if matches!(callee_name(&call.callee), Some("includes" | "has")) => {
                let arg = call.arguments.first().and_then(Argument::as_expression)?;
                let resp = self.expr_status_owner(arg)?;
                let raw = self.ctx.text.get(call.callee.span().start as usize..call.callee.span().end as usize).unwrap_or("");
                if raw.contains("301") || raw.contains("302") || raw.contains("307") || raw.contains("308") {
                    return Some(resp);
                }
                None
            }
            _ => self.match_redirect_eq(expr),
        }
    }

    fn match_redirect_range(&self, expr: &Expression<'_>) -> Option<String> {
        let mut terms = Vec::new();
        flatten_logical_and(expr, &mut terms);
        let mut ge_300: Option<String> = None;
        let mut lt_400: Option<String> = None;
        for t in terms {
            let Expression::BinaryExpression(b) = t.get_inner_expression() else { continue };
            if let (Some(resp), Some(n)) = (self.expr_status_owner(&b.left), numeric_literal(&b.right)) {
                if matches!(b.operator, BinaryOperator::GreaterEqualThan | BinaryOperator::GreaterThan) && (299..=300).contains(&n) {
                    ge_300 = Some(resp);
                } else if matches!(b.operator, BinaryOperator::LessThan | BinaryOperator::LessEqualThan) && (399..=400).contains(&n) {
                    lt_400 = Some(resp);
                }
            }
        }
        match (ge_300, lt_400) {
            (Some(a), Some(b)) if a == b => Some(a),
            _ => None,
        }
    }

    fn match_redirect_eq(&self, expr: &Expression<'_>) -> Option<String> {
        let Expression::BinaryExpression(b) = expr.get_inner_expression() else { return None };
        if !matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) {
            return None;
        }
        if let (Some(resp), Some(n)) = (self.expr_status_owner(&b.left), numeric_literal(&b.right))
            && REDIRECT_STATUSES.contains(&n)
        {
            return Some(resp);
        }
        None
    }

    fn match_opaque_redirect_pred(&self, expr: &Expression<'_>) -> Option<String> {
        let Expression::BinaryExpression(b) = expr.get_inner_expression() else { return None };
        if !matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) {
            return None;
        }
        if let (Some(resp), Some("opaqueredirect")) = (self.match_prop_of_response(&b.left, "type"), string_literal_value(&b.right)) {
            return Some(resp);
        }
        None
    }

    fn match_status_ok_pred(&self, expr: &Expression<'_>) -> Option<BodyPred> {
        match expr.get_inner_expression() {
            Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
                if let Some(resp) = self.expr_ok_owner(&u.argument) {
                    return Some(BodyPred::ResponseNotOk(resp));
                }
                None
            }
            Expression::BinaryExpression(b) => {
                if let Some(resp) = self.expr_ok_owner(&b.left)
                    && let Expression::BooleanLiteral(lit) = b.right.get_inner_expression()
                {
                    let is_eq = matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality);
                    let is_neq = matches!(b.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality);
                    if (is_eq && !lit.value) || (is_neq && lit.value) {
                        return Some(BodyPred::ResponseNotOk(resp));
                    }
                    if (is_eq && lit.value) || (is_neq && !lit.value) {
                        return Some(BodyPred::ResponseOk(resp));
                    }
                }
                if let (Some(resp), Some(n)) = (self.expr_status_owner(&b.left), numeric_literal(&b.right)) {
                    if matches!(b.operator, BinaryOperator::GreaterEqualThan | BinaryOperator::GreaterThan) && n >= 399 {
                        return Some(BodyPred::ResponseNotOk(resp));
                    }
                    if matches!(b.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality) && n == 200 {
                        return Some(BodyPred::ResponseNotOk(resp));
                    }
                    if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) && n == 200 {
                        return Some(BodyPred::ResponseOk(resp));
                    }
                }
                None
            }
            Expression::LogicalExpression(log) if log.operator == LogicalOperator::Or => {
                // `res.status < 200 || res.status >= 300`
                let left_bad = match log.left.get_inner_expression() {
                    Expression::BinaryExpression(b)
                        if matches!(b.operator, BinaryOperator::LessThan) && numeric_literal(&b.right) == Some(200) =>
                    {
                        self.expr_status_owner(&b.left)
                    }
                    _ => None,
                };
                let right_bad = match log.right.get_inner_expression() {
                    Expression::BinaryExpression(b)
                        if matches!(b.operator, BinaryOperator::GreaterEqualThan) && numeric_literal(&b.right) == Some(300) =>
                    {
                        self.expr_status_owner(&b.left)
                    }
                    _ => None,
                };
                if left_bad.is_some() && left_bad == right_bad {
                    return left_bad.map(BodyPred::ResponseNotOk);
                }
                None
            }
            _ => self.expr_ok_owner(expr).map(BodyPred::ResponseOk),
        }
    }

    fn match_content_length_exceeded(&self, expr: &Expression<'_>) -> Option<String> {
        let mut terms = Vec::new();
        flatten_logical_and(expr, &mut terms);
        for t in terms {
            let Expression::BinaryExpression(b) = t.get_inner_expression() else { continue };
            if matches!(b.operator, BinaryOperator::GreaterThan | BinaryOperator::GreaterEqualThan)
                && let Some(resp) = self.expr_content_length_owner(&b.left)
            {
                return Some(resp);
            }
            if matches!(b.operator, BinaryOperator::LessThan | BinaryOperator::LessEqualThan)
                && let Some(resp) = self.expr_content_length_owner(&b.right)
            {
                return Some(resp);
            }
        }
        None
    }

    fn match_content_length_present(&self, expr: &Expression<'_>) -> Option<String> {
        match expr.get_inner_expression() {
            Expression::Identifier(id) => match self.roles.get(id.name.as_str()) {
                Some(VarRole::ContentLengthHeader(r)) => Some(r.clone()),
                _ => None,
            },
            Expression::BinaryExpression(b)
                if matches!(b.operator, BinaryOperator::Inequality | BinaryOperator::StrictInequality) && is_nullish(&b.right) =>
            {
                self.expr_content_length_owner(&b.left)
            }
            _ => None,
        }
    }

    fn match_body_null_pred(&self, expr: &Expression<'_>) -> Option<BodyPred> {
        match expr.get_inner_expression() {
            Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
                self.resolve_body_owner(&u.argument).map(BodyPred::BodyAbsent)
            }
            Expression::BinaryExpression(b) => {
                if let Some(owner) = self.resolve_body_owner(&b.left)
                    && is_nullish(&b.right)
                {
                    return match b.operator {
                        BinaryOperator::Equality | BinaryOperator::StrictEquality => Some(BodyPred::BodyAbsent(owner)),
                        BinaryOperator::Inequality | BinaryOperator::StrictInequality => Some(BodyPred::BodyPresent(owner)),
                        _ => None,
                    };
                }
                if let Some(owner) = self.resolve_body_owner(&b.right)
                    && is_nullish(&b.left)
                {
                    return match b.operator {
                        BinaryOperator::Equality | BinaryOperator::StrictEquality => Some(BodyPred::BodyAbsent(owner)),
                        BinaryOperator::Inequality | BinaryOperator::StrictInequality => Some(BodyPred::BodyPresent(owner)),
                        _ => None,
                    };
                }
                None
            }
            _ => self.resolve_body_owner(expr).map(BodyPred::BodyPresent),
        }
    }

    fn match_chunk_done(&self, expr: &Expression<'_>) -> bool {
        match expr.get_inner_expression() {
            Expression::Identifier(id) => matches!(self.roles.get(id.name.as_str()), Some(VarRole::ChunkDone)),
            Expression::StaticMemberExpression(m) => {
                m.property.name == "done"
                    && matches!(m.object.get_inner_expression(), Expression::Identifier(id) if matches!(self.roles.get(id.name.as_str()), Some(VarRole::ChunkDone)))
            }
            _ => false,
        }
    }

    fn match_chunk_size_exceeded(&self, expr: &Expression<'_>) -> bool {
        let Expression::BinaryExpression(b) = expr.get_inner_expression() else { return false };
        if matches!(b.operator, BinaryOperator::GreaterThan | BinaryOperator::GreaterEqualThan) {
            return self.is_chunk_total_expr(&b.left);
        }
        if matches!(b.operator, BinaryOperator::LessThan | BinaryOperator::LessEqualThan) {
            return self.is_chunk_total_expr(&b.right);
        }
        false
    }

    fn is_chunk_total_expr(&self, expr: &Expression<'_>) -> bool {
        match expr.get_inner_expression() {
            Expression::Identifier(id) => matches!(self.roles.get(id.name.as_str()), Some(VarRole::ChunkTotal)),
            Expression::BinaryExpression(b) => self.is_chunk_total_expr(&b.left) || self.is_chunk_total_expr(&b.right),
            _ => self.expr_mentions_chunk_value(expr),
        }
    }

    fn expr_ok_owner(&self, expr: &Expression<'_>) -> Option<String> {
        match expr.get_inner_expression() {
            Expression::StaticMemberExpression(m) if m.property.name == "ok" => {
                if let Expression::Identifier(id) = m.object.get_inner_expression() {
                    return Some(id.name.as_str().to_string());
                }
                None
            }
            Expression::Identifier(id) => match self.roles.get(id.name.as_str()) {
                Some(VarRole::OkFlag(r)) => Some(r.clone()),
                _ => None,
            },
            _ => None,
        }
    }

    fn expr_status_owner(&self, expr: &Expression<'_>) -> Option<String> {
        match expr.get_inner_expression() {
            Expression::StaticMemberExpression(m) if m.property.name == "status" => {
                if let Expression::Identifier(id) = m.object.get_inner_expression() {
                    return Some(id.name.as_str().to_string());
                }
                None
            }
            Expression::Identifier(id) => match self.roles.get(id.name.as_str()) {
                Some(VarRole::StatusCode(r)) => Some(r.clone()),
                _ => None,
            },
            _ => None,
        }
    }
}

// ---------------------------------------------------------------------------
// Small AST helper functions
// ---------------------------------------------------------------------------

fn extract_param_pattern(pat: &BindingPattern<'_>, is_custom_fetch: bool, roles: &mut BTreeMap<String, VarRole>) -> ParamShape {
    match pat {
        BindingPattern::BindingIdentifier(id) => {
            let name = id.name.as_str().to_string();
            if is_custom_fetch {
                roles.insert(name.clone(), VarRole::CustomFetch(name.clone()));
            }
            ParamShape::Ident(name)
        }
        BindingPattern::AssignmentPattern(ap) => extract_param_pattern(&ap.left, is_custom_fetch, roles),
        BindingPattern::ObjectPattern(obj) => {
            let mut props = Vec::new();
            for prop in &obj.properties {
                let Some(key) = key_name(&prop.key) else { continue };
                let Some(local) = prop.value.get_binding_identifier() else { continue };
                props.push((key.to_string(), local.name.as_str().to_string()));
            }
            ParamShape::ObjectDestructure(props)
        }
        BindingPattern::ArrayPattern(arr) => {
            let mut elems = Vec::new();
            for (idx, elem) in arr.elements.iter().enumerate() {
                if let Some(id) = elem.as_binding_pattern().and_then(BindingPattern::get_binding_identifier) {
                    elems.push((idx, id.name.as_str().to_string()));
                }
            }
            ParamShape::ArrayDestructure(elems)
        }
    }
}

fn mark_typed_param_roles(pat: &BindingPattern<'_>, ty: &TSType<'_>, roles: &mut BTreeMap<String, VarRole>) {
    match (pat, ty) {
        (BindingPattern::BindingIdentifier(id), _) if is_response_type(ty) => {
            roles.insert(id.name.as_str().to_string(), VarRole::Response);
        }
        (BindingPattern::AssignmentPattern(ap), _) => mark_typed_param_roles(&ap.left, ty, roles),
        (BindingPattern::ObjectPattern(obj), TSType::TSTypeLiteral(lit)) => {
            for prop in &obj.properties {
                let Some(key) = key_name(&prop.key) else { continue };
                let Some(local) = prop.value.get_binding_identifier() else { continue };
                for sig in &lit.members {
                    if let oxc_ast::ast::TSSignature::TSPropertySignature(ps) = sig
                        && key_name(&ps.key) == Some(key)
                        && let Some(ta) = &ps.type_annotation
                    {
                        if is_response_type(&ta.type_annotation) {
                            roles.insert(local.name.as_str().to_string(), VarRole::Response);
                        } else if is_fetch_fn_type(&ta.type_annotation) {
                            roles.insert(local.name.as_str().to_string(), VarRole::CustomFetch(local.name.as_str().to_string()));
                        }
                    }
                }
            }
        }
        _ => {}
    }
}

fn is_response_type(ty: &TSType<'_>) -> bool {
    match ty {
        TSType::TSTypeReference(r) => matches!(
            &r.type_name,
            oxc_ast::ast::TSTypeName::IdentifierReference(id) if id.name == "Response"
        ),
        _ => false,
    }
}

fn is_fetch_fn_type(ty: &TSType<'_>) -> bool {
    match ty {
        TSType::TSTypeQuery(q) => matches!(
            &q.expr_name,
            oxc_ast::ast::TSTypeQueryExprName::IdentifierReference(id) if id.name == "fetch"
        ),
        _ => false,
    }
}

fn unwrap_await_and_parens<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        expr = expr.get_inner_expression();
        match expr {
            Expression::AwaitExpression(a) => expr = &a.argument,
            _ => return expr,
        }
    }
}

fn unwrap_promise_catch<'a>(call: &'a CallExpression<'a>) -> Option<(&'a CallExpression<'a>, bool)> {
    let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return None };
    if m.property.name != "catch" {
        return None;
    }
    match m.object.get_inner_expression() {
        Expression::CallExpression(inner) => Some((inner, true)),
        Expression::ChainExpression(ch) => {
            if let ChainElement::CallExpression(inner) = &ch.expression {
                Some((inner, true))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn is_promise_resolve(call: &CallExpression<'_>) -> bool {
    let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return false };
    m.property.name == "resolve" && matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name == "Promise")
}

fn match_array_or_promise_all<'a>(expr: &'a Expression<'a>) -> Option<&'a oxc_ast::ast::ArrayExpression<'a>> {
    match unwrap_await_and_parens(expr) {
        Expression::ArrayExpression(arr) => Some(arr),
        Expression::CallExpression(call) => {
            let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return None };
            if matches!(m.property.name.as_str(), "all" | "allSettled")
                && matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name == "Promise")
                && let Some(first) = call.arguments.first().and_then(Argument::as_expression)
                && let Expression::ArrayExpression(arr) = first.get_inner_expression()
            {
                return Some(arr);
            }
            None
        }
        _ => None,
    }
}

fn has_redirect_manual(expr: &Expression<'_>) -> bool {
    let Expression::ObjectExpression(obj) = expr.get_inner_expression() else { return false };
    obj.properties.iter().any(|p| {
        matches!(
            p,
            ObjectPropertyKind::ObjectProperty(prop)
                if key_name(&prop.key) == Some("redirect") && string_literal_value(&prop.value) == Some("manual")
        )
    })
}

fn is_benign_member_call(callee: &Expression<'_>) -> bool {
    let Expression::StaticMemberExpression(m) = callee.get_inner_expression() else { return false };
    matches!(m.property.name.as_str(), "get" | "has" | "keys" | "values" | "entries" | "forEach")
}

fn string_literal_value<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match expr.get_inner_expression() {
        Expression::StringLiteral(s) => s.value.as_str(),
        _ => None,
    }
}

fn numeric_literal(expr: &Expression<'_>) -> Option<u64> {
    match expr.get_inner_expression() {
        Expression::NumericLiteral(n) if n.value >= 0.0 && n.value.fract() == 0.0 => Some(n.value as u64),
        _ => None,
    }
}

fn is_nullish(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::NullLiteral(_) => true,
        Expression::Identifier(id) => id.name == "undefined",
        _ => false,
    }
}

fn flatten_logical_and<'a>(expr: &'a Expression<'a>, out: &mut Vec<&'a Expression<'a>>) {
    match expr.get_inner_expression() {
        Expression::LogicalExpression(log) if log.operator == LogicalOperator::And => {
            flatten_logical_and(&log.left, out);
            flatten_logical_and(&log.right, out);
        }
        other => out.push(other),
    }
}

fn classify_loop_kind(body: &[BodyOp], cond: Option<&BodyPred>) -> LoopKind {
    if matches!(cond, Some(BodyPred::ResponseRedirect(_))) {
        return LoopKind::RedirectWhile;
    }
    if ops_contain_fetch(body) {
        return LoopKind::RedirectFor;
    }
    if ops_contain_reader_read(body) {
        return LoopKind::ReaderLoop;
    }
    LoopKind::General
}

fn ops_contain_reader_read(ops: &[BodyOp]) -> bool {
    ops.iter().any(|op| match op {
        BodyOp::ReaderRead { .. } => true,
        BodyOp::If { then_ops, else_ops, .. } => ops_contain_reader_read(then_ops) || ops_contain_reader_read(else_ops),
        BodyOp::Loop { body, .. } => ops_contain_reader_read(body),
        BodyOp::Try { try_ops, catch_ops, finally_ops, .. } => {
            ops_contain_reader_read(try_ops)
                || catch_ops.as_deref().is_some_and(ops_contain_reader_read)
                || finally_ops.as_deref().is_some_and(ops_contain_reader_read)
        }
        _ => false,
    })
}

fn ops_unconditionally_throw(ops: &[BodyOp]) -> bool {
    for op in ops {
        match op {
            BodyOp::Throw { .. } => return true,
            BodyOp::Return { .. } => return false,
            BodyOp::If { then_ops, else_ops, .. }
                if !else_ops.is_empty() && ops_unconditionally_throw(then_ops) && ops_unconditionally_throw(else_ops) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}
