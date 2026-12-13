//! TypeScript evidence for a snapshot. Only owned answers leave the checker pool.

use super::typecheck;
use crate::model::{FileId, Literal, Nullability, OracleType, Program, Resolution, TyTag};
use std::collections::{BTreeMap, HashMap};
use std::sync::{Arc, Mutex};
use tsrs_ast::{Node, SourceFile};
use tsrs_checker::{CheckMode, Checker, ElementFlags, LiteralValue, ObjectFlags, SignatureKind, Type, TypeFlags};
use tsrs_compiler::{Context, ProgramOptions};
use tsrs_core::collections::OrderedMap;
use tsrs_core::{CompilerOptions, JsxEmit, ModuleKind, ModuleResolutionKind, P, ScriptTarget, Tristate, tspath};
use tsrs_lint::engine::{ConfigHost, find_tsconfig};
use tsrs_vfs::{FS, bundled, cachedvfs, osvfs};

/// Per file, the spans `[start, end)` to ask about.
pub type Queries = BTreeMap<FileId, Vec<(u32, u32)>>;

/// Per file, by span, the type of each queried span the checker has a node for.
pub type Types = BTreeMap<FileId, BTreeMap<(u32, u32), OracleType>>;

pub use crate::model::{Completeness, OracleConfig as Config, TupleBounds, TypeEvidence};
pub type Evidence = Types;

/// The implementation reached by a declaration, when its body belongs to this snapshot.
pub fn implementation(program: &Program, declaration: (FileId, u32)) -> Option<usize> {
    let (file, start) = declaration;
    let functions = &program.files[file].functions;
    let index = functions.partition_point(|f| f.span.start < start);
    let function = functions.get(index)?;
    if function.span.start != start {
        let path = &program.files[file].path;
        let prefix = program.snapshot.text(path)?.get(start as usize..function.span.start as usize)?;
        // The TS method starts at its name. The lowered function starts at the
        // parameter list (or type parameters) that immediately follows it.
        let prefix = prefix.trim_end();
        let modifiers = function.name.as_deref().and_then(|name| prefix.strip_suffix(name)).unwrap_or(prefix);
        if !modifiers
            .split_whitespace()
            .all(|word| matches!(word, "export" | "default" | "get" | "static" | "public" | "private" | "protected" | "async" | "override"))
        {
            return None;
        }
    }
    Some(program.functions_of(file).start + index)
}

/// The extensions the checker reads as code.
const SCRIPTS: [&str; 8] = [".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs"];

/// Fills each file's `oracle_types` with the types of its lowered bodies' parameters, calls, member and
/// index reads and awaits, and of the spans the flow engines ask for.
pub fn enrich(program: &mut Program, policy: &crate::config::Policy) -> Result<typecheck::Checks, String> {
    let queries = crate::flow::report::oracle_queries(program);
    let mut checks = typecheck::Checks::schedule(program, policy);
    // A project without a root config can use different inferred strictness for lint.
    // In that case run each configuration independently.
    let share = !checks.files.is_empty() && program.snapshot.text(&crate::model::RepoPath::new("tsconfig.json")).is_some();
    let answers = if share {
        collect(program, &queries, Some(&mut checks))?
    } else {
        checks.separate(program)?;
        types(program, &queries)?
    };
    for (file, types) in answers {
        program.files[file].oracle_types = types;
    }
    Ok(checks)
}

pub fn types(program: &Program, queries: &Queries) -> Result<Types, String> {
    evidence(program, queries)
}

/// Group by the same solution, include globs and project references as the lint engine.
pub fn evidence(program: &Program, queries: &Queries) -> Result<Evidence, String> {
    collect(program, queries, None)
}

fn collect(program: &Program, queries: &Queries, mut checks: Option<&mut typecheck::Checks>) -> Result<Evidence, String> {
    let root = typecheck::root(program);
    let mut asked = queries.clone();
    asked.retain(|&file, spans| !spans.is_empty() && SCRIPTS.iter().any(|ext| program.files[file].path.as_str().ends_with(ext)));
    if asked.is_empty() && checks.is_none() {
        return Ok(BTreeMap::new());
    }
    for spans in asked.values_mut() {
        spans.sort_unstable();
        spans.dedup();
    }
    let absolute = |file: FileId| format!("{root}/{}", program.files[file].path);
    let files = SourcePositions {
        ids: (0..program.files.len()).map(|file| (absolute(file), file)).collect(),
        functions: program
            .files
            .iter()
            .enumerate()
            .flat_map(|(file, facts)| facts.functions.iter().map(move |f| ((file, f.span.end), f.span.start)))
            .collect(),
    };
    let mut out = Evidence::new();
    let selectors = Mutex::new(InitialFields::new());
    let methods = Mutex::new(Implementations::new());
    let files_to_check = if let Some(batch) = checks.as_ref() {
        let mut group = batch.files.clone();
        group.extend(asked.keys().copied());
        group.sort_unstable();
        group.dedup();
        group
    } else {
        asked.keys().copied().collect()
    };
    with_projects(program, files_to_check, false, |tsrs, sources, settings| {
        if let Some(batch) = checks.as_deref_mut() {
            batch.collect(tsrs, sources)?;
        }
        let sources: Vec<_> = sources.iter().copied().filter(|(id, _)| asked.contains_key(id)).collect();
        if sources.is_empty() {
            return Ok(());
        }
        let list: Vec<_> = sources.iter().map(|&(_, source)| source).collect();
        let found: Vec<Mutex<BTreeMap<_, _>>> = sources.iter().map(|_| Mutex::default()).collect();
        let pooled = tsrs.for_each_checker_group(&Context::default(), &list, |checker, index, source| {
            let spans = &asked[&sources[index].0];
            if program.files[sources[index].0].imports.iter().any(|import| import.specifier == "redux") {
                let found = selector_inputs(checker, source, &files);
                let mut inputs = selectors.lock().unwrap_or_else(|e| e.into_inner());
                for (id, value) in found {
                    inputs
                        .entry(id)
                        .and_modify(|before| {
                            if (value.0, value.1.start) < (before.0, before.1.start) {
                                *before = value;
                            }
                        })
                        .or_insert(value);
                }
            }
            let implementations = implementations(checker, source, &files);
            if !implementations.is_empty() {
                let mut methods = methods.lock().unwrap_or_else(|e| e.into_inner());
                for (signature, bodies) in implementations {
                    methods.entry(signature).or_default().extend(bodies);
                }
            }
            let descriptors = descriptors(checker, source, &files);
            let mut answers = BTreeMap::new();
            for &(start, end) in spans {
                let answer = match node_at(source, start, end) {
                    Some(node) => {
                        // Use-site types include correlated guards (e.g. discriminants and assertion functions).
                        let call = tsrs_ast::is_call_or_new_expression(node);
                        let access = if call { node.expression() } else { Some(node) };
                        if let Some(access) = access {
                            let member = tsrs_ast::is_property_access_expression(access) || tsrs_ast::is_element_access_expression(access);
                            let receiver = if member { access.expression() } else { Some(access) };
                            if let Some(receiver) = receiver.filter(|n| tsrs_ast::is_identifier(*n))
                                && let Some(end) = receiver.end().source_offset()
                            {
                                let start = tsrs_scanner::get_token_pos_of_node(receiver, source, false);
                                answers.entry((start, end)).or_insert_with(|| fact(checker, receiver, &files, settings));
                            }
                            if call
                                && tsrs_ast::is_element_access_expression(access)
                                && let Some(end) = access.end().source_offset()
                            {
                                answers.entry((start, end)).or_insert_with(|| fact(checker, access, &files, settings));
                            }
                        }
                        let mut answer = fact(checker, node, &files, settings);
                        if let Some(getter) = descriptors.getter(checker, node) {
                            if !answer.callee_candidates.contains(&getter) {
                                answer.callee_candidates.push(getter);
                            }
                            answer.callee = (answer.callee_candidates.len() == 1).then_some(getter);
                        }
                        answer
                    }
                    None => missing(settings),
                };
                answers.insert((start, end), answer);
            }
            *found[index].lock().unwrap_or_else(|e| e.into_inner()) = answers;
        });
        assert!(pooled, "a program tsrs_compiler creates has a checker pool");
        for (&(file, _), found) in sources.iter().zip(found) {
            out.insert(file, found.into_inner().unwrap_or_else(|e| e.into_inner()));
        }
        Ok(())
    })?;
    let selectors = selectors.into_inner().unwrap_or_else(|e| e.into_inner());
    let methods = methods.into_inner().unwrap_or_else(|e| e.into_inner());
    if !selectors.is_empty() || !methods.is_empty() {
        for answers in out.values_mut() {
            for ty in answers.values_mut() {
                ty.initial_state = ty.callee.and_then(|id| selectors.get(&id).copied());
                if let Some(bodies) = ty.callee.and_then(|id| methods.get(&id)) {
                    // External implementers remain possible. Keep candidates for consumers
                    // that check every known body, without asserting a unique target.
                    ty.callee = None;
                    ty.callee_candidates.extend(bodies);
                }
            }
        }
    }
    Ok(out)
}

/// A file has exactly the same project, imports and dependency boundary for lint and flow.
pub(super) fn with_projects(
    program: &Program,
    project_files: Vec<FileId>,
    lint: bool,
    mut visit: impl FnMut(&'static tsrs_compiler::Program, &[(FileId, P<SourceFile>)], &Arc<Config>) -> Result<(), String> + Send,
) -> Result<(), String> {
    let root = typecheck::root(program);
    let absolute = |file: FileId| format!("{root}/{}", program.files[file].path);
    let mut overrides = typecheck::sources(program, &root);
    // Inferred index reads keep the element type. A possible miss travels separately.
    if !lint && !program.snapshot.paths().iter().any(|p| p.as_str() == "tsconfig.json") {
        overrides.remove(&format!("{root}/tsconfig.json"));
    }
    typecheck::on_checker_thread(|| {
        let region = tsrs_core::arena::Region::new_scratch(1 << 20);
        let _entered = region.enter();
        let fs = filesystem(overrides, program.snapshot.root.as_ref().filter(|_| program.snapshot.rev.is_none()).map(|_| root.clone()));
        let host = ConfigHost::new(Arc::clone(&fs), root.clone());
        let mut configs = Default::default();
        let mut groups = BTreeMap::<_, Vec<FileId>>::new();
        for file in project_files {
            groups.entry(find_tsconfig(&absolute(file), &host, &mut configs)).or_default().push(file);
        }

        for (path, group) in groups {
            let group_region = tsrs_core::arena::Region::new_scratch(1 << 20);
            let _group = group_region.enter();
            let config = path.as_ref().and_then(|path| {
                let key = tspath::to_path(path, &root, fs.use_case_sensitive_file_names());
                configs.remove(&key).flatten()
            });
            let mut config = config.unwrap_or_else(|| inferred(&root, &*fs, group.iter().copied().map(absolute).collect()));
            // A same-stem file of higher extension priority can hide a requested source.
            let mut roots = config.file_names().to_vec();
            let known: std::collections::BTreeSet<_> = config.file_names().iter().collect();
            roots.extend(group.iter().copied().map(absolute).filter(|path| !known.contains(path)));
            if roots.len() != config.file_names().len() {
                config = config.with_file_names(roots);
            }
            let mut options = (*config.compiler_options().expect("a parsed config has compiler options")).clone();
            if let Ok(threads) = std::env::var("RAYON_NUM_THREADS")
                && let Ok(count) = threads.parse::<i64>()
                && count > 0
            {
                options.checkers = Some(count);
            }
            let paths = Arc::make_mut(options.paths.get_or_insert_with(Default::default));
            for (name, targets) in aliases(program, &root, &group) {
                paths.entry(name).or_insert(targets);
            }
            let settings = Arc::new(Config {
                path: path.as_deref().map(|p| p.strip_prefix(&root).unwrap_or(p).trim_start_matches('/').to_owned()),
                strict_null_checks: options.get_strict_option_value(options.strict_null_checks),
                no_unchecked_indexed_access: options.no_unchecked_indexed_access.is_true(),
                exact_optional_property_types: options.exact_optional_property_types.is_true(),
            });
            config.parsed_config.compiler_options = Some(P::new(options));
            let directory = path.as_deref().map(tspath::get_directory_path).unwrap_or_else(|| root.clone());
            let host = tsrs_compiler::new_compiler_host(&directory, Arc::clone(&fs), &bundled::default_lib_path(), None, None, None);
            let mut options = ProgramOptions::new(P::new(config), host);
            options.use_source_of_project_reference = true;
            // The compiler's parallel loader and binder run on long-lived pool threads.
            // Their arenas need the same lifetime as this program, including its teardown.
            let loaders = Arc::new(tsrs_compiler::ProgramRegions::default());
            options.regions = Some(Arc::clone(&loaders));
            options.checker_regions = true;
            let tsrs = tsrs_compiler::new_program(&Context::default(), options).expect("a program without cancellation is always created");
            let owner = Owner { program: tsrs, _loaders: loaders };
            let sources: Vec<_> = group.iter().filter_map(|&f| tsrs.get_source_file(&absolute(f)).map(|source| (f, source))).collect();
            if sources.len() != group.len() {
                return Err("a configured source is missing from its TypeScript project".into());
            }
            visit(owner.program, &sources, &settings)?;
        }
        Ok(())
    })?
}

/// The pool must finish and release the program before its worker arenas are dropped.
struct Owner {
    program: &'static tsrs_compiler::Program,
    _loaders: Arc<tsrs_compiler::ProgramRegions>,
}

impl Drop for Owner {
    fn drop(&mut self) {
        // SAFETY: this program is unshared, and no checker handles escape the visit.
        unsafe { tsrs_compiler::free_unshared_program(self.program) };
    }
}

/// Each bare specifier that every file importing it resolves to the same file of the snapshot, to that
/// file: workspace packages and aliases, which the checker would otherwise look for in `node_modules`.
fn aliases(program: &Program, root: &str, group: &[FileId]) -> OrderedMap<String, Option<Vec<String>>> {
    let mut found: BTreeMap<&str, Option<&str>> = BTreeMap::new();
    for &file in group {
        let (facts, resolutions) = (&program.files[file], &program.resolutions[file]);
        for (import, resolution) in facts.imports.iter().zip(resolutions) {
            if import.specifier.starts_with('.') || import.specifier.starts_with('/') {
                continue;
            }
            let target = match resolution {
                Resolution::File(path) => Some(path.as_str()),
                _ => None,
            };
            found.entry(&import.specifier).and_modify(|seen| *seen = seen.filter(|seen| Some(*seen) == target)).or_insert(target);
        }
    }
    found.into_iter().filter_map(|(specifier, target)| Some((specifier.to_string(), Some(vec![format!("{root}/{}", target?)])))).collect()
}

/// Only installed package trees can extend a worktree snapshot. A workspace link
/// resolves back into the snapshot, including when a patch has deleted its target.
struct SnapshotFs {
    files: BTreeMap<String, String>,
    installed: Option<String>,
}

impl SnapshotFs {
    fn resolve<'a>(&self, path: &'a str) -> (std::borrow::Cow<'a, str>, bool) {
        let dependency = |path: &str| {
            self.installed
                .as_ref()
                .and_then(|root| path.strip_prefix(root)?.strip_prefix('/'))
                .is_some_and(|p| p.split('/').any(|s| s == "node_modules") && !p.split('/').any(|s| s == ".."))
        };
        if !dependency(path) {
            return (path.into(), false);
        }
        let real = osvfs::fs().realpath(path);
        let installed = dependency(&real);
        (real.into(), installed)
    }

    fn children(&self, path: &str) -> impl Iterator<Item = &str> {
        let prefix = format!("{}/", tspath::normalize_path(path).trim_end_matches('/'));
        let len = prefix.len();
        self.files
            .range(prefix.clone()..)
            .map(|(file, _)| file)
            .take_while(move |file| file.starts_with(&prefix))
            .map(move |file| &file[len..])
    }
}

impl FS for SnapshotFs {
    fn use_case_sensitive_file_names(&self) -> bool {
        osvfs::fs().use_case_sensitive_file_names()
    }
    fn file_exists(&self, path: &str) -> bool {
        let (path, disk) = self.resolve(path);
        self.files.contains_key(path.as_ref()) || disk && osvfs::fs().file_exists(&path)
    }
    fn read_file(&self, path: &str) -> Option<String> {
        let (path, disk) = self.resolve(path);
        self.files.get(path.as_ref()).cloned().or_else(|| if disk { osvfs::fs().read_file(&path) } else { None })
    }
    fn directory_exists(&self, path: &str) -> bool {
        let (path, disk) = self.resolve(path);
        self.children(&path).next().is_some() || disk && osvfs::fs().directory_exists(&path)
    }
    fn get_accessible_entries(&self, path: &str) -> tsrs_vfs::Entries {
        let (path, disk) = self.resolve(path);
        let mut entries = if disk { osvfs::fs().get_accessible_entries(&path) } else { tsrs_vfs::Entries::default() };
        for file in self.children(&path) {
            match file.split_once('/') {
                Some((dir, _)) => entries.directories.push(dir.into()),
                None => entries.files.push(file.into()),
            }
        }
        entries.files.sort_unstable();
        entries.files.dedup();
        entries.directories.sort_unstable();
        entries.directories.dedup();
        entries
    }
    fn stat(&self, path: &str) -> Option<tsrs_vfs::FileInfo> {
        let (path, disk) = self.resolve(path);
        if disk {
            return osvfs::fs().stat(&path);
        }
        let text = self.files.get(path.as_ref())?;
        Some(tsrs_vfs::FileInfo {
            name: path.into_owned(),
            size: i64::try_from(text.len()).unwrap_or(i64::MAX),
            mode: tsrs_vfs::FileMode::None,
            mod_time: None,
        })
    }
    fn realpath(&self, path: &str) -> String {
        self.resolve(path).0.into_owned()
    }
    fn write_file(&self, _: &str, _: &str) -> Result<(), String> {
        Err("read-only snapshot".into())
    }
    fn append_file(&self, _: &str, _: &str) -> Result<(), String> {
        Err("read-only snapshot".into())
    }
    fn remove(&self, _: &str) -> Result<(), String> {
        Err("read-only snapshot".into())
    }
    fn chtimes(&self, _: &str, _: std::time::SystemTime, _: std::time::SystemTime) -> Result<(), String> {
        Err("read-only snapshot".into())
    }
}

fn filesystem(files: BTreeMap<String, String>, installed: Option<String>) -> Arc<dyn FS> {
    Arc::new(bundled::wrap_fs(cachedvfs::from(Arc::new(SnapshotFs { files, installed }))))
}

fn inferred(root: &str, fs: &dyn FS, roots: Vec<String>) -> tsrs_tsoptions::ParsedCommandLine {
    let options = CompilerOptions {
        allow_js: Tristate::True,
        strict: Tristate::True,
        module: ModuleKind::ES_NEXT,
        module_resolution: ModuleResolutionKind::BUNDLER,
        target: ScriptTarget::ES2022,
        jsx: JsxEmit::REACT_JSX,
        allow_importing_ts_extensions: Tristate::True,
        es_module_interop: Tristate::True,
        resolve_json_module: Tristate::True,
        no_emit: Tristate::True,
        ..Default::default()
    };
    tsrs_tsoptions::new_parsed_command_line(
        P::new(options),
        roots,
        Vec::new(),
        tspath::ComparePathsOptions { current_directory: root.into(), use_case_sensitive_file_names: fs.use_case_sensitive_file_names() },
    )
}

/// The outermost node that starts at `start` (after trivia) and ends at `end`.
fn node_at(file: P<SourceFile>, start: u32, end: u32) -> Option<P<Node>> {
    let mut node = tsrs_astnav::get_touching_token(file, start);
    let mut found = None;
    loop {
        let node_end = node.end().source_offset()?;
        if tsrs_scanner::get_token_pos_of_node(node, file, false) != start || node_end > end {
            return found;
        }
        if node_end == end && !tsrs_ast::is_expression_statement(node) {
            found = Some(node);
        }
        node = node.parent()?;
    }
}

/// A method may implement a member inherited through aliases, intersections and generics.
/// Use the checker to identify that declaration, never the spelling of the method alone.
type Implementations = BTreeMap<Position, std::collections::BTreeSet<Position>>;

fn implementations(checker: &mut Checker, source: P<SourceFile>, files: &SourcePositions) -> Implementations {
    let mut out = Implementations::new();
    for &class in source.statements().nodes() {
        if !tsrs_ast::is_class_declaration(class) {
            continue;
        }
        let Some(clauses) = class.as_class_declaration().heritage_clauses() else { continue };
        for &clause in clauses.nodes() {
            for &base in clause.as_heritage_clause().types().nodes() {
                let t = checker.get_type_at_location(base);
                for &member in class.members() {
                    if !tsrs_ast::is_method_declaration(member) || member.body().is_none() {
                        continue;
                    }
                    let Some(name) = member.name().filter(|n| tsrs_ast::is_identifier(*n)) else { continue };
                    let Some(property) = checker.get_property_of_type(t, name.text()) else { continue };
                    let Some(body) = position(member, files) else { continue };
                    for &decl in property.declarations() {
                        if let Some(at) = position(decl, files) {
                            out.entry(at).or_default().insert(body);
                        }
                    }
                }
            }
        }
    }
    out
}

/// A selector called on a store's state is also callable before its first dispatch.
/// Follow the store binding, the registered reducer and the exact projected fields.
type Position = (FileId, u32);
type InitialFields = BTreeMap<Position, (FileId, crate::finding::Span)>;

fn selector_inputs(checker: &mut Checker, source: P<SourceFile>, files: &SourcePositions) -> InitialFields {
    let mut calls = Vec::new();
    let mut pending = source.statements().nodes().to_vec();
    while let Some(node) = pending.pop() {
        if tsrs_ast::is_call_expression(node) {
            calls.push(node);
        }
        pending.extend(node.iter_children());
    }
    let mut stores = HashMap::new();
    for &call in &calls {
        if let Some((id, registrations)) = registered_reducers(checker, call) {
            stores.insert(id, registrations);
        }
    }
    calls
        .into_iter()
        .filter_map(|call| {
            let [arg] = call.arguments() else { return None };
            let state = initializer(checker, *arg)?;
            if !tsrs_ast::is_call_expression(state) {
                return None;
            }
            let method = state.expression().filter(|n| tsrs_ast::is_property_access_expression(*n))?;
            if method.name()?.text() != "getState" {
                return None;
            }
            let store = binding(checker, method.expression()?)?;
            let registrations = stores.get(&store)?;
            let selector = checker.get_resolved_signature(call, None, CheckMode::Normal).declaration()?;
            let field = selector.body().filter(|n| tsrs_ast::is_property_access_expression(*n))?;
            let slice = field.expression().filter(|n| tsrs_ast::is_property_access_expression(*n))?;
            if binding(checker, slice.expression()?)? != binding(checker, selector.parameters().first()?.name()?)? {
                return None;
            }
            let reducer = property(*registrations, slice.name()?.text())?;
            let t = checker.get_type_at_location(reducer);
            let [signature] = checker.get_signatures_of_type(t, SignatureKind::Call) else { return None };
            let value = initial_field(checker, signature.declaration()?, field.name()?.text())?;
            let (file, start) = position(value, files)?;
            let text = tsrs_ast::get_source_file_of_node(value)?.text();
            let span = super::local::LineIndex::new(text).span(start, value.end().source_offset()?);
            Some((position(selector, files)?, (file, span)))
        })
        .collect()
}

fn initializer(checker: &mut Checker, node: P<Node>) -> Option<P<Node>> {
    if !tsrs_ast::is_identifier(node) {
        return Some(node);
    }
    checker.get_symbol_at_location_exported(node)?.value_declaration()?.initializer()
}

fn property(object: P<Node>, name: &str) -> Option<P<Node>> {
    if !tsrs_ast::is_object_literal_expression(object) {
        return None;
    }
    for field in object.iter_children().into_iter().rev() {
        let key = field.name()?;
        if !tsrs_ast::is_identifier(key) && !tsrs_ast::is_string_literal_like(key) {
            return None;
        }
        if key.text() == name {
            return field.initializer();
        }
    }
    None
}

fn redux(checker: &mut Checker, call: P<Node>, name: &str) -> Option<()> {
    if !tsrs_ast::is_call_expression(call) {
        return None;
    }
    let symbol = checker.get_symbol_at_location_exported(call.expression()?)?;
    let [decl] = symbol.declarations() else { return None };
    if !tsrs_ast::is_import_specifier(*decl) {
        return None;
    }
    let specifier = decl.as_import_specifier();
    let source = decl.parent()?.parent()?.parent()?.module_specifier()?;
    (source.text() == "redux" && specifier.property_name().unwrap_or(specifier.name()).text() == name).then_some(())
}

fn registered_reducers(checker: &mut Checker, call: P<Node>) -> Option<(u32, P<Node>)> {
    redux(checker, call, "createStore")?;
    let [combine] = call.arguments() else { return None };
    redux(checker, *combine, "combineReducers")?;
    let parent = call.parent()?;
    let store = if tsrs_ast::is_variable_declaration(parent) {
        parent.name()?
    } else if tsrs_ast::is_binary_expression(parent) && parent.as_binary_expression().operator_token().kind() == tsrs_ast::Kind::EqualsToken
    {
        parent.as_binary_expression().left()
    } else {
        return None;
    };
    Some((binding(checker, store)?, *combine.arguments().first()?))
}

/// On initialization the reducer returns its first parameter's default. An action
/// replaces this field later, so treating the initialized value as permanent is unsound.
fn initial_field(checker: &mut Checker, reducer: P<Node>, key: &str) -> Option<P<Node>> {
    let state = *reducer.parameters().first()?;
    let value = property(initializer(checker, state.initializer()?)?, key)?;
    if value.kind() != tsrs_ast::Kind::NullKeyword {
        return None;
    }
    let [branch, fallback] = reducer.body()?.statements() else { return None };
    if !tsrs_ast::is_if_statement(*branch)
        || !tsrs_ast::is_return_statement(*fallback)
        || binding(checker, fallback.expression()?)? != binding(checker, state.name()?)?
    {
        return None;
    }
    let condition = branch.as_if_statement().expression();
    if !tsrs_ast::is_binary_expression(condition)
        || condition.as_binary_expression().operator_token().kind() != tsrs_ast::Kind::EqualsEqualsEqualsToken
    {
        return None;
    }
    let update = branch.as_if_statement().then_statement();
    let update = if tsrs_ast::is_block(update) { *update.statements().first()? } else { update };
    if !tsrs_ast::is_return_statement(update) {
        return None;
    }
    property(update.expression()?, key)?;
    Some(value)
}

/// A descriptor's function runs with the receiver as `this`, even when the function is anonymous.
#[derive(Default)]
struct Descriptors {
    receivers: HashMap<u32, u32>,
    getters: HashMap<(u32, String), (FileId, u32)>,
}

fn binding(checker: &mut Checker, node: P<Node>) -> Option<u32> {
    checker.get_symbol_at_location_exported(node)?.value_declaration()?.end().source_offset()
}

fn descriptors(checker: &mut Checker, file: P<SourceFile>, files: &SourcePositions) -> Descriptors {
    let mut out = Descriptors::default();
    for &statement in file.statements().nodes() {
        if !tsrs_ast::is_expression_statement(statement) {
            continue;
        }
        let Some(call) = statement.expression().filter(|n| tsrs_ast::is_call_expression(*n)) else { continue };
        let Some(callee) = call.expression().filter(|n| tsrs_ast::is_property_access_expression(*n)) else { continue };
        let Some(method) = callee.name() else { continue };
        let Some(owner) = callee.expression() else { continue };
        let (receiver, key, getter) = match (method.text(), call.arguments()) {
            ("__defineGetter__", [key, getter]) => (owner, *key, *getter),
            ("defineProperty", [receiver, key, descriptor])
                if tsrs_ast::is_identifier(owner) && owner.text() == "Object" && tsrs_ast::is_object_literal_expression(*descriptor) =>
            {
                let Some(getter) =
                    descriptor.iter_children().into_iter().find(|child| child.name().is_some_and(|name| name.text() == "get"))
                else {
                    continue;
                };
                (*receiver, *key, getter.initializer().unwrap_or(getter))
            }
            _ => continue,
        };
        if !tsrs_ast::is_string_literal_like(key) || !tsrs_ast::is_function_like(getter) {
            continue;
        }
        if let Some(id) = binding(checker, receiver)
            && let Some(at) = position(getter, files)
        {
            if let Some(end) = getter.end().source_offset() {
                out.receivers.insert(end, id);
            }
            out.getters.insert((id, key.text().to_string()), at);
        }
    }
    out
}

impl Descriptors {
    fn getter(&self, checker: &mut Checker, node: P<Node>) -> Option<(FileId, u32)> {
        if self.getters.is_empty() || !tsrs_ast::is_property_access_expression(node) {
            return None;
        }
        let object = node.expression()?;
        let id = if object.kind() == tsrs_ast::Kind::ThisKeyword {
            let mut parent = node.parent()?;
            while !tsrs_ast::is_function_like(parent) {
                parent = parent.parent()?;
            }
            *self.receivers.get(&parent.end().source_offset()?)?
        } else {
            binding(checker, object)?
        };
        self.getters.get(&(id, node.name()?.text().to_string())).copied()
    }
}

fn missing(config: &Arc<Config>) -> TypeEvidence {
    TypeEvidence {
        is_unknown: true,
        config: Arc::clone(config),
        completeness: Completeness::MissingNode,
        reason: Some("no matching expression in the checker program"),
        ..TypeEvidence::default()
    }
}

fn describe(checker: &mut Checker, t: P<Type>) -> (P<Type>, Nullability) {
    let parts: &[P<Type>] = if t.flags().intersects(TypeFlags::Union) { t.types() } else { std::slice::from_ref(&t) };
    let null = parts.iter().any(|p| p.flags().intersects(TypeFlags::Null));
    let undefined = parts.iter().any(|p| p.flags().intersects(TypeFlags::Undefined | TypeFlags::Void));
    let only_nullish = parts.iter().all(|p| p.flags().intersects(TypeFlags::Null | TypeFlags::Undefined | TypeFlags::Void));
    let solid =
        if only_nullish || t.flags().intersects(TypeFlags::Any | TypeFlags::Unknown) { t } else { checker.get_non_nullable_type(t) };
    (
        solid,
        match (null, undefined) {
            (false, false) => Nullability::NonNull,
            (true, false) => Nullability::NullOnly,
            (false, true) => Nullability::MaybeUndefined,
            (true, true) => Nullability::Nullable,
        },
    )
}

fn fact(checker: &mut Checker, node: P<Node>, files: &SourcePositions, config: &Arc<Config>) -> TypeEvidence {
    let t = checker.get_type_at_location(node);
    // The short-circuit edge has its own block. The live edge keeps genuine optional fields.
    let t = if tsrs_ast::is_optional_chain(node) && !tsrs_ast::is_outermost_optional_chain(node) {
        checker.get_non_optional_type(t)
    } else {
        t
    };
    let flags = t.flags();
    let (solid, nullability) = describe(checker, t);
    let narrowed = tag(checker, solid);
    let symbol = if tsrs_ast::is_property_access_expression(node) {
        node.name().and_then(|name| checker.get_symbol_at_location_exported(name))
    } else if tsrs_ast::is_identifier(node) || tsrs_ast::is_parameter_declaration(node) {
        checker.get_symbol_at_location_exported(node).or_else(|| node.symbol())
    } else {
        None
    };
    let declared = symbol.map(|symbol| {
        let declared = checker.get_type_of_symbol_exported(symbol);
        if declared == t {
            (narrowed, nullability)
        } else {
            let (ty, nullability) = describe(checker, declared);
            (tag(checker, ty), nullability)
        }
    });
    let tuple_bounds = solid.is_tuple_type().then(|| {
        let tuple = solid.target().expect("tuple target").as_tuple_type();
        let open = tuple.combined_flags().intersects(ElementFlags::Variable);
        TupleBounds { required: tuple.min_length() as u32, maximum: (!open).then_some(tuple.fixed_length() as u32) }
    });
    let stored_undefined = narrowed == TyTag::Map
        && solid.object_flags().intersects(ObjectFlags::Reference)
        && checker
            .get_type_arguments_exported(solid)
            .get(1)
            .is_some_and(|&item| matches!(describe(checker, item).1, Nullability::MaybeUndefined | Nullability::Nullable));
    let indexed = stored_undefined
        || tuple_bounds.map_or_else(
            || checker.is_array_type(solid) || !checker.get_index_infos_of_type(solid).is_empty(),
            |b| b.maximum != Some(b.required),
        );
    let (completeness, reason) = if flags.intersects(TypeFlags::Any) {
        (Completeness::Any, Some("any supplies no constraint"))
    } else if flags.intersects(TypeFlags::Unknown) {
        (Completeness::Unknown, Some("unknown requires a runtime check"))
    } else if flags.intersects(TypeFlags::Never) {
        (Completeness::Unreachable, Some("the checker inferred never"))
    } else if matches!(
        node.kind(),
        tsrs_ast::Kind::AsExpression | tsrs_ast::Kind::TypeAssertionExpression | tsrs_ast::Kind::NonNullExpression
    ) {
        (Completeness::Assertion, Some("type asserted by the caller"))
    } else {
        (Completeness::Known, None)
    };
    let mut callee_candidates = vec![];
    let mut bodies = Vec::new();
    let mut add = |declaration| {
        if let Some(at) = position(declaration, files)
            && !callee_candidates.contains(&at)
        {
            callee_candidates.push(at);
            if tsrs_ast::is_function_like(declaration) && declaration.body().is_some() {
                bodies.push(at);
            }
        }
    };
    let mut open = false;
    let mut declaration = symbol.and_then(|s| s.value_declaration());
    if tsrs_ast::is_call_or_new_expression(node) {
        let signature = checker.get_resolved_signature(node, None, CheckMode::Normal);
        if signature.composite().is_some()
            && let Some(expr) = node.expression()
        {
            open = true;
            let callee = checker.get_type_at_location(expr);
            let kind = if tsrs_ast::is_new_expression(node) { SignatureKind::Construct } else { SignatureKind::Call };
            if callee.flags().intersects(TypeFlags::Union) {
                for &arm in callee.types() {
                    for sig in checker.get_signatures_of_type(arm, kind) {
                        if let Some(declaration) = sig.declaration() {
                            add(declaration);
                        }
                    }
                }
            }
        }
        declaration = signature.declaration();
        if let Some(declaration) = declaration {
            add(declaration);
            if let Some(symbol) = declaration.symbol() {
                for &candidate in symbol.declarations() {
                    if candidate.kind() == declaration.kind() && candidate.body().is_some() {
                        add(candidate);
                    }
                }
            }
        }
    } else if let Some(symbol) = symbol {
        for &declaration in symbol.declarations() {
            if tsrs_ast::is_get_accessor_declaration(declaration) {
                add(declaration);
            }
        }
    }
    // A type's contract belongs to its declaration. Formatting structural types here
    // also includes unrelated nested members and allocates their entire display text.
    let name = solid.alias().and_then(|alias| alias.symbol()).or_else(|| solid.symbol()).map_or("", |symbol| symbol.name());
    TypeEvidence {
        declared,
        tag: narrowed,
        declaration: declaration.and_then(|n| position(n, files)),
        bundled: declaration.and_then(tsrs_ast::get_source_file_of_node).is_some_and(|s| bundled::is_bundled(s.file_name())),
        optional_call: tsrs_ast::is_call_expression(node) && node.question_dot_token().is_some(),
        initial_state: None,
        nullability,
        is_any: completeness == Completeness::Any,
        is_unknown: completeness == Completeness::Unknown,
        is_never: completeness == Completeness::Unreachable,
        tuple: tuple_bounds.map(|b| b.required),
        callee: match (open, bodies.as_slice(), callee_candidates.as_slice()) {
            (false, [body], _) => Some(*body),
            (false, [], [decl]) => Some(*decl),
            _ => None,
        },
        index_element_nullable: completeness == Completeness::Known && indexed,
        tuple_bounds,
        literals: literals(checker, solid),
        callee_candidates,
        config: Arc::clone(config),
        completeness,
        reason,
        is_contract_mutable: ["Builder", "Context", "State", "Mutable", "Request", "Response"].iter().any(|w| name.contains(w)),
    }
}

/// The members of a literal type or a union of literals; none when a member is not a literal.
fn literals(checker: &Checker, t: P<Type>) -> Vec<Literal> {
    let parts: &[P<Type>] = if t.flags().intersects(TypeFlags::Union) { t.types() } else { std::slice::from_ref(&t) };
    let literal = |part: P<Type>| {
        if part.flags().intersects(TypeFlags::BooleanLiteral) {
            return Some(Literal::Bool(part == checker.get_true_type()));
        }
        if !part.flags().intersects(TypeFlags::StringLiteral | TypeFlags::NumberLiteral | TypeFlags::BigIntLiteral) {
            return None;
        }
        Some(match part.as_literal_type().value()? {
            LiteralValue::String(text) => Literal::String(text.into()),
            LiteralValue::Number(number) => Literal::Number(number.0),
            LiteralValue::BigInt(big) => Literal::BigInt(big.to_string()),
            LiteralValue::Boolean(on) => Literal::Bool(on),
        })
    };
    parts.iter().map(|&part| literal(part)).collect::<Option<_>>().unwrap_or_default()
}

struct SourcePositions {
    ids: HashMap<String, FileId>,
    functions: HashMap<Position, u32>,
}

fn position(declaration: P<Node>, files: &SourcePositions) -> Option<(FileId, u32)> {
    let source = tsrs_ast::get_source_file_of_node(declaration)?;
    let file = *files.ids.get(source.file_name())?;
    // Class and object methods have a name in TypeScript's span. Oxc starts the
    // function at its parameters. Both spans end at the same closing brace.
    if (tsrs_ast::is_method_declaration(declaration) || tsrs_ast::is_get_accessor_declaration(declaration))
        && declaration.body().is_some()
        && let Some(&start) = files.functions.get(&(file, declaration.end().source_offset()?))
    {
        return Some((file, start));
    }
    Some((file, tsrs_scanner::get_token_pos_of_node(declaration, source, false)))
}

/// The tag of a type without `null` and `undefined`; `Unknown` for a union of several tags, an
/// interface, or an object type the platform does not name.
fn tag(checker: &mut Checker, t: P<Type>) -> TyTag {
    let flags = t.flags();
    if flags.intersects(TypeFlags::Union) {
        let mut tags = t.types().iter().map(|p| tag(checker, *p));
        let first = tags.next().unwrap_or_default();
        return if tags.all(|t| t == first) { first } else { TyTag::Unknown };
    }
    let primitive = [
        (TypeFlags::StringLike, TyTag::String),
        (TypeFlags::NumberLike, TyTag::Number),
        (TypeFlags::BigIntLike, TyTag::BigInt),
        (TypeFlags::BooleanLike, TyTag::Bool),
        (TypeFlags::ESSymbolLike, TyTag::Symbol),
        (TypeFlags::VoidLike, TyTag::Undefined),
        (TypeFlags::Null, TyTag::Null),
    ];
    if let Some((_, tag)) = primitive.iter().find(|(f, _)| flags.intersects(*f)) {
        return *tag;
    }
    if checker.is_array_type(t) || t.is_tuple_type() {
        return TyTag::Array;
    }
    if !flags.intersects(TypeFlags::Object) {
        return TyTag::Unknown;
    }
    let symbol = t.symbol().map_or("", |symbol| symbol.name());
    let object = t.object_flags() | t.target().map_or(ObjectFlags::empty(), |target| target.object_flags());
    match () {
        () if matches!(symbol, "Map" | "ReadonlyMap" | "WeakMap") => TyTag::Map,
        () if matches!(symbol, "Set" | "ReadonlySet" | "WeakSet") => TyTag::Set,
        () if symbol == "WeakRef" => TyTag::WeakRef,
        () if symbol == "RegExp" => TyTag::Regex,
        () if symbol == "Date" => TyTag::Date,
        () if symbol.ends_with("Error") => TyTag::Error,
        () if checker.get_promised_type_of_promise(t).is_some() => TyTag::Promise,
        () if [SignatureKind::Call, SignatureKind::Construct]
            .into_iter()
            .any(|kind| !checker.get_signatures_of_type(t, kind).is_empty()) =>
        {
            TyTag::Function
        }
        () if object.intersects(ObjectFlags::Class) => TyTag::OtherObject,
        () if object.intersects(ObjectFlags::Anonymous | ObjectFlags::Mapped | ObjectFlags::ObjectLiteral) => TyTag::PlainObject,
        () => TyTag::Unknown,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn constraints_keep_their_declaration_and_reason() {
        let source = "export function read(x:string|null,row:[1,2?],opaque:any){if(!x)return;return [x,row,opaque]}";
        let program = crate::flow::interp::tests::program(source);
        let span = |word: &str| {
            let at = source.rfind(word).unwrap() as u32;
            (at, at + word.len() as u32)
        };
        let answers = evidence(&program, &Queries::from([(0, ["x", "row", "opaque"].map(span).to_vec())])).unwrap();
        let answer = |word: &str| &answers[&0][&span(word)];
        assert_eq!(answer("x").declared, Some((TyTag::String, Nullability::NullOnly)));
        assert_eq!(answer("x").nullability, Nullability::NonNull);
        assert!(answer("x").config.strict_null_checks);
        assert_eq!(answer("row").tuple_bounds, Some(TupleBounds { required: 1, maximum: Some(2) }));
        assert!(answer("row").index_element_nullable);
        assert_eq!(answer("opaque").completeness, Completeness::Any);
        assert!(answer("opaque").reason.is_some());
    }

    #[test]
    fn both_checkers_read_only_the_snapshot_and_its_installed_packages() {
        use crate::config::{Filters, Policy};
        use crate::snapshot::Snapshot;
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::create_dir_all(root.join("src")).unwrap();
        std::fs::create_dir_all(root.join("node_modules/library")).unwrap();
        let loose = r#"{"compilerOptions":{"strict":false}}"#;
        let strict = r#"{"compilerOptions":{"strict":true}}"#;
        let declaration = "export declare function read(): Promise<string>;";
        std::fs::write(root.join("src/new.d.ts"), declaration).unwrap();
        std::fs::write(root.join("node_modules/library/index.d.ts"), declaration).unwrap();
        std::fs::write(root.join("src/tsconfig.json"), loose).unwrap();
        let source = "import {read} from './new'; export function f(x:string|null){read();return x.trim()}";
        let analyze = |files: &[(&str, &str)], historical: bool| {
            let mut snapshot = Snapshot::from_texts(files);
            snapshot.root = Some(root.to_path_buf());
            snapshot.rev = historical.then(|| "before".into());
            let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
            let (program, findings) = crate::program::build(&snapshot, &policy).unwrap();
            let facts = program.files.iter().find(|f| f.path.as_str() == "src/app.ts").unwrap();
            let contents = snapshot.text(&facts.path).unwrap();
            let at = contents.find("read()").unwrap() as u32;
            let evidence = &facts.oracle_types[&(at, at + 6)];
            let floated = findings.iter().any(|f| f.rule.name() == "floating-promise");
            (evidence.tag, evidence.config.strict_null_checks, floated)
        };
        for historical in [true, false] {
            for inputs in [vec![("src/app.ts", source)], vec![("src/app.ts", source), ("src/tsconfig.json", strict)]] {
                assert_eq!(analyze(&inputs, historical), (TyTag::Unknown, true, false));
            }
        }
        let present = [("src/app.ts", source), ("src/new.d.ts", declaration), ("src/tsconfig.json", strict)];
        assert_eq!(analyze(&present, true), (TyTag::Promise, true, true));
        let installed = source.replace("./new", "library");
        assert_eq!(analyze(&[("src/app.ts", &installed)], false), (TyTag::Promise, true, true));
        assert_eq!(analyze(&[("src/app.ts", &installed)], true), (TyTag::Unknown, true, false));
    }

    #[test]
    fn dispatch_preserves_alternatives_without_choosing_an_arbitrary_body() {
        let source = "function one(x:string){return 1} function two(y:string){return 2} export function run(f: typeof one | typeof two){return f('a')}";
        let program = crate::flow::interp::tests::program(source);
        let at = source.find("f('a')").unwrap() as u32;
        let answer = &program.files[0].oracle_types[&(at, at + 6)];
        assert_eq!(answer.callee_candidates.len(), 2, "{answer:?}");
        assert_eq!(answer.callee, None);
    }
}

#[cfg(test)]
mod shared_project_tests {
    use super::*;
    use crate::config::{Filters, Policy};
    use crate::model::RepoPath;
    use crate::snapshot::Snapshot;

    #[test]
    fn lint_and_oracle_sharing_matches_independent_checkers() {
        let snapshot = Snapshot::from_texts(&[
            ("tsconfig.json", r#"{"compilerOptions":{"strict":true,"target":"esnext","moduleResolution":"bundler","module":"esnext"}}"#),
            ("lib.ts", "export async function fetchId(){return 1}\n"),
            ("index.ts", "import { fetchId } from './lib'\nfetchId()\nexport async function read(){ fetchId(); return await fetchId() }\n"),
            ("types.d.ts", "export declare const name: string\n"),
        ]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let (program, raw) = crate::program::build(&snapshot, &policy).unwrap();
        let file = program.file(&RepoPath::new("index.ts")).unwrap();
        let calls = &program.files[file].oracle_types;
        let source = snapshot.text(&RepoPath::new("index.ts")).unwrap();
        let call = source.find("fetchId()").unwrap() as u32;
        assert!(calls.contains_key(&(call, call + 9)), "module-level calls need the same evidence as function calls");
        for (f, facts) in types(&program, &crate::flow::report::oracle_queries(&program)).unwrap() {
            assert_eq!(program.files[f].oracle_types, facts);
        }
        let mut separate = typecheck::Checks::schedule(&program, &policy);
        separate.separate(&program).unwrap();
        let messages = |items: &[crate::finding::Finding]| {
            items
                .iter()
                .filter(|f| matches!(f.rule.rule().run, crate::rules::Run::TypeAware(_)))
                .map(|f| (f.key(), f.span, f.message.clone()))
                .collect::<Vec<_>>()
        };
        let expected = messages(&separate.finish(&program).unwrap());
        assert!(!expected.is_empty());
        assert_eq!(messages(&raw), expected);
    }
}
