//! TypeScript evidence for a snapshot. Only owned answers leave the checker pool.

use super::typecheck;
use crate::model::{FileFacts, FileId, Literal, Nullability, Op, OracleType, Program, Resolution, TyTag};
use std::collections::{BTreeMap, HashMap};
use std::sync::{Arc, Mutex};
use tsrs_ast::{Node, SourceFile};
use tsrs_checker::{CheckMode, Checker, ElementFlags, LiteralValue, ObjectFlags, SignatureKind, Type, TypeFlags};
use tsrs_compiler::{Context, ProgramOptions};
use tsrs_core::collections::OrderedMap;
use tsrs_core::{CompilerOptions, JsxEmit, ModuleKind, ModuleResolutionKind, P, ScriptTarget, Tristate, tspath};
use tsrs_lint::engine::{ConfigHost, find_tsconfig};
use tsrs_vfs::{FS, bundled, cachedvfs, osvfs, wrapvfs};

/// Per file, the spans `[start, end)` to ask about.
pub type Queries = BTreeMap<FileId, Vec<(u32, u32)>>;

/// Per file, by span, the type of each queried span the checker has a node for.
pub type Types = BTreeMap<FileId, BTreeMap<(u32, u32), OracleType>>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Config {
    pub path: Option<String>,
    pub strict_null_checks: bool,
    pub no_unchecked_indexed_access: bool,
    pub exact_optional_property_types: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TupleBounds {
    pub required: u32,
    pub maximum: Option<u32>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Completeness {
    Known,
    Any,
    Unknown,
    Unreachable,
    Assertion,
    MissingNode,
}

/// The declaration and the flow type need not agree at a guarded read.
#[derive(Clone, Debug, PartialEq)]
pub struct TypeEvidence {
    pub declared: Option<(TyTag, Nullability)>,
    pub narrowed: TyTag,
    pub nullability: Nullability,
    pub index_may_miss: bool,
    pub tuple_bounds: Option<TupleBounds>,
    pub literals: Vec<Literal>,
    pub callee_candidates: Vec<(FileId, u32)>,
    pub config: Arc<Config>,
    pub completeness: Completeness,
    pub reason: Option<&'static str>,
    pub is_contract_mutable: bool,
}

pub type Evidence = BTreeMap<FileId, BTreeMap<(u32, u32), TypeEvidence>>;

impl TypeEvidence {
    /// The small facts kept for every lowered operation. A tuple guarantees only its required prefix.
    fn compact(self) -> OracleType {
        OracleType {
            tag: self.narrowed,
            nullability: self.nullability,
            is_any: self.completeness == Completeness::Any,
            is_unknown: matches!(self.completeness, Completeness::Unknown | Completeness::MissingNode),
            is_never: self.completeness == Completeness::Unreachable,
            tuple: self.tuple_bounds.map(|b| b.required),
            literals: self.literals,
            index_element_nullable: self.index_may_miss,
            is_contract_mutable: self.is_contract_mutable,
            callee: self.callee_candidates.last().copied(),
        }
    }
}

/// The implementation reached by a declaration, when its body belongs to this snapshot.
pub fn implementation(program: &Program, declaration: (FileId, u32)) -> Option<usize> {
    let (file, start) = declaration;
    let functions = &program.files[file].functions;
    let index = functions.partition_point(|f| f.span.start < start);
    let function = functions.get(index)?;
    if function.span.start != start {
        let path = &program.files[file].path;
        let prefix = program.snapshot.text(path)?.get(start as usize..function.span.start as usize)?;
        if !prefix
            .split_whitespace()
            .all(|word| matches!(word, "export" | "default" | "get" | "static" | "public" | "private" | "protected" | "async"))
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
pub fn enrich(program: &mut Program) -> Result<(), String> {
    let mut queries = crate::flow::report::oracle_queries(program);
    for (file, facts) in program.files.iter().enumerate() {
        let spans: Vec<(u32, u32)> = lowered_spans(facts).collect();
        if !spans.is_empty() {
            queries.entry(file).or_default().extend(spans);
        }
    }
    for (file, types) in types(program, &queries)? {
        program.files[file].oracle_types = types;
    }
    Ok(())
}

fn lowered_spans(facts: &FileFacts) -> impl Iterator<Item = (u32, u32)> + '_ {
    facts.flows.iter().flatten().filter(|body| !body.opaque).flat_map(|body| {
        let params = body.locals[..usize::from(body.params)].iter().map(|local| local.span);
        let reads = body.ops.iter().zip(&body.spans).filter(|(op, _)| matches!(op, Op::Call { .. } | Op::Load { .. } | Op::Await { .. }));
        params.chain(reads.map(|(_, span)| *span)).filter(|span| span.end > span.start).map(|span| (span.start, span.end))
    })
}

pub fn types(program: &Program, queries: &Queries) -> Result<Types, String> {
    Ok(evidence(program, queries)?
        .into_iter()
        .map(|(file, answers)| (file, answers.into_iter().map(|(span, answer)| (span, answer.compact())).collect()))
        .collect())
}

/// Group by the same solution, include globs and project references as the lint engine.
pub fn evidence(program: &Program, queries: &Queries) -> Result<Evidence, String> {
    let root = typecheck::root(program);
    let mut asked = queries.clone();
    asked.retain(|&file, spans| !spans.is_empty() && SCRIPTS.iter().any(|ext| program.files[file].path.as_str().ends_with(ext)));
    if asked.is_empty() {
        return Ok(BTreeMap::new());
    }
    for spans in asked.values_mut() {
        spans.sort_unstable();
        spans.dedup();
    }
    let absolute = |file: FileId| format!("{root}/{}", program.files[file].path);
    let mut overrides = typecheck::sources(program, &root);
    // Inferred index reads keep the element type. A possible miss travels separately.
    if !program.snapshot.paths().iter().any(|p| p.as_str() == "tsconfig.json") {
        overrides.remove(&format!("{root}/tsconfig.json"));
    }
    let files: HashMap<String, FileId> = (0..program.files.len()).map(|file| (absolute(file), file)).collect();
    typecheck::on_checker_thread(|| {
        let region = tsrs_core::arena::Region::new_scratch(1 << 20);
        let _entered = region.enter();
        let fs = filesystem(overrides);
        let host = ConfigHost::new(Arc::clone(&fs), root.clone());
        let mut configs = Default::default();
        let mut groups = BTreeMap::<_, Vec<FileId>>::new();
        for &file in asked.keys() {
            groups.entry(find_tsconfig(&absolute(file), &host, &mut configs)).or_default().push(file);
        }
        let mut out = Evidence::new();
        for (path, group) in groups {
            let group_region = tsrs_core::arena::Region::new_scratch(1 << 20);
            let _group = group_region.enter();
            let config = path.as_ref().and_then(|path| {
                let key = tspath::to_path(path, &root, fs.use_case_sensitive_file_names());
                configs.remove(&key).flatten()
            });
            let mut config = config.unwrap_or_else(|| inferred(&root, &*fs, group.iter().copied().map(absolute).collect()));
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
            let sources: Vec<_> = group.iter().filter_map(|&f| tsrs.get_source_file(&absolute(f)).map(|source| (f, source))).collect();
            let list: Vec<_> = sources.iter().map(|&(_, source)| source).collect();
            let found: Vec<Mutex<BTreeMap<_, _>>> = sources.iter().map(|_| Mutex::default()).collect();
            let pooled = tsrs.for_each_checker_group(&Context::default(), &list, |checker, index, source| {
                let spans = &asked[&sources[index].0];
                let descriptors = descriptors(checker, source, &files);
                let mut answers = BTreeMap::new();
                for &(start, end) in spans {
                    let answer = match node_at(source, start, end) {
                        Some(node) => {
                            // Use-site types include correlated guards (e.g. discriminants and assertion functions).
                            let call = tsrs_ast::is_call_or_new_expression(node);
                            let access = if call { node.expression() } else { Some(node) };
                            if let Some(access) = access {
                                let member =
                                    tsrs_ast::is_property_access_expression(access) || tsrs_ast::is_element_access_expression(access);
                                let receiver = if member { access.expression() } else { Some(access) };
                                if let Some(receiver) = receiver.filter(|n| tsrs_ast::is_identifier(*n))
                                    && let Some(end) = receiver.end().source_offset()
                                {
                                    let start = tsrs_scanner::get_token_pos_of_node(receiver, source, false);
                                    answers.entry((start, end)).or_insert_with(|| fact(checker, receiver, &files, &settings));
                                }
                                if call
                                    && tsrs_ast::is_element_access_expression(access)
                                    && let Some(end) = access.end().source_offset()
                                {
                                    answers.entry((start, end)).or_insert_with(|| fact(checker, access, &files, &settings));
                                }
                            }
                            let mut answer = fact(checker, node, &files, &settings);
                            if let Some(getter) = descriptors.getter(checker, node) {
                                answer.callee_candidates.insert(0, getter);
                            }
                            answer
                        }
                        None => missing(&settings),
                    };
                    answers.insert((start, end), answer);
                }
                *found[index].lock().unwrap_or_else(|e| e.into_inner()) = answers;
            });
            assert!(pooled, "a program tsrs_compiler creates has a checker pool");
            for ((file, _), found) in sources.into_iter().zip(found) {
                out.insert(file, found.into_inner().unwrap_or_else(|e| e.into_inner()));
            }
            for file in group {
                out.entry(file).or_insert_with(|| asked[&file].iter().map(|&span| (span, missing(&settings))).collect());
            }
            // SAFETY: this program is unshared, and every checker handle has been dropped.
            unsafe { tsrs_compiler::free_unshared_program(tsrs) };
            drop(loaders);
        }
        out
    })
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

fn filesystem(overrides: BTreeMap<String, String>) -> Arc<dyn FS> {
    let overrides = Arc::new(overrides);
    let (exists, read, dirs, entries, stat, real) =
        (Arc::clone(&overrides), Arc::clone(&overrides), Arc::clone(&overrides), Arc::clone(&overrides), Arc::clone(&overrides), overrides);
    let under = |overrides: &BTreeMap<String, String>, path: &str| {
        let prefix = format!("{}/", tspath::normalize_path(path).trim_end_matches('/'));
        overrides.range(prefix.clone()..).next().is_some_and(|(file, _)| file.starts_with(&prefix))
    };
    let fs = wrapvfs::wrap(
        osvfs::fs(),
        wrapvfs::Replacements {
            file_exists: Some(Box::new(move |path| exists.contains_key(path) || osvfs::fs().file_exists(path))),
            read_file: Some(Box::new(move |path| read.get(path).cloned().or_else(|| osvfs::fs().read_file(path)))),
            directory_exists: Some(Box::new(move |path| under(&dirs, path) || osvfs::fs().directory_exists(path))),
            get_accessible_entries: Some(Box::new(move |path| {
                let mut found = osvfs::fs().get_accessible_entries(path);
                let prefix = format!("{}/", tspath::normalize_path(path).trim_end_matches('/'));
                for file in entries.range(prefix.clone()..).map(|(file, _)| file).take_while(|file| file.starts_with(&prefix)) {
                    match file[prefix.len()..].split_once('/') {
                        Some((directory, _)) => found.directories.push(directory.into()),
                        None => found.files.push(file[prefix.len()..].into()),
                    }
                }
                found.files.sort_unstable();
                found.files.dedup();
                found.directories.sort_unstable();
                found.directories.dedup();
                found
            })),
            stat: Some(Box::new(move |path| match stat.get(path) {
                Some(text) => Some(tsrs_vfs::FileInfo {
                    name: path.into(),
                    size: i64::try_from(text.len()).unwrap_or(i64::MAX),
                    mode: tsrs_vfs::FileMode::None,
                    mod_time: None,
                }),
                None => osvfs::fs().stat(path),
            })),
            realpath: Some(Box::new(move |path| if real.contains_key(path) { path.into() } else { osvfs::fs().realpath(path) })),
            ..Default::default()
        },
    );
    Arc::new(bundled::wrap_fs(cachedvfs::from(Arc::new(fs))))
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

/// A descriptor's function runs with the receiver as `this`, even when the function is anonymous.
#[derive(Default)]
struct Descriptors {
    receivers: HashMap<u32, u32>,
    getters: HashMap<(u32, String), (FileId, u32)>,
}

fn binding(checker: &mut Checker, node: P<Node>) -> Option<u32> {
    checker.get_symbol_at_location_exported(node)?.value_declaration()?.end().source_offset()
}

fn descriptors(checker: &mut Checker, file: P<SourceFile>, files: &HashMap<String, FileId>) -> Descriptors {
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
        declared: None,
        narrowed: TyTag::Unknown,
        nullability: Nullability::NonNull,
        index_may_miss: false,
        tuple_bounds: None,
        literals: vec![],
        callee_candidates: vec![],
        config: Arc::clone(config),
        completeness: Completeness::MissingNode,
        reason: Some("no matching expression in the checker program"),
        is_contract_mutable: false,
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

fn fact(checker: &mut Checker, node: P<Node>, files: &HashMap<String, FileId>, config: &Arc<Config>) -> TypeEvidence {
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
    let mut add = |declaration| {
        if let Some(at) = position(declaration, files)
            && !callee_candidates.contains(&at)
        {
            callee_candidates.push(at);
        }
    };
    if tsrs_ast::is_call_or_new_expression(node) {
        if let Some(declaration) = checker.get_resolved_signature(node, None, CheckMode::Normal).declaration() {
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
        narrowed,
        nullability,
        index_may_miss: completeness == Completeness::Known && indexed,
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

fn position(declaration: P<Node>, files: &HashMap<String, FileId>) -> Option<(FileId, u32)> {
    let source = tsrs_ast::get_source_file_of_node(declaration)?;
    let file = *files.get(source.file_name())?;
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
        assert!(answer("row").index_may_miss);
        assert_eq!(answer("opaque").completeness, Completeness::Any);
        assert!(answer("opaque").reason.is_some());
    }
}
