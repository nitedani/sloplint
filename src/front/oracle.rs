//! The TypeScript 7.1 checker as an oracle for the flow engines: for each queried span of an expression
//! or a binding, the type the checker infers, reduced to an `OracleType`. It builds its own tsrs
//! program from the snapshot's texts (the type-aware lane's program lives inside `tsrs_lint`'s engine,
//! which answers rule names only), with `noUncheckedIndexedAccess` off so an index read keeps its
//! declared type and `index_element_nullable` says what the flag would have added.

use super::typecheck;
use crate::markdown;
use crate::model::{FileFacts, FileId, Literal, Nullability, Op, OracleType, Program, Resolution, TyTag};
use std::collections::{BTreeMap, HashMap};
use std::sync::{Arc, Mutex};
use tsrs_ast::{Node, SourceFile};
use tsrs_checker::{CheckMode, Checker, LiteralValue, ObjectFlags, SignatureKind, Type, TypeFlags};
use tsrs_compiler::{Context, ProgramOptions};
use tsrs_core::collections::OrderedMap;
use tsrs_core::{CompilerOptions, JsxEmit, ModuleKind, ModuleResolutionKind, P, ScriptTarget, Tristate, tspath};
use tsrs_vfs::{FS, bundled, cachedvfs, osvfs, wrapvfs};

/// Per file, the spans `[start, end)` to ask about.
pub type Queries = BTreeMap<FileId, Vec<(u32, u32)>>;

/// Per file, by span, the type of each queried span the checker has a node for.
pub type Types = BTreeMap<FileId, BTreeMap<(u32, u32), OracleType>>;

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

/// Per file, by span, the type of each queried span the checker has a node for. Files are answered in
/// parallel, one task per checker; no answer depends on the order, so the result is the same on any
/// number of threads.
pub fn types(program: &Program, queries: &Queries) -> Result<Types, String> {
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
    let snapshot = &program.snapshot;
    let mut overrides = BTreeMap::new();
    for (path, text) in snapshot.texts().filter(|(path, _)| !markdown::is_doc(path)) {
        overrides.insert(format!("{root}/{path}"), text.to_string());
    }
    for (link, target) in snapshot.links() {
        if let Some(text) = snapshot.text(target) {
            overrides.insert(format!("{root}/{link}"), text.to_string());
        }
    }
    let paths = aliases(program, &root);
    let files: HashMap<String, FileId> = (0..program.files.len()).map(|file| (absolute(file), file)).collect();
    typecheck::on_checker_thread(|| {
        let region = tsrs_core::arena::Region::new_scratch(1 << 20);
        let _entered = region.enter();
        let tsrs = create(&root, overrides, paths, asked.keys().map(|&file| absolute(file)).collect());
        let sources: Vec<(FileId, P<SourceFile>)> =
            asked.keys().filter_map(|&file| tsrs.get_source_file(&absolute(file)).map(|source| (file, source))).collect();
        let list: Vec<P<SourceFile>> = sources.iter().map(|&(_, source)| source).collect();
        let found: Vec<Mutex<BTreeMap<(u32, u32), OracleType>>> = sources.iter().map(|_| Mutex::default()).collect();
        let pooled = tsrs.for_each_checker_group(&Context::default(), &list, |checker, index, source| {
            let spans = &asked[&sources[index].0];
            let answers =
                spans.iter().filter_map(|&(start, end)| Some(((start, end), fact(checker, node_at(source, start, end)?, &files))));
            *found[index].lock().unwrap_or_else(|poisoned| poisoned.into_inner()) = answers.collect();
        });
        assert!(pooled, "a program tsrs_compiler creates has a checker pool");
        let out = sources
            .iter()
            .zip(found)
            .map(|(&(file, _), found)| (file, found.into_inner().unwrap_or_else(|poisoned| poisoned.into_inner())))
            .collect();
        // SAFETY: the program was created above, is shared with nothing, and every checker handle is dropped.
        unsafe { tsrs_compiler::free_unshared_program(tsrs) };
        out
    })
}

/// Each bare specifier that every file importing it resolves to the same file of the snapshot, to that
/// file: workspace packages and aliases, which the checker would otherwise look for in `node_modules`.
fn aliases(program: &Program, root: &str) -> OrderedMap<String, Option<Vec<String>>> {
    let mut found: BTreeMap<&str, Option<&str>> = BTreeMap::new();
    for (facts, resolutions) in program.files.iter().zip(&program.resolutions) {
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

/// A program over `roots`, reading `overrides` before the disk and resolving `paths` before
/// `node_modules`, with strict options and the bundled `lib.*.d.ts` files.
fn create(
    root: &str,
    overrides: BTreeMap<String, String>,
    paths: OrderedMap<String, Option<Vec<String>>>,
    roots: Vec<String>,
) -> &'static tsrs_compiler::Program {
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
    let fs: Arc<dyn FS> = Arc::new(bundled::wrap_fs(cachedvfs::from(Arc::new(fs))));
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
        paths: Some(Arc::new(paths)),
        ..Default::default()
    };
    let config = tsrs_tsoptions::new_parsed_command_line(
        P::new(options),
        roots,
        Vec::new(),
        tspath::ComparePathsOptions { current_directory: root.into(), use_case_sensitive_file_names: fs.use_case_sensitive_file_names() },
    );
    let host = tsrs_compiler::new_compiler_host(root, fs, &bundled::default_lib_path(), None, None, None);
    let options = ProgramOptions::new(P::new(config), host);
    tsrs_compiler::new_program(&Context::default(), options).expect("a program without cancellation is always created")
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
        if node_end == end {
            found = Some(node);
        }
        node = node.parent()?;
    }
}

/// What the checker infers for `node`; `files` holds each program file's id by its absolute path.
fn fact(checker: &mut Checker, node: P<Node>, files: &HashMap<String, FileId>) -> OracleType {
    let t = checker.get_type_at_location(node);
    let flags = t.flags();
    let parts: &[P<Type>] = if flags.intersects(TypeFlags::Union) { t.types() } else { std::slice::from_ref(&t) };
    let null = parts.iter().any(|p| p.flags().intersects(TypeFlags::Null));
    let undefined = parts.iter().any(|p| p.flags().intersects(TypeFlags::Undefined | TypeFlags::Void));
    // Without `null` and `undefined`, `void` alone would be `never` and `unknown` would be `{}`.
    let only_nullish = parts.iter().all(|p| p.flags().intersects(TypeFlags::Null | TypeFlags::Undefined | TypeFlags::Void));
    let solid = if only_nullish || flags.intersects(TypeFlags::Any | TypeFlags::Unknown) { t } else { checker.get_non_nullable_type(t) };
    let any = flags.intersects(TypeFlags::Any);
    let name = checker.type_to_string_exported(solid);
    let tuple = solid.is_tuple_type().then(|| solid.target().map_or(0, |target| target.as_tuple_type().fixed_length() as u32));
    let indexed = checker.is_array_type(solid) || (tuple.is_none() && !checker.get_index_infos_of_type(solid).is_empty());
    OracleType {
        tag: tag(checker, solid),
        nullability: match (null, undefined) {
            (false, false) => Nullability::NonNull,
            (true, false) => Nullability::NullOnly,
            (false, true) => Nullability::MaybeUndefined,
            (true, true) => Nullability::Nullable,
        },
        is_any: any,
        is_unknown: flags.intersects(TypeFlags::Unknown),
        is_never: flags.intersects(TypeFlags::Never),
        tuple,
        literals: literals(checker, solid),
        index_element_nullable: !any && indexed,
        // B2's guard: the types callers hand over to be changed.
        is_contract_mutable: ["Builder", "Context", "State", "Mutable", "Request", "Response"].iter().any(|w| name.contains(w)),
        callee: callee(checker, node, files),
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

/// The declaration a call or `new` resolves to, when it is in one of `files`.
fn callee(checker: &mut Checker, node: P<Node>, files: &HashMap<String, FileId>) -> Option<(FileId, u32)> {
    if !tsrs_ast::is_call_or_new_expression(node) {
        return None;
    }
    let declaration = checker.get_resolved_signature(node, None, CheckMode::Normal).declaration()?;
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
