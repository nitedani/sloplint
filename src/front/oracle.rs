//! The TypeScript 7.1 checker as an oracle for the flow engines: for each queried span of an expression
//! or a binding, the type the checker infers, reduced to an `OracleType`. It builds its own tsrs
//! program from the snapshot's texts (the type-aware lane's program lives inside `tsrs_lint`'s engine,
//! which answers rule names only), with `noUncheckedIndexedAccess` off so an index read keeps its
//! declared type and `index_element_nullable` says what the flag would have added.

use super::typecheck;
use crate::markdown;
use crate::model::{FileId, OracleType, Program, TyTag};
use std::collections::BTreeMap;
use std::sync::Arc;
use tsrs_ast::{Node, SourceFile};
use tsrs_checker::{Checker, Type, TypeFlags};
use tsrs_compiler::{Context, ProgramOptions};
use tsrs_core::{CompilerOptions, JsxEmit, ModuleKind, ModuleResolutionKind, P, ScriptTarget, Tristate, tspath};
use tsrs_vfs::{FS, bundled, cachedvfs, osvfs, wrapvfs};

/// Per file, the spans `[start, end)` to ask about.
pub type Queries = BTreeMap<FileId, Vec<(u32, u32)>>;

/// Per file, by span start, the type of each queried span the checker has a node for.
pub fn types(program: &Program, queries: &Queries) -> Result<BTreeMap<FileId, BTreeMap<u32, OracleType>>, String> {
    if queries.values().all(Vec::is_empty) {
        return Ok(BTreeMap::new());
    }
    let root = typecheck::root(program);
    let mut overrides = BTreeMap::new();
    for (path, text) in program.snapshot.texts().filter(|(path, _)| !markdown::is_doc(path)) {
        overrides.insert(format!("{root}/{path}"), text.to_string());
    }
    let files: Vec<(FileId, String)> = queries.keys().map(|&file| (file, format!("{root}/{}", program.files[file].path))).collect();
    typecheck::on_checker_thread(|| {
        let region = tsrs_core::arena::Region::new_scratch(1 << 20);
        let _entered = region.enter();
        let tsrs = create(&root, overrides, files.iter().map(|(_, path)| path.clone()).collect());
        let ctx = Context::default();
        let mut out = BTreeMap::new();
        for (file, path) in &files {
            let Some(source) = tsrs.get_source_file(path) else { continue };
            let mut checker = tsrs.get_type_checker_for_file_exclusive(&ctx, source);
            let mut found = BTreeMap::new();
            for &(start, end) in &queries[file] {
                if let Some(node) = node_at(source, start, end) {
                    let t = checker.get_type_at_location(node);
                    found.insert(start, classify(&mut checker, t));
                }
            }
            drop(checker);
            out.insert(*file, found);
        }
        // SAFETY: the program was created above, is shared with nothing, and every checker handle is dropped.
        unsafe { tsrs_compiler::free_unshared_program(tsrs) };
        out
    })
}

/// A program over `roots`, reading `overrides` before the disk, with strict options and the bundled
/// `lib.*.d.ts` files.
fn create(root: &str, overrides: BTreeMap<String, String>, roots: Vec<String>) -> &'static tsrs_compiler::Program {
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

fn classify(checker: &mut Checker, t: P<Type>) -> OracleType {
    let flags = t.flags();
    let parts: &[P<Type>] = if flags.intersects(TypeFlags::Union) { t.types() } else { std::slice::from_ref(&t) };
    let nullable = parts.iter().any(|p| p.flags().intersects(TypeFlags::Nullable | TypeFlags::Void));
    let solid = checker.get_non_nullable_type(t);
    let any = flags.intersects(TypeFlags::Any);
    let name = checker.type_to_string_exported(solid);
    let indexed = checker.is_array_type(solid) || (!solid.is_tuple_type() && !checker.get_index_infos_of_type(solid).is_empty());
    OracleType {
        tag: tag(checker, solid, &name),
        nullable,
        is_any: any,
        is_unknown: flags.intersects(TypeFlags::Unknown),
        index_element_nullable: !any && indexed,
        // B2's guard: the types callers hand over to be changed.
        is_contract_mutable: ["Builder", "Context", "State", "Mutable", "Request", "Response"].iter().any(|w| name.contains(w)),
    }
}

/// The tag of a type without `null` and `undefined`; `Unknown` for a union of several tags or an
/// object type the platform does not name.
fn tag(checker: &mut Checker, t: P<Type>, name: &str) -> TyTag {
    let flags = t.flags();
    if flags.intersects(TypeFlags::Union) {
        let mut tags = t.types().iter().map(|p| {
            let name = checker.type_to_string_exported(*p);
            tag(checker, *p, &name)
        });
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
    if !flags.intersects(TypeFlags::Object | TypeFlags::NonPrimitive) {
        return TyTag::Unknown;
    }
    let generic = |prefix: &str| name.strip_prefix(prefix).is_some_and(|rest| rest.is_empty() || rest.starts_with('<'));
    match () {
        () if generic("Map") || generic("ReadonlyMap") || generic("WeakMap") => TyTag::Map,
        () if generic("Set") || generic("ReadonlySet") || generic("WeakSet") => TyTag::Set,
        () if generic("Promise") || generic("PromiseLike") => TyTag::Promise,
        () if generic("WeakRef") => TyTag::WeakRef,
        () if name == "RegExp" => TyTag::Regex,
        () if name == "Date" => TyTag::Date,
        () if name.ends_with("Error") => TyTag::Error,
        () if name.starts_with('(') || name.starts_with("new (") => TyTag::Function,
        () if name.starts_with('{') || generic("Record") => TyTag::PlainObject,
        () => TyTag::Unknown,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{Filters, Policy};
    use crate::snapshot::Snapshot;

    const TEXT: &str = "export function f(xs: number[], m: Map<string, number>, j: any, o: { a?: string }, r: Record<string, Date>) {\n\
        \x20 const first = xs[0]\n  const e = new Error('x')\n  return [first, m.get('k'), j, o.a, r, e, xs]\n}\n";

    /// The type of the first `needle` after `after`.
    fn ask(program: &Program, needle: &str, after: &str) -> OracleType {
        let start = (TEXT.find(after).unwrap() + TEXT[TEXT.find(after).unwrap()..].find(needle).unwrap()) as u32;
        let queries = Queries::from([(0, vec![(start, start + needle.len() as u32)])]);
        let mut found = types(program, &queries).unwrap();
        found.remove(&0).unwrap().remove(&start).unwrap_or_else(|| panic!("no type for {needle}"))
    }

    #[test]
    fn the_checker_answers_for_spans() {
        let snapshot = Snapshot::from_texts(&[("src/a.ts", TEXT)]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let program = crate::program::analyze(&snapshot, &policy).unwrap().program;
        let xs = ask(&program, "xs", "return");
        assert_eq!((xs.tag, xs.nullable, xs.index_element_nullable), (TyTag::Array, false, true));
        // `noUncheckedIndexedAccess` is off: the element keeps its declared type.
        let first = ask(&program, "xs[0]", "const first");
        assert_eq!((first.tag, first.nullable, first.index_element_nullable), (TyTag::Number, false, false));
        let got = ask(&program, "m.get('k')", "return");
        assert_eq!((got.tag, got.nullable), (TyTag::Number, true));
        assert!(ask(&program, "j", "first, m.get('k'), ").is_any);
        let a = ask(&program, "o.a", "return");
        assert_eq!((a.tag, a.nullable), (TyTag::String, true));
        let r = ask(&program, "r", "o.a, ");
        assert_eq!((r.tag, r.index_element_nullable), (TyTag::PlainObject, true));
        assert_eq!(ask(&program, "e", "r, ").tag, TyTag::Error);
        assert_eq!(ask(&program, "m", "first, ").tag, TyTag::Map);
    }
}
