//! An incremental project owns ordinary values, never a pointer into compiler arenas.
//! Project selection and compiler reads have different lifetimes. A changed lookup
//! during selection invalidates the batch. Otherwise each project stands alone.
use super::*;
use tsrs_lint::protocol::Diagnostic;

#[derive(Default)]
pub(crate) struct Projects {
    pub(super) oracle: Batch,
    pub(super) lint: Batch,
}

#[derive(Default)]
pub(in crate::front) struct Batch {
    config: reads::Inputs,
    projects: BTreeMap<Option<String>, Arc<Saved>>,
}

struct Saved {
    key: Key,
    inputs: reads::Inputs,
    answers: Answers,
}

#[derive(PartialEq, Eq)]
struct Key {
    group: Vec<FileId>,
    queries: Queries,
    rules: Option<BTreeMap<FileId, Vec<String>>>,
    aliases: Vec<(String, Option<Vec<String>>)>,
}

#[derive(Default)]
pub(in crate::front) struct Answers {
    pub(super) types: SharedTypes,
    pub(super) selectors: InitialFields,
    pub(super) methods: Implementations,
    pub(in crate::front) frames: Vec<Diagnostic>,
}

pub(in crate::front) struct Request<'a> {
    pub program: &'a Program,
    pub files: Vec<FileId>,
    pub lint_only: bool,
    pub checks: Option<&'a typecheck::Checks>,
    pub queries: &'a Queries,
}

#[cfg(feature = "profiling")]
impl Projects {
    pub(crate) fn counts(&self) -> (usize, usize) {
        let groups = self.oracle.projects.values().chain(self.lint.projects.values());
        (groups.clone().count(), groups.filter(|group| Arc::strong_count(group) > 1).count())
    }
}

impl Batch {
    pub(in crate::front) fn frames(&self) -> impl Iterator<Item = &Diagnostic> {
        self.projects.values().flat_map(|group| &group.answers.frames)
    }

    /// Merge registrations anew even when the declaration and its use came
    /// from unchanged projects. A third project can contribute an implementation.
    pub(super) fn link(&self) -> SharedTypes {
        let mut out = SharedTypes::new();
        let mut selectors = InitialFields::new();
        let mut methods = Implementations::new();
        for project in self.projects.values() {
            let answers = &project.answers;
            out.extend(answers.types.iter().map(|(&id, facts)| (id, Arc::clone(facts))));
            for (&id, &value) in &answers.selectors {
                let current = selectors.entry(id).or_insert(value);
                if (value.0, value.1.start) < (current.0, current.1.start) {
                    *current = value;
                }
            }
            for (&id, bodies) in &answers.methods {
                methods.entry(id).or_default().extend(bodies);
            }
        }
        if selectors.is_empty() && methods.is_empty() {
            return out;
        }
        for facts in out.values_mut() {
            if !facts.values().any(|ty| ty.callee.is_some_and(|id| selectors.contains_key(&id) || methods.contains_key(&id))) {
                continue;
            }
            for ty in Arc::make_mut(facts).values_mut() {
                ty.initial_state = ty.callee.and_then(|id| selectors.get(&id).copied());
                if let Some(bodies) = ty.callee.and_then(|id| methods.get(&id)) {
                    ty.callee = None;
                    ty.callee_candidates.extend(bodies);
                }
            }
        }
        out
    }
}

/// A file has exactly the same project, imports and dependency boundary for lint and flow.
pub(in crate::front) fn with_projects(
    request: Request<'_>,
    previous: Option<&Batch>,
    mut visit: impl FnMut(&'static tsrs_compiler::Program, &[(FileId, P<SourceFile>)], &Arc<Config>) -> Result<Answers, String> + Send,
) -> Result<Batch, String> {
    let Request { program, files: project_files, lint_only: lint, checks, queries } = request;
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
        let installed = program.snapshot.root.as_ref().filter(|_| program.snapshot.rev.is_none()).map(|_| root.clone());
        let recorder = Arc::new(reads::Recorder::new(SnapshotFs { files: overrides, installed }));
        let fs: Arc<dyn FS> = Arc::new(bundled::wrap_fs(Arc::clone(&recorder)));
        let host = ConfigHost::new(Arc::clone(&fs), root.clone());
        let mut configs = Default::default();
        let mut groups = BTreeMap::<_, Vec<FileId>>::new();
        for file in project_files {
            groups.entry(find_tsconfig(&absolute(file), &host, &mut configs)).or_default().push(file);
        }

        let mut batch = Batch { config: recorder.take(), ..Batch::default() };
        let previous = previous.filter(|old| recorder.matches(&old.config));
        for (path, group) in groups {
            let aliases = aliases(program, &root, &group).into_iter().collect::<Vec<_>>();
            let key = Key {
                queries: group.iter().filter_map(|f| Some((*f, queries.get(f)?.clone()))).collect(),
                rules: checks.map(|c| c.rules(&group)),
                aliases,
                group,
            };
            if let Some(saved) = previous.and_then(|old| old.projects.get(&path))
                && saved.key == key
                && recorder.matches(&saved.inputs)
            {
                batch.projects.insert(path, Arc::clone(saved));
                continue;
            }
            let group = &key.group;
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
            for (name, targets) in &key.aliases {
                paths.entry(name.clone()).or_insert_with(|| targets.clone());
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
            let answers = visit(owner.program, &sources, &settings)?;
            drop(owner);
            batch.projects.insert(path, Arc::new(Saved { key, answers, inputs: recorder.take() }));
        }
        Ok(batch)
    })?
}
