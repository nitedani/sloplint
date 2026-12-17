//! An incremental project owns ordinary values, never a pointer into compiler arenas.
//! Each project records its own tsconfig and source reads independently and keys cached
//! answers by `RepoPath`, remapping `FileId` ordinals when the file list changes.
use super::*;
use crate::model::RepoPath;
use std::collections::BTreeSet;
use tsrs_lint::protocol::Diagnostic;

#[derive(Default)]
pub struct Projects {
    pub(super) oracle: Batch,
    pub(super) lint: Batch,
}

impl Projects {
    /// TypeScript compiler semantic diagnostic counts (`code -> count`) recorded for `path`
    /// during the project's type-checking pass, at zero extra checker cost.
    pub(crate) fn type_errors_for(&self, path: &RepoPath) -> BTreeMap<u32, usize> {
        let mut counts = BTreeMap::new();
        for saved in self.oracle.projects.values().chain(self.lint.projects.values()) {
            if let Some(map) = saved.answers.type_errors.get(path) {
                for (&code, &n) in map {
                    counts.entry(code).and_modify(|cur: &mut usize| *cur = (*cur).max(n)).or_insert(n);
                }
            }
        }
        counts
    }

    /// Map each known file path to its `tsconfig.json` project key so batched verification waves
    /// compile one TypeScript project per wave instead of straddling multiple projects.
    pub(crate) fn project_keys(&self) -> BTreeMap<RepoPath, String> {
        let mut map = BTreeMap::new();
        for (key, saved) in self.oracle.projects.iter().chain(self.lint.projects.iter()) {
            let label = key.as_deref().unwrap_or("__inferred__");
            for path in &saved.key.group {
                map.entry(path.clone()).or_insert_with(|| label.to_owned());
            }
        }
        map
    }
}

#[derive(Default)]
pub(in crate::front) struct Batch {
    pub(super) projects: BTreeMap<Option<String>, Arc<Saved>>,
}

pub(in crate::front) struct Saved {
    pub(super) key: Key,
    pub(super) inputs: reads::Inputs,
    pub(super) origin_files: Arc<[RepoPath]>,
    pub(in crate::front) answers: Answers,
    pub(in crate::front) prepared: std::sync::OnceLock<typecheck::PreparedFrames>,
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Key {
    pub(super) group: Vec<RepoPath>,
    pub(super) lint_files: Vec<RepoPath>,
    pub(super) queries: BTreeMap<RepoPath, Vec<(u32, u32)>>,
    pub(super) rules: Option<BTreeMap<RepoPath, Vec<String>>>,
    pub(super) aliases: Vec<(String, Option<Vec<String>>)>,
}

#[derive(Default)]
pub(in crate::front) struct Answers {
    pub(super) types: SharedTypes,
    pub(super) selectors: InitialFields,
    pub(super) methods: Implementations,
    pub(in crate::front) frames: Vec<Diagnostic>,
    pub(in crate::front) type_errors: BTreeMap<RepoPath, BTreeMap<u32, usize>>,
}

pub(in crate::front) struct Request<'a> {
    pub program: &'a Program,
    pub files: Vec<FileId>,
    pub lint_only: bool,
    pub disk_cache: bool,
    pub checks: Option<&'a typecheck::Checks>,
    pub lint_files: Option<&'a BTreeSet<FileId>>,
    pub queries: &'a Queries,
    pub snapshot_files: Arc<BTreeMap<String, Arc<str>>>,
}

#[cfg(feature = "profiling")]
impl Projects {
    pub(crate) fn counts(&self) -> (usize, usize) {
        let groups = self.oracle.projects.values().chain(self.lint.projects.values());
        (groups.clone().count(), groups.filter(|group| Arc::strong_count(group) > 1).count())
    }
}

fn evidence_needs_remap(ty: &TypeEvidence, remap: &[Option<FileId>]) -> bool {
    let shifted = |file: FileId| remap.get(file).copied().flatten() != Some(file);
    ty.declaration.is_some_and(|(f, _)| shifted(f))
        || ty.callee.is_some_and(|(f, _)| shifted(f))
        || ty.callee_candidates.iter().any(|&(f, _)| shifted(f))
        || ty.initial_state.is_some_and(|(f, _)| shifted(f))
}

fn remap_evidence(ty: &TypeEvidence, remap: &[Option<FileId>]) -> TypeEvidence {
    let mut out = ty.clone();
    out.declaration = out.declaration.and_then(|(f, off)| Some((remap.get(f).copied().flatten()?, off)));
    out.callee = out.callee.and_then(|(f, off)| Some((remap.get(f).copied().flatten()?, off)));
    out.callee_candidates = out.callee_candidates.iter().filter_map(|&(f, off)| Some((remap.get(f).copied().flatten()?, off))).collect();
    out.initial_state = out.initial_state.and_then(|(f, span)| Some((remap.get(f).copied().flatten()?, span)));
    out
}

impl Batch {
    pub(in crate::front) fn saved(&self) -> impl Iterator<Item = &Arc<Saved>> {
        self.projects.values()
    }

    /// Merge registrations anew even when the declaration and its use came
    /// from unchanged projects. A third project can contribute an implementation.
    pub(super) fn link(&self, program: &Program) -> SharedTypes {
        let mut out = SharedTypes::new();
        let mut selectors = InitialFields::new();
        let mut methods = Implementations::new();
        let mut path_to_id: Option<HashMap<&RepoPath, FileId>> = None;
        for project in self.projects.values() {
            let answers = &project.answers;
            let same_layout = project.origin_files.len() == program.files.len()
                && project.origin_files.iter().zip(&program.files).all(|(a, b)| a == &b.path);
            if same_layout {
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
                continue;
            }
            let by_path = path_to_id.get_or_insert_with(|| program.files.iter().enumerate().map(|(id, facts)| (&facts.path, id)).collect());
            let remap: Vec<Option<FileId>> = project.origin_files.iter().map(|path| by_path.get(path).copied()).collect();
            for (&old_id, facts) in &answers.types {
                let Some(new_id) = remap.get(old_id).copied().flatten() else { continue };
                let remapped = if facts.values().any(|ty| evidence_needs_remap(ty, &remap)) {
                    Arc::new(facts.iter().map(|(&span, ty)| (span, remap_evidence(ty, &remap))).collect())
                } else {
                    Arc::clone(facts)
                };
                out.insert(new_id, remapped);
            }
            for (&(old_k, off), &(old_v, span)) in &answers.selectors {
                if let (Some(nk), Some(nv)) = (remap.get(old_k).copied().flatten(), remap.get(old_v).copied().flatten()) {
                    let value = (nv, span);
                    let current = selectors.entry((nk, off)).or_insert(value);
                    if (value.0, value.1.start) < (current.0, current.1.start) {
                        *current = value;
                    }
                }
            }
            for (&(old_k, off), bodies) in &answers.methods {
                if let Some(nk) = remap.get(old_k).copied().flatten() {
                    methods
                        .entry((nk, off))
                        .or_default()
                        .extend(bodies.iter().filter_map(|&(f, boff)| Some((remap.get(f).copied().flatten()?, boff))));
                }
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
    visit: impl Fn(&'static tsrs_compiler::Program, &[(FileId, P<SourceFile>)], &Arc<Config>) -> Result<Answers, String> + Send + Sync,
) -> Result<Batch, String> {
    with_projects_ignoring(request, previous, None, visit)
}

pub(in crate::front) fn with_projects_ignoring(
    request: Request<'_>,
    previous: Option<&Batch>,
    ignored_sources: Option<&BTreeSet<String>>,
    visit: impl Fn(&'static tsrs_compiler::Program, &[(FileId, P<SourceFile>)], &Arc<Config>) -> Result<Answers, String> + Send + Sync,
) -> Result<Batch, String> {
    use rayon::prelude::*;

    let Request { program, files: project_files, lint_only: lint, disk_cache, checks, lint_files, queries, snapshot_files } = request;
    let root = typecheck::root(program);
    let absolute = |file: FileId| format!("{root}/{}", program.files[file].path);
    let origin_files: Arc<[RepoPath]> = program.files.iter().map(|f| f.path.clone()).collect();
    // Inferred index reads keep the element type. A possible miss travels separately.
    let synthetic_tsconfig = lint.then(|| typecheck::default_tsconfig(program)).flatten().map(Arc::<str>::from);
    let installed = program.snapshot.root.as_ref().filter(|_| program.snapshot.rev.is_none()).map(|_| root.clone());
    let snapshot_fs = Arc::new(SnapshotFs::new(root.clone(), snapshot_files, synthetic_tsconfig, installed));
    let discovery_fs: Arc<dyn FS> = Arc::new(bundled::wrap_fs(Arc::clone(&snapshot_fs)));
    let discovery_host = ConfigHost::new(discovery_fs, root.clone());
    let mut configs = Default::default();
    let mut groups = BTreeMap::<Option<String>, Vec<FileId>>::new();
    for file in project_files {
        groups.entry(find_tsconfig(&absolute(file), &discovery_host, &mut configs)).or_default().push(file);
    }
    drop(configs);
    drop(discovery_host);

    // Validate cached projects (in-memory previous first, then persistent on-disk cache on
    // cold/diff runs when the repository lives on disk).
    let use_disk_cache = disk_cache && previous.is_none() && program.snapshot.root.is_some();
    let mut batch = Batch::default();
    let mut disk_candidates = Vec::new();
    let mut misses = Vec::new();
    for (path, group) in groups {
        let group_paths: Vec<RepoPath> = group.iter().map(|&f| program.files[f].path.clone()).collect();
        let group_lint: Vec<RepoPath> = lint_files
            .map(|set| group.iter().filter(|f| set.contains(f)).map(|&f| program.files[f].path.clone()).collect())
            .unwrap_or_default();
        let rules = checks.map(|c| {
            group
                .iter()
                .filter(|f| lint_files.is_none_or(|set| set.contains(f)))
                .filter_map(|&f| Some((program.files[f].path.clone(), c.rules_for_file(f)?)))
                .collect()
        });
        let aliases = aliases(program, &root, &group).into_iter().collect::<Vec<_>>();
        let key = Key {
            queries: group.iter().filter_map(|&f| Some((program.files[f].path.clone(), queries.get(&f)?.clone()))).collect(),
            lint_files: group_lint,
            rules,
            aliases,
            group: group_paths,
        };
        let inputs_match = |saved: &Saved| {
            if let Some(ignored) = ignored_sources {
                let group_abs: BTreeSet<String> = group.iter().map(|&f| absolute(f)).collect();
                let refs_ignored = !key.queries.is_empty()
                    && saved.answers.types.values().any(|map| {
                        map.values().any(|ty| {
                            let hit = |file: FileId| saved.origin_files.get(file).is_some_and(|p| ignored.contains(&format!("{root}/{p}")));
                            ty.declaration.is_some_and(|(f, _)| hit(f))
                                || ty.callee.is_some_and(|(f, _)| hit(f))
                                || ty.callee_candidates.iter().any(|&(f, _)| hit(f))
                                || ty.initial_state.is_some_and(|(f, _)| hit(f))
                        })
                    });
                if !refs_ignored && reads::matches_snapshot_ignoring(&snapshot_fs, &saved.inputs, ignored, &group_abs) {
                    return true;
                }
            }
            reads::matches_snapshot(&snapshot_fs, &saved.inputs)
        };
        let key_matches = |saved: &Saved| {
            if key.queries.is_empty() {
                saved.key.lint_files == key.lint_files
                    && saved.key.rules == key.rules
                    && (saved.key.group == key.group || key.group.iter().all(|p| saved.key.group.binary_search(p).is_ok()))
                    && (saved.key.aliases == key.aliases || key.aliases.iter().all(|a| saved.key.aliases.contains(a)))
            } else {
                saved.key == key
            }
        };
        if let Some(saved) = previous.and_then(|old| old.projects.get(&path))
            && key_matches(saved)
            && inputs_match(saved)
        {
            batch.projects.insert(path, Arc::clone(saved));
        } else if use_disk_cache {
            disk_candidates.push((path, group, key));
        } else {
            #[cfg(feature = "profiling")]
            if let Some(saved) = previous.and_then(|old| old.projects.get(&path))
                && misses.len() < 2
            {
                let group_abs: BTreeSet<String> = group.iter().map(|&f| absolute(f)).collect();
                let why = if !key_matches(saved) {
                    format!(
                        "key(group={} lint={} rules={} aliases={} queries={})",
                        saved.key.group == key.group,
                        saved.key.lint_files == key.lint_files,
                        saved.key.rules == key.rules,
                        saved.key.aliases == key.aliases,
                        saved.key.queries == key.queries
                    )
                } else if let Some((op, p)) = reads::first_mismatch(&snapshot_fs, &saved.inputs, ignored_sources, &group_abs) {
                    format!("read({op}:{p})")
                } else {
                    "refs_ignored".to_owned()
                };
                eprintln!(
                    "{{\"stage\":\"proj-miss\",\"proj\":{:?},\"light\":{},\"ignored\":{},\"why\":{:?}}}",
                    path,
                    key.queries.is_empty(),
                    ignored_sources.map_or(0, BTreeSet::len),
                    why
                );
            }
            misses.push((path, group, key));
        }
    }
    if !disk_candidates.is_empty() {
        let loaded: Vec<_> = disk_candidates
            .into_par_iter()
            .map(|(path, group, key)| {
                let hit = super::disk_cache::load(&root, path.as_deref(), lint, &key, &snapshot_fs);
                (path, group, key, hit)
            })
            .collect();
        for (path, group, key, hit) in loaded {
            if let Some(saved) = hit {
                batch.projects.insert(path, saved);
            } else {
                misses.push((path, group, key));
            }
        }
    }
    if misses.is_empty() {
        return Ok(batch);
    }

    // Process-wide concurrency permit for live `tsrs` compiler programs so all 32 cores stay
    // saturated across multi-tsconfig monorepos and parallel Tier 3 verification workers while
    // staying cleanly inside `tsrs_core`'s 32 GiB compressed-pointer address range.
    let misses_len = misses.len();
    // Longest-Processing-Time (LPT) scheduling: start the largest tsconfigs immediately so
    // smaller projects backfill the tail instead of stalling on a late straggler.
    misses.sort_by(|a, b| b.1.len().cmp(&a.1.len()).then_with(|| a.0.cmp(&b.0)));
    let checker_threads = std::env::var("RAYON_NUM_THREADS")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
        .filter(|&n| n > 0)
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(4, std::num::NonZero::get).clamp(4, 32));
    let max_par = misses_len.min(checker_threads.div_ceil(2).clamp(4, 16));
    let next_idx = std::sync::atomic::AtomicUsize::new(0);
    type CompileSlot = Mutex<Option<Result<(Option<String>, Arc<Saved>), String>>>;
    let results: Vec<CompileSlot> = (0..misses_len).map(|_| Mutex::new(None)).collect();
    let compile_one = |idx: usize| -> Result<(Option<String>, Arc<Saved>), String> {
        // Acquire permit OUTSIDE `CHECKER_POOL` so checker-pool threads never block on `Condvar`
        // while `tsrs_compiler::new_program` schedules parallel binder/checker tasks on the pool.
        let _permit = TsrsPermit::acquire();
        let (path, group, key) = &misses[idx];
        typecheck::on_checker_thread(|| -> Result<(Option<String>, Arc<Saved>), String> {
            let group_region = tsrs_core::arena::Region::new_scratch(1 << 20);
            let _group = group_region.enter();
            let recorder = Arc::new(reads::Recorder::new(Arc::clone(&snapshot_fs)));
            let fs: Arc<dyn FS> = Arc::new(bundled::wrap_fs(Arc::clone(&recorder)));
            let host = ConfigHost::new(Arc::clone(&fs), root.clone());
            let config = path.as_ref().and_then(|tsconfig| {
                let (config, diagnostics) = tsrs_tsoptions::get_parsed_command_line_of_config_file(tsconfig, None, None, &host, None);
                diagnostics
                    .is_empty()
                    .then_some(config)
                    .flatten()
                    .filter(|config| config.config_file.is_none_or(|file| file.source_file.diagnostics().is_empty()))
            });
            let mut config = config.unwrap_or_else(|| inferred(&root, &*fs, group.iter().copied().map(absolute).collect()));
            // A same-stem file of higher extension priority can hide a requested source.
            let mut roots = config.file_names().to_vec();
            let known: BTreeSet<_> = config.file_names().iter().collect();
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
            options.checker_diagnostic_regions = true;
            options.size_load_pool = true;
            if misses_len > 1 || group.len() >= 16 {
                options.build_checkers = true;
                options.min_parallel_round_files = 8;
            }
            let tsrs = tsrs_compiler::new_program(&Context::default(), options).expect("a program without cancellation is always created");
            let owner = Owner { program: tsrs, _loaders: loaders };
            let sources: Vec<_> = group.iter().filter_map(|&f| tsrs.get_source_file(&absolute(f)).map(|source| (f, source))).collect();
            if sources.len() != group.len() {
                return Err("a configured source is missing from its TypeScript project".into());
            }
            let answers = visit(owner.program, &sources, &settings)?;
            drop(owner);
            Ok((
                path.clone(),
                Arc::new(Saved {
                    key: key.clone(),
                    answers,
                    inputs: recorder.take(),
                    origin_files: Arc::clone(&origin_files),
                    prepared: std::sync::OnceLock::new(),
                }),
            ))
        })?
    };
    if max_par <= 1 {
        for (idx, slot) in results.iter().enumerate() {
            *slot.lock().unwrap_or_else(|e| e.into_inner()) = Some(compile_one(idx));
        }
    } else {
        std::thread::scope(|scope| {
            for _ in 0..max_par {
                scope.spawn(|| {
                    loop {
                        let idx = next_idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if idx >= misses_len {
                            break;
                        }
                        let res = compile_one(idx);
                        *results[idx].lock().unwrap_or_else(|e| e.into_inner()) = Some(res);
                    }
                });
            }
        });
    }
    let mut compiled: Vec<(Option<String>, Arc<Saved>)> = Vec::with_capacity(misses_len);
    for slot in results {
        let res = slot.into_inner().unwrap_or_else(|e| e.into_inner()).expect("every miss is processed");
        compiled.push(res?);
    }
    if use_disk_cache {
        compiled.par_iter().for_each(|(path, saved)| {
            super::disk_cache::store(&root, path.as_deref(), lint, saved);
        });
    }
    for (path, saved) in compiled {
        batch.projects.insert(path, saved);
    }
    Ok(batch)
}

/// Process-wide semaphore bounding simultaneous live `tsrs` compiler instances so we saturate
/// multi-core CPUs without exceeding `tsrs_core`'s 32 GiB compressed-pointer arena.
pub(super) struct TsrsPermit;

fn tsrs_gate() -> &'static (Mutex<usize>, std::sync::Condvar, usize) {
    static GATE: std::sync::OnceLock<(Mutex<usize>, std::sync::Condvar, usize)> = std::sync::OnceLock::new();
    GATE.get_or_init(|| {
        let limit = std::env::var("RAYON_NUM_THREADS")
            .ok()
            .and_then(|v| v.parse::<usize>().ok())
            .filter(|&n| n > 0)
            .map(|n| n.div_ceil(2).clamp(1, 16))
            .unwrap_or_else(|| std::thread::available_parallelism().map_or(4, std::num::NonZero::get).div_ceil(2).clamp(4, 16));
        (Mutex::new(0), std::sync::Condvar::new(), limit)
    })
}

impl TsrsPermit {
    pub(super) fn acquire() -> Self {
        let (lock, cvar, limit) = tsrs_gate();
        let mut active = lock.lock().unwrap_or_else(|e| e.into_inner());
        while *active >= *limit {
            active = cvar.wait(active).unwrap_or_else(|e| e.into_inner());
        }
        *active += 1;
        Self
    }
}

impl Drop for TsrsPermit {
    fn drop(&mut self) {
        let (lock, cvar, _) = tsrs_gate();
        let mut active = lock.lock().unwrap_or_else(|e| e.into_inner());
        *active = active.saturating_sub(1);
        cvar.notify_one();
    }
}
