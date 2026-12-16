//! Crash-prefix and restart-recovery persistence simulation (`--study restart`).

#[path = "file_image.rs"]
pub mod file_image;

use super::order_flow::{self, Action, Call, Kind, Trace, Value};
use crate::model::{BinOp, FileId, FunctionId, Program, Term};
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use file_image::{ModeSimulation, RestartCut, simulate_atomic_temp_rename, simulate_broken_rename, simulate_direct_write};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Serialize)]
struct RestartModeSpec {
    id: String,
    label: String,
    default: bool,
    cuts: Vec<RestartCut>,
}

#[derive(Debug, Clone, Serialize)]
struct RestartInteractive {
    kind: &'static str,
    total_bytes: usize,
    modes: Vec<RestartModeSpec>,
}

const READ_METHODS: &[&str] = &[
    "readFile",
    "readFileSync",
    "readText",
    "readTextSync",
    "readTextFile",
    "readTextFileSync",
    "readJson",
    "readJsonSync",
    "readJSON",
    "readJSONSync",
];
const DIRECT_JSON_READ_METHODS: &[&str] = &["readJson", "readJsonSync", "readJSON", "readJSONSync"];
const WRITE_METHODS: &[&str] = &[
    "writeFile",
    "writeFileSync",
    "writeText",
    "writeTextSync",
    "writeTextFile",
    "writeTextFileSync",
    "writeJson",
    "writeJsonSync",
    "writeJSON",
    "writeJSONSync",
    "outputJson",
    "outputJsonSync",
    "outputFile",
    "outputFileSync",
    "write",
];
const DIRECT_JSON_WRITE_METHODS: &[&str] = &["writeJson", "writeJsonSync", "writeJSON", "writeJSONSync", "outputJson", "outputJsonSync"];
const RENAME_METHODS: &[&str] = &["rename", "renameSync", "move", "moveSync"];

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum RecoveryMode {
    /// Invalid JSON is caught and silently replaced with an empty default (`[]`, `{}`, `{ projects: [] }`).
    SilentEmpty,
    /// Invalid JSON throws (no catch around parse, or catch only handles `ENOENT` and rethrows).
    StrictThrow,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum WriteStrategy {
    /// Writes serialized JSON directly to the destination path.
    DirectWrite,
    /// Writes to a sibling temporary path and atomically replaces the exact destination via `rename`.
    AtomicTempRename,
    /// Uses temp+`rename` when available, with a direct-write fallback branch when `rename` is absent.
    AtomicWithDirectFallback { guard_expr: String },
    /// Writes to a temp path and renames, but the rename source or destination does not match the target.
    BrokenRename { rename_dest: String, reason: String },
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum StoreShape {
    /// Object with a primary record array field, e.g. `{"projects":["/a"]}`.
    ObjectArrayField { field: String },
    /// Top-level JSON array, e.g. `["/a"]`.
    Array,
    /// Top-level JSON object map, e.g. `{"/a":true}`.
    ObjectMap,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Location {
    Literal(String),
    Parameter(String),
    Module(FileId, String),
    Derived(String),
}

impl Location {
    fn display(&self) -> &str {
        match self {
            Self::Literal(s) | Self::Parameter(s) | Self::Module(_, s) | Self::Derived(s) => s,
        }
    }
}

fn location(t: &Trace, v: Value) -> Option<Location> {
    Some(match t.kind(v) {
        Kind::Text(s) => Location::Literal(s.into()),
        Kind::Binding(id, local) if (local as usize) < t.p.function(id).params.len() => Location::Parameter(t.label(t.resolve(v)).into()),
        Kind::Unknown => {
            let (file, name) = t.module_binding(t.resolve(v))?;
            Location::Module(file, name.into())
        }
        Kind::Field(base, key) => Location::Derived(format!("{}.{key}", t.label(base))),
        Kind::Binary(BinOp::Add, a, b) => Location::Derived(format!("{}{}", location(t, a)?.display(), location(t, b)?.display())),
        Kind::Call(i) => {
            let c = t.events[i].call()?;
            let args = c.args.iter().map(|&v| Some(location(t, v)?.display().to_owned())).collect::<Option<Vec<_>>>()?;
            Location::Derived(format!("{}({})", c.name, args.join(", ")))
        }
        _ => return None,
    })
}

#[derive(Clone)]
struct ReaderInfo {
    function_name: String,
    target: Location,
    recovery: RecoveryMode,
    fallback_excerpt: Option<String>,
    shape: StoreShape,
    site: StudySite,
}

#[derive(Clone)]
struct WriterInfo {
    function_name: String,
    target: Location,
    strategy: WriteStrategy,
    site: StudySite,
}

struct PersistencePair {
    key: String,
    file_path: String,
    source_digests: Vec<(String, String)>,
    store_name: String,
    reader: ReaderInfo,
    writer: WriterInfo,
    mutator: Option<StudySite>,
}

fn global(t: &Trace, c: &Call, name: &str) -> bool {
    c.receiver.is_some_and(|v| matches!(t.kind(v), Kind::Global(g) if g == name))
}

fn shape(t: &Trace, value: Value) -> Option<StoreShape> {
    match t.kind(value) {
        Kind::Array(_) => Some(StoreShape::Array),
        Kind::Object => {
            for (_, cell, v) in t.writes(0..t.events.len()) {
                if let Kind::Field(base, key) = t.values[cell]
                    && t.same(base, value)
                    && matches!(t.kind(v), Kind::Array(_))
                {
                    return Some(StoreShape::ObjectArrayField { field: key.into() });
                }
            }
            Some(StoreShape::ObjectMap)
        }
        _ => None,
    }
}

fn recovery(t: &Trace, at: usize) -> Option<(StoreShape, String)> {
    let source = &t.events[at];
    if let Some(handler) = source.handler(t.p, "SyntaxError") {
        let mut fallback = None;
        for e in t.events.iter().filter(|e| handler(e)) {
            if matches!(e.flow(t.p).blocks[e.block() as usize].term, Term::Throw(_)) {
                return None;
            }
            if let Action::Exit(Some(v)) | Action::Write { value: v, .. } = e.action
                && let Some(s) = shape(t, v)
            {
                fallback = Some((s, e.site(t.p, "").excerpt));
            }
        }
        return fallback.or_else(|| Some((StoreShape::Array, "catch".into())));
    }
    for (i, call) in t.calls(at + 1..t.events.len()) {
        if call.api() == Some("catch") && call.receiver.is_some_and(|v| t.depends_on(v, source.call().unwrap().result, i)) {
            let callback = t.closure(*call.args.first()?)?;
            let mut chain = t.clone();
            let run = chain.run(callback, None, &[]);
            if chain.events[run.events].iter().any(|e| matches!(e.flow(t.p).blocks[e.block() as usize].term, Term::Throw(_))) {
                return None;
            }
            return Some((shape(&chain, run.result?)?, t.events[i].site(t.p, "").excerpt));
        }
    }
    None
}

fn read(t: &Trace, i: usize, call: &Call, name: &str) -> Option<ReaderInfo> {
    let api = call.api()?;
    let (path, direct) = if READ_METHODS.contains(&api) {
        (*call.args.first()?, DIRECT_JSON_READ_METHODS.contains(&api))
    } else if matches!(api, "json" | "text") {
        let (_, open) = t.origin(call.receiver?)?;
        if open.name != "file" || !global(t, open, "Bun") {
            return None;
        }
        (*open.args.first()?, api == "json")
    } else {
        return None;
    };
    let parse = if direct {
        i
    } else {
        t.calls(i + 1..t.events.len())
            .find(|(j, c)| c.name == "parse" && global(t, c, "JSON") && c.args.first().is_some_and(|&v| t.depends_on(v, call.result, *j)))?
            .0
    };
    let (recovery, shape, fallback_excerpt) = match recovery(t, parse) {
        Some((shape, excerpt)) => (RecoveryMode::SilentEmpty, shape, Some(excerpt)),
        None => (RecoveryMode::StrictThrow, StoreShape::Array, None),
    };
    Some(ReaderInfo {
        function_name: name.into(),
        target: location(t, path)?,
        recovery,
        fallback_excerpt,
        shape,
        site: t.events[i].site(t.p, ""),
    })
}

fn json_write(t: &Trace, i: usize, c: &Call) -> bool {
    let Some(api) = c.api() else { return false };
    if !WRITE_METHODS.contains(&api) || (api == "write" && !global(t, c, "Bun")) || c.args.len() < 2 {
        return false;
    }
    DIRECT_JSON_WRITE_METHODS.contains(&api)
        || t.calls(0..i)
            .any(|(_, encode)| encode.name == "stringify" && global(t, encode, "JSON") && t.depends_on(c.args[1], encode.result, i))
}

fn writes(t: &Trace, name: &str) -> Vec<WriterInfo> {
    let mut pending: BTreeMap<_, _> =
        t.calls(0..t.events.len()).filter(|&(i, c)| json_write(t, i, c)).map(|(i, c)| (i, c.args[0])).collect();
    let mut writers = Vec::new();
    let writer = |i: usize, target, strategy| WriterInfo { function_name: name.into(), target, strategy, site: t.events[i].site(t.p, "") };
    for (i, rename) in t.calls(0..t.events.len()) {
        if !rename.api().is_some_and(|api| RENAME_METHODS.contains(&api)) {
            continue;
        }
        let [src, dst, ..] = rename.args[..] else { continue };
        let Some((&write, &temp)) = pending
            .range(..i)
            .rev()
            .find(|&(_, &v)| t.same(v, src))
            .or_else(|| (pending.len() == 1).then(|| pending.range(..i).next()).flatten())
        else {
            continue;
        };
        let same = |a, b| t.same(a, b) || location(t, a).is_some_and(|x| Some(x) == location(t, b));
        let mut target = dst;
        let mut prefix = temp;
        while let Kind::Binary(BinOp::Add, left, _) = t.kind(prefix) {
            target = left;
            if same(target, dst) {
                break;
            }
            prefix = left;
        }
        let Some(path) = location(t, target) else { continue };
        pending.remove(&write);
        if !same(temp, src) || same(temp, dst) || !same(target, dst) {
            let rename_dest = location(t, dst).map_or_else(|| t.label(dst).into(), |d| d.display().to_owned());
            let reason = format!("rename does not move the written temporary file to `{}`", path.display());
            writers.push(writer(write, path, WriteStrategy::BrokenRename { rename_dest, reason }));
        } else if let Some((&fallback, _)) = pending.iter().find(|&(_, &v)| same(v, dst)) {
            pending.remove(&fallback);
            let guard_expr = t.events[i]
                .guards
                .iter()
                .find_map(|&(v, _)| {
                    let Kind::Field(receiver, key) = t.kind(v) else { return None };
                    Some(format!("{}.{key}", t.label(receiver)))
                })
                .unwrap_or_else(|| rename.name.into());
            writers.push(writer(fallback, path, WriteStrategy::AtomicWithDirectFallback { guard_expr }));
        } else {
            writers.push(writer(write, path, WriteStrategy::AtomicTempRename));
        }
    }
    for (i, v) in pending {
        if let Some(path) = location(t, v) {
            writers.push(writer(i, path, WriteStrategy::DirectWrite));
        }
    }
    writers
}

#[derive(Default)]
struct Store {
    readers: Vec<ReaderInfo>,
    writers: Vec<WriterInfo>,
}

impl Store {
    fn pair(&self, p: &Program, file: FileId, root: Option<FunctionId>, pairs: &mut Vec<PersistencePair>) {
        let path = &p.files[file].path;
        let unique = root.is_none() && self.readers.len() == 1 && self.writers.len() == 1;
        for reader in &self.readers {
            for writer in &self.writers {
                if reader.target != writer.target
                    && !(unique && matches!((&reader.target, &writer.target), (Location::Parameter(_), Location::Parameter(_))))
                {
                    continue;
                }
                let store_name = if reader.function_name == writer.function_name {
                    reader.function_name.clone()
                } else {
                    format!("{}/{}", reader.function_name, writer.function_name)
                };
                let mut digests = order_flow::digests(p, &[reader.site.clone(), writer.site.clone()]);
                if !digests.iter().any(|(file, _)| file == path.as_str()) {
                    digests.push((path.to_string(), order_flow::digest(p, path)));
                }
                pairs.push(PersistencePair {
                    key: format!("{path}::{store_name}::{}", reader.target.display()),
                    file_path: path.to_string(),
                    source_digests: digests,
                    store_name,
                    reader: reader.clone(),
                    writer: writer.clone(),
                    mutator: root.map(|id| {
                        order_flow::site(p, file, p.function(id).span, format!("mutator `{}` (read-modify-write)", order_flow::name(p, id)))
                    }),
                });
            }
        }
    }
}

fn extract_program(p: &Program) -> Vec<PersistencePair> {
    let seeds = order_flow::api_users(p, |api| READ_METHODS.contains(&api) || (api != "write" && WRITE_METHODS.contains(&api)))
        .chain(order_flow::global_users(p, "Bun"))
        .collect();
    let mut modules = BTreeMap::new();
    let mut pairs = Vec::new();
    use rayon::prelude::*;
    let roots: Vec<FunctionId> = order_flow::callers_of(p, seeds)
        .into_iter()
        .filter_map(|(root, parents)| {
            if !parents.is_empty() && p.function(root).exported_as.is_empty() {
                return None;
            }
            let file = p.calls.functions[root].0;
            if [".generated.ts", ".generated.js", ".g.ts"].iter().any(|suffix| p.files[file].path.as_str().ends_with(suffix)) {
                return None;
            }
            Some(root)
        })
        .collect();
    let traced: Vec<_> = roots
        .into_par_iter()
        .map(|root| {
            let file = p.calls.functions[root].0;
            let name = order_flow::name(p, root);
            let mut trace = Trace::lifecycle(p);
            let run = trace.run(root, None, &[]);
            let readers = trace.calls(run.events).filter_map(|(i, c)| read(&trace, i, c, name)).collect::<Vec<_>>();
            let writers = writes(&trace, name);
            (root, file, readers, writers)
        })
        .collect();
    for (root, file, readers, writers) in traced {
        if !readers.is_empty() && !writers.is_empty() {
            Store { readers, writers }.pair(p, file, Some(root), &mut pairs);
        } else {
            let module = modules.entry((file, p.function(root).class.as_deref())).or_insert_with(Store::default);
            module.readers.extend(readers);
            module.writers.extend(writers);
        }
    }
    for ((file, _), store) in modules {
        store.pair(p, file, None, &mut pairs);
    }
    let endpoints = |pair: &PersistencePair| {
        let key = |s: &StudySite| (s.path.clone(), s.line, s.column);
        (key(&pair.reader.site), key(&pair.writer.site), pair.writer.strategy.clone())
    };
    let linked: BTreeSet<_> = pairs.iter().filter(|pair| pair.mutator.is_some()).map(endpoints).collect();
    pairs.retain(|pair| pair.mutator.is_some() || !linked.contains(&endpoints(pair)));
    let mut emitted = BTreeSet::new();
    pairs.retain(|pair| emitted.insert(endpoints(pair)));
    pairs
}

#[derive(Default)]
struct Simulations {
    writes: BTreeMap<(StoreShape, RecoveryMode), (ModeSimulation, ModeSimulation)>,
    broken: BTreeMap<(StoreShape, RecoveryMode, String), ModeSimulation>,
}

pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let head_pairs = extract_program(head);
    let base_pairs = base.map(extract_program).unwrap_or_default();

    let mut base_by_key: BTreeMap<&str, &PersistencePair> = BTreeMap::new();
    let mut base_by_store: BTreeMap<(&str, &str), &PersistencePair> = BTreeMap::new();
    let mut base_by_reader: BTreeMap<(&str, &str), &PersistencePair> = BTreeMap::new();
    for bp in &base_pairs {
        base_by_key.insert(bp.key.as_str(), bp);
        base_by_store.insert((bp.file_path.as_str(), bp.store_name.as_str()), bp);
        base_by_reader.insert((bp.file_path.as_str(), bp.reader.function_name.as_str()), bp);
    }

    let mut used_ids: BTreeSet<String> = BTreeSet::new();
    let mut cases = Vec::new();
    let mut cache = Simulations::default();
    for pair in &head_pairs {
        let base_pair = base_by_key
            .get(pair.key.as_str())
            .or_else(|| base_by_store.get(&(pair.file_path.as_str(), pair.store_name.as_str())))
            .or_else(|| base_by_reader.get(&(pair.file_path.as_str(), pair.reader.function_name.as_str())))
            .copied();

        if let Some(case) = evaluate_pair(pair, base_pair, &mut used_ids, &mut cache) {
            cases.push(case);
        }
    }
    cases
}

fn evaluate_pair(
    pair: &PersistencePair,
    base_pair: Option<&PersistencePair>,
    used_ids: &mut BTreeSet<String>,
    cache: &mut Simulations,
) -> Option<StudyCase> {
    let should_emit = match &pair.writer.strategy {
        WriteStrategy::DirectWrite => {
            pair.reader.recovery == RecoveryMode::SilentEmpty
                || base_pair.is_some_and(|bp| matches!(bp.writer.strategy, WriteStrategy::AtomicTempRename))
        }
        WriteStrategy::AtomicWithDirectFallback { .. } => true,
        WriteStrategy::BrokenRename { .. } => true,
        WriteStrategy::AtomicTempRename => base_pair.is_some_and(|bp| !matches!(bp.writer.strategy, WriteStrategy::AtomicTempRename)),
    };
    if !should_emit {
        return None;
    }

    let shape = &pair.reader.shape;
    let recovery = pair.reader.recovery;
    let (direct_sim, atomic_sim) = cache
        .writes
        .entry((shape.clone(), recovery))
        .or_insert_with(|| (simulate_direct_write(shape, recovery), simulate_atomic_temp_rename(shape, recovery)));
    let broken_sim = match &pair.writer.strategy {
        WriteStrategy::BrokenRename { rename_dest, .. } => Some(
            &*cache
                .broken
                .entry((shape.clone(), recovery, rename_dest.clone()))
                .or_insert_with(|| simulate_broken_rename(shape, recovery, rename_dest)),
        ),
        _ => None,
    };
    let n = direct_sim.total_bytes;
    let id = unique_id(pair, used_ids);
    let title = format!("{} · {}", pair.store_name, pair.file_path);

    let (status, headline) = build_status_and_headline(pair, base_pair, direct_sim, atomic_sim);
    let sites = build_sites(pair);
    let summary_metrics = build_metrics(pair, base_pair, direct_sim, atomic_sim, broken_sim);
    let observations = build_observations(pair, base_pair, direct_sim, atomic_sim, broken_sim);
    let alternatives = build_alternatives(pair, direct_sim, atomic_sim, broken_sim);
    let interactive = build_interactive(pair, direct_sim, atomic_sim, broken_sim);

    let mut source_digests = pair.source_digests.clone();
    if let Some(bp) = base_pair {
        for (path, digest) in bp.source_digests.iter().filter(|entry| !pair.source_digests.contains(entry)) {
            source_digests.push((format!("{path} (base)"), digest.clone()));
        }
    }

    Some(StudyCase {
        study: "restart".to_owned(),
        id,
        title,
        headline,
        status,
        scope: "one writer · process exit · byte-prefix truncation + same-fs rename".to_owned(),
        assumptions: vec![
            "Single writer; process terminates immediately after writing k bytes (pending callbacks and finally blocks do not run)."
                .to_owned(),
            "Temporary file and destination reside on the same filesystem for atomic rename(2).".to_owned(),
            "Excludes power loss, kernel writeback reordering, and disk durability after reboot.".to_owned(),
        ],
        source_digests,
        sites,
        summary_metrics,
        input: format!("Initial {} -> Save(\"/b\") ({n} bytes) -> kill after byte k -> reopen -> Save(\"/c\")", direct_sim.old_json),
        observations,
        alternatives,
        interactive: Some(serde_json::to_value(interactive).expect("RestartInteractive serializes")),
        coverage: format!("exhaustive across all {} byte prefixes (0..={n}) + post-rename state", n + 1),
        unknown_reason: None,
    })
}

fn build_status_and_headline(
    pair: &PersistencePair,
    base_pair: Option<&PersistencePair>,
    direct: &ModeSimulation,
    atomic: &ModeSimulation,
) -> (StudyStatus, String) {
    let bad = direct.bad_prefixes;
    let total = direct.total_bytes;
    match &pair.writer.strategy {
        WriteStrategy::DirectWrite => {
            if pair.reader.recovery == RecoveryMode::SilentEmpty {
                (
                    StudyStatus::Witness,
                    format!(
                        "All {bad} of {total} partial direct-write prefixes reopen empty and permanently erase \"/a\" on the next Save"
                    ),
                )
            } else {
                (
                    StudyStatus::Witness,
                    format!("All {bad} of {total} partial direct-write prefixes leave corrupt JSON on disk and throw on restart"),
                )
            }
        }
        WriteStrategy::AtomicWithDirectFallback { guard_expr, .. } => {
            if pair.reader.recovery == RecoveryMode::SilentEmpty {
                (
                    StudyStatus::Witness,
                    format!(
                        "Fallback branch when `{guard_expr}` is falsy exposes {bad} partial direct-write prefixes that permanently erase \"/a\" on the next Save"
                    ),
                )
            } else {
                (
                    StudyStatus::Witness,
                    format!(
                        "Fallback branch when `{guard_expr}` is falsy exposes {bad} partial direct-write prefixes that corrupt the store on crash"
                    ),
                )
            }
        }
        WriteStrategy::BrokenRename { rename_dest, .. } => (
            StudyStatus::Witness,
            format!(
                "Atomic rename targets `{rename_dest}` instead of `{}`, failing atomic preservation and losing \"/b\" on reopen",
                pair.reader.target.display()
            ),
        ),
        WriteStrategy::AtomicTempRename => {
            let base_label = base_pair.map_or("base direct write", |bp| strategy_short(&bp.writer.strategy));
            (
                StudyStatus::ExhaustiveWithinScope,
                format!(
                    "Head atomic temp + rename eliminates all {bad} partial-write data-loss prefixes from {base_label} ({} bad prefixes in head)",
                    atomic.bad_prefixes
                ),
            )
        }
    }
}

fn build_sites(pair: &PersistencePair) -> Vec<StudySite> {
    let reader_label = match pair.reader.recovery {
        RecoveryMode::SilentEmpty => match &pair.reader.fallback_excerpt {
            Some(fb) => format!("reader `{}` (silent catch -> empty fallback: {fb})", pair.reader.function_name),
            None => format!("reader `{}` (silent catch -> empty fallback)", pair.reader.function_name),
        },
        RecoveryMode::StrictThrow => format!("reader `{}` (strict JSON.parse)", pair.reader.function_name),
    };
    let writer_label = match &pair.writer.strategy {
        WriteStrategy::DirectWrite => format!("writer `{}` (direct write)", pair.writer.function_name),
        WriteStrategy::AtomicTempRename => format!("writer `{}` (atomic temp + rename)", pair.writer.function_name),
        WriteStrategy::AtomicWithDirectFallback { .. } => {
            format!("writer `{}` (atomic temp + rename with direct fallback)", pair.writer.function_name)
        }
        WriteStrategy::BrokenRename { .. } => format!("writer `{}` (broken rename destination)", pair.writer.function_name),
    };
    let mut sites =
        vec![StudySite { label: reader_label, ..pair.reader.site.clone() }, StudySite { label: writer_label, ..pair.writer.site.clone() }];
    sites.extend(pair.mutator.clone());
    sites
}

fn build_metrics(
    pair: &PersistencePair,
    base_pair: Option<&PersistencePair>,
    direct: &ModeSimulation,
    atomic: &ModeSimulation,
    broken: Option<&ModeSimulation>,
) -> Vec<(String, String)> {
    let mut metrics = vec![
        ("Target save size".to_owned(), format!("{} bytes", direct.total_bytes)),
        ("Direct-write bad prefixes".to_owned(), format!("{} / {}", direct.bad_prefixes, direct.total_bytes)),
        ("Temp-rename bad prefixes".to_owned(), format!("{} / {}", atomic.bad_prefixes, atomic.total_cuts_checked)),
        (
            "Recovery mode".to_owned(),
            match pair.reader.recovery {
                RecoveryMode::SilentEmpty => "silent empty fallback".to_owned(),
                RecoveryMode::StrictThrow => "strict throw on invalid JSON".to_owned(),
            },
        ),
    ];
    if let Some(b) = broken {
        metrics.push(("Broken-rename preservation".to_owned(), format!("FAILED ({} lost cut)", b.bad_prefixes)));
    }
    if let Some(bp) = base_pair {
        metrics.push(("Base strategy".to_owned(), strategy_short(&bp.writer.strategy).to_owned()));
        metrics.push(("Head strategy".to_owned(), strategy_short(&pair.writer.strategy).to_owned()));
    }
    metrics
}

fn build_observations(
    pair: &PersistencePair,
    base_pair: Option<&PersistencePair>,
    direct: &ModeSimulation,
    atomic: &ModeSimulation,
    broken: Option<&ModeSimulation>,
) -> Vec<String> {
    let n = direct.total_bytes;
    let end = direct.bad_range_end.unwrap_or(n.saturating_sub(1));
    let mut obs = Vec::new();

    if let Some(bp) = base_pair {
        obs.push(format!(
            "Diff transition: base used {} -> head uses {}.",
            strategy_short(&bp.writer.strategy),
            strategy_short(&pair.writer.strategy)
        ));
    }

    match pair.reader.recovery {
        RecoveryMode::SilentEmpty => {
            obs.push(format!(
                "Direct write: 0..={end} bytes written ({} bad prefixes) -> restart [] -> Save(\"/c\") -> [\"/c\"] (permanently loses \"/a\").",
                direct.bad_prefixes
            ));
        }
        RecoveryMode::StrictThrow => {
            obs.push(format!(
                "Direct write: 0..={end} bytes written ({} bad prefixes) -> restart throws SyntaxError -> Save(\"/c\") blocked.",
                direct.bad_prefixes
            ));
        }
    }
    obs.push(format!("Direct write: {n} bytes written -> restart [\"/a\",\"/b\"]."));
    obs.push(format!(
        "Atomic temp + rename: 0..={n} temp bytes ({} bad prefixes) -> restart [\"/a\"] -> Save(\"/c\") -> [\"/a\",\"/c\"].",
        atomic.bad_prefixes
    ));
    obs.push("Atomic temp + rename: after rename -> restart [\"/a\",\"/b\"].".to_owned());

    match &pair.writer.strategy {
        WriteStrategy::AtomicWithDirectFallback { guard_expr, .. } => {
            obs.push(format!(
                "Adapter without rename (`{guard_expr}` falsy): exposes the exact same {} bad direct-write prefixes.",
                direct.bad_prefixes
            ));
        }
        WriteStrategy::BrokenRename { reason, .. } => {
            obs.push(format!("Broken rename destination: {reason}."));
            if broken.is_some_and(|b| b.bad_prefixes > 0) {
                obs.push(
                    "After completed Save(\"/b\"), target path still holds [\"/a\"]; \"/b\" is permanently missing on restart.".to_owned(),
                );
            }
        }
        _ => {}
    }

    obs
}

fn build_alternatives(
    pair: &PersistencePair,
    direct: &ModeSimulation,
    atomic: &ModeSimulation,
    broken: Option<&ModeSimulation>,
) -> Vec<StudyAlternative> {
    let n = direct.total_bytes;
    let end = direct.bad_range_end.unwrap_or(n.saturating_sub(1));
    let mut alts = Vec::new();

    if let (WriteStrategy::BrokenRename { rename_dest, reason, .. }, Some(b_sim)) = (&pair.writer.strategy, broken) {
        alts.push(StudyAlternative {
            id: "broken-rename".to_owned(),
            label: "Broken rename destination".to_owned(),
            summary: reason.clone(),
            outcome: vec![
                format!("rename writes to {rename_dest}, leaving target `{}` stale", pair.reader.target.display()),
                format!("After completed Save(\"/b\"): reopen [\"/a\"] -> permanently loses \"/b\" ({} failed cut)", b_sim.bad_prefixes),
            ],
            code: Some(pair.writer.site.excerpt.clone()),
            highlight: Some(rename_dest.clone()),
            breaks: true,
        });
    }

    let direct_label = match &pair.writer.strategy {
        WriteStrategy::AtomicWithDirectFallback { .. } => "Adapter without rename (direct fallback)",
        _ => "Direct write",
    };
    let direct_outcome = match pair.reader.recovery {
        RecoveryMode::SilentEmpty => vec![
            format!("0..={end} bytes written -> reopen [] -> Save(\"/c\") -> [\"/c\"]"),
            format!("Permanently erases \"/a\" across all {} partial prefixes", direct.bad_prefixes),
        ],
        RecoveryMode::StrictThrow => vec![
            format!("0..={end} bytes written -> reopen throws SyntaxError"),
            format!("Corrupts store across all {} partial prefixes", direct.bad_prefixes),
        ],
    };
    alts.push(StudyAlternative {
        id: "direct".to_owned(),
        label: direct_label.to_owned(),
        summary: format!("{} of {} prefixes lose or corrupt \"/a\"", direct.bad_prefixes, n),
        outcome: direct_outcome,
        code: Some(pair.writer.site.excerpt.clone()),
        highlight: Some(format!("0..={end} bytes")),
        breaks: true,
    });

    alts.push(StudyAlternative {
        id: "atomic".to_owned(),
        label: "Atomic temp + rename".to_owned(),
        summary: format!("0 of {} crash points lose existing records", atomic.total_cuts_checked),
        outcome: vec![
            format!("0..={n} temp bytes -> dest intact -> reopen [\"/a\"] -> Save(\"/c\") -> [\"/a\",\"/c\"]"),
            "After rename(tmp, dest) -> reopen [\"/a\",\"/b\"] -> Save(\"/c\") -> [\"/a\",\"/b\",\"/c\"]".to_owned(),
        ],
        code: None,
        highlight: Some("0 bad prefixes".to_owned()),
        breaks: false,
    });

    alts
}

fn build_interactive(
    pair: &PersistencePair,
    direct: &ModeSimulation,
    atomic: &ModeSimulation,
    broken: Option<&ModeSimulation>,
) -> RestartInteractive {
    let mut modes = Vec::new();
    match &pair.writer.strategy {
        WriteStrategy::BrokenRename { .. } => {
            if let Some(b_sim) = broken {
                modes.push(RestartModeSpec {
                    id: "broken-rename".to_owned(),
                    label: "Broken rename".to_owned(),
                    default: true,
                    cuts: b_sim.cuts.clone(),
                });
            }
            modes.push(RestartModeSpec {
                id: "direct".to_owned(),
                label: "Direct write".to_owned(),
                default: false,
                cuts: direct.cuts.clone(),
            });
            modes.push(RestartModeSpec {
                id: "atomic".to_owned(),
                label: "Atomic temp + rename".to_owned(),
                default: false,
                cuts: atomic.cuts.clone(),
            });
        }
        WriteStrategy::AtomicTempRename => {
            modes.push(RestartModeSpec {
                id: "direct".to_owned(),
                label: "Direct write".to_owned(),
                default: false,
                cuts: direct.cuts.clone(),
            });
            modes.push(RestartModeSpec {
                id: "atomic".to_owned(),
                label: "Atomic temp + rename".to_owned(),
                default: true,
                cuts: atomic.cuts.clone(),
            });
        }
        WriteStrategy::DirectWrite | WriteStrategy::AtomicWithDirectFallback { .. } => {
            modes.push(RestartModeSpec {
                id: "direct".to_owned(),
                label: "Direct write".to_owned(),
                default: true,
                cuts: direct.cuts.clone(),
            });
            modes.push(RestartModeSpec {
                id: "atomic".to_owned(),
                label: "Atomic temp + rename".to_owned(),
                default: false,
                cuts: atomic.cuts.clone(),
            });
        }
    }
    RestartInteractive { kind: "restart", total_bytes: direct.total_bytes, modes }
}

fn strategy_short(strategy: &WriteStrategy) -> &'static str {
    match strategy {
        WriteStrategy::DirectWrite => "direct write",
        WriteStrategy::AtomicTempRename => "atomic temp + rename",
        WriteStrategy::AtomicWithDirectFallback { .. } => "atomic temp + rename with direct fallback",
        WriteStrategy::BrokenRename { .. } => "broken rename destination",
    }
}

fn unique_id(pair: &PersistencePair, used: &mut BTreeSet<String>) -> String {
    let base = format!("restart-{}-{}", slug(&pair.file_path), slug(&pair.store_name));
    if used.insert(base.clone()) {
        return base;
    }
    let with_line = format!("{base}-l{}", pair.writer.site.line);
    if used.insert(with_line.clone()) {
        return with_line;
    }
    let mut n = 2usize;
    loop {
        let candidate = format!("{with_line}-{n}");
        if used.insert(candidate.clone()) {
            return candidate;
        }
        n += 1;
    }
}

fn slug(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut prev_dash = false;
    for ch in s.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
            prev_dash = false;
        } else if !prev_dash && !out.is_empty() {
            out.push('-');
            prev_dash = true;
        }
    }
    out.trim_end_matches('-').to_owned()
}
