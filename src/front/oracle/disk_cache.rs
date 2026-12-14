//! Persistent content-addressed on-disk cache for compiled TypeScript (`tsrs`) projects.
//!
//! Each entry stores one `Saved` project's recorded filesystem reads (`reads::Inputs`) and
//! owned semantic/lint answers under `$XDG_CACHE_HOME/slopzero/oracle-v1/<hash>.json`.
//! Entries are keyed by `SLOPZERO_VERSION`, repository root, tsconfig path, and `projects::Key`,
//! and are accepted on load only after `reads::matches_snapshot` proves every observed source
//! file, `node_modules` declaration, directory listing, and symlink matches the current snapshot.

use super::projects::{Answers, Key, Saved};
use super::reads::{Answer, Inputs, Op, Read};
use super::{Completeness, Literal, Nullability, SnapshotFs, SourceStamp, TupleBounds, TyTag, TypeEvidence};
use crate::finding::Span;
use crate::model::{FileId, OracleConfig, RepoPath};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{Duration, SystemTime, UNIX_EPOCH};
use tsrs_lint::protocol::{Diagnostic, LabeledRange, Range, RuleMessage};
use tsrs_vfs::{Entries, FileInfo, FileMode};
use xxhash_rust::xxh3::xxh3_128;

const CACHE_SCHEMA: u32 = 1;
const MISSING_NODE_REASON: &str = "no matching expression in the checker program";

fn cache_dir(root: &str) -> Option<PathBuf> {
    if std::env::var_os("SLOPZERO_NO_CACHE").is_some() {
        return None;
    }
    let tmp = std::env::temp_dir();
    let root_path = Path::new(root);
    if root_path.starts_with(&tmp) || root_path.starts_with("/tmp") {
        return None;
    }
    let base = std::env::var_os("XDG_CACHE_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").filter(|v| !v.is_empty()).map(|h| PathBuf::from(h).join(".cache")))?;
    Some(base.join("slopzero").join("oracle-v1"))
}

fn cache_file(root: &str, tsconfig: Option<&str>, lint_only: bool, key: &Key) -> Option<PathBuf> {
    let dir = cache_dir(root)?;
    let key_bytes = serde_json::to_vec(&KeyWire::from_key(key)).ok()?;
    let mut material = Vec::with_capacity(key_bytes.len() + root.len() + 128);
    material.extend_from_slice(&CACHE_SCHEMA.to_le_bytes());
    material.extend_from_slice(env!("SLOPZERO_VERSION").as_bytes());
    material.push(0);
    material.extend_from_slice(root.as_bytes());
    material.push(0);
    if let Some(tc) = tsconfig {
        material.extend_from_slice(tc.as_bytes());
    }
    material.push(u8::from(lint_only));
    material.extend_from_slice(&key_bytes);
    let hash = xxh3_128(&material);
    Some(dir.join(format!("{hash:032x}.json")))
}

pub(super) fn load(root: &str, tsconfig: Option<&str>, lint_only: bool, key: &Key, fs: &SnapshotFs) -> Option<Arc<Saved>> {
    let path = cache_file(root, tsconfig, lint_only, key)?;
    let bytes = std::fs::read(&path).ok()?;
    let wire: SavedWire = serde_json::from_slice(&bytes).ok()?;
    if wire.schema != CACHE_SCHEMA || wire.version != env!("SLOPZERO_VERSION") {
        return None;
    }
    let saved = wire.into_saved()?;
    if saved.key != *key {
        return None;
    }
    if !super::reads::matches_snapshot(fs, &saved.inputs) {
        return None;
    }
    Some(Arc::new(saved))
}

pub(super) fn store(root: &str, tsconfig: Option<&str>, lint_only: bool, saved: &Saved) {
    let Some(path) = cache_file(root, tsconfig, lint_only, &saved.key) else {
        return;
    };
    let Some(dir) = path.parent() else {
        return;
    };
    if std::fs::create_dir_all(dir).is_err() {
        return;
    }
    let wire = SavedWire::from_saved(saved);
    let Ok(bytes) = serde_json::to_vec(&wire) else {
        return;
    };
    let pid = std::process::id();
    let tid = xxh3_128(format!("{:?}", std::thread::current().id()).as_bytes());
    let tmp = path.with_extension(format!("tmp.{pid}.{tid:016x}"));
    if std::fs::write(&tmp, &bytes).is_ok() {
        let _ = std::fs::rename(&tmp, &path);
    }
}

#[derive(Serialize, Deserialize)]
struct SavedWire {
    schema: u32,
    version: String,
    key: KeyWire,
    inputs: Vec<ReadWire>,
    origin_files: Vec<String>,
    answers: AnswersWire,
}

#[derive(Serialize, Deserialize)]
struct KeyWire {
    group: Vec<String>,
    lint_files: Vec<String>,
    queries: Vec<(String, Vec<(u32, u32)>)>,
    rules: Option<Vec<(String, Vec<String>)>>,
    aliases: Vec<(String, Option<Vec<String>>)>,
}

impl KeyWire {
    fn from_key(k: &Key) -> Self {
        Self {
            group: k.group.iter().map(|p| p.as_str().to_owned()).collect(),
            lint_files: k.lint_files.iter().map(|p| p.as_str().to_owned()).collect(),
            queries: k.queries.iter().map(|(p, qs)| (p.as_str().to_owned(), qs.clone())).collect(),
            rules: k.rules.as_ref().map(|m| m.iter().map(|(p, rs)| (p.as_str().to_owned(), rs.clone())).collect()),
            aliases: k.aliases.clone(),
        }
    }

    fn into_key(self) -> Key {
        Key {
            group: self.group.into_iter().map(RepoPath::new).collect(),
            lint_files: self.lint_files.into_iter().map(RepoPath::new).collect(),
            queries: self.queries.into_iter().map(|(p, qs)| (RepoPath::new(p), qs)).collect(),
            rules: self.rules.map(|v| v.into_iter().map(|(p, rs)| (RepoPath::new(p), rs)).collect()),
            aliases: self.aliases,
        }
    }
}

#[derive(Serialize, Deserialize)]
enum OpWire {
    Source,
    File,
    Directory,
    Children,
    Stat,
    Real,
}

#[derive(Serialize, Deserialize)]
enum StampWire {
    Missing,
    Snapshot(u128),
    Disk { len: u64, mtime_nanos: Option<u128>, hash: u128 },
}

#[derive(Serialize, Deserialize)]
struct EntriesWire {
    files: Vec<String>,
    directories: Vec<String>,
    symlinks: Option<Vec<String>>,
}

#[derive(Serialize, Deserialize)]
struct FileInfoWire {
    name: String,
    size: i64,
    mode: u32,
    mod_time_nanos: Option<u128>,
}

#[derive(Serialize, Deserialize)]
enum AnswerWire {
    Source(StampWire),
    Exists(bool),
    Children(EntriesWire),
    Stat(Option<FileInfoWire>),
    Real(String),
}

#[derive(Serialize, Deserialize)]
struct ReadWire {
    path: String,
    op: OpWire,
    answer: AnswerWire,
}

fn time_to_nanos(t: Option<SystemTime>) -> Option<u128> {
    t.and_then(|s| s.duration_since(UNIX_EPOCH).ok()).map(|d| d.as_nanos())
}

fn nanos_to_time(n: Option<u128>) -> Option<SystemTime> {
    n.and_then(|v| {
        let secs = u64::try_from(v / 1_000_000_000).ok()?;
        let sub = (v % 1_000_000_000) as u32;
        UNIX_EPOCH.checked_add(Duration::new(secs, sub))
    })
}

#[derive(Serialize, Deserialize)]
struct SpanWire {
    start: u32,
    end: u32,
    line: u32,
    column: u32,
}

impl From<Span> for SpanWire {
    fn from(s: Span) -> Self {
        Self { start: s.start, end: s.end, line: s.line, column: s.column }
    }
}

impl From<SpanWire> for Span {
    fn from(s: SpanWire) -> Self {
        Self { start: s.start, end: s.end, line: s.line, column: s.column }
    }
}

#[derive(Serialize, Deserialize)]
enum TyTagWire {
    Unknown,
    Undefined,
    Null,
    Bool,
    Number,
    BigInt,
    String,
    Symbol,
    Array,
    Map,
    Set,
    WeakRef,
    Promise,
    Function,
    Regex,
    Date,
    Error,
    PlainObject,
    OtherObject,
    Handle(u16),
}

impl From<TyTag> for TyTagWire {
    fn from(t: TyTag) -> Self {
        match t {
            TyTag::Unknown => Self::Unknown,
            TyTag::Undefined => Self::Undefined,
            TyTag::Null => Self::Null,
            TyTag::Bool => Self::Bool,
            TyTag::Number => Self::Number,
            TyTag::BigInt => Self::BigInt,
            TyTag::String => Self::String,
            TyTag::Symbol => Self::Symbol,
            TyTag::Array => Self::Array,
            TyTag::Map => Self::Map,
            TyTag::Set => Self::Set,
            TyTag::WeakRef => Self::WeakRef,
            TyTag::Promise => Self::Promise,
            TyTag::Function => Self::Function,
            TyTag::Regex => Self::Regex,
            TyTag::Date => Self::Date,
            TyTag::Error => Self::Error,
            TyTag::PlainObject => Self::PlainObject,
            TyTag::OtherObject => Self::OtherObject,
            TyTag::Handle(h) => Self::Handle(h),
        }
    }
}

impl From<TyTagWire> for TyTag {
    fn from(t: TyTagWire) -> Self {
        match t {
            TyTagWire::Unknown => Self::Unknown,
            TyTagWire::Undefined => Self::Undefined,
            TyTagWire::Null => Self::Null,
            TyTagWire::Bool => Self::Bool,
            TyTagWire::Number => Self::Number,
            TyTagWire::BigInt => Self::BigInt,
            TyTagWire::String => Self::String,
            TyTagWire::Symbol => Self::Symbol,
            TyTagWire::Array => Self::Array,
            TyTagWire::Map => Self::Map,
            TyTagWire::Set => Self::Set,
            TyTagWire::WeakRef => Self::WeakRef,
            TyTagWire::Promise => Self::Promise,
            TyTagWire::Function => Self::Function,
            TyTagWire::Regex => Self::Regex,
            TyTagWire::Date => Self::Date,
            TyTagWire::Error => Self::Error,
            TyTagWire::PlainObject => Self::PlainObject,
            TyTagWire::OtherObject => Self::OtherObject,
            TyTagWire::Handle(h) => Self::Handle(h),
        }
    }
}

#[derive(Serialize, Deserialize)]
enum NullabilityWire {
    NonNull,
    NullOnly,
    MaybeUndefined,
    Nullable,
}

impl From<Nullability> for NullabilityWire {
    fn from(n: Nullability) -> Self {
        match n {
            Nullability::NonNull => Self::NonNull,
            Nullability::NullOnly => Self::NullOnly,
            Nullability::MaybeUndefined => Self::MaybeUndefined,
            Nullability::Nullable => Self::Nullable,
        }
    }
}

impl From<NullabilityWire> for Nullability {
    fn from(n: NullabilityWire) -> Self {
        match n {
            NullabilityWire::NonNull => Self::NonNull,
            NullabilityWire::NullOnly => Self::NullOnly,
            NullabilityWire::MaybeUndefined => Self::MaybeUndefined,
            NullabilityWire::Nullable => Self::Nullable,
        }
    }
}

#[derive(Serialize, Deserialize)]
enum CompletenessWire {
    Known,
    Any,
    Unknown,
    Unreachable,
    Assertion,
    MissingNode,
}

impl From<Completeness> for CompletenessWire {
    fn from(c: Completeness) -> Self {
        match c {
            Completeness::Known => Self::Known,
            Completeness::Any => Self::Any,
            Completeness::Unknown => Self::Unknown,
            Completeness::Unreachable => Self::Unreachable,
            Completeness::Assertion => Self::Assertion,
            Completeness::MissingNode => Self::MissingNode,
        }
    }
}

impl From<CompletenessWire> for Completeness {
    fn from(c: CompletenessWire) -> Self {
        match c {
            CompletenessWire::Known => Self::Known,
            CompletenessWire::Any => Self::Any,
            CompletenessWire::Unknown => Self::Unknown,
            CompletenessWire::Unreachable => Self::Unreachable,
            CompletenessWire::Assertion => Self::Assertion,
            CompletenessWire::MissingNode => Self::MissingNode,
        }
    }
}

#[derive(Serialize, Deserialize)]
enum LiteralWire {
    Bool(bool),
    NumberBits(u64),
    BigInt(String),
    String(String),
}

impl From<&Literal> for LiteralWire {
    fn from(l: &Literal) -> Self {
        match l {
            Literal::Bool(b) => Self::Bool(*b),
            Literal::Number(n) => Self::NumberBits(n.to_bits()),
            Literal::BigInt(s) => Self::BigInt(s.clone()),
            Literal::String(s) => Self::String(s.clone()),
        }
    }
}

impl From<LiteralWire> for Literal {
    fn from(l: LiteralWire) -> Self {
        match l {
            LiteralWire::Bool(b) => Self::Bool(b),
            LiteralWire::NumberBits(bits) => Self::Number(f64::from_bits(bits)),
            LiteralWire::BigInt(s) => Self::BigInt(s),
            LiteralWire::String(s) => Self::String(s),
        }
    }
}

#[derive(Serialize, Deserialize)]
struct OracleConfigWire {
    path: Option<String>,
    strict_null_checks: bool,
    no_unchecked_indexed_access: bool,
    exact_optional_property_types: bool,
}

#[derive(Serialize, Deserialize)]
struct TypeEvidenceWire {
    declared: Option<(TyTagWire, NullabilityWire)>,
    declaration: Option<(FileId, u32)>,
    bundled: bool,
    optional_call: bool,
    tuple_bounds: Option<(u32, Option<u32>)>,
    callee_candidates: Vec<(FileId, u32)>,
    initial_state: Option<(FileId, SpanWire)>,
    config_idx: usize,
    completeness: CompletenessWire,
    missing_reason: bool,
    tag: TyTagWire,
    nullability: NullabilityWire,
    is_any: bool,
    is_unknown: bool,
    is_never: bool,
    tuple: Option<u32>,
    literals: Vec<LiteralWire>,
    index_element_nullable: bool,
    is_contract_mutable: bool,
    callee: Option<(FileId, u32)>,
}

#[derive(Serialize, Deserialize)]
struct FrameWire {
    range: Option<(u32, u32)>,
    msg_id: String,
    msg_desc: String,
    file_path: Option<String>,
    labeled: Vec<(String, u32, u32)>,
    rule: Option<String>,
}

type FileTypesWire = (FileId, Vec<((u32, u32), TypeEvidenceWire)>);
type MethodEntryWire = ((FileId, u32), Vec<(FileId, u32)>);

#[derive(Serialize, Deserialize)]
struct AnswersWire {
    configs: Vec<OracleConfigWire>,
    types: Vec<FileTypesWire>,
    selectors: Vec<((FileId, u32), (FileId, SpanWire))>,
    methods: Vec<MethodEntryWire>,
    frames: Vec<FrameWire>,
    type_errors: Vec<(String, Vec<(u32, usize)>)>,
}

impl SavedWire {
    fn from_saved(saved: &Saved) -> Self {
        let inputs = saved
            .inputs
            .0
            .iter()
            .map(|r| ReadWire {
                path: r.path.clone(),
                op: match r.op {
                    Op::Source => OpWire::Source,
                    Op::File => OpWire::File,
                    Op::Directory => OpWire::Directory,
                    Op::Children => OpWire::Children,
                    Op::Stat => OpWire::Stat,
                    Op::Real => OpWire::Real,
                },
                answer: match &r.answer {
                    Answer::Source(st) => AnswerWire::Source(match st {
                        SourceStamp::Missing => StampWire::Missing,
                        SourceStamp::Snapshot(h) => StampWire::Snapshot(*h),
                        SourceStamp::Disk { len, mtime, hash } => {
                            StampWire::Disk { len: *len, mtime_nanos: time_to_nanos(*mtime), hash: *hash }
                        }
                    }),
                    Answer::Exists(b) => AnswerWire::Exists(*b),
                    Answer::Children(e) => AnswerWire::Children(EntriesWire {
                        files: e.files.clone(),
                        directories: e.directories.clone(),
                        symlinks: e.symlinks.as_ref().map(|s| s.iter().cloned().collect()),
                    }),
                    Answer::Stat(info) => AnswerWire::Stat(info.as_ref().map(|i| FileInfoWire {
                        name: i.name.clone(),
                        size: i.size,
                        mode: i.mode.bits(),
                        mod_time_nanos: time_to_nanos(i.mod_time),
                    })),
                    Answer::Real(s) => AnswerWire::Real(s.clone()),
                },
            })
            .collect();

        let mut configs: Vec<OracleConfigWire> = Vec::new();
        let mut config_map: HashMap<(Option<String>, bool, bool, bool), usize> = HashMap::new();
        let mut intern_cfg = |c: &OracleConfig| -> usize {
            let k = (c.path.clone(), c.strict_null_checks, c.no_unchecked_indexed_access, c.exact_optional_property_types);
            if let Some(&idx) = config_map.get(&k) {
                return idx;
            }
            let idx = configs.len();
            configs.push(OracleConfigWire {
                path: c.path.clone(),
                strict_null_checks: c.strict_null_checks,
                no_unchecked_indexed_access: c.no_unchecked_indexed_access,
                exact_optional_property_types: c.exact_optional_property_types,
            });
            config_map.insert(k, idx);
            idx
        };

        let types = saved
            .answers
            .types
            .iter()
            .map(|(&fid, spans)| {
                let items = spans
                    .iter()
                    .map(|(&span, ty)| {
                        let config_idx = intern_cfg(&ty.config);
                        (
                            span,
                            TypeEvidenceWire {
                                declared: ty.declared.map(|(t, n)| (t.into(), n.into())),
                                declaration: ty.declaration,
                                bundled: ty.bundled,
                                optional_call: ty.optional_call,
                                tuple_bounds: ty.tuple_bounds.map(|b| (b.required, b.maximum)),
                                callee_candidates: ty.callee_candidates.clone(),
                                initial_state: ty.initial_state.map(|(f, s)| (f, s.into())),
                                config_idx,
                                completeness: ty.completeness.into(),
                                missing_reason: ty.reason.is_some(),
                                tag: ty.tag.into(),
                                nullability: ty.nullability.into(),
                                is_any: ty.is_any,
                                is_unknown: ty.is_unknown,
                                is_never: ty.is_never,
                                tuple: ty.tuple,
                                literals: ty.literals.iter().map(Into::into).collect(),
                                index_element_nullable: ty.index_element_nullable,
                                is_contract_mutable: ty.is_contract_mutable,
                                callee: ty.callee,
                            },
                        )
                    })
                    .collect();
                (fid, items)
            })
            .collect();

        let selectors = saved.answers.selectors.iter().map(|(&k, &(f, s))| (k, (f, s.into()))).collect();
        let methods = saved.answers.methods.iter().map(|(&k, v)| (k, v.iter().copied().collect())).collect();
        let frames = saved
            .answers
            .frames
            .iter()
            .map(|f| FrameWire {
                range: f.range.map(|r| (r.pos, r.end)),
                msg_id: f.message.id.clone(),
                msg_desc: f.message.description.clone(),
                file_path: f.file_path.clone(),
                labeled: f.labeled_ranges.iter().map(|l| (l.label.clone(), l.range.pos, l.range.end)).collect(),
                rule: f.rule.clone(),
            })
            .collect();
        let type_errors =
            saved.answers.type_errors.iter().map(|(p, m)| (p.as_str().to_owned(), m.iter().map(|(&c, &n)| (c, n)).collect())).collect();

        Self {
            schema: CACHE_SCHEMA,
            version: env!("SLOPZERO_VERSION").to_owned(),
            key: KeyWire::from_key(&saved.key),
            inputs,
            origin_files: saved.origin_files.iter().map(|p| p.as_str().to_owned()).collect(),
            answers: AnswersWire { configs, types, selectors, methods, frames, type_errors },
        }
    }

    fn into_saved(self) -> Option<Saved> {
        let inputs = Inputs(
            self.inputs
                .into_iter()
                .map(|r| {
                    Arc::new(Read {
                        path: r.path,
                        op: match r.op {
                            OpWire::Source => Op::Source,
                            OpWire::File => Op::File,
                            OpWire::Directory => Op::Directory,
                            OpWire::Children => Op::Children,
                            OpWire::Stat => Op::Stat,
                            OpWire::Real => Op::Real,
                        },
                        answer: match r.answer {
                            AnswerWire::Source(st) => Answer::Source(match st {
                                StampWire::Missing => SourceStamp::Missing,
                                StampWire::Snapshot(h) => SourceStamp::Snapshot(h),
                                StampWire::Disk { len, mtime_nanos, hash } => {
                                    SourceStamp::Disk { len, mtime: nanos_to_time(mtime_nanos), hash }
                                }
                            }),
                            AnswerWire::Exists(b) => Answer::Exists(b),
                            AnswerWire::Children(e) => Answer::Children(Entries {
                                files: e.files,
                                directories: e.directories,
                                symlinks: e.symlinks.map(|v| v.into_iter().collect()),
                            }),
                            AnswerWire::Stat(info) => Answer::Stat(info.map(|i| FileInfo {
                                name: i.name,
                                size: i.size,
                                mode: FileMode::from_bits_retain(i.mode),
                                mod_time: nanos_to_time(i.mod_time_nanos),
                            })),
                            AnswerWire::Real(s) => Answer::Real(s),
                        },
                    })
                })
                .collect(),
        );

        let configs: Vec<Arc<OracleConfig>> = self
            .answers
            .configs
            .into_iter()
            .map(|c| {
                Arc::new(OracleConfig {
                    path: c.path,
                    strict_null_checks: c.strict_null_checks,
                    no_unchecked_indexed_access: c.no_unchecked_indexed_access,
                    exact_optional_property_types: c.exact_optional_property_types,
                })
            })
            .collect();

        let mut types = BTreeMap::new();
        for (fid, spans) in self.answers.types {
            let mut map = BTreeMap::new();
            for (span, ty) in spans {
                let config = Arc::clone(configs.get(ty.config_idx)?);
                map.insert(
                    span,
                    TypeEvidence {
                        declared: ty.declared.map(|(t, n)| (t.into(), n.into())),
                        declaration: ty.declaration,
                        bundled: ty.bundled,
                        optional_call: ty.optional_call,
                        tuple_bounds: ty.tuple_bounds.map(|(required, maximum)| TupleBounds { required, maximum }),
                        callee_candidates: ty.callee_candidates,
                        initial_state: ty.initial_state.map(|(f, s)| (f, s.into())),
                        config,
                        completeness: ty.completeness.into(),
                        reason: ty.missing_reason.then_some(MISSING_NODE_REASON),
                        tag: ty.tag.into(),
                        nullability: ty.nullability.into(),
                        is_any: ty.is_any,
                        is_unknown: ty.is_unknown,
                        is_never: ty.is_never,
                        tuple: ty.tuple,
                        literals: ty.literals.into_iter().map(Into::into).collect(),
                        index_element_nullable: ty.index_element_nullable,
                        is_contract_mutable: ty.is_contract_mutable,
                        callee: ty.callee,
                    },
                );
            }
            types.insert(fid, Arc::new(map));
        }

        let selectors = self.answers.selectors.into_iter().map(|(k, (f, s))| (k, (f, s.into()))).collect();
        let methods = self.answers.methods.into_iter().map(|(k, v)| (k, v.into_iter().collect())).collect();
        let frames = self
            .answers
            .frames
            .into_iter()
            .map(|f| Diagnostic {
                range: f.range.map(|(pos, end)| Range { pos, end }),
                message: RuleMessage { id: f.msg_id, description: f.msg_desc, help: String::new() },
                file_path: f.file_path,
                labeled_ranges: f.labeled.into_iter().map(|(label, pos, end)| LabeledRange { label, range: Range { pos, end } }).collect(),
                rule: f.rule,
                fixes: Vec::new(),
                suggestions: Vec::new(),
                category: None,
            })
            .collect();
        let type_errors = self.answers.type_errors.into_iter().map(|(p, v)| (RepoPath::new(p), v.into_iter().collect())).collect();

        Some(Saved {
            key: self.key.into_key(),
            inputs,
            origin_files: self.origin_files.into_iter().map(RepoPath::new).collect(),
            answers: Answers { types, selectors, methods, frames, type_errors },
            prepared: std::sync::OnceLock::new(),
        })
    }
}
