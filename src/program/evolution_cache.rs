//! Persistent binary disk cache for `evolution::trace` (`evolution-v1`).
//!
//! Two complementary layers under `$SLOPZERO_CACHE_DIR/evolution-v1` (or
//! `$XDG_CACHE_HOME/slopzero/evolution-v1` / `$HOME/.cache/slopzero/evolution-v1`):
//!
//! 1. **Per-blob summary table** (`blobs-<repo>.bin`): immutable git blob OIDs mapped to their
//!    reduced declaration summaries and function identities, so new commits only fetch and parse
//!    uncached blobs.
//! 2. **Final evolution result** (`result-<repo>-<rev>.bin`): full `Evolution` keyed by a 128-bit
//!    fingerprint of the history window and tracked head files, so warm runs with unchanged
//!    history spawn zero `git cat-file` processes and do zero historical re-parses.

use super::{Key, Reduced, Revision, State, Subjects, pkg_flags, subjects};
use crate::correspondence::Identity;
use crate::finding::Span;
use crate::history::{History, HistoryState};
use crate::model::{
    BodyShape, DecisionKind, Delta, Element, Evolution, FileFacts, Function, JsxRuntime, Lineage, Program, RepoPath, Step, Subject,
};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use xxhash_rust::xxh3::{xxh3_64, xxh3_128};

const BLOB_MAGIC: [u8; 4] = *b"SZEB";
const RESULT_MAGIC: [u8; 4] = *b"SZER";
const CACHE_SCHEMA: u32 = 1;
const MAX_CACHED_BLOBS: usize = 32_768;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct BlobKey {
    pub blob: String,
    pub ext: String,
    pub flags: u8,
}

impl BlobKey {
    pub(super) fn new(blob: &str, path: &RepoPath, jsx: JsxRuntime, released: bool) -> Self {
        Self { blob: blob.to_owned(), ext: source_ext(path), flags: pack_flags(jsx, released) }
    }
}

/// Serializable counterpart to `correspondence::Identity`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct FnIdent {
    pub anchor: String,
    pub test: Option<String>,
    pub name: Option<String>,
    pub content: u64,
    pub statements: Vec<u64>,
}

impl FnIdent {
    pub(super) fn of(function: &Function) -> Self {
        let mut statements: Vec<u64> = function.elements.iter().map(|e| e.hash).collect();
        statements.sort_unstable();
        Self {
            anchor: function.anchor.clone(),
            test: function.test.clone(),
            name: function.name.clone(),
            content: function.content,
            statements,
        }
    }

    pub(super) fn to_identity(&self) -> Identity {
        let elements = self
            .statements
            .iter()
            .map(|&hash| Element { hash, locals: Vec::new(), weighted: false, span: Span::default(), bare: 0, masks: Vec::new() })
            .collect();
        let stub = Function {
            name: self.name.clone(),
            anchor: self.anchor.clone(),
            span: Span::default(),
            content: self.content,
            class: None,
            parent: None,
            inline: false,
            top_level: false,
            exported_as: Vec::new(),
            used_as_value: false,
            test: self.test.clone(),
            statements: 0,
            cognitive: 0,
            is_async: false,
            is_generator: false,
            returns: None,
            params: Vec::new(),
            body: BodyShape::Other,
            calls: Vec::new(),
            writes: Vec::new(),
            asserts_calls: Vec::new(),
            retry_loop: false,
            throws: 0,
            warnings: 0,
            empty_returns: 0,
            invariants: Vec::new(),
            elements,
        };
        Identity::of(&stub)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct BlobSummary {
    pub subjects: Subjects,
    pub functions: Vec<FnIdent>,
}

impl BlobSummary {
    pub(super) fn of(facts: &FileFacts) -> Self {
        Self { subjects: subjects(facts), functions: facts.functions.iter().map(FnIdent::of).collect() }
    }

    pub(super) fn to_reduced(&self) -> Reduced {
        Reduced { subjects: self.subjects.clone(), functions: self.functions.iter().map(FnIdent::to_identity).collect() }
    }
}

pub(super) type BlobStore = BTreeMap<BlobKey, Option<BlobSummary>>;

pub(super) fn cache_dir(root: &Path) -> Option<PathBuf> {
    cache_dir_with(root, |k| std::env::var_os(k))
}

fn cache_dir_with(root: &Path, env: impl Fn(&str) -> Option<OsString>) -> Option<PathBuf> {
    if env("SLOPZERO_NO_CACHE").is_some_and(|v| !v.is_empty() && v != "0") {
        return None;
    }
    if let Some(dir) = env("SLOPZERO_CACHE_DIR").filter(|v| !v.is_empty()) {
        return Some(PathBuf::from(dir).join("evolution-v1"));
    }
    let tmp = std::env::temp_dir();
    if root.starts_with(&tmp) || root.starts_with("/tmp") {
        return None;
    }
    let base = env("XDG_CACHE_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .or_else(|| env("HOME").filter(|v| !v.is_empty()).map(|h| PathBuf::from(h).join(".cache")))?;
    Some(base.join("slopzero").join("evolution-v1"))
}

fn source_ext(path: &RepoPath) -> String {
    let lower = path.file_name().to_ascii_lowercase();
    for dts in [".d.ts", ".d.mts", ".d.cts"] {
        if lower.ends_with(dts) {
            return dts[1..].to_owned();
        }
    }
    match lower.rsplit_once('.') {
        Some((_, ext)) => ext.to_owned(),
        None => String::new(),
    }
}

pub(super) fn pack_flags(jsx: JsxRuntime, released: bool) -> u8 {
    let jsx_bits: u8 = match jsx {
        JsxRuntime::Classic => 0,
        JsxRuntime::Automatic => 1,
        JsxRuntime::Unknown => 2,
    };
    jsx_bits | (u8::from(released) << 2)
}

fn repo_hash(root: &Path) -> u128 {
    xxh3_128(root.to_string_lossy().as_bytes())
}

fn blobs_file(dir: &Path, root: &Path) -> PathBuf {
    dir.join(format!("blobs-{:032x}.bin", repo_hash(root)))
}

fn result_file(dir: &Path, root: &Path, rev: Option<&str>) -> PathBuf {
    let tag = match rev {
        None => "wt".to_owned(),
        Some(r) => format!("{:016x}", xxh3_64(r.as_bytes())),
    };
    dir.join(format!("result-{:032x}-{tag}.bin", repo_hash(root)))
}

pub(super) fn result_fingerprint(program: &Program, revisions: &[(usize, Vec<Revision>)]) -> Option<u128> {
    let mut w = Writer::with_capacity(4096);
    w.u32(CACHE_SCHEMA);
    w.str(env!("SLOPZERO_VERSION"));
    write_history_sig(&mut w, &program.snapshot.history);
    w.usize(program.files.len());
    w.usize(revisions.len());
    for (file, revs) in revisions {
        let path = &program.files[*file].path;
        let text = program.snapshot.text(path)?;
        let (jsx, released) = pkg_flags(&program.workspace, path);
        w.usize(*file);
        w.str(path.as_str());
        w.u128(xxh3_128(text.as_bytes()));
        w.u8(pack_flags(jsx, released));
        w.usize(revs.len());
        for rev in revs {
            let (rjsx, rrel) = pkg_flags(&program.workspace, &rev.path);
            w.usize(rev.commit);
            w.str(&rev.blob);
            w.str(rev.path.as_str());
            w.u8(pack_flags(rjsx, rrel));
        }
    }
    Some(xxh3_128(&w.buf))
}

fn write_history_sig(w: &mut Writer, history: &History) {
    w.u8(match history.state {
        HistoryState::NotGit => 0,
        HistoryState::Shallow => 1,
        HistoryState::Complete => 2,
    });
    w.usize(history.commits.len());
    for commit in &history.commits {
        w.str(&commit.sha);
        w.usize(commit.changes.len());
        for ch in &commit.changes {
            w.str(ch.path.as_str());
            w.opt_str(ch.blob.as_deref());
            w.opt_str(ch.renamed_from.as_ref().map(RepoPath::as_str));
        }
    }
}

pub(super) fn load_blobs_from_dir(dir: &Path, root: &Path) -> BlobStore {
    let path = blobs_file(dir, root);
    let Ok(bytes) = std::fs::read(&path) else {
        return BlobStore::new();
    };
    decode_blobs(&bytes).unwrap_or_default()
}

pub(super) fn store_blobs_to_dir(dir: &Path, root: &Path, store: &BlobStore, active: &BTreeSet<BlobKey>) {
    let path = blobs_file(dir, root);
    if std::fs::create_dir_all(dir).is_err() {
        return;
    }
    let bytes = encode_blobs(store, active);
    write_atomic(&path, &bytes);
}

pub(super) fn load_result_from_dir(dir: &Path, root: &Path, rev: Option<&str>, fingerprint: u128, file_count: usize) -> Option<Evolution> {
    let path = result_file(dir, root, rev);
    let bytes = std::fs::read(&path).ok()?;
    decode_result(&bytes, fingerprint, file_count)
}

pub(super) fn store_result_to_dir(dir: &Path, root: &Path, rev: Option<&str>, fingerprint: u128, evolution: &Evolution) {
    let path = result_file(dir, root, rev);
    if std::fs::create_dir_all(dir).is_err() {
        return;
    }
    let bytes = encode_result(fingerprint, evolution);
    write_atomic(&path, &bytes);
}

fn write_atomic(path: &Path, bytes: &[u8]) {
    let pid = std::process::id();
    let tid = xxh3_128(format!("{:?}", std::thread::current().id()).as_bytes());
    let tmp = path.with_extension(format!("tmp.{pid}.{tid:016x}"));
    if std::fs::write(&tmp, bytes).is_ok() {
        if std::fs::rename(&tmp, path).is_err() {
            let _ = std::fs::remove_file(&tmp);
        }
    } else {
        let _ = std::fs::remove_file(&tmp);
    }
}

struct Writer {
    buf: Vec<u8>,
}

impl Writer {
    fn with_capacity(cap: usize) -> Self {
        Self { buf: Vec::with_capacity(cap) }
    }
    fn u8(&mut self, v: u8) {
        self.buf.push(v);
    }
    fn bool(&mut self, v: bool) {
        self.buf.push(u8::from(v));
    }
    fn u32(&mut self, v: u32) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }
    fn u64(&mut self, v: u64) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }
    fn u128(&mut self, v: u128) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }
    fn usize(&mut self, v: usize) {
        self.u32(v as u32);
    }
    fn str(&mut self, s: &str) {
        self.usize(s.len());
        self.buf.extend_from_slice(s.as_bytes());
    }
    fn opt_str(&mut self, s: Option<&str>) {
        match s {
            Some(v) => {
                self.u8(1);
                self.str(v);
            }
            None => self.u8(0),
        }
    }
    fn span(&mut self, s: Span) {
        self.u32(s.start);
        self.u32(s.end);
        self.u32(s.line);
        self.u32(s.column);
    }
}

struct Reader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }
    fn remaining(&self) -> usize {
        self.buf.len().saturating_sub(self.pos)
    }
    fn count(&mut self, min_bytes_each: usize) -> Option<usize> {
        let count = self.usize()?;
        let needed = count.checked_mul(min_bytes_each)?;
        (needed <= self.remaining()).then_some(count)
    }
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let end = self.pos.checked_add(n)?;
        let slice = self.buf.get(self.pos..end)?;
        self.pos = end;
        Some(slice)
    }
    fn u8(&mut self) -> Option<u8> {
        Some(self.take(1)?[0])
    }
    fn bool(&mut self) -> Option<bool> {
        match self.u8()? {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }
    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }
    fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }
    fn u128(&mut self) -> Option<u128> {
        Some(u128::from_le_bytes(self.take(16)?.try_into().ok()?))
    }
    fn usize(&mut self) -> Option<usize> {
        Some(self.u32()? as usize)
    }
    fn str(&mut self) -> Option<String> {
        let len = self.usize()?;
        let bytes = self.take(len)?;
        std::str::from_utf8(bytes).ok().map(str::to_owned)
    }
    fn opt_str(&mut self) -> Option<Option<String>> {
        match self.u8()? {
            0 => Some(None),
            1 => Some(Some(self.str()?)),
            _ => None,
        }
    }
    fn span(&mut self) -> Option<Span> {
        Some(Span { start: self.u32()?, end: self.u32()?, line: self.u32()?, column: self.u32()? })
    }
}

fn encode_decision_kind(k: DecisionKind) -> u8 {
    match k {
        DecisionKind::Guard => 0,
        DecisionKind::Catch => 1,
        DecisionKind::Fallback => 2,
        DecisionKind::Branch => 3,
    }
}

fn decode_decision_kind(v: u8) -> Option<DecisionKind> {
    Some(match v {
        0 => DecisionKind::Guard,
        1 => DecisionKind::Catch,
        2 => DecisionKind::Fallback,
        3 => DecisionKind::Branch,
        _ => return None,
    })
}

fn write_state(w: &mut Writer, state: &State) {
    let mut flags: u8 = 0;
    if !state.decisions.is_empty() {
        flags |= 1 << 0;
    }
    if !state.cells.is_empty() {
        flags |= 1 << 1;
    }
    if !state.members.is_empty() {
        flags |= 1 << 2;
    }
    if !state.params.is_empty() {
        flags |= 1 << 3;
    }
    if !state.elements.is_empty() {
        flags |= 1 << 4;
    }
    w.u8(flags);
    w.u32(state.statements);
    w.u32(state.cognitive);
    if !state.decisions.is_empty() {
        w.usize(state.decisions.len());
        for &(kind, hash) in &state.decisions {
            w.u8(encode_decision_kind(kind));
            w.u64(hash);
        }
    }
    if !state.cells.is_empty() {
        w.usize(state.cells.len());
        for cell in &state.cells {
            w.str(cell);
        }
    }
    if !state.members.is_empty() {
        w.usize(state.members.len());
        for (name, optional) in &state.members {
            w.str(name);
            w.bool(*optional);
        }
    }
    if !state.params.is_empty() {
        w.usize(state.params.len());
        for param in &state.params {
            w.str(param);
        }
    }
    if !state.elements.is_empty() {
        w.usize(state.elements.len());
        for &hash in &state.elements {
            w.u64(hash);
        }
    }
}

fn read_state(r: &mut Reader<'_>) -> Option<State> {
    let flags = r.u8()?;
    let statements = r.u32()?;
    let cognitive = r.u32()?;
    let decisions = if (flags & (1 << 0)) != 0 {
        let n = r.count(9)?;
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            v.push((decode_decision_kind(r.u8()?)?, r.u64()?));
        }
        v
    } else {
        Vec::new()
    };
    let cells = if (flags & (1 << 1)) != 0 {
        let n = r.count(4)?;
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            v.push(r.str()?);
        }
        v
    } else {
        Vec::new()
    };
    let members = if (flags & (1 << 2)) != 0 {
        let n = r.count(5)?;
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            v.push((r.str()?, r.bool()?));
        }
        v
    } else {
        Vec::new()
    };
    let params = if (flags & (1 << 3)) != 0 {
        let n = r.count(4)?;
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            v.push(r.str()?);
        }
        v
    } else {
        Vec::new()
    };
    let elements = if (flags & (1 << 4)) != 0 {
        let n = r.count(8)?;
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            v.push(r.u64()?);
        }
        v
    } else {
        Vec::new()
    };
    Some(State { decisions, cells, members, params, elements, statements, cognitive })
}

fn encode_blobs(store: &BlobStore, active: &BTreeSet<BlobKey>) -> Vec<u8> {
    let entries: Vec<(&BlobKey, &Option<BlobSummary>)> = if store.len() <= MAX_CACHED_BLOBS {
        store.iter().collect()
    } else {
        let mut kept: Vec<(&BlobKey, &Option<BlobSummary>)> = Vec::with_capacity(MAX_CACHED_BLOBS);
        for (k, v) in store {
            if active.contains(k) {
                kept.push((k, v));
            }
        }
        for (k, v) in store {
            if kept.len() >= MAX_CACHED_BLOBS {
                break;
            }
            if !active.contains(k) {
                kept.push((k, v));
            }
        }
        kept.sort_by_key(|(a, _)| *a);
        kept
    };

    let mut w = Writer::with_capacity(entries.len().saturating_mul(256).max(1024));
    w.buf.extend_from_slice(&BLOB_MAGIC);
    w.u32(CACHE_SCHEMA);
    w.str(env!("SLOPZERO_VERSION"));
    w.usize(entries.len());
    for (key, summary) in entries {
        w.str(&key.blob);
        w.str(&key.ext);
        w.u8(key.flags);
        match summary {
            None => w.u8(0),
            Some(s) => {
                w.u8(1);
                w.usize(s.subjects.len());
                for ((kind, anchor), (state, span, function)) in &s.subjects {
                    w.u8(*kind);
                    w.str(anchor);
                    write_state(&mut w, state);
                    w.span(*span);
                    match function {
                        None => w.u8(0),
                        Some(idx) => {
                            w.u8(1);
                            w.usize(*idx);
                        }
                    }
                }
                w.usize(s.functions.len());
                for f in &s.functions {
                    w.str(&f.anchor);
                    w.opt_str(f.test.as_deref());
                    w.opt_str(f.name.as_deref());
                    w.u64(f.content);
                    w.usize(f.statements.len());
                    for &h in &f.statements {
                        w.u64(h);
                    }
                }
            }
        }
    }
    w.buf
}

fn decode_blobs(bytes: &[u8]) -> Option<BlobStore> {
    let mut r = Reader::new(bytes);
    if r.take(4)? != BLOB_MAGIC || r.u32()? != CACHE_SCHEMA || r.str()? != env!("SLOPZERO_VERSION") {
        return None;
    }
    let count = r.count(10)?;
    let mut store = BlobStore::new();
    for _ in 0..count {
        let key = BlobKey { blob: r.str()?, ext: r.str()?, flags: r.u8()? };
        let summary = match r.u8()? {
            0 => None,
            1 => {
                let subj_len = r.count(22)?;
                let mut subjects: Subjects = BTreeMap::new();
                for _ in 0..subj_len {
                    let k: Key = (r.u8()?, r.str()?);
                    let state = read_state(&mut r)?;
                    let span = r.span()?;
                    let function = match r.u8()? {
                        0 => None,
                        1 => Some(r.usize()?),
                        _ => return None,
                    };
                    subjects.insert(k, (state, span, function));
                }
                let fn_len = r.count(18)?;
                let mut functions = Vec::with_capacity(fn_len);
                for _ in 0..fn_len {
                    let anchor = r.str()?;
                    let test = r.opt_str()?;
                    let name = r.opt_str()?;
                    let content = r.u64()?;
                    let st_len = r.count(8)?;
                    let mut statements = Vec::with_capacity(st_len);
                    for _ in 0..st_len {
                        statements.push(r.u64()?);
                    }
                    functions.push(FnIdent { anchor, test, name, content, statements });
                }
                Some(BlobSummary { subjects, functions })
            }
            _ => return None,
        };
        store.insert(key, summary);
    }
    if r.pos != r.buf.len() {
        return None;
    }
    Some(store)
}

fn write_delta(w: &mut Writer, d: &Delta) {
    let mut flags: u8 = 0;
    if !d.cells.is_empty() {
        flags |= 1 << 0;
    }
    if !d.decisions.is_empty() {
        flags |= 1 << 1;
    }
    if !d.members.is_empty() {
        flags |= 1 << 2;
    }
    w.u8(flags);
    if !d.cells.is_empty() {
        w.usize(d.cells.len());
        for c in &d.cells {
            w.str(c);
        }
    }
    if !d.decisions.is_empty() {
        w.usize(d.decisions.len());
        for &(kind, hash) in &d.decisions {
            w.u8(encode_decision_kind(kind));
            w.u64(hash);
        }
    }
    if !d.members.is_empty() {
        w.usize(d.members.len());
        for (name, opt) in &d.members {
            w.str(name);
            w.bool(*opt);
        }
    }
}

fn read_delta(r: &mut Reader<'_>) -> Option<Delta> {
    let flags = r.u8()?;
    let cells = if (flags & (1 << 0)) != 0 {
        let n = r.count(4)?;
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            v.push(r.str()?);
        }
        v
    } else {
        Vec::new()
    };
    let decisions = if (flags & (1 << 1)) != 0 {
        let n = r.count(9)?;
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            v.push((decode_decision_kind(r.u8()?)?, r.u64()?));
        }
        v
    } else {
        Vec::new()
    };
    let members = if (flags & (1 << 2)) != 0 {
        let n = r.count(5)?;
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            v.push((r.str()?, r.bool()?));
        }
        v
    } else {
        Vec::new()
    };
    Some(Delta { cells, decisions, members })
}

fn encode_result(fingerprint: u128, evolution: &Evolution) -> Vec<u8> {
    let non_empty: Vec<(usize, &[Lineage])> =
        evolution.lineages.iter().enumerate().filter(|(_, ls)| !ls.is_empty()).map(|(i, ls)| (i, ls.as_slice())).collect();
    let mut w = Writer::with_capacity(4096);
    w.buf.extend_from_slice(&RESULT_MAGIC);
    w.u32(CACHE_SCHEMA);
    w.str(env!("SLOPZERO_VERSION"));
    w.u128(fingerprint);
    w.usize(evolution.blobs_read);
    w.usize(evolution.blobs_skipped);
    w.usize(evolution.lineages.len());
    w.usize(non_empty.len());
    for (file_idx, lineages) in non_empty {
        w.usize(file_idx);
        w.usize(lineages.len());
        for lineage in lineages {
            match &lineage.subject {
                Subject::Function(name) => {
                    w.u8(0);
                    w.str(name);
                }
                Subject::Component(name) => {
                    w.u8(1);
                    w.str(name);
                }
                Subject::Class(name) => {
                    w.u8(2);
                    w.str(name);
                }
                Subject::Module => w.u8(3),
                Subject::Type(name) => {
                    w.u8(4);
                    w.str(name);
                }
            }
            w.span(lineage.span);
            w.usize(lineage.steps.len());
            for step in &lineage.steps {
                w.usize(step.commit);
                write_delta(&mut w, &step.added);
                write_delta(&mut w, &step.removed);
                w.u32(step.statements);
                w.u8(step.turnover);
            }
        }
    }
    w.buf
}

fn decode_result(bytes: &[u8], expected_fingerprint: u128, expected_files: usize) -> Option<Evolution> {
    let mut r = Reader::new(bytes);
    if r.take(4)? != RESULT_MAGIC || r.u32()? != CACHE_SCHEMA || r.str()? != env!("SLOPZERO_VERSION") {
        return None;
    }
    if r.u128()? != expected_fingerprint {
        return None;
    }
    let blobs_read = r.usize()?;
    let blobs_skipped = r.usize()?;
    let file_count = r.usize()?;
    if file_count != expected_files {
        return None;
    }
    let non_empty = r.count(8)?;
    let mut lineages = vec![Vec::new(); file_count];
    for _ in 0..non_empty {
        let file_idx = r.usize()?;
        if file_idx >= file_count {
            return None;
        }
        let lin_len = r.count(21)?;
        let mut items = Vec::with_capacity(lin_len);
        for _ in 0..lin_len {
            let subject = match r.u8()? {
                0 => Subject::Function(r.str()?),
                1 => Subject::Component(r.str()?),
                2 => Subject::Class(r.str()?),
                3 => Subject::Module,
                4 => Subject::Type(r.str()?),
                _ => return None,
            };
            let span = r.span()?;
            let step_len = r.count(11)?;
            let mut steps = Vec::with_capacity(step_len);
            for _ in 0..step_len {
                let commit = r.usize()?;
                let added = read_delta(&mut r)?;
                let removed = read_delta(&mut r)?;
                let statements = r.u32()?;
                let turnover = r.u8()?;
                steps.push(Step { commit, added, removed, statements, turnover });
            }
            items.push(Lineage { subject, span, steps });
        }
        lineages[file_idx] = items;
    }
    if r.pos != r.buf.len() {
        return None;
    }
    Some(Evolution { lineages, blobs_read, blobs_skipped })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{Filters, Policy};
    use crate::history;
    use crate::snapshot::{Location, Snapshot};
    use std::process::Command;

    fn assert_evolution_eq(a: &Evolution, b: &Evolution) {
        assert_eq!(a.blobs_read, b.blobs_read, "blobs_read mismatch");
        assert_eq!(a.blobs_skipped, b.blobs_skipped, "blobs_skipped mismatch");
        assert_eq!(a.lineages.len(), b.lineages.len(), "lineages len mismatch");
        for (i, (la, lb)) in a.lineages.iter().zip(&b.lineages).enumerate() {
            assert_eq!(la.len(), lb.len(), "file {i} lineage count mismatch");
            for (xa, xb) in la.iter().zip(lb) {
                assert_eq!(xa.subject, xb.subject);
                assert_eq!(xa.span, xb.span);
                assert_eq!(xa.steps.len(), xb.steps.len());
                for (sa, sb) in xa.steps.iter().zip(&xb.steps) {
                    assert_eq!(sa.commit, sb.commit);
                    assert_eq!(sa.statements, sb.statements);
                    assert_eq!(sa.turnover, sb.turnover);
                    assert_eq!(sa.added.cells, sb.added.cells);
                    assert_eq!(sa.added.decisions, sb.added.decisions);
                    assert_eq!(sa.added.members, sb.added.members);
                    assert_eq!(sa.removed.cells, sb.removed.cells);
                    assert_eq!(sa.removed.decisions, sb.removed.decisions);
                    assert_eq!(sa.removed.members, sb.removed.members);
                }
            }
        }
    }

    fn git(dir: &Path, args: &[&str]) {
        let out = Command::new("git").current_dir(dir).args(args).output().unwrap();
        assert!(out.status.success(), "git {args:?} failed: {}", String::from_utf8_lossy(&out.stderr));
    }

    fn build_repo_with_history() -> (tempfile::TempDir, PathBuf) {
        let td = tempfile::tempdir().unwrap();
        let dir = td.path().to_path_buf();
        git(&dir, &["init", "-q", "-b", "main"]);
        git(&dir, &["config", "user.email", "test@example.com"]);
        git(&dir, &["config", "user.name", "Test"]);
        std::fs::write(dir.join("package.json"), r#"{ "name": "app", "private": true, "type": "module" }"#).unwrap();
        std::fs::create_dir_all(dir.join("src")).unwrap();

        let commit_file = |rel: &str, text: &str, msg: &str| {
            let full = dir.join(rel);
            std::fs::create_dir_all(full.parent().unwrap()).unwrap();
            std::fs::write(&full, text).unwrap();
            git(&dir, &["add", "-A"]);
            git(&dir, &["commit", "-q", "-m", msg]);
        };

        commit_file(
            "src/loader.ts",
            "export interface Config { host: string }\nlet cached = false\nexport function load(p: string) {\n  if (!p) return ''\n  return p.trim()\n}\n",
            "v1",
        );
        commit_file(
            "src/loader.ts",
            "export interface Config { host: string; port?: number }\nlet cached = false\nlet retries = 0\nexport function load(p: string) {\n  if (!p) return ''\n  if (p.length > 100) throw new Error('long')\n  return p.trim()\n}\n",
            "v2",
        );
        commit_file(
            "src/loader.ts",
            "export interface Config { host: string; port?: number; tls?: boolean }\nlet cached = false\nlet retries = 0\nexport function load(p: string) {\n  if (!p) return ''\n  if (p.length > 100) throw new Error('long')\n  if (p.includes('..')) throw new Error('bad')\n  return p.trim()\n}\n",
            "v3",
        );
        (td, dir)
    }

    fn analyze_dir(dir: &Path) -> (Program, Policy) {
        let loc = Location { root: dir.to_path_buf(), prefix: String::new(), in_git: true };
        let mut snap = Snapshot::from_worktree(&loc).unwrap();
        snap.history = history::load(dir, "HEAD", None);
        let policy = Policy::load(&snap, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let (program, _) = crate::program::build(&snap, &policy).unwrap();
        (program, policy)
    }

    #[test]
    fn cache_dir_respects_no_cache_and_overrides() {
        let repo = Path::new("/home/user/repo");
        let tmp_repo = Path::new("/tmp/ephemeral-repo");
        let env = |pairs: &[(&str, &str)]| {
            let map: BTreeMap<String, OsString> = pairs.iter().map(|(k, v)| ((*k).to_owned(), OsString::from(v))).collect();
            move |k: &str| map.get(k).cloned()
        };

        assert_eq!(cache_dir_with(repo, env(&[("SLOPZERO_NO_CACHE", "1"), ("HOME", "/home/u")])), None);
        assert_eq!(cache_dir_with(repo, env(&[("SLOPZERO_NO_CACHE", "1"), ("SLOPZERO_CACHE_DIR", "/custom/cache")])), None,);
        assert_eq!(
            cache_dir_with(repo, env(&[("SLOPZERO_NO_CACHE", "0"), ("XDG_CACHE_HOME", "/xdg")])),
            Some(PathBuf::from("/xdg/slopzero/evolution-v1")),
        );
        assert_eq!(
            cache_dir_with(tmp_repo, env(&[("XDG_CACHE_HOME", "/xdg")])),
            None,
            "temp repos must stay uncached unless SLOPZERO_CACHE_DIR is explicit"
        );
        assert_eq!(cache_dir_with(tmp_repo, env(&[("SLOPZERO_CACHE_DIR", "/explicit")])), Some(PathBuf::from("/explicit/evolution-v1")),);
        assert_eq!(cache_dir_with(repo, env(&[("HOME", "/home/u")])), Some(PathBuf::from("/home/u/.cache/slopzero/evolution-v1")),);
    }

    #[test]
    fn round_trip_matches_uncached_and_handles_new_commits_and_edits() {
        let (_repo_td, dir) = build_repo_with_history();
        let cache_td = tempfile::tempdir().unwrap();
        let cache_path = cache_td.path();

        let (program, policy) = analyze_dir(&dir);
        let uncached = super::super::trace_with_cache(&program, &policy, None, None);
        assert!(uncached.blobs_read >= 3, "expected historical blobs read, got {}", uncached.blobs_read);
        assert!(uncached.lineages.iter().any(|ls| !ls.is_empty()), "expected non-empty lineages");

        // Cold populate
        let cold = super::super::trace_with_cache(&program, &policy, None, Some(cache_path));
        assert_evolution_eq(&uncached, &cold);
        assert!(blobs_file(cache_path, &dir).exists());
        assert!(result_file(cache_path, &dir, None).exists());

        // Warm Layer 2 hit: matches uncached identically even if blobs file is deleted
        let _ = std::fs::remove_file(blobs_file(cache_path, &dir));
        let warm_result = super::super::trace_with_cache(&program, &policy, None, Some(cache_path));
        assert_evolution_eq(&uncached, &warm_result);

        // Repopulate blobs, then edit working tree file -> Layer 2 invalidates, Layer 1 serves all historical blobs
        let _ = std::fs::remove_file(result_file(cache_path, &dir, None));
        let _ = super::super::trace_with_cache(&program, &policy, None, Some(cache_path));
        let blobs_before = load_blobs_from_dir(cache_path, &dir).len();
        assert_eq!(blobs_before, 3);

        std::fs::write(
            dir.join("src/loader.ts"),
            "export interface Config { host: string; port?: number; tls?: boolean; timeout?: number }\nlet cached = false\nlet retries = 0\nexport function load(p: string) {\n  if (!p) return ''\n  if (p.length > 100) throw new Error('long')\n  if (p.includes('..')) throw new Error('bad')\n  if (p.startsWith('/')) throw new Error('abs')\n  return p.trim()\n}\n",
        )
        .unwrap();
        let (edited_prog, edited_policy) = analyze_dir(&dir);
        let uncached_edited = super::super::trace_with_cache(&edited_prog, &edited_policy, None, None);
        let cached_edited = super::super::trace_with_cache(&edited_prog, &edited_policy, None, Some(cache_path));
        assert_evolution_eq(&uncached_edited, &cached_edited);

        // Commit the edit -> 1 new blob OID added incrementally to blobs store
        git(&dir, &["add", "-A"]);
        git(&dir, &["commit", "-q", "-m", "v4"]);
        let (v4_prog, v4_policy) = analyze_dir(&dir);
        let uncached_v4 = super::super::trace_with_cache(&v4_prog, &v4_policy, None, None);
        let cached_v4 = super::super::trace_with_cache(&v4_prog, &v4_policy, None, Some(cache_path));
        assert_evolution_eq(&uncached_v4, &cached_v4);
        assert_eq!(load_blobs_from_dir(cache_path, &dir).len(), 4);

        // Rename file in git -> cached trace matches uncached across rename boundary
        git(&dir, &["mv", "src/loader.ts", "src/renamed_loader.ts"]);
        git(&dir, &["commit", "-q", "-m", "v5 rename"]);
        let (v5_prog, v5_policy) = analyze_dir(&dir);
        let uncached_v5 = super::super::trace_with_cache(&v5_prog, &v5_policy, None, None);
        let cached_v5 = super::super::trace_with_cache(&v5_prog, &v5_policy, None, Some(cache_path));
        assert_evolution_eq(&uncached_v5, &cached_v5);
    }

    #[test]
    fn corrupt_and_truncated_cache_files_recover_cleanly() {
        let (_repo_td, dir) = build_repo_with_history();
        let cache_td = tempfile::tempdir().unwrap();
        let cache_path = cache_td.path();

        let (program, policy) = analyze_dir(&dir);
        let uncached = super::super::trace_with_cache(&program, &policy, None, None);

        // Populate valid caches first
        let _ = super::super::trace_with_cache(&program, &policy, None, Some(cache_path));
        let bf = blobs_file(cache_path, &dir);
        let rf = result_file(cache_path, &dir, None);

        // 1. Corrupt both with garbage and huge length prefixes
        let mut bogus = Vec::new();
        bogus.extend_from_slice(&BLOB_MAGIC);
        bogus.extend_from_slice(&CACHE_SCHEMA.to_le_bytes());
        bogus.extend_from_slice(&(env!("SLOPZERO_VERSION").len() as u32).to_le_bytes());
        bogus.extend_from_slice(env!("SLOPZERO_VERSION").as_bytes());
        bogus.extend_from_slice(&u32::MAX.to_le_bytes()); // bogus huge count
        std::fs::write(&bf, &bogus).unwrap();
        std::fs::write(&rf, b"SZER\x01\x00\x00\x00truncated").unwrap();

        let recovered = super::super::trace_with_cache(&program, &policy, None, Some(cache_path));
        assert_evolution_eq(&uncached, &recovered);
        assert_eq!(load_blobs_from_dir(cache_path, &dir).len(), 3);

        // 2. Truncate both mid-stream
        let orig_blobs = std::fs::read(&bf).unwrap();
        let orig_res = std::fs::read(&rf).unwrap();
        std::fs::write(&bf, &orig_blobs[..orig_blobs.len() / 2]).unwrap();
        std::fs::write(&rf, &orig_res[..orig_res.len() / 2]).unwrap();

        let recovered_trunc = super::super::trace_with_cache(&program, &policy, None, Some(cache_path));
        assert_evolution_eq(&uncached, &recovered_trunc);
    }
}
