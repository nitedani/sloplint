//! Persistent content-addressed on-disk binary cache for compiled TypeScript (`tsrs`) projects.
//!
//! Each entry stores one `Saved` project's recorded filesystem reads (`reads::Inputs`) and
//! owned semantic/lint answers under `$XDG_CACHE_HOME/slopzero/oracle-v2/<hash>.bin` using a
//! compact little-endian binary encoding (~25x smaller and ~200x faster to load than JSON).
//! Entries are keyed by `SLOPZERO_VERSION`, repository root, tsconfig path, and `projects::Key`,
//! and are accepted on load only after `reads::matches_snapshot` proves every observed source
//! file, `node_modules` declaration, directory listing, and symlink matches the current snapshot.

use super::projects::{Answers, Key, Saved};
use super::reads::{Answer, Inputs, Op, Read};
use super::{Completeness, Literal, Nullability, SnapshotFs, SourceStamp, TupleBounds, TyTag, TypeEvidence};
use crate::finding::Span;
use crate::model::{FileId, OracleConfig, RepoPath};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{Duration, SystemTime, UNIX_EPOCH};
use tsrs_lint::protocol::{Diagnostic, LabeledRange, Range, RuleMessage};
use tsrs_vfs::{Entries, FileInfo, FileMode};
use xxhash_rust::xxh3::xxh3_128;

const MAGIC: [u8; 4] = *b"SZOC";
const CACHE_SCHEMA: u32 = 2;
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
    Some(base.join("slopzero").join("oracle-v2"))
}

fn cache_file(root: &str, tsconfig: Option<&str>, lint_only: bool, key: &Key) -> Option<PathBuf> {
    let dir = cache_dir(root)?;
    let mut w = Writer::with_capacity(4096);
    w.u32(CACHE_SCHEMA);
    w.str(env!("SLOPZERO_VERSION"));
    w.str(root);
    w.opt_str(tsconfig);
    w.bool(lint_only);
    write_key(&mut w, key);
    let hash = xxh3_128(&w.buf);
    Some(dir.join(format!("{hash:032x}.bin")))
}

pub(super) fn load(root: &str, tsconfig: Option<&str>, lint_only: bool, key: &Key, fs: &SnapshotFs) -> Option<Arc<Saved>> {
    let path = cache_file(root, tsconfig, lint_only, key)?;
    let bytes = std::fs::read(&path).ok()?;
    let saved = decode_saved(&bytes)?;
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
    let bytes = encode_saved(saved);
    let pid = std::process::id();
    let tid = xxh3_128(format!("{:?}", std::thread::current().id()).as_bytes());
    let tmp = path.with_extension(format!("tmp.{pid}.{tid:016x}"));
    if std::fs::write(&tmp, &bytes).is_ok() {
        let _ = std::fs::rename(&tmp, &path);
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
    fn u16(&mut self, v: u16) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }
    fn u32(&mut self, v: u32) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }
    fn u64(&mut self, v: u64) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }
    fn i64(&mut self, v: i64) {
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
    fn opt_time(&mut self, t: Option<SystemTime>) {
        match t.and_then(|s| s.duration_since(UNIX_EPOCH).ok()) {
            Some(d) => {
                self.u8(1);
                self.u128(d.as_nanos());
            }
            None => self.u8(0),
        }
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
    fn u16(&mut self) -> Option<u16> {
        Some(u16::from_le_bytes(self.take(2)?.try_into().ok()?))
    }
    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }
    fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }
    fn i64(&mut self) -> Option<i64> {
        Some(i64::from_le_bytes(self.take(8)?.try_into().ok()?))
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
    fn opt_time(&mut self) -> Option<Option<SystemTime>> {
        match self.u8()? {
            0 => Some(None),
            1 => {
                let v = self.u128()?;
                let secs = u64::try_from(v / 1_000_000_000).ok()?;
                let sub = (v % 1_000_000_000) as u32;
                Some(UNIX_EPOCH.checked_add(Duration::new(secs, sub)))
            }
            _ => None,
        }
    }
}

fn write_key(w: &mut Writer, k: &Key) {
    w.usize(k.group.len());
    for p in &k.group {
        w.str(p.as_str());
    }
    w.usize(k.lint_files.len());
    for p in &k.lint_files {
        w.str(p.as_str());
    }
    w.usize(k.queries.len());
    for (p, qs) in &k.queries {
        w.str(p.as_str());
        w.usize(qs.len());
        for &(a, b) in qs {
            w.u32(a);
            w.u32(b);
        }
    }
    match &k.rules {
        None => w.u8(0),
        Some(map) => {
            w.u8(1);
            w.usize(map.len());
            for (p, rs) in map {
                w.str(p.as_str());
                w.usize(rs.len());
                for r in rs {
                    w.str(r);
                }
            }
        }
    }
    w.usize(k.aliases.len());
    for (name, targets) in &k.aliases {
        w.str(name);
        match targets {
            None => w.u8(0),
            Some(ts) => {
                w.u8(1);
                w.usize(ts.len());
                for t in ts {
                    w.str(t);
                }
            }
        }
    }
}

fn read_key(r: &mut Reader<'_>) -> Option<Key> {
    let n = r.usize()?;
    let mut group = Vec::with_capacity(n);
    for _ in 0..n {
        group.push(RepoPath::new(r.str()?));
    }
    let n = r.usize()?;
    let mut lint_files = Vec::with_capacity(n);
    for _ in 0..n {
        lint_files.push(RepoPath::new(r.str()?));
    }
    let n = r.usize()?;
    let mut queries = BTreeMap::new();
    for _ in 0..n {
        let p = RepoPath::new(r.str()?);
        let qn = r.usize()?;
        let mut qs = Vec::with_capacity(qn);
        for _ in 0..qn {
            qs.push((r.u32()?, r.u32()?));
        }
        queries.insert(p, qs);
    }
    let rules = match r.u8()? {
        0 => None,
        1 => {
            let rn = r.usize()?;
            let mut map = BTreeMap::new();
            for _ in 0..rn {
                let p = RepoPath::new(r.str()?);
                let ln = r.usize()?;
                let mut rs = Vec::with_capacity(ln);
                for _ in 0..ln {
                    rs.push(r.str()?);
                }
                map.insert(p, rs);
            }
            Some(map)
        }
        _ => return None,
    };
    let n = r.usize()?;
    let mut aliases = Vec::with_capacity(n);
    for _ in 0..n {
        let name = r.str()?;
        let targets = match r.u8()? {
            0 => None,
            1 => {
                let tn = r.usize()?;
                let mut ts = Vec::with_capacity(tn);
                for _ in 0..tn {
                    ts.push(r.str()?);
                }
                Some(ts)
            }
            _ => return None,
        };
        aliases.push((name, targets));
    }
    Some(Key { group, lint_files, queries, rules, aliases })
}

fn write_tag(w: &mut Writer, t: TyTag) {
    match t {
        TyTag::Unknown => w.u8(0),
        TyTag::Undefined => w.u8(1),
        TyTag::Null => w.u8(2),
        TyTag::Bool => w.u8(3),
        TyTag::Number => w.u8(4),
        TyTag::BigInt => w.u8(5),
        TyTag::String => w.u8(6),
        TyTag::Symbol => w.u8(7),
        TyTag::Array => w.u8(8),
        TyTag::Map => w.u8(9),
        TyTag::Set => w.u8(10),
        TyTag::WeakRef => w.u8(11),
        TyTag::Promise => w.u8(12),
        TyTag::Function => w.u8(13),
        TyTag::Regex => w.u8(14),
        TyTag::Date => w.u8(15),
        TyTag::Error => w.u8(16),
        TyTag::PlainObject => w.u8(17),
        TyTag::OtherObject => w.u8(18),
        TyTag::Handle(h) => {
            w.u8(19);
            w.u16(h);
        }
    }
}

fn read_tag(r: &mut Reader<'_>) -> Option<TyTag> {
    Some(match r.u8()? {
        0 => TyTag::Unknown,
        1 => TyTag::Undefined,
        2 => TyTag::Null,
        3 => TyTag::Bool,
        4 => TyTag::Number,
        5 => TyTag::BigInt,
        6 => TyTag::String,
        7 => TyTag::Symbol,
        8 => TyTag::Array,
        9 => TyTag::Map,
        10 => TyTag::Set,
        11 => TyTag::WeakRef,
        12 => TyTag::Promise,
        13 => TyTag::Function,
        14 => TyTag::Regex,
        15 => TyTag::Date,
        16 => TyTag::Error,
        17 => TyTag::PlainObject,
        18 => TyTag::OtherObject,
        19 => TyTag::Handle(r.u16()?),
        _ => return None,
    })
}

fn encode_nullability(n: Nullability) -> u8 {
    match n {
        Nullability::NonNull => 0,
        Nullability::NullOnly => 1,
        Nullability::MaybeUndefined => 2,
        Nullability::Nullable => 3,
    }
}

fn decode_nullability(v: u8) -> Option<Nullability> {
    Some(match v {
        0 => Nullability::NonNull,
        1 => Nullability::NullOnly,
        2 => Nullability::MaybeUndefined,
        3 => Nullability::Nullable,
        _ => return None,
    })
}

fn encode_completeness(c: Completeness) -> u8 {
    match c {
        Completeness::Known => 0,
        Completeness::Any => 1,
        Completeness::Unknown => 2,
        Completeness::Unreachable => 3,
        Completeness::Assertion => 4,
        Completeness::MissingNode => 5,
    }
}

fn decode_completeness(v: u8) -> Option<Completeness> {
    Some(match v {
        0 => Completeness::Known,
        1 => Completeness::Any,
        2 => Completeness::Unknown,
        3 => Completeness::Unreachable,
        4 => Completeness::Assertion,
        5 => Completeness::MissingNode,
        _ => return None,
    })
}

fn encode_saved(saved: &Saved) -> Vec<u8> {
    let mut w = Writer::with_capacity(64 * 1024);
    w.buf.extend_from_slice(&MAGIC);
    w.u32(CACHE_SCHEMA);
    w.str(env!("SLOPZERO_VERSION"));
    write_key(&mut w, &saved.key);

    // Inputs
    w.usize(saved.inputs.0.len());
    for read in &saved.inputs.0 {
        w.str(&read.path);
        w.u8(read.op as u8);
        match &read.answer {
            Answer::Source(st) => {
                w.u8(0);
                match st {
                    SourceStamp::Missing => w.u8(0),
                    SourceStamp::Snapshot(h) => {
                        w.u8(1);
                        w.u128(*h);
                    }
                    SourceStamp::Disk { len, mtime, hash } => {
                        w.u8(2);
                        w.u64(*len);
                        w.opt_time(*mtime);
                        w.u128(*hash);
                    }
                }
            }
            Answer::Exists(b) => {
                w.u8(1);
                w.bool(*b);
            }
            Answer::Children(e) => {
                w.u8(2);
                w.usize(e.files.len());
                for f in &e.files {
                    w.str(f);
                }
                w.usize(e.directories.len());
                for d in &e.directories {
                    w.str(d);
                }
                match &e.symlinks {
                    None => w.u8(0),
                    Some(s) => {
                        w.u8(1);
                        #[allow(clippy::iter_over_hash_type)]
                        let mut sorted: Vec<&str> = s.iter().map(String::as_str).collect();
                        sorted.sort_unstable();
                        w.usize(sorted.len());
                        for k in sorted {
                            w.str(k);
                        }
                    }
                }
            }
            Answer::Stat(info) => {
                w.u8(3);
                match info {
                    None => w.u8(0),
                    Some(i) => {
                        w.u8(1);
                        w.str(&i.name);
                        w.i64(i.size);
                        w.u32(i.mode.bits());
                        w.opt_time(i.mod_time);
                    }
                }
            }
            Answer::Real(s) => {
                w.u8(4);
                w.str(s);
            }
        }
    }

    // Origin files
    w.usize(saved.origin_files.len());
    for p in saved.origin_files.iter() {
        w.str(p.as_str());
    }

    // Intern OracleConfigs
    let mut configs: Vec<&OracleConfig> = Vec::new();
    let mut cfg_map: HashMap<(Option<&str>, bool, bool, bool), u16> = HashMap::new();
    for spans in saved.answers.types.values() {
        for ty in spans.values() {
            let c = ty.config.as_ref();
            let k = (c.path.as_deref(), c.strict_null_checks, c.no_unchecked_indexed_access, c.exact_optional_property_types);
            cfg_map.entry(k).or_insert_with(|| {
                let idx = configs.len() as u16;
                configs.push(c);
                idx
            });
        }
    }
    w.usize(configs.len());
    for c in &configs {
        w.opt_str(c.path.as_deref());
        let bits = u8::from(c.strict_null_checks)
            | (u8::from(c.no_unchecked_indexed_access) << 1)
            | (u8::from(c.exact_optional_property_types) << 2);
        w.u8(bits);
    }

    // Types (ultra-compact packed encoding)
    w.usize(saved.answers.types.len());
    for (&fid, spans) in &saved.answers.types {
        w.usize(fid);
        w.usize(spans.len());
        for (&(start, end), ty) in spans.iter() {
            w.u32(start);
            w.u32(end);
            let c = ty.config.as_ref();
            let cfg_idx =
                cfg_map[&(c.path.as_deref(), c.strict_null_checks, c.no_unchecked_indexed_access, c.exact_optional_property_types)];
            w.u16(cfg_idx);
            let flags: u16 = u16::from(ty.bundled)
                | (u16::from(ty.optional_call) << 1)
                | (u16::from(ty.is_any) << 2)
                | (u16::from(ty.is_unknown) << 3)
                | (u16::from(ty.is_never) << 4)
                | (u16::from(ty.index_element_nullable) << 5)
                | (u16::from(ty.is_contract_mutable) << 6)
                | (u16::from(ty.reason.is_some()) << 7)
                | (u16::from(ty.declared.is_some()) << 8)
                | (u16::from(ty.declaration.is_some()) << 9)
                | (u16::from(ty.tuple_bounds.is_some()) << 10)
                | (u16::from(!ty.callee_candidates.is_empty()) << 11)
                | (u16::from(ty.initial_state.is_some()) << 12)
                | (u16::from(ty.tuple.is_some()) << 13)
                | (u16::from(!ty.literals.is_empty()) << 14)
                | (u16::from(ty.callee.is_some()) << 15);
            w.u16(flags);
            write_tag(&mut w, ty.tag);
            w.u8(encode_nullability(ty.nullability) | (encode_completeness(ty.completeness) << 2));
            if let Some((dt, dn)) = ty.declared {
                write_tag(&mut w, dt);
                w.u8(encode_nullability(dn));
            }
            if let Some((df, off)) = ty.declaration {
                w.usize(df);
                w.u32(off);
            }
            if let Some(tb) = ty.tuple_bounds {
                w.u32(tb.required);
                match tb.maximum {
                    Some(m) => {
                        w.u8(1);
                        w.u32(m);
                    }
                    None => w.u8(0),
                }
            }
            if !ty.callee_candidates.is_empty() {
                w.usize(ty.callee_candidates.len());
                for &(cf, off) in &ty.callee_candidates {
                    w.usize(cf);
                    w.u32(off);
                }
            }
            if let Some((sf, sp)) = ty.initial_state {
                w.usize(sf);
                w.span(sp);
            }
            if let Some(t) = ty.tuple {
                w.u32(t);
            }
            if !ty.literals.is_empty() {
                w.usize(ty.literals.len());
                for lit in &ty.literals {
                    match lit {
                        Literal::Bool(b) => {
                            w.u8(0);
                            w.bool(*b);
                        }
                        Literal::Number(n) => {
                            w.u8(1);
                            w.u64(n.to_bits());
                        }
                        Literal::BigInt(s) => {
                            w.u8(2);
                            w.str(s);
                        }
                        Literal::String(s) => {
                            w.u8(3);
                            w.str(s);
                        }
                    }
                }
            }
            if let Some((cf, off)) = ty.callee {
                w.usize(cf);
                w.u32(off);
            }
        }
    }

    // Selectors
    w.usize(saved.answers.selectors.len());
    for (&(kf, ko), &(vf, sp)) in &saved.answers.selectors {
        w.usize(kf);
        w.u32(ko);
        w.usize(vf);
        w.span(sp);
    }

    // Methods
    w.usize(saved.answers.methods.len());
    for (&(kf, ko), set) in &saved.answers.methods {
        w.usize(kf);
        w.u32(ko);
        w.usize(set.len());
        for &(mf, mo) in set {
            w.usize(mf);
            w.u32(mo);
        }
    }

    // Frames
    w.usize(saved.answers.frames.len());
    for f in &saved.answers.frames {
        match f.range {
            Some(rg) => {
                w.u8(1);
                w.u32(rg.pos);
                w.u32(rg.end);
            }
            None => w.u8(0),
        }
        w.str(&f.message.id);
        w.str(&f.message.description);
        w.opt_str(f.file_path.as_deref());
        w.opt_str(f.rule.as_deref());
        w.usize(f.labeled_ranges.len());
        for lr in &f.labeled_ranges {
            w.str(&lr.label);
            w.u32(lr.range.pos);
            w.u32(lr.range.end);
        }
    }

    // Type errors
    w.usize(saved.answers.type_errors.len());
    for (p, errs) in &saved.answers.type_errors {
        w.str(p.as_str());
        w.usize(errs.len());
        for (&code, &count) in errs {
            w.u32(code);
            w.usize(count);
        }
    }

    w.buf
}

fn decode_saved(bytes: &[u8]) -> Option<Saved> {
    let mut r = Reader::new(bytes);
    if r.take(4)? != MAGIC || r.u32()? != CACHE_SCHEMA || r.str()? != env!("SLOPZERO_VERSION") {
        return None;
    }
    let key = read_key(&mut r)?;

    let in_len = r.usize()?;
    let mut reads = Vec::with_capacity(in_len);
    for _ in 0..in_len {
        let path = r.str()?;
        let op = match r.u8()? {
            0 => Op::Source,
            1 => Op::File,
            2 => Op::Directory,
            3 => Op::Children,
            4 => Op::Stat,
            5 => Op::Real,
            _ => return None,
        };
        let answer = match r.u8()? {
            0 => Answer::Source(match r.u8()? {
                0 => SourceStamp::Missing,
                1 => SourceStamp::Snapshot(r.u128()?),
                2 => SourceStamp::Disk { len: r.u64()?, mtime: r.opt_time()?, hash: r.u128()? },
                _ => return None,
            }),
            1 => Answer::Exists(r.bool()?),
            2 => {
                let fn_len = r.usize()?;
                let mut files = Vec::with_capacity(fn_len);
                for _ in 0..fn_len {
                    files.push(r.str()?);
                }
                let dn_len = r.usize()?;
                let mut directories = Vec::with_capacity(dn_len);
                for _ in 0..dn_len {
                    directories.push(r.str()?);
                }
                let symlinks = match r.u8()? {
                    0 => None,
                    1 => {
                        let sn = r.usize()?;
                        let mut syms = Vec::with_capacity(sn);
                        for _ in 0..sn {
                            syms.push(r.str()?);
                        }
                        Some(syms.into_iter().collect())
                    }
                    _ => return None,
                };
                Answer::Children(Entries { files, directories, symlinks })
            }
            3 => Answer::Stat(match r.u8()? {
                0 => None,
                1 => Some(FileInfo { name: r.str()?, size: r.i64()?, mode: FileMode::from_bits_retain(r.u32()?), mod_time: r.opt_time()? }),
                _ => return None,
            }),
            4 => Answer::Real(r.str()?),
            _ => return None,
        };
        reads.push(Arc::new(Read { path, op, answer }));
    }

    let orig_len = r.usize()?;
    let mut origin_files = Vec::with_capacity(orig_len);
    for _ in 0..orig_len {
        origin_files.push(RepoPath::new(r.str()?));
    }

    let cfg_len = r.usize()?;
    let mut configs = Vec::with_capacity(cfg_len);
    for _ in 0..cfg_len {
        let path = r.opt_str()?;
        let bits = r.u8()?;
        configs.push(Arc::new(OracleConfig {
            path,
            strict_null_checks: (bits & 1) != 0,
            no_unchecked_indexed_access: (bits & 2) != 0,
            exact_optional_property_types: (bits & 4) != 0,
        }));
    }

    let types_len = r.usize()?;
    let mut types = BTreeMap::new();
    for _ in 0..types_len {
        let fid: FileId = r.usize()?;
        let span_len = r.usize()?;
        let mut map = BTreeMap::new();
        for _ in 0..span_len {
            let start = r.u32()?;
            let end = r.u32()?;
            let cfg_idx = r.u16()? as usize;
            let config = Arc::clone(configs.get(cfg_idx)?);
            let flags = r.u16()?;
            let tag = read_tag(&mut r)?;
            let nc = r.u8()?;
            let nullability = decode_nullability(nc & 0x03)?;
            let completeness = decode_completeness(nc >> 2)?;
            let declared = if (flags & (1 << 8)) != 0 { Some((read_tag(&mut r)?, decode_nullability(r.u8()?)?)) } else { None };
            let declaration = if (flags & (1 << 9)) != 0 { Some((r.usize()?, r.u32()?)) } else { None };
            let tuple_bounds = if (flags & (1 << 10)) != 0 {
                let required = r.u32()?;
                let maximum = match r.u8()? {
                    0 => None,
                    1 => Some(r.u32()?),
                    _ => return None,
                };
                Some(TupleBounds { required, maximum })
            } else {
                None
            };
            let callee_candidates = if (flags & (1 << 11)) != 0 {
                let cn = r.usize()?;
                let mut v = Vec::with_capacity(cn);
                for _ in 0..cn {
                    v.push((r.usize()?, r.u32()?));
                }
                v
            } else {
                Vec::new()
            };
            let initial_state = if (flags & (1 << 12)) != 0 { Some((r.usize()?, r.span()?)) } else { None };
            let tuple = if (flags & (1 << 13)) != 0 { Some(r.u32()?) } else { None };
            let literals = if (flags & (1 << 14)) != 0 {
                let ln = r.usize()?;
                let mut v = Vec::with_capacity(ln);
                for _ in 0..ln {
                    v.push(match r.u8()? {
                        0 => Literal::Bool(r.bool()?),
                        1 => Literal::Number(f64::from_bits(r.u64()?)),
                        2 => Literal::BigInt(r.str()?),
                        3 => Literal::String(r.str()?),
                        _ => return None,
                    });
                }
                v
            } else {
                Vec::new()
            };
            let callee = if (flags & (1 << 15)) != 0 { Some((r.usize()?, r.u32()?)) } else { None };
            map.insert(
                (start, end),
                TypeEvidence {
                    declared,
                    declaration,
                    bundled: (flags & 1) != 0,
                    optional_call: (flags & (1 << 1)) != 0,
                    tuple_bounds,
                    callee_candidates,
                    initial_state,
                    config,
                    completeness,
                    reason: ((flags & (1 << 7)) != 0).then_some(MISSING_NODE_REASON),
                    tag,
                    nullability,
                    is_any: (flags & (1 << 2)) != 0,
                    is_unknown: (flags & (1 << 3)) != 0,
                    is_never: (flags & (1 << 4)) != 0,
                    tuple,
                    literals,
                    index_element_nullable: (flags & (1 << 5)) != 0,
                    is_contract_mutable: (flags & (1 << 6)) != 0,
                    callee,
                },
            );
        }
        types.insert(fid, Arc::new(map));
    }

    let sel_len = r.usize()?;
    let mut selectors = BTreeMap::new();
    for _ in 0..sel_len {
        selectors.insert((r.usize()?, r.u32()?), (r.usize()?, r.span()?));
    }

    let meth_len = r.usize()?;
    let mut methods = BTreeMap::new();
    for _ in 0..meth_len {
        let k = (r.usize()?, r.u32()?);
        let sn = r.usize()?;
        let mut set = BTreeSet::new();
        for _ in 0..sn {
            set.insert((r.usize()?, r.u32()?));
        }
        methods.insert(k, set);
    }

    let fr_len = r.usize()?;
    let mut frames = Vec::with_capacity(fr_len);
    for _ in 0..fr_len {
        let range = match r.u8()? {
            0 => None,
            1 => Some(Range { pos: r.u32()?, end: r.u32()? }),
            _ => return None,
        };
        let id = r.str()?;
        let description = r.str()?;
        let file_path = r.opt_str()?;
        let rule = r.opt_str()?;
        let lr_len = r.usize()?;
        let mut labeled_ranges = Vec::with_capacity(lr_len);
        for _ in 0..lr_len {
            labeled_ranges.push(LabeledRange { label: r.str()?, range: Range { pos: r.u32()?, end: r.u32()? } });
        }
        frames.push(Diagnostic {
            range,
            message: RuleMessage { id, description, help: String::new() },
            file_path,
            labeled_ranges,
            rule,
            fixes: Vec::new(),
            suggestions: Vec::new(),
            category: None,
        });
    }

    let te_len = r.usize()?;
    let mut type_errors = BTreeMap::new();
    for _ in 0..te_len {
        let p = RepoPath::new(r.str()?);
        let en = r.usize()?;
        let mut errs = BTreeMap::new();
        for _ in 0..en {
            errs.insert(r.u32()?, r.usize()?);
        }
        type_errors.insert(p, errs);
    }

    if r.pos != r.buf.len() {
        return None;
    }
    Some(Saved {
        key,
        inputs: Inputs(reads),
        origin_files: origin_files.into(),
        answers: Answers { types, selectors, methods, frames, type_errors },
        prepared: std::sync::OnceLock::new(),
    })
}
