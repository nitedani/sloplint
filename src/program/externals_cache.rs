//! Persistent content-addressed on-disk binary cache for `node_modules` library summaries.
//!
//! Stores one `externals::Report`'s compact `LibrarySummaries` metadata, `Stats`, and
//! `ReuseKey` validation stamps under `$XDG_CACHE_HOME/slopzero/externals-v1/<hash>.bin`.
//! Accepted on load only after every resolved on-disk library file and package manifest
//! matches its `(byte_len, mtime_nanos)` stamp and every previously unresolved specifier
//! remains unresolved.

use super::externals::{DemandSig, DemandedImports, EntryPath, ReuseKey, Stats};
use crate::finding::Span;
use crate::front::library::{Disk, Edge, Runtime};
use crate::model::{
    Access, Effects, FalsySet, LibraryFile, LibraryFunction, LibrarySummaries, Mutation, MutationKind, Nullish, Origin, OuterFact,
    ParamFact, Program, PromiseFact, Protocol, RepoPath, Resolution, Restore, ReturnFact, SinkKind, SinkUse, Slot, Summary, TaintFlow,
    TaintSet, Tested, Throws, Tick, Trust, TyTag,
};
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use xxhash_rust::xxh3::{xxh3_64, xxh3_128};

const MAGIC: [u8; 4] = *b"SZEX";
const CACHE_SCHEMA: u32 = 2;

fn cache_dir(root: &Path) -> Option<PathBuf> {
    if std::env::var_os("SLOPZERO_NO_CACHE").is_some() {
        return None;
    }
    let tmp = std::env::temp_dir();
    if root.starts_with(&tmp) || root.starts_with("/tmp") {
        return None;
    }
    let base = std::env::var_os("XDG_CACHE_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").filter(|v| !v.is_empty()).map(|h| PathBuf::from(h).join(".cache")))?;
    Some(base.join("slopzero").join("externals-v1"))
}

fn cache_file(root: &Path, sigs: &[DemandSig], manifests: &[(RepoPath, u64)]) -> Option<PathBuf> {
    let dir = cache_dir(root)?;
    let mut w = Writer::with_capacity(4096);
    w.u32(CACHE_SCHEMA);
    w.str(env!("SLOPZERO_VERSION"));
    w.str(&root.to_string_lossy());
    w.usize(manifests.len());
    for (p, h) in manifests {
        w.str(p.as_str());
        w.u64(*h);
    }
    w.usize(sigs.len());
    for s in sigs {
        write_demand_sig(&mut w, s);
    }
    let hash = xxh3_128(&w.buf);
    Some(dir.join(format!("{hash:032x}.bin")))
}

struct DecodedExternals {
    stats: Stats,
    library: LibrarySummaries,
    reuse: ReuseKey,
    user_dep_hashes: Vec<(RepoPath, u64)>,
}

pub(super) struct CachedExternals {
    pub stats: Stats,
    pub library: LibrarySummaries,
    pub reuse: ReuseKey,
}

pub(super) fn load(
    program: &Program,
    sigs: &[DemandSig],
    manifests: &[(RepoPath, u64)],
    demanded_imports: &DemandedImports,
) -> Option<CachedExternals> {
    if program.snapshot.rev.is_some() {
        return None;
    }
    let root = program.snapshot.root.as_deref()?;
    let path = cache_file(root, sigs, manifests)?;
    let bytes = std::fs::read(&path).ok()?;
    let decoded = decode(&bytes, program.files.len(), program.calls.functions.len())?;
    if decoded.reuse.demands.as_slice() != sigs || decoded.reuse.manifests.as_slice() != manifests {
        return None;
    }
    for (upath, uhash) in &decoded.user_dep_hashes {
        let text = program.snapshot.text(upath)?;
        if xxh3_64(text.as_bytes()) != *uhash {
            return None;
        }
    }
    let disk_unchanged = decoded.reuse.disk_files.par_iter().all(|(p, len, mtime)| {
        let Ok(meta) = std::fs::metadata(p) else { return false };
        let Ok(mod_t) = meta.modified() else { return false };
        let Ok(dur) = mod_t.duration_since(std::time::UNIX_EPOCH) else { return false };
        meta.len() == *len && dur.as_nanos() == *mtime
    });
    if !disk_unchanged {
        return None;
    }
    if !decoded.reuse.unresolved.is_empty() {
        let mut disk = Disk::new(&program.snapshot);
        for (importer, specifier, host, edge_kind) in &decoded.reuse.unresolved {
            if disk.resolve(&root.join(importer.as_str()), specifier, *host, *edge_kind).is_some() {
                return None;
            }
        }
    }
    let mut entries: BTreeMap<(usize, usize), BTreeMap<String, usize>> = BTreeMap::new();
    for (importer, specifier, edge_kind, name, target_idx) in &decoded.reuse.entry_paths {
        let locs = demanded_imports.get(&(importer.clone(), specifier.clone(), *edge_kind, name.clone()))?;
        for &(file, import_idx) in locs {
            entries.entry((file, import_idx)).or_default().insert(name.clone(), *target_idx);
        }
    }
    let mut library = decoded.library;
    library.entries = entries;
    let mut reuse = decoded.reuse;
    reuse.root = program.snapshot.root.clone();
    reuse.rev = program.snapshot.rev.clone();
    reuse.user_file_count = program.files.len();
    reuse.user_fn_count = program.calls.functions.len();
    Some(CachedExternals { stats: decoded.stats, library, reuse })
}

pub(super) fn store(program: &Program, stats: &Stats, library: &LibrarySummaries, reuse: &ReuseKey) {
    if program.snapshot.rev.is_some() || reuse.has_user_refs {
        return;
    }
    let Some(root) = program.snapshot.root.as_deref() else { return };
    let Some(path) = cache_file(root, &reuse.demands, &reuse.manifests) else { return };
    let Some(dir) = path.parent() else { return };
    if std::fs::create_dir_all(dir).is_err() {
        return;
    }
    let mut user_dep_hashes = Vec::with_capacity(reuse.user_deps.len());
    for upath in &reuse.user_deps {
        let Some(text) = program.snapshot.text(upath) else { return };
        user_dep_hashes.push((upath.clone(), xxh3_64(text.as_bytes())));
    }
    let bytes = encode(stats, library, reuse, &user_dep_hashes);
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
    fn opt_span(&mut self, s: Option<Span>) {
        match s {
            Some(sp) => {
                self.u8(1);
                self.span(sp);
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
    fn opt_span(&mut self) -> Option<Option<Span>> {
        match self.u8()? {
            0 => Some(None),
            1 => Some(Some(self.span()?)),
            _ => None,
        }
    }
}

fn write_edge(w: &mut Writer, e: Edge) {
    w.u8(match e {
        Edge::Import => 0,
        Edge::Require => 1,
        Edge::Dynamic => 2,
        Edge::SideEffect => 3,
        Edge::Type => 4,
    });
}

fn read_edge(r: &mut Reader<'_>) -> Option<Edge> {
    Some(match r.u8()? {
        0 => Edge::Import,
        1 => Edge::Require,
        2 => Edge::Dynamic,
        3 => Edge::SideEffect,
        4 => Edge::Type,
        _ => return None,
    })
}

fn write_runtime(w: &mut Writer, rt: Runtime) {
    w.u8(match rt {
        Runtime::Node => 0,
        Runtime::Browser => 1,
    });
}

fn read_runtime(r: &mut Reader<'_>) -> Option<Runtime> {
    Some(match r.u8()? {
        0 => Runtime::Node,
        1 => Runtime::Browser,
        _ => return None,
    })
}

fn write_resolution(w: &mut Writer, res: &Resolution) {
    match res {
        Resolution::File(p) => {
            w.u8(0);
            w.str(p.as_str());
        }
        Resolution::Asset => w.u8(1),
        Resolution::External(s) => {
            w.u8(2);
            w.str(s);
        }
        Resolution::Builtin => w.u8(3),
        Resolution::Unresolved => w.u8(4),
    }
}

fn read_resolution(r: &mut Reader<'_>) -> Option<Resolution> {
    Some(match r.u8()? {
        0 => Resolution::File(RepoPath::new(r.str()?)),
        1 => Resolution::Asset,
        2 => Resolution::External(r.str()?),
        3 => Resolution::Builtin,
        4 => Resolution::Unresolved,
        _ => return None,
    })
}

fn write_demand_sig(w: &mut Writer, s: &DemandSig) {
    w.str(s.importer.as_str());
    w.str(&s.specifier);
    write_edge(w, s.edge_kind);
    write_runtime(w, s.conditions);
    w.usize(s.export_path.len());
    for p in &s.export_path {
        w.str(p);
    }
    write_resolution(w, &s.resolution);
}

fn read_demand_sig(r: &mut Reader<'_>) -> Option<DemandSig> {
    let importer = RepoPath::new(r.str()?);
    let specifier = r.str()?;
    let edge_kind = read_edge(r)?;
    let conditions = read_runtime(r)?;
    let ep_len = r.usize()?;
    let mut export_path = Vec::with_capacity(ep_len);
    for _ in 0..ep_len {
        export_path.push(r.str()?);
    }
    let resolution = read_resolution(r)?;
    Some(DemandSig { importer, specifier, edge_kind, conditions, export_path, resolution })
}

fn write_tag(w: &mut Writer, tag: TyTag) {
    match tag {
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

fn write_param(w: &mut Writer, p: &ParamFact) {
    let mut flags: u16 = 0;
    if p.escapes.returned {
        flags |= 1 << 0;
    }
    if p.escapes.stored {
        flags |= 1 << 1;
    }
    if p.escapes.captured {
        flags |= 1 << 2;
    }
    if p.invoked.now {
        flags |= 1 << 3;
    }
    if p.invoked.later {
        flags |= 1 << 4;
    }
    if p.invoked.result_dropped {
        flags |= 1 << 5;
    }
    if p.settles {
        flags |= 1 << 6;
    }
    if p.tested.truthy {
        flags |= 1 << 7;
    }
    if p.tested.nullish {
        flags |= 1 << 8;
    }
    if p.tested.identity {
        flags |= 1 << 9;
    }
    if p.tested.key {
        flags |= 1 << 10;
    }
    if p.deref {
        flags |= 1 << 11;
    }
    if p.mutates.kind != MutationKind::None || !p.mutates.path.is_empty() || p.mutates.span.is_some() {
        flags |= 1 << 12;
    }
    if p.flows.survives.0 != 0 || p.flows.sanitized != 0 {
        flags |= 1 << 13;
    }
    if !p.sinks.is_empty() {
        flags |= 1 << 14;
    }
    if p.releases.is_some() {
        flags |= 1 << 15;
    }
    w.u16(flags);
    if (flags & (1 << 12)) != 0 {
        w.u8(match p.mutates.kind {
            MutationKind::None => 0,
            MutationKind::Appends => 1,
            MutationKind::Reorders => 2,
            MutationKind::Writes => 3,
        });
        w.usize(p.mutates.path.len());
        for seg in &p.mutates.path {
            w.str(seg);
        }
        w.opt_span(p.mutates.span);
    }
    if (flags & (1 << 13)) != 0 {
        w.u8(p.flows.survives.0);
        w.u16(p.flows.sanitized);
    }
    if (flags & (1 << 14)) != 0 {
        w.usize(p.sinks.len());
        for s in &p.sinks {
            w.u8(match s.kind {
                SinkKind::Shell => 0,
                SinkKind::Code => 1,
                SinkKind::Html => 2,
                SinkKind::FsPath => 3,
                SinkKind::Fetch => 4,
                SinkKind::Pattern => 5,
            });
            w.u8(s.context);
            match s.contract {
                None => w.u8(0),
                Some((lo, hi)) => {
                    w.u8(1);
                    w.u64(lo.to_bits());
                    w.u64(hi.to_bits());
                }
            }
            w.span(s.span);
        }
    }
    if let Some(proto) = p.releases {
        w.u16(proto.0);
    }
}

fn read_param(r: &mut Reader<'_>) -> Option<ParamFact> {
    let flags = r.u16()?;
    let mutates = if (flags & (1 << 12)) != 0 {
        let kind = match r.u8()? {
            0 => MutationKind::None,
            1 => MutationKind::Appends,
            2 => MutationKind::Reorders,
            3 => MutationKind::Writes,
            _ => return None,
        };
        let n = r.usize()?;
        let mut path = Vec::with_capacity(n);
        for _ in 0..n {
            path.push(r.str()?);
        }
        let span = r.opt_span()?;
        Mutation { kind, path, span }
    } else {
        Mutation::default()
    };
    let flows =
        if (flags & (1 << 13)) != 0 { TaintFlow { survives: TaintSet(r.u8()?), sanitized: r.u16()? } } else { TaintFlow::default() };
    let sinks = if (flags & (1 << 14)) != 0 {
        let n = r.usize()?;
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            let kind = match r.u8()? {
                0 => SinkKind::Shell,
                1 => SinkKind::Code,
                2 => SinkKind::Html,
                3 => SinkKind::FsPath,
                4 => SinkKind::Fetch,
                5 => SinkKind::Pattern,
                _ => return None,
            };
            let context = r.u8()?;
            let contract = match r.u8()? {
                0 => None,
                1 => Some((f64::from_bits(r.u64()?), f64::from_bits(r.u64()?))),
                _ => return None,
            };
            let span = r.span()?;
            v.push(SinkUse { kind, context, contract, span });
        }
        v
    } else {
        Vec::new()
    };
    let releases = if (flags & (1 << 15)) != 0 { Some(Protocol(r.u16()?)) } else { None };
    Some(ParamFact {
        mutates,
        escapes: crate::model::Escape {
            returned: (flags & (1 << 0)) != 0,
            stored: (flags & (1 << 1)) != 0,
            captured: (flags & (1 << 2)) != 0,
        },
        invoked: crate::model::Invoked {
            now: (flags & (1 << 3)) != 0,
            later: (flags & (1 << 4)) != 0,
            result_dropped: (flags & (1 << 5)) != 0,
        },
        flows,
        sinks,
        releases,
        settles: (flags & (1 << 6)) != 0,
        tested: Tested {
            truthy: (flags & (1 << 7)) != 0,
            nullish: (flags & (1 << 8)) != 0,
            identity: (flags & (1 << 9)) != 0,
            key: (flags & (1 << 10)) != 0,
        },
        deref: (flags & (1 << 11)) != 0,
    })
}

fn write_summary(w: &mut Writer, s: &Summary, user_file_count: usize, user_fn_count: usize) {
    let default_ret = s.ret == ReturnFact::default();
    let default_this = s.this == ParamFact::default();
    let mut flags: u8 = 0;
    if s.forwards_to.is_some() {
        flags |= 1 << 0;
    }
    if !s.params.is_empty() {
        flags |= 1 << 1;
    }
    if !default_this {
        flags |= 1 << 2;
    }
    if !default_ret {
        flags |= 1 << 3;
    }
    if !s.outer.is_empty() {
        flags |= 1 << 4;
    }
    let trust_bits: u8 = match s.trust {
        Trust::Exact => 0,
        Trust::Truncated => 1,
        Trust::Opaque => 2,
    };
    flags |= trust_bits << 5;
    w.u8(flags);
    w.u32(s.effects.bits());
    match s.throws {
        Throws::Never => w.u8(0),
        Throws::May { sync, rejects, errors_only } => {
            w.u8(1 | (u8::from(sync) << 1) | (u8::from(rejects) << 2) | (u8::from(errors_only) << 3));
        }
    }
    if let Some(to) = s.forwards_to {
        w.usize(to - user_fn_count);
    }
    if !s.params.is_empty() {
        w.usize(s.params.len());
        for p in &s.params {
            write_param(w, p);
        }
    }
    if !default_this {
        write_param(w, &s.this);
    }
    if !default_ret {
        write_tag(w, s.ret.tag);
        w.opt_span(s.ret.nullish.null);
        w.opt_span(s.ret.nullish.undefined);
        w.opt_span(s.ret.falsy.empty_string);
        w.opt_span(s.ret.falsy.zero);
        w.opt_span(s.ret.falsy.nan);
        w.opt_span(s.ret.falsy.r#false);
        match s.ret.origin {
            Origin::Unknown => w.u8(0),
            Origin::Fresh => w.u8(1),
            Origin::Param(i) => {
                w.u8(2);
                w.u8(i);
            }
            Origin::ParamField(i) => {
                w.u8(3);
                w.u8(i);
            }
            Origin::WideParam { index, field } => {
                w.u8(4);
                w.usize(index);
                w.bool(field);
            }
            Origin::Outer => w.u8(5),
            Origin::Caught => w.u8(6),
            Origin::Mixed => w.u8(7),
        }
        w.u8(s.ret.taint.0);
        match s.ret.acquires {
            None => w.u8(0),
            Some(p) => {
                w.u8(1);
                w.u16(p.0);
            }
        }
        w.bool(s.ret.disposer);
        w.u8(match s.ret.promise {
            PromiseFact::NotAPromise => 0,
            PromiseFact::Settles => 1,
            PromiseFact::MayReject => 2,
        });
    }
    if !s.outer.is_empty() {
        w.usize(s.outer.len());
        for o in &s.outer {
            w.usize(o.file - user_file_count);
            match &o.slot {
                Slot::Module(a) => {
                    w.u8(0);
                    w.u32(*a);
                }
                Slot::Captured { function, local } => {
                    w.u8(1);
                    w.usize(*function);
                    w.u32(*local);
                }
                Slot::Global(a) => {
                    w.u8(2);
                    w.u32(*a);
                }
                Slot::Import { import, name } => {
                    w.u8(3);
                    w.usize(*import);
                    w.u32(*name);
                }
            }
            w.u8(match o.access {
                Access::Read => 0,
                Access::Write => 1,
                Access::ReadWrite => 2,
            });
            match o.from_param {
                None => w.u8(0),
                Some(i) => {
                    w.u8(1);
                    w.usize(i);
                }
            }
            w.u8(match o.tick {
                Tick::Same => 0,
                Tick::AfterAwait => 1,
            });
        }
    }
}

fn read_summary(r: &mut Reader<'_>, user_file_count: usize, user_fn_count: usize) -> Option<Summary> {
    let flags = r.u8()?;
    let trust = match (flags >> 5) & 0x3 {
        0 => Trust::Exact,
        1 => Trust::Truncated,
        2 => Trust::Opaque,
        _ => return None,
    };
    let effects = Effects::from_bits(r.u32()?);
    let tb = r.u8()?;
    let throws =
        if (tb & 1) == 0 { Throws::Never } else { Throws::May { sync: (tb & 2) != 0, rejects: (tb & 4) != 0, errors_only: (tb & 8) != 0 } };
    let forwards_to = if (flags & (1 << 0)) != 0 { Some(user_fn_count + r.usize()?) } else { None };
    let params = if (flags & (1 << 1)) != 0 {
        let n = r.usize()?;
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            v.push(read_param(r)?);
        }
        v
    } else {
        Vec::new()
    };
    let this = if (flags & (1 << 2)) != 0 { read_param(r)? } else { ParamFact::default() };
    let ret = if (flags & (1 << 3)) != 0 {
        let tag = read_tag(r)?;
        let nullish = Nullish { null: r.opt_span()?, undefined: r.opt_span()? };
        let falsy = FalsySet { empty_string: r.opt_span()?, zero: r.opt_span()?, nan: r.opt_span()?, r#false: r.opt_span()? };
        let origin = match r.u8()? {
            0 => Origin::Unknown,
            1 => Origin::Fresh,
            2 => Origin::Param(r.u8()?),
            3 => Origin::ParamField(r.u8()?),
            4 => Origin::WideParam { index: r.usize()?, field: r.bool()? },
            5 => Origin::Outer,
            6 => Origin::Caught,
            7 => Origin::Mixed,
            _ => return None,
        };
        let taint = TaintSet(r.u8()?);
        let acquires = match r.u8()? {
            0 => None,
            1 => Some(Protocol(r.u16()?)),
            _ => return None,
        };
        let disposer = r.bool()?;
        let promise = match r.u8()? {
            0 => PromiseFact::NotAPromise,
            1 => PromiseFact::Settles,
            2 => PromiseFact::MayReject,
            _ => return None,
        };
        ReturnFact { tag, nullish, falsy, origin, taint, acquires, disposer, promise }
    } else {
        ReturnFact::default()
    };
    let outer = if (flags & (1 << 4)) != 0 {
        let n = r.usize()?;
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            let file = user_file_count + r.usize()?;
            let slot = match r.u8()? {
                0 => Slot::Module(r.u32()?),
                1 => Slot::Captured { function: r.usize()?, local: r.u32()? },
                2 => Slot::Global(r.u32()?),
                3 => Slot::Import { import: r.usize()?, name: r.u32()? },
                _ => return None,
            };
            let access = match r.u8()? {
                0 => Access::Read,
                1 => Access::Write,
                2 => Access::ReadWrite,
                _ => return None,
            };
            let from_param = match r.u8()? {
                0 => None,
                1 => Some(r.usize()?),
                _ => return None,
            };
            let tick = match r.u8()? {
                0 => Tick::Same,
                1 => Tick::AfterAwait,
                _ => return None,
            };
            v.push(OuterFact { file, slot, access, from_param, tick, restored: Restore::Never });
        }
        v
    } else {
        Vec::new()
    };
    Some(Summary { effects, forwards_to, params, this, ret, outer, throws, trust })
}

fn encode(stats: &Stats, library: &LibrarySummaries, reuse: &ReuseKey, user_dep_hashes: &[(RepoPath, u64)]) -> Vec<u8> {
    let mut w = Writer::with_capacity(256 * 1024);
    w.buf.extend_from_slice(&MAGIC);
    w.u32(CACHE_SCHEMA);
    w.str(env!("SLOPZERO_VERSION"));

    // Stats
    w.usize(stats.requested);
    w.usize(stats.resolved);
    w.usize(stats.parsed);
    w.usize(stats.reached);
    w.usize(stats.partially_answered);
    w.usize(stats.exact);
    w.usize(stats.open);
    w.usize(stats.builtin_model);

    // Library counters
    w.u32(library.demanded);
    w.u32(library.summarized);
    w.u32(library.packages_demanded);
    w.u32(library.packages_summarized);
    w.u32(library.files_loaded);
    w.bool(library.truncated);

    // Library files
    w.usize(library.files.len());
    for file in &library.files {
        w.str(file.path.as_str());
        w.usize(file.functions.len());
        for f in &file.functions {
            let bits = u8::from(f.is_async) | (u8::from(f.has_flow) << 1) | (u8::from(f.returns_value) << 2);
            w.u8(bits);
            w.opt_str(f.name.as_deref());
            w.str(&f.label);
            w.span(f.span);
        }
    }

    // Functions index
    w.usize(library.functions.len());
    for &(file_idx, fn_idx) in &library.functions {
        w.usize(file_idx);
        w.usize(fn_idx);
    }

    // Summaries (normalized relative to user_file_count/user_fn_count)
    w.usize(library.summaries.len());
    for s in &library.summaries {
        write_summary(&mut w, s, reuse.user_file_count, reuse.user_fn_count);
    }

    // ReuseKey fields
    w.usize(reuse.demands.len());
    for d in &reuse.demands {
        write_demand_sig(&mut w, d);
    }
    w.usize(reuse.manifests.len());
    for (p, h) in &reuse.manifests {
        w.str(p.as_str());
        w.u64(*h);
    }
    w.usize(reuse.disk_files.len());
    for (p, len, mtime) in &reuse.disk_files {
        w.str(&p.to_string_lossy());
        w.u64(*len);
        w.u128(*mtime);
    }
    w.usize(reuse.unresolved.len());
    for (imp, spec, rt, edge) in &reuse.unresolved {
        w.str(imp.as_str());
        w.str(spec);
        write_runtime(&mut w, *rt);
        write_edge(&mut w, *edge);
    }
    w.usize(reuse.entry_paths.len());
    for (imp, spec, edge, name, target) in &reuse.entry_paths {
        w.str(imp.as_str());
        w.str(spec);
        write_edge(&mut w, *edge);
        w.str(name);
        w.usize(*target);
    }
    w.bool(reuse.lib_touches_user);
    w.usize(user_dep_hashes.len());
    for (p, h) in user_dep_hashes {
        w.str(p.as_str());
        w.u64(*h);
    }
    w.buf
}

fn decode(bytes: &[u8], user_file_count: usize, user_fn_count: usize) -> Option<DecodedExternals> {
    let mut r = Reader::new(bytes);
    if r.take(4)? != MAGIC {
        return None;
    }
    if r.u32()? != CACHE_SCHEMA {
        return None;
    }
    if r.str()? != env!("SLOPZERO_VERSION") {
        return None;
    }

    let stats = Stats {
        requested: r.usize()?,
        resolved: r.usize()?,
        parsed: r.usize()?,
        reached: r.usize()?,
        partially_answered: r.usize()?,
        exact: r.usize()?,
        open: r.usize()?,
        builtin_model: r.usize()?,
    };

    let demanded = r.u32()?;
    let summarized = r.u32()?;
    let packages_demanded = r.u32()?;
    let packages_summarized = r.u32()?;
    let files_loaded = r.u32()?;
    let truncated = r.bool()?;

    let file_len = r.usize()?;
    let mut files = Vec::with_capacity(file_len);
    for _ in 0..file_len {
        let path = RepoPath::new(r.str()?);
        let fn_len = r.usize()?;
        let mut functions = Vec::with_capacity(fn_len);
        for _ in 0..fn_len {
            let bits = r.u8()?;
            let name = r.opt_str()?;
            let label = r.str()?;
            let span = r.span()?;
            functions.push(LibraryFunction {
                name,
                label,
                span,
                is_async: (bits & 1) != 0,
                has_flow: (bits & 2) != 0,
                returns_value: (bits & 4) != 0,
            });
        }
        files.push(LibraryFile { path, functions });
    }

    let fns_len = r.usize()?;
    let mut functions = Vec::with_capacity(fns_len);
    for _ in 0..fns_len {
        functions.push((r.usize()?, r.usize()?));
    }

    let sum_len = r.usize()?;
    let mut summaries = Vec::with_capacity(sum_len);
    for _ in 0..sum_len {
        summaries.push(read_summary(&mut r, user_file_count, user_fn_count)?);
    }

    let dem_len = r.usize()?;
    let mut demands = Vec::with_capacity(dem_len);
    for _ in 0..dem_len {
        demands.push(read_demand_sig(&mut r)?);
    }

    let man_len = r.usize()?;
    let mut manifests = Vec::with_capacity(man_len);
    for _ in 0..man_len {
        manifests.push((RepoPath::new(r.str()?), r.u64()?));
    }

    let disk_len = r.usize()?;
    let mut disk_files = Vec::with_capacity(disk_len);
    for _ in 0..disk_len {
        disk_files.push((PathBuf::from(r.str()?), r.u64()?, r.u128()?));
    }

    let unres_len = r.usize()?;
    let mut unresolved = Vec::with_capacity(unres_len);
    for _ in 0..unres_len {
        unresolved.push((RepoPath::new(r.str()?), r.str()?, read_runtime(&mut r)?, read_edge(&mut r)?));
    }

    let ep_len = r.usize()?;
    let mut entry_paths: Vec<EntryPath> = Vec::with_capacity(ep_len);
    for _ in 0..ep_len {
        entry_paths.push((RepoPath::new(r.str()?), r.str()?, read_edge(&mut r)?, r.str()?, r.usize()?));
    }

    let lib_touches_user = r.bool()?;
    let ud_len = r.usize()?;
    let mut user_dep_hashes = Vec::with_capacity(ud_len);
    let mut user_deps = BTreeSet::new();
    for _ in 0..ud_len {
        let p = RepoPath::new(r.str()?);
        let h = r.u64()?;
        user_deps.insert(p.clone());
        user_dep_hashes.push((p, h));
    }

    if r.pos != r.buf.len() {
        return None;
    }

    Some(DecodedExternals {
        stats,
        library: LibrarySummaries {
            files,
            functions,
            summaries,
            entries: BTreeMap::new(),
            demanded,
            summarized,
            packages_demanded,
            packages_summarized,
            files_loaded,
            truncated,
        },
        reuse: ReuseKey {
            root: None,
            rev: None,
            demands,
            manifests,
            disk_files,
            unresolved,
            lib_touches_user,
            user_deps,
            user_file_count,
            user_fn_count,
            entry_paths,
            has_user_refs: false,
        },
        user_dep_hashes,
    })
}
