//! Persistent content-addressed binary disk cache for `MachineIndex::build_from` (`machines-v1`).
//!
//! Stores a complete serialized `MachineIndex` under `$SLOPZERO_CACHE_DIR/machines-v1/<hash>.bin`
//! (or `$XDG_CACHE_HOME/slopzero/machines-v1/<hash>.bin` / `$HOME/.cache/slopzero/machines-v1/<hash>.bin`).
//! Every `FileId` is interned by `RepoPath` so unrelated file additions/removals remap cleanly on load.

use super::participants::included;
use crate::finding::Span;
use crate::model::{FileId, FileKind, JsxRuntime, Liveness, Program, RepoPath, Resolution, SlotValue};
use crate::program::relations::{Family, MachineIndex, Owner, Participant, Protocol, UseRole};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use xxhash_rust::xxh3::{xxh3_64, xxh3_128};

const MAGIC: [u8; 4] = *b"SZMI";
const CACHE_SCHEMA: u32 = 1;

#[derive(Clone, Debug, PartialEq, Eq)]
struct FileStamp {
    path: RepoPath,
    content_hash: u128,
    flags: u8,
    resolutions_hash: u64,
}

pub(super) fn cache_dir(root: &Path) -> Option<PathBuf> {
    cache_dir_with(root, |k| std::env::var_os(k))
}

fn cache_dir_with(root: &Path, env: impl Fn(&str) -> Option<OsString>) -> Option<PathBuf> {
    if env("SLOPZERO_NO_CACHE").is_some_and(|v| !v.is_empty() && v != "0") {
        return None;
    }
    if let Some(dir) = env("SLOPZERO_CACHE_DIR").filter(|v| !v.is_empty()) {
        return Some(PathBuf::from(dir).join("machines-v1"));
    }
    let tmp = std::env::temp_dir();
    if root.starts_with(&tmp) || root.starts_with("/tmp") {
        return None;
    }
    let base = env("XDG_CACHE_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .or_else(|| env("HOME").filter(|v| !v.is_empty()).map(|h| PathBuf::from(h).join(".cache")))?;
    Some(base.join("slopzero").join("machines-v1"))
}

fn cache_file(dir: &Path, fingerprint: u128) -> PathBuf {
    dir.join(format!("{fingerprint:032x}.bin"))
}

fn pack_file_flags(kind: FileKind, liveness: Liveness, parsed: bool, jsx: JsxRuntime) -> u8 {
    let kind_bits: u8 = match kind {
        FileKind::Source => 0,
        FileKind::Test => 1,
        FileKind::Story => 2,
        FileKind::Config => 3,
        FileKind::Declaration => 4,
        FileKind::Generated => 5,
    };
    let live_bits: u8 = match liveness {
        Liveness::Production => 0,
        Liveness::TestOnly => 1,
        Liveness::Dead => 2,
        Liveness::Unknown => 3,
    };
    let jsx_bits: u8 = match jsx {
        JsxRuntime::Classic => 0,
        JsxRuntime::Automatic => 1,
        JsxRuntime::Unknown => 2,
    };
    // 3 bits kind (0..=5), 2 bits liveness (0..=3), 1 bit parsed, 2 bits jsx (0..=2) = 8 bits total.
    kind_bits | (live_bits << 3) | (u8::from(parsed) << 5) | (jsx_bits << 6)
}

fn resolutions_hash(resolutions: &[Resolution]) -> u64 {
    let mut w = Writer::with_capacity(resolutions.len().saturating_mul(24).max(32));
    w.usize(resolutions.len());
    for res in resolutions {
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
    xxh3_64(&w.buf)
}

fn file_stamp(program: &Program, path: &RepoPath) -> Option<FileStamp> {
    let fid = program.file(path)?;
    let facts = &program.files[fid];
    let text = program.snapshot.text(path)?;
    let jsx = program.workspace.package_of(path).map_or(JsxRuntime::Unknown, |p| p.jsx);
    let flags = pack_file_flags(facts.kind, program.liveness[fid], facts.parsed, jsx);
    Some(FileStamp {
        path: path.clone(),
        content_hash: xxh3_128(text.as_bytes()),
        flags,
        resolutions_hash: resolutions_hash(&program.resolutions[fid]),
    })
}

fn is_ts_or_js_config(path: &RepoPath) -> bool {
    let name = path.file_name();
    (name.starts_with("tsconfig") || name.starts_with("jsconfig")) && name.ends_with(".json")
}

fn fingerprint(
    root: &Path,
    program: &Program,
    relevant: &BTreeSet<RepoPath>,
    alias_map: &BTreeMap<String, Option<RepoPath>>,
) -> Option<u128> {
    let mut w = Writer::with_capacity(4096);
    w.u32(CACHE_SCHEMA);
    w.str(env!("SLOPZERO_VERSION"));
    w.str(&root.to_string_lossy());

    // Bare specifier alias map
    w.usize(alias_map.len());
    for (spec, target) in alias_map {
        w.str(spec);
        w.opt_str(target.as_ref().map(RepoPath::as_str));
    }

    // tsconfig / jsconfig contents in snapshot
    let configs: Vec<(&RepoPath, u128)> =
        program.snapshot.texts().filter(|(p, _)| is_ts_or_js_config(p)).map(|(p, t)| (p, xxh3_128(t.as_bytes()))).collect();
    w.usize(configs.len());
    for (p, h) in configs {
        w.str(p.as_str());
        w.u128(h);
    }

    // Script files (no import/export) or `declare global` expose declarations across files without imports.
    let has_global_scope = relevant.iter().any(|path| {
        program.file(path).is_some_and(|fid| {
            let f = &program.files[fid];
            (f.imports.is_empty() && f.exports.is_empty() && f.stars.is_empty())
                || program.snapshot.text(path).is_some_and(|t| t.contains("declare global"))
        })
    });
    w.bool(has_global_scope);

    if has_global_scope {
        let all_included: Vec<&RepoPath> = program.files.iter().filter(|f| included(f)).map(|f| &f.path).collect();
        w.usize(all_included.len());
        for path in all_included {
            write_stamp(&mut w, &file_stamp(program, path)?);
        }
    } else {
        w.usize(relevant.len());
        for path in relevant {
            write_stamp(&mut w, &file_stamp(program, path)?);
        }
    }
    Some(xxh3_128(&w.buf))
}

pub(super) fn load_from_dir(
    dir: &Path,
    program: &Program,
    relevant: &BTreeSet<RepoPath>,
    alias_map: &BTreeMap<String, Option<RepoPath>>,
) -> Option<MachineIndex> {
    let root = program.snapshot.root.as_deref()?;
    let fp = fingerprint(root, program, relevant, alias_map)?;
    let path = cache_file(dir, fp);
    let bytes = std::fs::read(&path).ok()?;
    decode(&bytes, fp, program, relevant, alias_map)
}

pub(super) fn store_to_dir(dir: &Path, program: &Program, index: &MachineIndex) {
    let Some(root) = program.snapshot.root.as_deref() else { return };
    let Some(fp) = fingerprint(root, program, &index.relevant_paths, &index.alias_map) else { return };
    let Some(bytes) = encode(fp, program, index) else { return };
    if std::fs::create_dir_all(dir).is_err() {
        return;
    }
    let path = cache_file(dir, fp);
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

fn write_stamp(w: &mut Writer, stamp: &FileStamp) {
    w.str(stamp.path.as_str());
    w.u128(stamp.content_hash);
    w.u8(stamp.flags);
    w.u64(stamp.resolutions_hash);
}

fn read_stamp(r: &mut Reader<'_>) -> Option<FileStamp> {
    Some(FileStamp { path: RepoPath::new(r.str()?), content_hash: r.u128()?, flags: r.u8()?, resolutions_hash: r.u64()? })
}

fn encode_role(role: UseRole) -> u8 {
    match role {
        UseRole::Construct => 0,
        UseRole::Read => 1,
        UseRole::Mutate => 2,
        UseRole::PassThrough => 3,
        UseRole::Invoke => 4,
        UseRole::Publish => 5,
        UseRole::Escape => 6,
    }
}

fn decode_role(v: u8) -> Option<UseRole> {
    Some(match v {
        0 => UseRole::Construct,
        1 => UseRole::Read,
        2 => UseRole::Mutate,
        3 => UseRole::PassThrough,
        4 => UseRole::Invoke,
        5 => UseRole::Publish,
        6 => UseRole::Escape,
        _ => return None,
    })
}

fn write_slot_value(w: &mut Writer, v: SlotValue) {
    match v {
        SlotValue::False => w.u8(0),
        SlotValue::True => w.u8(1),
        SlotValue::Null => w.u8(2),
        SlotValue::Set => w.u8(3),
        SlotValue::Literal(i) => {
            w.u8(4);
            w.usize(i);
        }
        SlotValue::Any => w.u8(5),
    }
}

fn read_slot_value(r: &mut Reader<'_>) -> Option<SlotValue> {
    Some(match r.u8()? {
        0 => SlotValue::False,
        1 => SlotValue::True,
        2 => SlotValue::Null,
        3 => SlotValue::Set,
        4 => SlotValue::Literal(r.usize()?),
        5 => SlotValue::Any,
        _ => return None,
    })
}

fn write_participant(w: &mut Writer, p: &Participant, file_to_idx: &BTreeMap<FileId, u32>) {
    w.u32(file_to_idx[&p.file]);
    w.span(p.span);
    w.u8(encode_role(p.role));
    w.str(&p.field);
}

fn read_participant(r: &mut Reader<'_>, remapped: &[FileId]) -> Option<Participant> {
    let idx = r.u32()? as usize;
    let file = *remapped.get(idx)?;
    let span = r.span()?;
    let role = decode_role(r.u8()?)?;
    let field = r.str()?;
    Some(Participant { file, span, role, field })
}

fn encode(fingerprint: u128, program: &Program, index: &MachineIndex) -> Option<Vec<u8>> {
    let mut extra_stamps = Vec::with_capacity(index.extra_paths.len());
    for path in &index.extra_paths {
        extra_stamps.push(file_stamp(program, path)?);
    }

    // Intern every referenced FileId by its RepoPath so FileId shifts across unrelated edits remap cleanly.
    let mut used_files = BTreeSet::new();
    for (&(file, _), family) in &index.families {
        used_files.insert(file);
        for p in &family.uses {
            used_files.insert(p.file);
        }
        for &(f, _) in &family.states {
            used_files.insert(f);
        }
    }
    for protocol in &index.protocols {
        used_files.insert(protocol.at.file);
        for obs in &protocol.observations {
            used_files.insert(obs.file);
        }
    }
    let mut path_table: Vec<&RepoPath> = Vec::with_capacity(used_files.len());
    let mut file_to_idx: BTreeMap<FileId, u32> = BTreeMap::new();
    for fid in used_files {
        let p = &program.files.get(fid)?.path;
        let idx = u32::try_from(path_table.len()).ok()?;
        path_table.push(p);
        file_to_idx.insert(fid, idx);
    }

    let mut w = Writer::with_capacity(16 * 1024);
    w.buf.extend_from_slice(&MAGIC);
    w.u32(CACHE_SCHEMA);
    w.str(env!("SLOPZERO_VERSION"));
    w.u128(fingerprint);

    // Relevant paths
    w.usize(index.relevant_paths.len());
    for p in &index.relevant_paths {
        w.str(p.as_str());
    }

    // Extra path validation stamps
    w.usize(extra_stamps.len());
    for stamp in &extra_stamps {
        write_stamp(&mut w, stamp);
    }

    // Alias map
    w.usize(index.alias_map.len());
    for (spec, target) in &index.alias_map {
        w.str(spec);
        w.opt_str(target.as_ref().map(RepoPath::as_str));
    }

    // Interned path table
    w.usize(path_table.len());
    for p in &path_table {
        w.str(p.as_str());
    }

    // Families
    w.usize(index.families.len());
    for (&(file, machine_idx), family) in &index.families {
        w.u32(file_to_idx[&file]);
        w.usize(machine_idx);
        match family.header {
            None => w.u8(0),
            Some((a, b)) => {
                w.u8(1);
                w.u32(a);
                w.u32(b);
            }
        }
        w.usize(family.guards.len());
        for (&(k0, k1), &(v0, v1)) in &family.guards {
            w.usize(k0);
            w.usize(k1);
            w.usize(v0);
            w.usize(v1);
        }
        w.usize(family.uses.len());
        for p in &family.uses {
            write_participant(&mut w, p, &file_to_idx);
        }
        w.usize(family.states.len());
        for (f, state) in &family.states {
            w.u32(file_to_idx[f]);
            w.usize(state.len());
            for &val in state {
                write_slot_value(&mut w, val);
            }
        }
    }

    // Protocols
    w.usize(index.protocols.len());
    for protocol in &index.protocols {
        w.str(&protocol.owner);
        write_participant(&mut w, &protocol.at, &file_to_idx);
        w.usize(protocol.observations.len());
        for obs in &protocol.observations {
            write_participant(&mut w, obs, &file_to_idx);
        }
        w.usize(protocol.conclusions.len());
        for c in &protocol.conclusions {
            w.str(c);
        }
    }

    Some(w.buf)
}

fn decode(
    bytes: &[u8],
    expected_fp: u128,
    program: &Program,
    expected_relevant: &BTreeSet<RepoPath>,
    expected_aliases: &BTreeMap<String, Option<RepoPath>>,
) -> Option<MachineIndex> {
    let mut r = Reader::new(bytes);
    if r.take(4)? != MAGIC || r.u32()? != CACHE_SCHEMA || r.str()? != env!("SLOPZERO_VERSION") {
        return None;
    }
    if r.u128()? != expected_fp {
        return None;
    }

    // Relevant paths
    let rel_len = r.count(4)?;
    let mut relevant_paths = BTreeSet::new();
    for _ in 0..rel_len {
        relevant_paths.insert(RepoPath::new(r.str()?));
    }
    if relevant_paths != *expected_relevant {
        return None;
    }

    // Extra path stamps
    let extra_len = r.count(29)?;
    let mut extra_paths = BTreeSet::new();
    for _ in 0..extra_len {
        let stamp = read_stamp(&mut r)?;
        if file_stamp(program, &stamp.path).as_ref() != Some(&stamp) {
            return None;
        }
        extra_paths.insert(stamp.path);
    }

    // Alias map
    let alias_len = r.count(5)?;
    let mut alias_map = BTreeMap::new();
    for _ in 0..alias_len {
        let spec = r.str()?;
        let target = r.opt_str()?.map(RepoPath::new);
        alias_map.insert(spec, target);
    }
    if alias_map != *expected_aliases {
        return None;
    }

    // Interned path table -> current FileIds
    let table_len = r.count(4)?;
    let mut remapped = Vec::with_capacity(table_len);
    for _ in 0..table_len {
        let p = RepoPath::new(r.str()?);
        let fid = program.file(&p)?;
        remapped.push(fid);
    }

    // Families
    let fam_len = r.count(21)?;
    let mut families: BTreeMap<Owner, Family> = BTreeMap::new();
    for _ in 0..fam_len {
        let file = *remapped.get(r.u32()? as usize)?;
        let machine_idx = r.usize()?;
        if machine_idx >= program.files[file].machines.len() {
            return None;
        }
        let header = match r.u8()? {
            0 => None,
            1 => Some((r.u32()?, r.u32()?)),
            _ => return None,
        };
        let guard_len = r.count(16)?;
        let mut guards = BTreeMap::new();
        for _ in 0..guard_len {
            guards.insert((r.usize()?, r.usize()?), (r.usize()?, r.usize()?));
        }
        let use_len = r.count(25)?;
        let mut uses = BTreeSet::new();
        for _ in 0..use_len {
            uses.insert(read_participant(&mut r, &remapped)?);
        }
        let state_len = r.count(8)?;
        let mut states = Vec::with_capacity(state_len);
        for _ in 0..state_len {
            let f = *remapped.get(r.u32()? as usize)?;
            let sv_len = r.count(1)?;
            let mut vals = Vec::with_capacity(sv_len);
            for _ in 0..sv_len {
                vals.push(read_slot_value(&mut r)?);
            }
            states.push((f, vals));
        }
        families.insert((file, machine_idx), Family { header, guards, uses, states });
    }

    // Protocols
    let proto_len = r.count(37)?;
    let mut protocols = Vec::with_capacity(proto_len);
    for _ in 0..proto_len {
        let owner = r.str()?;
        let at = read_participant(&mut r, &remapped)?;
        let obs_len = r.count(25)?;
        let mut observations = Vec::with_capacity(obs_len);
        for _ in 0..obs_len {
            observations.push(read_participant(&mut r, &remapped)?);
        }
        let conc_len = r.count(4)?;
        let mut conclusions = Vec::with_capacity(conc_len);
        for _ in 0..conc_len {
            conclusions.push(r.str()?);
        }
        protocols.push(Protocol { owner, at, observations, conclusions });
    }

    if r.pos != r.buf.len() {
        return None;
    }

    Some(MachineIndex { families, protocols, built: true, relevant_paths, extra_paths, alias_map, groups_cache: Default::default() })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{Filters, Policy};
    use crate::snapshot::{Location, Snapshot};

    fn assert_index_eq(a: &MachineIndex, b: &MachineIndex) {
        assert_eq!(a.built, b.built);
        assert_eq!(a.relevant_paths, b.relevant_paths);
        assert_eq!(a.extra_paths, b.extra_paths);
        assert_eq!(a.alias_map, b.alias_map);
        assert_eq!(a.families.len(), b.families.len());
        for ((oa, fa), (ob, fb)) in a.families.iter().zip(&b.families) {
            assert_eq!(oa, ob);
            assert_eq!(fa.header, fb.header);
            assert_eq!(fa.guards, fb.guards);
            assert_eq!(fa.uses, fb.uses);
            assert_eq!(fa.states, fb.states);
        }
        assert_eq!(a.protocols.len(), b.protocols.len());
        for (pa, pb) in a.protocols.iter().zip(&b.protocols) {
            assert_eq!(pa.owner, pb.owner);
            assert_eq!(pa.at, pb.at);
            assert_eq!(pa.observations, pb.observations);
            assert_eq!(pa.conclusions, pb.conclusions);
        }
    }

    fn write_files(dir: &Path, files: &[(&str, &str)]) {
        for (rel, text) in files {
            let full = dir.join(rel);
            std::fs::create_dir_all(full.parent().unwrap()).unwrap();
            std::fs::write(full, text).unwrap();
        }
    }

    fn build_program(dir: &Path) -> Program {
        let loc = Location { root: dir.to_path_buf(), prefix: String::new(), in_git: false };
        let snap = Snapshot::from_worktree(&loc).unwrap();
        let policy = Policy::load(&snap, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        crate::program::build(&snap, &policy).unwrap().0
    }

    const PKG: &str = r#"{ "name": "app", "private": true, "type": "module", "main": "src/main.ts" }"#;
    const TSCONFIG: &str = r#"{ "compilerOptions": { "strict": true, "target": "ES2022", "module": "ESNext" } }"#;
    const SENDING: &str = "export interface Sending {\n  sent?: string\n  start?: { prompt: string; title: string }\n  unsent?: string\n}\n\n\
        export async function send(sessions: string[], text: string): Promise<Sending> {\n  for (const session of sessions) {\n    \
        try {\n      await fetch(session)\n      return { sent: session }\n    } catch (error) {\n      return { unsent: String(error) }\n    }\n  }\n  \
        return { start: { prompt: text, title: 'Design' } }\n}\n";
    const GUARDED: &str = "let ready = false\nlet busy = false\nexport function start() {\n  if (ready) busy = true\n}\nexport function stop() {\n  ready = true\n  busy = false\n}\n";
    const MAIN: &str = "import { send } from './sending'\nimport { start, stop } from './guarded'\n\n\
        export async function run() {\n  start()\n  const s = await send(['a'], 'hi')\n  stop()\n  return s.sent ?? s.unsent ?? s.start?.title ?? ''\n}\n";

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
            Some(PathBuf::from("/xdg/slopzero/machines-v1")),
        );
        assert_eq!(cache_dir_with(tmp_repo, env(&[("XDG_CACHE_HOME", "/xdg")])), None);
        assert_eq!(cache_dir_with(tmp_repo, env(&[("SLOPZERO_CACHE_DIR", "/explicit")])), Some(PathBuf::from("/explicit/machines-v1")),);
        assert_eq!(cache_dir_with(repo, env(&[("HOME", "/home/u")])), Some(PathBuf::from("/home/u/.cache/slopzero/machines-v1")),);
    }

    #[test]
    fn round_trip_matches_uncached_and_remaps_file_ids_on_unrelated_additions() {
        let repo_td = tempfile::tempdir().unwrap();
        let cache_td = tempfile::tempdir().unwrap();
        let dir = repo_td.path();
        let cache = cache_td.path();

        write_files(
            dir,
            &[
                ("package.json", PKG),
                ("tsconfig.json", TSCONFIG),
                ("src/sending.ts", SENDING),
                ("src/guarded.ts", GUARDED),
                ("src/main.ts", MAIN),
            ],
        );

        let program = build_program(dir);
        let uncached = MachineIndex::build_from_with_cache(&program, None, None);
        assert!(!uncached.families.is_empty(), "expected discovered machine families");

        // Cold populate
        let cold = MachineIndex::build_from_with_cache(&program, None, Some(cache));
        assert_index_eq(&uncached, &cold);

        // Warm hit directly via load_from_dir
        let loaded = load_from_dir(cache, &program, &uncached.relevant_paths, &uncached.alias_map).expect("expected warm cache hit");
        assert_index_eq(&uncached, &loaded);

        // Add an unrelated file alphabetically BEFORE src/guarded.ts -> shifts every FileId,
        // yet the cache STILL hits and remaps every FileId to match uncached identically!
        write_files(dir, &[("src/a_unrelated.ts", "export const UNRELATED = 123\n")]);
        let shifted_prog = build_program(dir);
        let uncached_shifted = MachineIndex::build_from_with_cache(&shifted_prog, None, None);
        let cached_shifted = load_from_dir(cache, &shifted_prog, &uncached_shifted.relevant_paths, &uncached_shifted.alias_map)
            .expect("unrelated file addition must keep cache hit and remap FileIds");
        assert_index_eq(&uncached_shifted, &cached_shifted);
    }

    #[test]
    fn invalidates_on_relevant_content_and_tsconfig_changes() {
        let repo_td = tempfile::tempdir().unwrap();
        let cache_td = tempfile::tempdir().unwrap();
        let dir = repo_td.path();
        let cache = cache_td.path();

        write_files(dir, &[("package.json", PKG), ("tsconfig.json", TSCONFIG), ("src/sending.ts", SENDING), ("src/main.ts", MAIN)]);

        let prog1 = build_program(dir);
        let idx1 = MachineIndex::build_from_with_cache(&prog1, None, Some(cache));
        assert!(load_from_dir(cache, &prog1, &idx1.relevant_paths, &idx1.alias_map).is_some());

        // Modify a relevant file -> cache must miss and rebuild new result
        let mutated_main = MAIN.replace("const s = await send(['a'], 'hi')", "const s = await send(['a'], 'hi'); s.sent = 'x'");
        write_files(dir, &[("src/main.ts", &mutated_main)]);
        let prog2 = build_program(dir);
        assert!(
            load_from_dir(cache, &prog2, &idx1.relevant_paths, &idx1.alias_map).is_none(),
            "modified relevant file must invalidate cache"
        );
        let uncached2 = MachineIndex::build_from_with_cache(&prog2, None, None);
        let cached2 = MachineIndex::build_from_with_cache(&prog2, None, Some(cache));
        assert_index_eq(&uncached2, &cached2);

        // Modify tsconfig.json -> cache must miss
        write_files(
            dir,
            &[("tsconfig.json", r#"{ "compilerOptions": { "strict": true, "target": "ES2022", "module": "ESNext", "paths": {} } }"#)],
        );
        let prog3 = build_program(dir);
        assert!(
            load_from_dir(cache, &prog3, &cached2.relevant_paths, &cached2.alias_map).is_none(),
            "modified tsconfig must invalidate cache"
        );
    }

    #[test]
    fn round_trip_preserves_protocols_and_guards() {
        let repo_td = tempfile::tempdir().unwrap();
        let cache_td = tempfile::tempdir().unwrap();
        let dir = repo_td.path();
        let cache = cache_td.path();

        let pending = "const inflight = new Map<string, Promise<string>>()\n\
            export function fetchItem(key: string): Promise<string> {\n\
              const p = Promise.resolve(key).finally(() => {\n\
                inflight.delete(key)\n\
              })\n\
              inflight.set(key, p)\n\
              return p\n\
            }\n";
        let caller = "import { fetchItem } from './pending'\nexport const run = () => fetchItem('a')\n";

        write_files(
            dir,
            &[
                ("package.json", PKG),
                ("tsconfig.json", TSCONFIG),
                ("src/pending.ts", pending),
                ("src/guarded.ts", GUARDED),
                ("src/main.ts", caller),
            ],
        );

        let program = build_program(dir);
        let uncached = MachineIndex::build_from_with_cache(&program, None, None);
        assert!(!uncached.protocols.is_empty(), "expected discovered pending protocol");
        assert!(uncached.families.values().any(|f| !f.guards.is_empty()), "expected discovered guarded write");

        let cold = MachineIndex::build_from_with_cache(&program, None, Some(cache));
        assert_index_eq(&uncached, &cold);
        let warm = load_from_dir(cache, &program, &uncached.relevant_paths, &uncached.alias_map).expect("expected warm cache hit");
        assert_index_eq(&uncached, &warm);
    }

    #[test]
    fn corrupt_and_truncated_cache_files_recover_cleanly() {
        let repo_td = tempfile::tempdir().unwrap();
        let cache_td = tempfile::tempdir().unwrap();
        let dir = repo_td.path();
        let cache = cache_td.path();

        write_files(dir, &[("package.json", PKG), ("tsconfig.json", TSCONFIG), ("src/sending.ts", SENDING), ("src/main.ts", MAIN)]);

        let program = build_program(dir);
        let uncached = MachineIndex::build_from_with_cache(&program, None, None);
        let _ = MachineIndex::build_from_with_cache(&program, None, Some(cache));

        let fp = fingerprint(dir, &program, &uncached.relevant_paths, &uncached.alias_map).unwrap();
        let file = cache_file(cache, fp);
        let orig = std::fs::read(&file).unwrap();

        // 1. Corrupt with bogus huge length prefix
        let mut bogus = Vec::new();
        bogus.extend_from_slice(&MAGIC);
        bogus.extend_from_slice(&CACHE_SCHEMA.to_le_bytes());
        bogus.extend_from_slice(&(env!("SLOPZERO_VERSION").len() as u32).to_le_bytes());
        bogus.extend_from_slice(env!("SLOPZERO_VERSION").as_bytes());
        bogus.extend_from_slice(&fp.to_le_bytes());
        bogus.extend_from_slice(&u32::MAX.to_le_bytes());
        std::fs::write(&file, &bogus).unwrap();

        assert!(load_from_dir(cache, &program, &uncached.relevant_paths, &uncached.alias_map).is_none());
        let rebuilt = MachineIndex::build_from_with_cache(&program, None, Some(cache));
        assert_index_eq(&uncached, &rebuilt);
        assert!(load_from_dir(cache, &program, &uncached.relevant_paths, &uncached.alias_map).is_some());

        // 2. Truncate mid-stream
        std::fs::write(&file, &orig[..orig.len() / 2]).unwrap();
        assert!(load_from_dir(cache, &program, &uncached.relevant_paths, &uncached.alias_map).is_none());
        let rebuilt_trunc = MachineIndex::build_from_with_cache(&program, None, Some(cache));
        assert_index_eq(&uncached, &rebuilt_trunc);
        assert!(load_from_dir(cache, &program, &uncached.relevant_paths, &uncached.alias_map).is_some());
    }
}
