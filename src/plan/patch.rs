//! Compile all edits against one snapshot. Every consumer sees the same checked bytes.

use super::{Edit, ModuleId};
use crate::closure::alignment;
use crate::finding::Span;
use crate::model::{DeclId, FileId, FileKind, Program, RepoPath};
use crate::snapshot::Snapshot;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::ops::Range;
use std::sync::Arc;
use xxhash_rust::xxh3::xxh3_128;

pub(super) mod imports;
mod relocate;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FileOp {
    Create(RepoPath, Arc<str>),
    Replace(RepoPath, Range<usize>, Arc<str>),
    Rename(RepoPath, RepoPath),
    Remove(RepoPath),
}

#[derive(Clone, Debug)]
pub struct FileChange {
    pub path: RepoPath,
    pub before: Option<Arc<str>>,
    pub after: Option<Arc<str>>,
    pub unified: String,
}

#[derive(Clone, Debug, Default)]
pub struct Patch {
    pub preimage: BTreeMap<RepoPath, u128>,
    pub ops: Vec<FileOp>,
    pub mapping: BTreeMap<DeclId, RepoPath>,
    pub files: Vec<FileChange>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Blocker {
    Source(RepoPath),
    Collision(RepoPath),
    Overlap(RepoPath),
    Open(String),
    Unsupported(String),
    Regression(String),
    Oversized(String),
    NoBenefit,
}

impl Blocker {
    pub fn reason(&self) -> String {
        match self {
            Self::Source(p) => format!("missing or changed source in {p}"),
            Self::Collision(p) => format!("path or binding collision in {p}"),
            Self::Overlap(p) => format!("overlapping or invalid edit in {p}"),
            Self::Open(s) | Self::Unsupported(s) | Self::Regression(s) | Self::Oversized(s) => s.clone(),
            Self::NoBenefit => "the patched program retains the finding".into(),
        }
    }
}

type Changes = BTreeMap<RepoPath, Option<Arc<str>>>;

impl Patch {
    pub fn apply(&self, base: &Snapshot) -> Result<Snapshot, Blocker> {
        let changes = self.changes(base)?;
        for file in &self.files {
            if base.text(&file.path) != file.before.as_ref() || changes.get(&file.path) != Some(&file.after) {
                return Err(Blocker::Source(file.path.clone()));
            }
        }
        base.with_changes(&changes).map_err(Blocker::Unsupported)
    }

    fn changes(&self, base: &Snapshot) -> Result<Changes, Blocker> {
        let mut changes = Changes::new();
        let mut replaced = BTreeMap::<_, Vec<_>>::new();
        let mut added = BTreeSet::new();
        for op in &self.ops {
            let from = match op {
                FileOp::Create(..) => None,
                FileOp::Replace(p, ..) | FileOp::Remove(p) | FileOp::Rename(p, _) => Some(p),
            };
            if let Some(p) = from
                && (base.links().keys().any(|link| p == link || p.is_under(link.as_str()))
                    || base.skipped.contains(p)
                    || base.text(p).map(|s| xxh3_128(s.as_bytes())) != self.preimage.get(p).copied()
                    || !self.preimage.contains_key(p))
            {
                return Err(Blocker::Source(p.clone()));
            }
            if let FileOp::Create(to, _) | FileOp::Rename(_, to) = op {
                let name = to.as_str();
                let folded = name.to_lowercase();
                let overlaps = |other: &str| {
                    let other = other.to_lowercase();
                    let below = |p: &str, q: &str| p.strip_prefix(q).is_some_and(|tail| tail.starts_with('/'));
                    other == folded || below(&other, &folded) || below(&folded, &other)
                };
                if name.split('/').any(|s| matches!(s, "" | "." | ".."))
                    || name.contains(['\\', '\0', '\n', '\r', '\t'])
                    || base.paths().iter().chain(base.links().keys()).chain(base.skipped.iter()).any(|p| overlaps(p.as_str()))
                    || added.iter().any(|p: &String| overlaps(p))
                    || !added.insert(folded)
                {
                    return Err(Blocker::Collision(to.clone()));
                }
            }
            match op {
                FileOp::Create(p, text) => {
                    changes.insert(p.clone(), Some(text.clone()));
                }
                FileOp::Remove(p) | FileOp::Rename(p, _) => {
                    if base.links().values().any(|target| target == p || p.is_under(target.as_str())) {
                        return Err(Blocker::Source(p.clone()));
                    }
                    if changes.insert(p.clone(), None).is_some() {
                        return Err(Blocker::Overlap(p.clone()));
                    }
                    if let FileOp::Rename(_, to) = op {
                        changes.insert(to.clone(), base.text(p).cloned());
                    }
                }
                FileOp::Replace(p, range, text) => replaced.entry(p).or_default().push((range, text)),
            }
        }
        for (p, mut ops) in replaced {
            if changes.contains_key(p) {
                return Err(Blocker::Overlap(p.clone()));
            }
            ops.sort_by_key(|(r, _)| (r.start, r.end));
            let original = &base.text(p).unwrap();
            let mut out = String::new();
            let mut end = 0;
            for (r, text) in ops {
                if original.get(r.clone()).is_none() {
                    return Err(Blocker::Overlap(p.clone()));
                }
                out.push_str(original.get(end..r.start).ok_or_else(|| Blocker::Overlap(p.clone()))?);
                out.push_str(text);
                end = r.end;
            }
            out.push_str(&original[end..]);
            if out != original.as_ref() {
                changes.insert(p.clone(), Some(out.into()));
            }
        }
        Ok(changes)
    }

    #[allow(dead_code, reason = "called by patch replay, closure and output tests")]
    pub fn from_ops(base: &Snapshot, ops: Vec<FileOp>) -> Result<Self, Blocker> {
        let mut patch = Self::from_ops_lazy(base, ops)?;
        patch.ensure_unified();
        Ok(patch)
    }

    pub(super) fn from_ops_lazy(base: &Snapshot, ops: Vec<FileOp>) -> Result<Self, Blocker> {
        let mut patch = Self { ops, ..Self::default() };
        for op in &patch.ops {
            if let FileOp::Replace(p, ..) | FileOp::Remove(p) | FileOp::Rename(p, _) = op {
                let text = base.text(p).ok_or_else(|| Blocker::Source(p.clone()))?;
                patch.preimage.entry(p.clone()).or_insert_with(|| xxh3_128(text.as_bytes()));
            }
        }
        for (path, after) in patch.changes(base)? {
            let before = base.text(&path).cloned();
            patch.files.push(FileChange { path, before, after, unified: String::new() });
        }
        Ok(patch)
    }

    pub fn ensure_unified(&mut self) {
        if self.files.len() > 1 {
            use rayon::prelude::*;
            self.files.par_iter_mut().for_each(|file| {
                if file.unified.is_empty() {
                    file.unified = unified(&file.path, file.before.as_deref(), file.after.as_deref());
                }
            });
            return;
        }
        for file in &mut self.files {
            if file.unified.is_empty() {
                file.unified = unified(&file.path, file.before.as_deref(), file.after.as_deref());
            }
        }
    }

    #[allow(dead_code, reason = "called by patch replay and recheck tests")]
    pub fn between(base: &Snapshot, head: &Snapshot) -> Result<Self, Blocker> {
        let mut patch = Self::between_lazy(base, head)?;
        patch.ensure_unified();
        Ok(patch)
    }

    pub(super) fn between_lazy(base: &Snapshot, head: &Snapshot) -> Result<Self, Blocker> {
        let mut ops = Vec::new();
        let mut removed = BTreeMap::<Arc<str>, Vec<RepoPath>>::new();
        for (p, before) in base.texts() {
            match head.text(p) {
                None => removed.entry(before.clone()).or_default().push(p.clone()),
                Some(after) if after != before => ops.push(FileOp::Replace(p.clone(), 0..before.len(), after.clone())),
                _ => {}
            }
        }
        for (p, text) in head.texts().filter(|(p, _)| !base.paths().contains(*p)) {
            ops.push(match removed.get_mut(text).and_then(Vec::pop) {
                Some(old) => FileOp::Rename(old, p.clone()),
                None => FileOp::Create(p.clone(), text.clone()),
            });
        }
        ops.extend(removed.into_values().flatten().map(FileOp::Remove));
        Self::from_ops_lazy(base, ops)
    }
}

fn unified(path: &RepoPath, before: Option<&str>, after: Option<&str>) -> String {
    if before.unwrap_or_default().is_empty() && after.unwrap_or_default().is_empty() {
        // Empty files have no lines from which to form a unified hunk.
        let change = if after.is_some() { "new" } else { "deleted" };
        return format!("diff --git a/{path} b/{path}\n{change} file mode 100644\n\n");
    }
    let a: Vec<_> = before.unwrap_or_default().split_inclusive('\n').collect();
    let b: Vec<_> = after.unwrap_or_default().split_inclusive('\n').collect();
    let mut out = format!(
        "--- {}\n+++ {}\n",
        before.map_or("/dev/null".into(), |_| format!("a/{path}")),
        after.map_or("/dev/null".into(), |_| format!("b/{path}"))
    );
    let mut rows = Vec::new();
    let (mut i, mut j) = (0, 0);
    for (x, y) in alignment(&a, &b).into_iter().enumerate().filter_map(|(i, j)| Some((i, j?))).chain([(a.len(), b.len())]) {
        while i < x {
            rows.push(('-', i, j, a[i]));
            i += 1;
        }
        while j < y {
            rows.push(('+', i, j, b[j]));
            j += 1;
        }
        if x < a.len() {
            rows.push((' ', i, j, a[i]));
            i += 1;
            j += 1;
        }
    }
    let mut hunks: Vec<Range<usize>> = Vec::new();
    for (r, _) in rows.iter().enumerate().filter(|(_, r)| r.0 != ' ') {
        let context = r.saturating_sub(3)..(r + 4).min(rows.len());
        if let Some(prev) = hunks.last_mut().filter(|p| p.end >= context.start) {
            prev.end = context.end;
        } else {
            hunks.push(context);
        }
    }
    for h in hunks {
        let lines = &rows[h];
        let (_, i, j, _) = lines[0];
        let n = lines.iter().filter(|r| r.0 != '+').count();
        let m = lines.iter().filter(|r| r.0 != '-').count();
        let _ = writeln!(out, "@@ -{},{n} +{},{m} @@", i + usize::from(n > 0), j + usize::from(m > 0));
        for &(sign, _, _, line) in lines {
            out.push(sign);
            out.push_str(line);
            if !line.ends_with('\n') {
                out.push_str("\n\\ No newline at end of file\n");
            }
        }
    }
    out
}

fn range(span: Span) -> Range<usize> {
    span.start as usize..span.end as usize
}

struct Compiler<'p> {
    base: &'p Program,
    ops: Vec<FileOp>,
    paths: BTreeMap<ModuleId, RepoPath>,
    homes: BTreeMap<DeclId, ModuleId>,
    removed: BTreeSet<FileId>,
    additions: BTreeMap<ModuleId, Vec<String>>,
    imports: BTreeMap<ModuleId, BTreeSet<String>>,
}

impl<'p> Compiler<'p> {
    fn path(&self, file: ModuleId) -> &RepoPath {
        self.paths.get(&file).unwrap_or_else(|| &self.base.files[file].path)
    }

    fn source(&self, file: FileId) -> Result<&'p str, Blocker> {
        let facts = &self.base.files[file];
        if matches!(facts.kind, FileKind::Generated | FileKind::Declaration) {
            return Err(Blocker::Source(facts.path.clone()));
        }
        self.base.snapshot.text(&facts.path).map(|s| s.as_ref()).ok_or_else(|| Blocker::Source(facts.path.clone()))
    }

    fn replace(&mut self, file: FileId, r: Range<usize>, text: impl Into<Arc<str>>) -> Result<(), Blocker> {
        if self.removed.contains(&file) {
            return Ok(());
        }
        self.source(file)?;
        self.ops.push(FileOp::Replace(self.path(file).clone(), r, text.into()));
        Ok(())
    }

    fn finish(mut self) -> Result<Patch, Blocker> {
        let changed: BTreeSet<_> = self.imports.keys().chain(self.additions.keys()).copied().collect();
        for file in changed {
            let path = self.path(file).clone();
            let mut body = self.additions.remove(&file).unwrap_or_default();
            let imports = self.imports.remove(&file).unwrap_or_default();
            if file >= self.base.files.len() {
                let first = self.homes.iter().find(|(_, m)| **m == file).unwrap().0;
                let original = self.source(self.base.symbols.decls[*first].0)?;
                let nl = newline(original);
                let mut lines = imports.into_iter().collect::<Vec<_>>();
                let directives = imports::directives(original);
                if !directives.is_empty() {
                    lines.insert(0, directives.into());
                }
                if !lines.is_empty() {
                    body.insert(0, lines.join(nl));
                }
                self.ops.push(FileOp::Create(path, format!("{}{nl}", body.join(&nl.repeat(2))).into()));
            } else {
                let source = self.source(file)?;
                let nl = newline(source);
                if !imports.is_empty() {
                    let at = imports::header(source);
                    let prefix = if at > 0 && !source[..at].ends_with(['\n', '\u{feff}']) { nl } else { "" };
                    let lines = imports.into_iter().collect::<Vec<_>>().join(nl);
                    self.replace(file, at..at, format!("{prefix}{lines}{nl}"))?;
                }
                if !body.is_empty() {
                    self.replace(file, source.len()..source.len(), format!("{nl}{}{nl}", body.join(&nl.repeat(2))))?;
                }
            }
        }
        let mut patch = Patch::from_ops_lazy(&self.base.snapshot, self.ops)?;
        for (d, m) in self.homes {
            patch.mapping.insert(d, self.paths.get(&m).unwrap_or_else(|| &self.base.files[m].path).clone());
        }
        if patch.files.is_empty() {
            return Err(Blocker::NoBenefit);
        }
        Ok(patch)
    }
}

fn newline(text: &str) -> &'static str {
    if text.contains("\r\n") { "\r\n" } else { "\n" }
}

fn compiler(base: &Program) -> Compiler<'_> {
    Compiler {
        base,
        ops: Vec::new(),
        paths: BTreeMap::new(),
        homes: BTreeMap::new(),
        removed: BTreeSet::new(),
        additions: BTreeMap::new(),
        imports: BTreeMap::new(),
    }
}

/// Preserve a caller's local binding (including aliases) while replacing its
/// source. Resolve each call through the program before editing its import.
pub(super) fn forward(base: &Program, head: DeclId, end: DeclId, callers: &BTreeSet<FileId>) -> Option<Vec<Edit>> {
    use crate::model::ImportKind;
    let mut cx = compiler(base);
    let from = base.symbols.decls[head].0;
    let dest = base.symbols.decls[end].0;
    let target = base.decl(end);
    let exported = target.exports.first().map(|&i| &base.files[dest].exports[i].name);
    let mut edits = Vec::new();
    for &file in callers {
        if file == from {
            let at = base.decl(head).span.start as usize;
            let name = base.decl(head).names.first()?;
            let src = cx.source(file).ok()?;
            if dest == from {
                let local = target.names.first()?;
                if target.kind != crate::model::DeclKind::Function {
                    return None;
                }
                edits.push(Edit::Rewrite { file, span: super::syntax::span(src, at..at), text: format!("const {name} = {local};") });
            } else {
                let spec = cx.spec(file, dest);
                cx.add_import(file, &spec, exported?, name, false, false);
            }
            continue;
        }
        let mut found = false;
        for (i, imp) in base.files[file].imports.iter().enumerate() {
            if base.imports.target(file, i) != Some(from) || imp.kind != ImportKind::Static {
                continue;
            }
            let mut names = BTreeSet::new();
            for binding in cx.statement(file, i).ok()?.bindings {
                if super::demand::declared(base, file, i, &binding.name) != Some(head) {
                    continue;
                }
                if dest == file {
                    if !target.names.contains(&binding.local) {
                        return None;
                    }
                } else {
                    let spec = imports::relative(cx.path(file), cx.path(dest), &imp.specifier);
                    cx.add_import(file, &spec, exported?, &binding.local, false, false);
                }
                names.insert(binding.name);
            }
            if !names.is_empty() {
                found = true;
                cx.cut(file, i, &names).ok()?;
            }
        }
        if !found {
            return None;
        }
    }
    if !cx.ops.is_empty() || !cx.imports.is_empty() {
        for op in cx.finish().ok()?.ops {
            let FileOp::Replace(path, r, text) = op else { return None };
            let file = base.file(&path)?;
            edits.push(Edit::Rewrite { file, span: super::syntax::span(base.snapshot.text(&path)?, r), text: text.to_string() });
        }
    }
    Some(edits)
}

#[allow(dead_code, reason = "called by demand, closure and patch replay tests")]
pub fn materialize(base: &Program, edits: &[Edit]) -> Result<Patch, Blocker> {
    let mut patch = materialize_lazy(base, edits)?;
    patch.ensure_unified();
    Ok(patch)
}

pub(super) fn materialize_lazy(base: &Program, edits: &[Edit]) -> Result<Patch, Blocker> {
    let mut cx = compiler(base);
    cx.relocate(edits)?;
    for edit in edits {
        match edit {
            Edit::Rewrite { file, span, text } => cx.replace(*file, range(*span), text.as_str())?,
            Edit::Create { path, text } => cx.ops.push(FileOp::Create(path.clone(), text.as_str().into())),
            Edit::Unite { file, machine, slots, .. } => {
                // A store generator may supply one atomic rewrite of the entire machine.
                // Unite then describes the proven state reduction, without a second write.
                let machine_facts = &base.files[*file].machines[*machine];
                let atomic = edits.iter().any(|e| {
                    matches!(e,Edit::Rewrite{file:f,span,..}
                    if f==file && slots.iter().all(|i|span.contains(machine_facts.slots[*i].span)))
                });
                if !atomic {
                    cx.unite(*file, *machine, slots)?;
                }
            }
            _ => {}
        }
    }
    let patch = cx.finish()?;
    // Remove an emptied private forwarding module only when its last
    // declaration and imports have gone. The linked judge checks every user.
    let empty: BTreeSet<_> = patch
        .files
        .iter()
        .filter(|f| f.after.as_ref().is_some_and(|s| s.trim().is_empty()))
        .filter_map(|f| {
            let file = base.file(&f.path)?;
            (!base.roots.contains(&file)
                && edits.iter().any(|e| matches!(e,Edit::Delete{decls} if decls.iter().any(|&d|base.symbols.decls[d].0==file))))
            .then_some(f.path.clone())
        })
        .collect();
    if empty.is_empty() {
        return Ok(patch);
    }
    let mut ops = patch.ops;
    ops.retain(|op| !matches!(op,FileOp::Replace(path,..) if empty.contains(path)));
    ops.extend(empty.into_iter().map(FileOp::Remove));
    let mut result = Patch::from_ops_lazy(&base.snapshot, ops)?;
    result.mapping = patch.mapping;
    Ok(result)
}
