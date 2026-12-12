//! Which file and which top-level declaration of one program is which of another's, so a finding
//! can follow the code it reports through a rename or a move.

use crate::finding::{Finding, MODULE_ANCHOR};
use crate::model::{DeclId, FileId, Program, RepoPath};
use std::collections::{BTreeMap, BTreeSet};

pub struct Correspondence<'p> {
    before: &'p Program,
    after: &'p Program,
    /// Per path of `before`, its path in `after`.
    files: BTreeMap<&'p RepoPath, &'p RepoPath>,
    /// Per declaration of `before`, its declaration in `after`.
    decls: BTreeMap<DeclId, DeclId>,
    /// The declarations of `after` with a counterpart.
    paired: BTreeSet<DeclId>,
}

impl<'p> Correspondence<'p> {
    /// Files by path, then by text. Declarations by name inside corresponding files, then anywhere by
    /// content, then by a name only one declaration on each side still has, then inside
    /// corresponding files by shared statements. Then a file left over corresponds to the file
    /// that took most of its declarations.
    pub fn between(before: &'p Program, after: &'p Program) -> Self {
        let (old, new) = (before.snapshot.paths(), after.snapshot.paths());
        let mut files: BTreeMap<&RepoPath, &RepoPath> = old.intersection(new).map(|p| (p, p)).collect();
        let mut added: BTreeSet<&RepoPath> = new.difference(old).collect();
        let hash = |text: &str| xxhash_rust::xxh3::xxh3_64(text.as_bytes());
        let mut by_text: BTreeMap<u64, Vec<&RepoPath>> = BTreeMap::new();
        for path in added.iter().rev() {
            if let Some(text) = after.snapshot.text(path) {
                by_text.entry(hash(text)).or_default().push(path);
            }
        }
        for path in old.difference(new) {
            let text = before.snapshot.text(path);
            let moved = text.and_then(|t| by_text.get_mut(&hash(t))).and_then(|ps| ps.pop());
            if let Some(moved) = moved.filter(|m| after.snapshot.text(m) == text) {
                added.remove(moved);
                files.insert(path, moved);
            }
        }
        let decls = Decls::new(before, after).pair(&files);
        let mut taken: BTreeMap<&RepoPath, BTreeMap<&RepoPath, usize>> = BTreeMap::new();
        for (&a, &b) in &decls {
            let (from, to) = (&before.files[before.symbols.decls[a].0].path, &after.files[after.symbols.decls[b].0].path);
            if !files.contains_key(from) && added.contains(to) {
                *taken.entry(from).or_default().entry(to).or_default() += 1;
            }
        }
        for (from, targets) in taken {
            let total = before.file(from).map_or(0, |f| before.decls_of(f).len());
            let best = targets.into_iter().filter(|(to, _)| added.contains(to)).max_by_key(|(_, n)| *n);
            if let Some((to, _)) = best.filter(|(_, n)| 2 * n >= total) {
                added.remove(to);
                files.insert(from, to);
            }
        }
        let paired = decls.values().copied().collect();
        Correspondence { before, after, files, decls, paired }
    }

    /// Whether `old`, a finding of `before`, and `new`, a finding of `after`, are about the same
    /// declaration, or else sit in corresponding files, where code moves between declarations and
    /// module level, unless `new`'s declaration replaced `old`'s: one is gone, the other is new.
    pub fn corresponds(&self, old: &Finding, new: &Finding) -> bool {
        let (a, b) = (decl(self.before, old), decl(self.after, new));
        if let (Some(a), Some(b)) = (a, b)
            && self.decls.get(&a) == Some(&b)
        {
            return true;
        }
        let replaced = a.is_some_and(|a| !self.decls.contains_key(&a)) && b.is_some_and(|b| !self.paired.contains(&b));
        self.files.get(&old.path) == Some(&&new.path) && !replaced
    }
}

/// The top-level declaration around a finding with a declaration in its anchor.
fn decl(program: &Program, finding: &Finding) -> Option<DeclId> {
    let file = program.file(&finding.path).filter(|_| finding.anchor != MODULE_ANCHOR)?;
    program.decls_of(file).find(|d| program.decl(*d).span.contains(finding.span))
}

/// The declarations of both sides still without a counterpart.
struct Decls<'p> {
    before: &'p Program,
    after: &'p Program,
    old: BTreeSet<DeclId>,
    new: BTreeSet<DeclId>,
    pairs: BTreeMap<DeclId, DeclId>,
}

impl<'p> Decls<'p> {
    fn new(before: &'p Program, after: &'p Program) -> Self {
        let (old, new) = ((0..before.symbols.decls.len()).collect(), (0..after.symbols.decls.len()).collect());
        Decls { before, after, old, new, pairs: BTreeMap::new() }
    }

    fn pair(mut self, files: &BTreeMap<&RepoPath, &RepoPath>) -> BTreeMap<DeclId, DeclId> {
        for (from, to) in files {
            let (Some(a), Some(b)) = (self.before.file(from), self.after.file(to)) else { continue };
            // An overload signature shares its implementation's name; the implementation holds the code.
            let named = |program: &Program, d: DeclId| {
                let decl = program.decl(d);
                (!decl.names.is_empty()).then(|| (decl.names.clone(), decl.function.is_some()))
            };
            self.match_by(self.before.decls_of(a).collect(), self.after.decls_of(b).collect(), named);
        }
        let (old, new) = (self.old.iter().copied().collect(), self.new.iter().copied().collect());
        self.match_by(old, new, |p, d| Some(content(p, d)));
        let unique = |program: &'p Program, ids: &BTreeSet<DeclId>| {
            let mut count: BTreeMap<&'p [String], usize> = BTreeMap::new();
            for d in ids {
                *count.entry(&program.decl(*d).names[..]).or_default() += 1;
            }
            count.into_iter().filter(|(names, n)| !names.is_empty() && *n == 1).map(|(names, _)| names.to_vec()).collect::<BTreeSet<_>>()
        };
        let both: BTreeSet<Vec<String>> = unique(self.before, &self.old).intersection(&unique(self.after, &self.new)).cloned().collect();
        let (old, new) = (self.old.iter().copied().collect(), self.new.iter().copied().collect());
        self.match_by(old, new, |p, d| Some(p.decl(d).names.clone()).filter(|n| both.contains(n)));
        for (from, to) in files {
            let (Some(a), Some(b)) = (self.before.file(from), self.after.file(to)) else { continue };
            self.match_by_statements(a, b);
        }
        self.pairs
    }

    /// Pairs the functions of two corresponding files left over, renamed and edited, that share at
    /// least half of their statements, each with the one it shares the most with.
    fn match_by_statements(&mut self, a: FileId, b: FileId) {
        let statements = |program: &Program, d: DeclId| {
            let (file, index) = program.symbols.decls[d];
            let facts = &program.files[file];
            let mut hashes: Vec<u64> =
                facts.decls[index].function.map_or(Vec::new(), |f| facts.functions[f].elements.iter().map(|e| e.hash).collect());
            hashes.sort_unstable();
            hashes
        };
        let news: Vec<(DeclId, Vec<u64>)> =
            self.after.decls_of(b).filter(|d| self.new.contains(d)).map(|d| (d, statements(self.after, d))).collect();
        for old in self.before.decls_of(a).filter(|d| self.old.contains(d)).collect::<Vec<_>>() {
            let mine = statements(self.before, old);
            let best = news
                .iter()
                .filter(|(d, theirs)| self.new.contains(d) && !theirs.is_empty())
                .map(|(d, theirs)| (shared(&mine, theirs), mine.len().max(theirs.len()), *d))
                .filter(|(common, total, _)| *common > 0 && 2 * common >= *total)
                .max_by_key(|(common, _, d)| (*common, std::cmp::Reverse(*d)));
            if let Some((_, _, new)) = best {
                self.old.remove(&old);
                self.new.remove(&new);
                self.pairs.insert(old, new);
            }
        }
    }

    /// Pairs each unpaired declaration of `old` with the first unpaired one of `new` of the same key.
    fn match_by<K: Ord>(&mut self, old: Vec<DeclId>, new: Vec<DeclId>, key: impl Fn(&Program, DeclId) -> Option<K>) {
        let mut by_key: BTreeMap<K, Vec<DeclId>> = BTreeMap::new();
        for d in new.into_iter().rev().filter(|d| self.new.contains(d)) {
            if let Some(k) = key(self.after, d) {
                by_key.entry(k).or_default().push(d);
            }
        }
        for a in old {
            if !self.old.contains(&a) {
                continue;
            }
            let Some(b) = key(self.before, a).and_then(|k| by_key.get_mut(&k)).and_then(Vec::pop) else { continue };
            self.old.remove(&a);
            self.new.remove(&b);
            self.pairs.insert(a, b);
        }
    }
}

/// How many items two sorted lists have in common, repeats counted.
fn shared(a: &[u64], b: &[u64]) -> usize {
    let (mut i, mut j, mut n) = (0, 0, 0);
    while i < a.len() && j < b.len() {
        match a[i].cmp(&b[j]) {
            std::cmp::Ordering::Less => i += 1,
            std::cmp::Ordering::Greater => j += 1,
            std::cmp::Ordering::Equal => (i, j, n) = (i + 1, j + 1, n + 1),
        }
    }
    n
}

/// A function's normalized hash, which ignores its own name and local names; else the text.
fn content(program: &Program, d: DeclId) -> u64 {
    let (file, index) = program.symbols.decls[d];
    let facts = &program.files[file];
    match facts.decls[index].function {
        Some(function) => facts.functions[function].content,
        None => {
            let span = facts.decls[index].span;
            let text = program.snapshot.text(&facts.path).map_or("", |t| &t[span.start as usize..span.end as usize]);
            xxhash_rust::xxh3::xxh3_64(text.as_bytes())
        }
    }
}
