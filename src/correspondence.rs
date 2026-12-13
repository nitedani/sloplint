//! Which file, declaration, function and parameter of one program is which of another's, so a
//! finding or a comparison can follow the code through a rename or a move.

use crate::finding::{Finding, MODULE_ANCHOR};
use crate::model::{DeclId, FileId, Function, FunctionId, Param, Program, RepoPath};
use std::cmp::Reverse;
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
    /// Per function of `before`, its function in `after`.
    functions: BTreeMap<FunctionId, FunctionId>,
    /// Per function of `after`, its function in `before`.
    origins: BTreeMap<FunctionId, FunctionId>,
}

impl<'p> Correspondence<'p> {
    /// Files by path, then by text. Declarations by name inside corresponding files, then anywhere by
    /// content, then by a name only one declaration on each side still has, then inside
    /// corresponding files by shared statements. Then a file left over corresponds to the file
    /// that took most of its declarations. Functions with their declarations, then the rest inside
    /// corresponding files as `functions` pairs them.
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
        let mut origins: BTreeMap<FunctionId, FunctionId> = BTreeMap::new();
        for (&a, &b) in &decls {
            if let (Some(a), Some(b)) = (function_of(before, a), function_of(after, b)) {
                origins.insert(b, a);
            }
        }
        let mut functions: BTreeMap<FunctionId, FunctionId> = origins.iter().map(|(&b, &a)| (a, b)).collect();
        for (from, to) in &files {
            let (Some(a), Some(b)) = (before.file(from), after.file(to)) else { continue };
            let (olds, news) = (before.functions_of(a), after.functions_of(b));
            let open_before = olds.clone().map(|f| !functions.contains_key(&f)).collect();
            let open_after = news.clone().map(|f| !origins.contains_key(&f)).collect();
            let (olds_of, news_of) = (identities(&before.files[a].functions), identities(&after.files[b].functions));
            for (i, j) in Functions::new(&olds_of, &news_of, open_before, open_after).pair() {
                functions.insert(olds.start + i, news.start + j);
                origins.insert(news.start + j, olds.start + i);
            }
        }
        Correspondence { before, after, files, decls, paired, functions, origins }
    }

    pub fn before(&self) -> &'p Program {
        self.before
    }

    pub fn after(&self) -> &'p Program {
        self.after
    }

    /// The path in `after` of the file at `path` in `before`.
    pub fn file(&self, path: &RepoPath) -> Option<&'p RepoPath> {
        self.files.get(path).copied()
    }

    /// The path in `before` of the file at `path` in `after`.
    pub fn origin_file(&self, path: &RepoPath) -> Option<&'p RepoPath> {
        self.files.iter().find(|(_, to)| **to == path).map(|(from, _)| *from)
    }

    /// The function of `after` that continues `function` of `before`.
    pub fn function(&self, function: FunctionId) -> Option<FunctionId> {
        self.functions.get(&function).copied()
    }

    /// The function of `before` that `function` of `after` continues.
    pub fn origin(&self, function: FunctionId) -> Option<FunctionId> {
        self.origins.get(&function).copied()
    }

    /// Each function of `before` with its function in `after`.
    pub fn functions(&self) -> impl Iterator<Item = (FunctionId, FunctionId)> + '_ {
        self.functions.iter().map(|(&a, &b)| (a, b))
    }

    /// Each declaration of `before` with its declaration in `after`.
    pub fn decls(&self) -> impl Iterator<Item = (DeclId, DeclId)> + '_ {
        self.decls.iter().map(|(&a, &b)| (a, b))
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

/// Each parameter of `after` with the parameter of `before` it continues: by name, and a
/// destructuring pattern by its position among the patterns. An inserted parameter shifts nothing.
pub fn params<'f>(before: &'f Function, after: &'f Function) -> Vec<(&'f Param, &'f Param)> {
    let patterns = |f: &'f Function| f.params.iter().filter(|p| p.name.is_none());
    let mut olds = patterns(before);
    let mut out = Vec::new();
    for param in &after.params {
        let old = match &param.name {
            Some(name) => before.params.iter().find(|p| p.name.as_ref() == Some(name)),
            None => olds.next(),
        };
        out.extend(old.map(|old| (old, param)));
    }
    out
}

/// What a function of one version of a file is paired by.
pub struct Identity {
    anchor: String,
    test: Option<String>,
    name: Option<String>,
    content: u64,
    /// Its statements' hashes, sorted.
    statements: Vec<u64>,
}

impl Identity {
    pub fn of(function: &Function) -> Self {
        let mut statements: Vec<u64> = function.elements.iter().map(|e| e.hash).collect();
        statements.sort_unstable();
        let Function { anchor, test, name, content, .. } = function;
        Identity { anchor: anchor.clone(), test: test.clone(), name: name.clone(), content: *content, statements }
    }

    pub fn anchor(&self) -> &str {
        &self.anchor
    }
}

pub fn identities(functions: &[Function]) -> Vec<Identity> {
    functions.iter().map(Identity::of).collect()
}

/// Pairs the functions of two versions of one file: each function with the one of the same anchor,
/// test title and name, by content where several share them or the function is anonymous; then,
/// renamed, by content, then by sharing at least half of their statements.
pub fn functions(before: &[Identity], after: &[Identity]) -> Vec<(usize, usize)> {
    Functions::new(before, after, vec![true; before.len()], vec![true; after.len()]).pair()
}

fn function_of(program: &Program, decl: DeclId) -> Option<FunctionId> {
    let (file, index) = program.symbols.decls[decl];
    program.files[file].decls[index].function.map(|f| program.functions_of(file).start + f)
}

/// The functions of two versions of one file, and which are still without a counterpart.
struct Functions<'f> {
    before: &'f [Identity],
    after: &'f [Identity],
    open_before: Vec<bool>,
    open_after: Vec<bool>,
    pairs: Vec<(usize, usize)>,
}

impl<'f> Functions<'f> {
    fn new(before: &'f [Identity], after: &'f [Identity], open_before: Vec<bool>, open_after: Vec<bool>) -> Self {
        Functions { before, after, open_before, open_after, pairs: Vec::new() }
    }

    fn pair(mut self) -> Vec<(usize, usize)> {
        let key = |f: &'f Identity| (f.anchor.as_str(), f.test.as_deref(), f.name.as_deref());
        let mut groups: BTreeMap<_, (Vec<usize>, Vec<usize>)> = BTreeMap::new();
        for i in (0..self.before.len()).filter(|i| self.open_before[*i]) {
            groups.entry(key(&self.before[i])).or_default().0.push(i);
        }
        for j in (0..self.after.len()).filter(|j| self.open_after[*j]) {
            groups.entry(key(&self.after[j])).or_default().1.push(j);
        }
        for ((_, test, name), (olds, news)) in &groups {
            self.by_content(olds, news);
            let open = |ids: &[usize], open: &[bool]| ids.iter().copied().filter(|i| open[*i]).collect::<Vec<_>>();
            match (&open(olds, &self.open_before)[..], &open(news, &self.open_after)[..]) {
                // A name or a test title is an identity; an anonymous callback's anchor alone is not.
                ([i], [j]) if name.is_some() || test.is_some() => self.take(*i, *j),
                (olds, news) => self.by_statements(olds, news),
            }
        }
        let olds: Vec<usize> = (0..self.before.len()).filter(|i| self.open_before[*i]).collect();
        let news: Vec<usize> = (0..self.after.len()).filter(|j| self.open_after[*j]).collect();
        self.by_content(&olds, &news);
        self.by_statements(&olds, &news);
        self.pairs
    }

    fn take(&mut self, i: usize, j: usize) {
        self.open_before[i] = false;
        self.open_after[j] = false;
        self.pairs.push((i, j));
    }

    /// Pairs each open function of `olds` with the first open one of `news` of the same content.
    fn by_content(&mut self, olds: &[usize], news: &[usize]) {
        let mut by_content: BTreeMap<u64, Vec<usize>> = BTreeMap::new();
        for &j in news.iter().rev().filter(|j| self.open_after[**j]) {
            by_content.entry(self.after[j].content).or_default().push(j);
        }
        for &i in olds {
            if !self.open_before[i] {
                continue;
            }
            if let Some(j) = by_content.get_mut(&self.before[i].content).and_then(Vec::pop) {
                self.take(i, j);
            }
        }
    }

    /// Pairs each open function of `olds` with the open one of `news` it shares the most statements
    /// with, when that is at least half of either's.
    fn by_statements(&mut self, olds: &[usize], news: &[usize]) {
        let news: Vec<(usize, &[u64])> =
            news.iter().filter(|j| self.open_after[**j]).map(|&j| (j, &self.after[j].statements[..])).collect();
        for &i in olds {
            if !self.open_before[i] {
                continue;
            }
            let mine = &self.before[i].statements;
            let best = news
                .iter()
                .filter(|(j, theirs)| self.open_after[*j] && !theirs.is_empty())
                .map(|(j, theirs)| (shared(mine, theirs), mine.len().max(theirs.len()), *j))
                .filter(|(common, total, _)| *common > 0 && 2 * common >= *total)
                .max_by_key(|(common, _, j)| (*common, Reverse(*j)));
            if let Some((_, _, j)) = best {
                self.take(i, j);
            }
        }
    }
}

fn sorted_hashes(function: &Function) -> Vec<u64> {
    let mut hashes: Vec<u64> = function.elements.iter().map(|e| e.hash).collect();
    hashes.sort_unstable();
    hashes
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
        let statements = |program: &Program, d: DeclId| function_of(program, d).map_or(Vec::new(), |f| sorted_hashes(program.function(f)));
        let news: Vec<(DeclId, Vec<u64>)> =
            self.after.decls_of(b).filter(|d| self.new.contains(d)).map(|d| (d, statements(self.after, d))).collect();
        for old in self.before.decls_of(a).filter(|d| self.old.contains(d)).collect::<Vec<_>>() {
            let mine = statements(self.before, old);
            let best = news
                .iter()
                .filter(|(d, theirs)| self.new.contains(d) && !theirs.is_empty())
                .map(|(d, theirs)| (shared(&mine, theirs), mine.len().max(theirs.len()), *d))
                .filter(|(common, total, _)| *common > 0 && 2 * common >= *total)
                .max_by_key(|(common, _, d)| (*common, Reverse(*d)));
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

#[cfg(test)]
mod tests {
    use super::{functions, identities};
    use crate::config::{Filters, Policy};
    use crate::front::FilePolicy;
    use crate::model::{FileKind, Function, JsxRuntime, RepoPath};
    use crate::snapshot::Snapshot;

    fn parsed(text: &str) -> Vec<Function> {
        let snapshot = Snapshot::from_texts(&[("src/a.ts", text)]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let file = FilePolicy { kind: FileKind::Source, jsx: JsxRuntime::Unknown, released: false, bin: false, policy: &policy };
        crate::front::facts(&RepoPath::new("src/a.ts"), text, &file).unwrap().functions.clone()
    }

    #[test]
    fn an_anonymous_callback_pairs_by_its_code_not_its_anchor() {
        let before = parsed(
            "function names(rows: any[]) {\n  const names = rows.map((r) => r.n)\n  rows.forEach((r) => {\n    check(r)\n    log(r)\n  })\n  return names\n}\n",
        );
        let after = parsed("function names(rows: any[]) {\n  return rows.map((r) => r.n)\n}\n");
        // `names`, then its `map` callback; the `forEach` callback is gone.
        assert_eq!(functions(&identities(&before), &identities(&after)), [(0, 0), (1, 1)]);
    }
}
