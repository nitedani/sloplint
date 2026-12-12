//! What closed each base finding the head no longer has: a fix, a mask over the same code, or the
//! same code moved into helpers. A masked or relocated finding is reported again under its own
//! rule and priority, so hiding or splitting code cannot pass the gate a real fix has to pass.

use crate::finding::{Finding, Key, Span, Status, Witness};
use crate::front::local::low_cohesion_module::module_lines;
use crate::model::{FileFacts, FileId, FileKind, FunctionId, Program, RepoPath, Resolution};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};

pub struct Audit {
    /// One per closed finding, sorted by key.
    pub closures: Vec<Closure>,
    /// The masked and relocated findings, placed at the head.
    pub reopened: Vec<Reopened>,
}

pub struct Closure {
    /// The base finding's key.
    pub key: Key,
    pub path: RepoPath,
    pub verdict: Verdict,
    /// Cured, and the function around it kept fewer than half of its statements.
    pub rewrite: bool,
}

pub struct Reopened {
    pub finding: Finding,
    /// `Masked` or `Relocated`.
    pub status: Status,
    /// The base finding's measure, summed over its unit for a relocated one.
    pub base_measure: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Verdict {
    /// The reported code changed without a mask.
    Cured,
    /// An escape, suppression, `void`, `!` or empty `catch` replaced the reported statement without changing what it does.
    Masked,
    /// The measure moved into helpers only this unit uses.
    Relocated,
}

impl Verdict {
    pub fn as_str(self) -> &'static str {
        match self {
            Verdict::Cured => "cured",
            Verdict::Masked => "masked",
            Verdict::Relocated => "relocated",
        }
    }
}

/// The rules whose measure belongs to a unit; their measure is summed over the unit at the head.
const MEASURED: [&str; 5] = ["cognitive-complexity", "state-explosion", "deps-bag", "cast-and-probe", "god-module"];

/// A relocated finding keeps at least this share of its measure, in tenths.
const KEPT_TENTHS: u32 = 9;

/// Above this many cells the alignment falls back to matching statements by hash alone.
const MAX_ALIGN_CELLS: usize = 1 << 22;

/// `closed` holds the base findings whose key the head lost and that no head finding inherited.
/// `changed` says whether a file's text differs between the two snapshots.
pub fn audit(head: &Program, base: &Program, closed: &[&Finding], changed: &dyn Fn(&RepoPath) -> bool) -> Audit {
    let mut cx = Cx::new(head, base, changed);
    let mut audit = Audit { closures: Vec::with_capacity(closed.len()), reopened: Vec::new() };
    for f in closed {
        let relocated = if MEASURED.contains(&f.rule.name()) { cx.relocated(f) } else { None };
        let (verdict, rewrite, reopened) = match relocated {
            Some((finding, base_measure)) => {
                (Verdict::Relocated, false, Some(Reopened { finding, status: Status::Relocated, base_measure }))
            }
            None => match cx.masked(f) {
                Ok(finding) => (Verdict::Masked, false, Some(Reopened { finding, status: Status::Masked, base_measure: f.measure })),
                Err(rewrite) => (Verdict::Cured, rewrite, None),
            },
        };
        audit.closures.push(Closure { key: f.key(), path: f.path.clone(), verdict, rewrite });
        audit.reopened.extend(reopened);
    }
    audit.closures.sort_by(|a, b| a.key.cmp(&b.key));
    audit
}

/// Totals over a program's production code that moving code between functions or files cannot change.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Mass {
    pub complexity: u64,
    /// React state cells, class fields and module state slots.
    pub cells: u64,
    pub escapes: u64,
    pub decisions: u64,
    pub suppressions: u64,
}

pub fn mass(program: &Program, shown: &impl Fn(&RepoPath) -> bool) -> Mass {
    let mut mass = Mass::default();
    for file in program.files.iter().filter(|f| f.kind == FileKind::Source && shown(&f.path)) {
        mass.complexity += file.functions.iter().map(|f| u64::from(f.cognitive)).sum::<u64>();
        let cells = file.components.iter().map(|c| c.cells.len()).sum::<usize>()
            + file.class_states.iter().map(|c| c.fields.len()).sum::<usize>()
            + file.module_state_slots.len();
        mass.cells += cells as u64;
        mass.escapes += file.seams.escapes.len() as u64;
        mass.decisions += file.decisions.len() as u64;
        mass.suppressions += file.suppressions.len() as u64;
    }
    mass
}

struct Cx<'p> {
    head: &'p Program,
    base: &'p Program,
    changed: &'p dyn Fn(&RepoPath) -> bool,
    /// Head functions of changed files by the hashes of their statements; built on first use.
    by_hash: Option<BTreeMap<u64, Vec<FunctionId>>>,
    /// Per function of the head and of the base, its call sites in the whole program; built on first use.
    incoming: Option<(Vec<u32>, Vec<u32>)>,
    /// Each file's lines, by side (`true` at the head) and path.
    lines: BTreeMap<(bool, RepoPath), Vec<Piece>>,
}

/// One statement of a body, or one line of a file, as the alignment reads it.
#[derive(Clone, Copy)]
struct Piece {
    hash: u64,
    span: Span,
}

impl Piece {
    fn is_marker(self) -> bool {
        self.span.start >= self.span.end
    }
}

fn element_pieces(program: &Program, id: FunctionId) -> Vec<Piece> {
    program.function(id).elements.iter().map(|e| Piece { hash: e.hash, span: e.span }).collect()
}

fn sorted_hashes(pieces: &[Piece]) -> Vec<u64> {
    let mut sorted: Vec<u64> = pieces.iter().map(|p| p.hash).collect();
    sorted.sort_unstable();
    sorted
}

impl<'p> Cx<'p> {
    fn new(head: &'p Program, base: &'p Program, changed: &'p dyn Fn(&RepoPath) -> bool) -> Self {
        Cx { head, base, changed, by_hash: None, incoming: None, lines: BTreeMap::new() }
    }

    /// The head function that holds what `base_fn` held: the one at its path and anchor sharing the
    /// most statements, else, unless `anchor_only`, a function of a changed file sharing half of them.
    fn image(&mut self, base_fn: FunctionId, anchor_only: bool) -> Option<FunctionId> {
        let (head, changed) = (self.head, self.changed);
        let function = self.base.function(base_fn);
        let hashes = sorted_hashes(&element_pieces(self.base, base_fn));
        if let Some(file) = head.file(self.base.function_path(base_fn)) {
            // A file's functions are contiguous in the call graph, in source order.
            let first = head.calls.functions.partition_point(|&(f, _)| f < file);
            let same = (first..first + head.files[file].functions.len()).filter(|&id| head.function(id).anchor == function.anchor);
            if let Some(id) = same.max_by_key(|&id| (shared(&hashes, &sorted_hashes(&element_pieces(head, id))), Reverse(id))) {
                return Some(id);
            }
        }
        if anchor_only || hashes.is_empty() {
            return None;
        }
        let index = self.by_hash.get_or_insert_with(|| {
            let mut index: BTreeMap<u64, Vec<FunctionId>> = BTreeMap::new();
            for id in (0..head.calls.functions.len()).filter(|&id| changed(head.function_path(id))) {
                let mut own = sorted_hashes(&element_pieces(head, id));
                own.dedup();
                own.into_iter().for_each(|h| index.entry(h).or_default().push(id));
            }
            index
        });
        let mut distinct = hashes;
        distinct.dedup();
        let mut counts: BTreeMap<FunctionId, usize> = BTreeMap::new();
        for h in &distinct {
            for &id in index.get(h).into_iter().flatten() {
                *counts.entry(id).or_default() += 1;
            }
        }
        let (best, n) = counts.into_iter().max_by_key(|&(id, n)| (n, Reverse(id)))?;
        (n * 2 >= distinct.len()).then_some(best)
    }

    fn line_pieces(&mut self, at_head: bool, path: &RepoPath) -> Option<Vec<Piece>> {
        let program = if at_head { self.head } else { self.base };
        let text = program.snapshot.text(path)?;
        Some(self.lines.entry((at_head, path.clone())).or_insert_with(|| line_pieces(text)).clone())
    }

    /// `Ok` with the finding placed at the head when a mask replaced its statement; `Err` with
    /// whether its function was rewritten otherwise.
    fn masked(&mut self, f: &Finding) -> Result<Finding, bool> {
        let (base, head) = (self.base, self.head);
        let base_text: &str = base.snapshot.text(&f.path).ok_or(false)?;
        let mut around = base.function_at(&f.path, f.span);
        while let Some(id) = around {
            let pieces = element_pieces(base, id);
            let Some(i) = smallest_around(&pieces, f.span) else {
                around = base.function(id).parent.map(|parent| id - base.calls.functions[id].1 + parent);
                continue;
            };
            let image = self.image(id, false).ok_or(false)?;
            let head_path = head.function_path(image);
            let head_text: &str = head.snapshot.text(head_path).ok_or(false)?;
            let head_pieces = element_pieces(head, image);
            let (candidates, kept) = candidates(&pieces, &head_pieces, i);
            for j in candidates {
                if let Some(mask) = mask_over(f, (base_text, pieces[i].span), (head_text, head_pieces[j].span)) {
                    let anchor = &head.function(image).anchor;
                    return Ok(reopen_masked(f, head_path, head_pieces[j].span, anchor, &mask, pieces[i].span));
                }
            }
            return Err(kept * 2 < pieces.len());
        }
        let pieces = self.line_pieces(false, &f.path).ok_or(false)?;
        let head_pieces = self.line_pieces(true, &f.path).ok_or(false)?;
        let head_text: &str = head.snapshot.text(&f.path).ok_or(false)?;
        let i = pieces.iter().position(|p| p.span.start <= f.span.start && f.span.start <= p.span.end).ok_or(false)?;
        for j in candidates(&pieces, &head_pieces, i).0 {
            if let Some(mask) = mask_over(f, (base_text, pieces[i].span), (head_text, head_pieces[j].span)) {
                return Ok(reopen_masked(f, &f.path, head_pieces[j].span, &f.anchor, &mask, pieces[i].span));
            }
        }
        Err(false)
    }

    fn incoming(&mut self, at_head: bool) -> &[u32] {
        let (head, base) = (self.head, self.base);
        let (at_head_side, at_base_side) = self.incoming.get_or_insert_with(|| (incoming(head), incoming(base)));
        if at_head { at_head_side } else { at_base_side }
    }

    /// The finding placed at the head, with its base measure, when the unit holding its code
    /// still carries nine tenths of that measure and helpers only the unit calls took a share.
    fn relocated(&mut self, f: &Finding) -> Option<(Finding, u32)> {
        let rule = f.rule.name();
        if rule == "god-module" {
            return self.relocated_module(f);
        }
        let (base, head) = (self.base, self.head);
        let base_root = base.function_at(&f.path, f.span)?;
        let head_root = self.image(base_root, true)?;
        let base_unit = unit(base, base_root, self.incoming(false));
        let head_unit = unit(head, head_root, self.incoming(true));
        let base_parts: Vec<u32> = base_unit.iter().map(|&id| measure(base, rule, id)).collect();
        let head_parts: Vec<u32> = head_unit.iter().map(|&id| measure(head, rule, id)).collect();
        let (base_sum, head_sum): (u32, u32) = (base_parts.iter().sum(), head_parts.iter().sum());
        let elements = |program: &Program, unit: &[FunctionId]| unit.iter().map(|&id| program.function(id).elements.len()).sum::<usize>();
        let base_elements = elements(base, &base_unit);
        if !kept(base_sum, head_sum, base_sum - base_parts[0], head_sum - head_parts[0])
            || (base_elements > 0 && 2 * elements(head, &head_unit) <= base_elements)
        {
            return None;
        }
        let root = head.function(head_root);
        let path = head.function_path(head_root);
        let parts: Vec<(String, u32)> =
            head_unit.iter().zip(&head_parts).map(|(&id, &n)| (format!("`{}`", head.function(id).label()), n)).collect();
        let mut finding = reopen_relocated(f, path, root.span, &root.anchor, base_sum, &parts);
        for (&id, (name, n)) in head_unit.iter().zip(&parts).skip(1).filter(|(_, (_, n))| *n > 0) {
            let note = format!("{name}: {n}, called only from `{}`", root.label());
            finding.witness.push(Witness { path: head.function_path(id).clone(), span: head.function(id).span, note });
        }
        Some((finding, base_sum))
    }

    /// A file's code lines, summed with the files the change added that only it, or such a file, imports.
    fn relocated_module(&mut self, f: &Finding) -> Option<(Finding, u32)> {
        let (base, head) = (self.base, self.head);
        let base_file = base.file(&f.path)?;
        let head_file = head.file(&f.path)?;
        let target = |resolution: &Resolution| match resolution {
            Resolution::File(path) => head.file(path),
            _ => None,
        };
        let mut importers: BTreeMap<FileId, BTreeSet<FileId>> = BTreeMap::new();
        for (from, resolutions) in head.resolutions.iter().enumerate() {
            for to in resolutions.iter().filter_map(target) {
                importers.entry(to).or_default().insert(from);
            }
        }
        let mut members = vec![head_file];
        let mut next = 0;
        while let Some(&member) = members.get(next) {
            next += 1;
            for to in head.resolutions[member].iter().filter_map(target) {
                let facts = &head.files[to];
                let added = base.file(&facts.path).is_none() && facts.kind == FileKind::Source;
                let only_unit = importers.get(&to).is_some_and(|from| from.iter().all(|f| members.contains(f)));
                if added && only_unit && !members.contains(&to) {
                    members.push(to);
                }
            }
        }
        let lines = |program: &Program, file: FileId| {
            let facts = &program.files[file];
            program.snapshot.text(&facts.path).map_or(0, |text| module_lines(facts, text).0 as u32)
        };
        let base_sum = lines(base, base_file);
        let parts: Vec<(String, u32)> = members.iter().map(|&file| (format!("`{}`", head.files[file].path), lines(head, file))).collect();
        let head_sum: u32 = parts.iter().map(|(_, n)| n).sum();
        if !kept(base_sum, head_sum, 0, head_sum - parts[0].1) {
            return None;
        }
        let mut finding = reopen_relocated(f, &f.path, f.span, &f.anchor, base_sum, &parts);
        for (&file, (_, n)) in members.iter().zip(&parts).skip(1) {
            let span = Span { start: 0, end: 0, line: 1, column: 1 };
            let note = format!("{n} code lines, imported only from this module");
            finding.witness.push(Witness { path: head.files[file].path.clone(), span, note });
        }
        Some((finding, base_sum))
    }
}

/// The head kept at least nine tenths of the base measure, and its helpers took a larger share of it.
fn kept(base_sum: u32, head_sum: u32, base_helpers: u32, head_helpers: u32) -> bool {
    base_sum > 0 && head_sum * 10 >= base_sum * KEPT_TENTHS && head_helpers > base_helpers
}

fn reopen_masked(f: &Finding, path: &RepoPath, span: Span, anchor: &str, mask: &str, base_span: Span) -> Finding {
    let mut finding = f.clone();
    finding.path = path.clone();
    finding.span = span;
    finding.anchor = anchor.to_string();
    finding.message = format!("masked: {mask} added over the reported code, which is otherwise unchanged; at base: {}", f.message);
    finding.witness = vec![Witness { path: f.path.clone(), span: base_span, note: format!("reported here at base; {mask} hides it") }];
    finding
}

/// `relocated: 41 → 12 here + 14 `readRows` + 16 `applyRows` = 42`.
fn reopen_relocated(f: &Finding, path: &RepoPath, span: Span, anchor: &str, base_sum: u32, parts: &[(String, u32)]) -> Finding {
    let mut terms = vec![format!("{} here", parts[0].1)];
    terms.extend(parts.iter().skip(1).filter(|(_, n)| *n > 0).map(|(name, n)| format!("{n} {name}")));
    let head_sum: u32 = parts.iter().map(|(_, n)| n).sum();
    let mut finding = f.clone();
    finding.path = path.clone();
    finding.span = span;
    finding.anchor = anchor.to_string();
    finding.measure = head_sum;
    finding.message = format!("relocated: {base_sum} → {} = {head_sum}; at base: {}", terms.join(" + "), f.message);
    finding.witness = vec![Witness { path: f.path.clone(), span: f.span, note: format!("at base: {}", f.message) }];
    finding
}

/// Per function, its call sites anywhere in the program.
fn incoming(program: &Program) -> Vec<u32> {
    let mut incoming = vec![0; program.calls.functions.len()];
    for &target in program.calls.targets.iter().flatten().flatten() {
        incoming[target] += 1;
    }
    incoming
}

/// `root` and the top-level helpers the program calls once, from inside the unit.
fn unit(program: &Program, root: FunctionId, incoming: &[u32]) -> Vec<FunctionId> {
    let private = |id: FunctionId| {
        let function = program.function(id);
        let public = !function.exported_as.is_empty() && program.roots.contains(&program.calls.functions[id].0);
        incoming[id] == 1 && function.top_level && !function.used_as_value && function.test.is_none() && !public
    };
    let mut members = vec![root];
    let mut next = 0;
    while let Some(&member) = members.get(next) {
        next += 1;
        for &inner in &program.calls.inner[member] {
            for &target in program.calls.targets[inner].iter().flatten() {
                if !members.contains(&target) && private(target) {
                    members.push(target);
                }
            }
        }
    }
    members
}

/// What `rule` measures in one function alone.
fn measure(program: &Program, rule: &str, id: FunctionId) -> u32 {
    let (file, index) = program.calls.functions[id];
    let facts = &program.files[file];
    let count = match rule {
        "cognitive-complexity" => return program.function(id).cognitive,
        "state-explosion" => facts.components.iter().filter(|c| c.function == index).map(|c| c.cells.len()).sum(),
        "deps-bag" => {
            facts.seams.deps_bags.iter().filter(|d| d.function == index).map(|d| d.member.as_str()).collect::<BTreeSet<_>>().len()
        }
        "cast-and-probe" => facts.seams.cast_probes.iter().filter(|p| owner(facts, p.function) == Some(index)).count(),
        _ => 0,
    };
    count as u32
}

/// The function a callback run in place belongs to.
fn owner(facts: &FileFacts, mut function: Option<usize>) -> Option<usize> {
    while let Some(f) = function.filter(|f| facts.functions[*f].inline) {
        function = facts.functions[f].parent;
    }
    function
}

/// How many items two sorted lists share, counting repeats.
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

/// The smallest statement that holds all of `span`.
fn smallest_around(pieces: &[Piece], span: Span) -> Option<usize> {
    let holds = |p: &Piece| !p.is_marker() && p.span.start <= span.start && span.end <= p.span.end;
    (0..pieces.len()).filter(|&i| holds(&pieces[i])).min_by_key(|&i| (pieces[i].span.end - pieces[i].span.start, i))
}

/// Each non-blank line, hashed without its whitespace.
fn line_pieces(text: &str) -> Vec<Piece> {
    let mut pieces = Vec::new();
    let mut start = 0;
    for (number, line) in text.split('\n').enumerate() {
        let squeezed: String = line.split_whitespace().collect();
        if !squeezed.is_empty() {
            let span = Span { start: start as u32, end: (start + line.len()) as u32, line: number as u32 + 1, column: 1 };
            pieces.push(Piece { hash: xxhash_rust::xxh3::xxh3_64(squeezed.as_bytes()), span });
        }
        start += line.len() + 1;
    }
    pieces
}

/// Per base piece, the head piece it aligns with: the longest common subsequence of hashes after
/// the common prefix and suffix. `None` when the rest is too large to align.
fn align(base: &[Piece], head: &[Piece]) -> Option<Vec<Option<usize>>> {
    let mut matches = vec![None; base.len()];
    let prefix = base.iter().zip(head).take_while(|(a, b)| a.hash == b.hash).count();
    let suffix = base[prefix..].iter().rev().zip(head[prefix..].iter().rev()).take_while(|(a, b)| a.hash == b.hash).count();
    for (i, m) in matches.iter_mut().enumerate().take(prefix) {
        *m = Some(i);
    }
    for k in 0..suffix {
        matches[base.len() - 1 - k] = Some(head.len() - 1 - k);
    }
    let (a, b) = (&base[prefix..base.len() - suffix], &head[prefix..head.len() - suffix]);
    if a.is_empty() || b.is_empty() {
        return Some(matches);
    }
    if (a.len() + 1) * (b.len() + 1) > MAX_ALIGN_CELLS {
        return None;
    }
    let width = b.len() + 1;
    let mut table = vec![0u32; (a.len() + 1) * width];
    for i in (0..a.len()).rev() {
        for j in (0..b.len()).rev() {
            table[i * width + j] = match a[i].hash == b[j].hash {
                true => table[(i + 1) * width + j + 1] + 1,
                false => table[(i + 1) * width + j].max(table[i * width + j + 1]),
            };
        }
    }
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        if a[i].hash == b[j].hash {
            matches[prefix + i] = Some(prefix + j);
            (i, j) = (i + 1, j + 1);
        } else if table[(i + 1) * width + j] >= table[i * width + j + 1] {
            i += 1;
        } else {
            j += 1;
        }
    }
    Some(matches)
}

/// The head pieces that may have replaced base piece `i`, and how many base pieces the head kept.
/// An aligned piece is replaced by its match and the new pieces around it, such as a `try`
/// wrapping it; any other by the new pieces between its aligned neighbours.
fn candidates(base: &[Piece], head: &[Piece], i: usize) -> (Vec<usize>, usize) {
    let Some(matches) = align(base, head) else {
        let base_hashes: BTreeSet<u64> = base.iter().map(|p| p.hash).collect();
        let replaced =
            (0..head.len()).filter(|&j| !head[j].is_marker() && (!base_hashes.contains(&head[j].hash) || head[j].hash == base[i].hash));
        return (replaced.collect(), shared(&sorted_hashes(base), &sorted_hashes(head)));
    };
    let kept = matches.iter().flatten().count();
    let aligned: BTreeSet<usize> = matches.iter().flatten().copied().collect();
    let replaced: Vec<usize> = match matches[i] {
        Some(j) => {
            let wraps =
                |k: usize| !aligned.contains(&k) && head[k].span.start <= head[j].span.start && head[j].span.end <= head[k].span.end;
            std::iter::once(j).chain((0..head.len()).filter(|&k| wraps(k))).collect()
        }
        None => {
            let from = matches[..i].iter().rev().find_map(|m| *m).map_or(0, |j| j + 1);
            let to = matches[i + 1..].iter().find_map(|m| *m).unwrap_or(head.len());
            (from..to).collect()
        }
    };
    (replaced.into_iter().filter(|&j| !head[j].is_marker()).collect(), kept)
}

/// The mask the head added over the base statement, when nothing else in it changed.
fn mask_over(f: &Finding, (base_text, base_span): (&str, Span), (head_text, head_span): (&str, Span)) -> Option<String> {
    let before = base_text.get(base_span.start as usize..base_span.end as usize)?;
    let after = head_text.get(head_span.start as usize..head_span.end as usize)?;
    let (before, base_masks) = strip(&tokens(before));
    let (after, head_masks) = strip(&tokens(after));
    if before != after {
        return None;
    }
    let base_masks = [base_masks, directives(base_text, base_span, f.rule.name())].concat();
    let head_masks = [head_masks, directives(head_text, head_span, f.rule.name())].concat();
    let count = |masks: &[(Mask, String)], kind: Mask| masks.iter().filter(|(k, _)| *k == kind).count();
    head_masks.iter().find(|(kind, _)| count(&head_masks, *kind) > count(&base_masks, *kind)).map(|(_, label)| label.clone())
}

/// What can hide a finding without changing what the code does.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Mask {
    Void,
    Cast,
    NonNull,
    EmptyCatch,
    /// `@ts-ignore`, `@ts-expect-error`.
    TypeCheckOff,
    Suppression,
}

/// The directives on the statement's lines and in the comment lines right above it.
fn directives(text: &str, span: Span, rule: &str) -> Vec<(Mask, String)> {
    let start = text[..span.start as usize].rfind('\n').map_or(0, |n| n + 1);
    let end = text[span.end as usize..].find('\n').map_or(text.len(), |n| span.end as usize + n);
    let comment = |line: &&str| ["//", "/*", "*", "<!--"].iter().any(|marker| line.trim_start().starts_with(marker));
    let above = text[..start.saturating_sub(1)].lines().rev().take_while(comment);
    let mut masks = Vec::new();
    for line in text[start..end].lines().chain(above) {
        for marker in ["@ts-ignore", "@ts-expect-error"] {
            if line.contains(marker) {
                masks.push((Mask::TypeCheckOff, format!("`// {marker}`")));
            }
        }
        if let Some((_, rest)) = line.split_once("slopzero-ignore") {
            let ids = rest.split(':').next().unwrap_or_default().split("-->").next().unwrap_or_default();
            if ids.split(|c: char| c == ',' || c.is_whitespace()).any(|id| id == rule) {
                masks.push((Mask::Suppression, format!("`// slopzero-ignore {rule}`")));
            }
        }
    }
    masks
}

/// Words, strings and operators; whitespace and comments dropped.
fn tokens(text: &str) -> Vec<&str> {
    const OPERATORS: [&str; 10] = ["!==", "===", "...", "!=", "==", "=>", "?.", "??", "&&", "||"];
    let bytes = text.as_bytes();
    let word = |c: u8| c.is_ascii_alphanumeric() || c == b'_' || c == b'$' || c >= 0x80;
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let rest = &text[i..];
        let c = bytes[i];
        let start = i;
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        } else if rest.starts_with("//") {
            i = rest.find('\n').map_or(bytes.len(), |n| i + n);
            continue;
        } else if let Some(comment) = rest.strip_prefix("/*") {
            i = comment.find("*/").map_or(bytes.len(), |n| i + n + 4);
            continue;
        } else if matches!(c, b'\'' | b'"' | b'`') {
            i += 1;
            while i < bytes.len() && bytes[i] != c {
                i += if bytes[i] == b'\\' { 2 } else { 1 };
            }
            i = (i + 1).min(bytes.len());
        } else if word(c) {
            while i < bytes.len() && word(bytes[i]) {
                i += 1;
            }
        } else {
            i += OPERATORS.iter().find(|op| rest.starts_with(*op)).map_or(1, |op| op.len());
        }
        if let Some(token) = text.get(start..i) {
            out.push(token);
        }
    }
    out
}

fn is_word(token: &str) -> bool {
    token.bytes().next().is_some_and(|c| c.is_ascii_alphanumeric() || c == b'_' || c == b'$' || c >= 0x80)
}

fn is_string(token: &str) -> bool {
    token.starts_with(['\'', '"', '`'])
}

/// The token ends an expression, so `as` after it is a cast and `!` a non-null assertion.
fn ends_expression(token: &str) -> bool {
    const KEYWORDS: [&str; 14] =
        ["return", "typeof", "await", "new", "in", "of", "case", "else", "do", "yield", "void", "delete", "throw", "import"];
    matches!(token, ")" | "]" | "}") || is_string(token) || (is_word(token) && !KEYWORDS.contains(&token))
}

/// The tokens without masks, parentheses and semicolons, and the masks taken out, in order.
fn strip<'t>(tokens: &[&'t str]) -> (Vec<&'t str>, Vec<(Mask, String)>) {
    let mut out = Vec::new();
    let mut masks: Vec<(Mask, String)> = Vec::new();
    // Where the last cast ended, so `as unknown as T` reads as one mask.
    let mut cast_end = None;
    let mut i = 0;
    while i < tokens.len() {
        let previous = i.checked_sub(1).map(|p| tokens[p]);
        let next = tokens.get(i + 1).copied();
        let token = tokens[i];
        if token == "void" && previous != Some(":") && next.is_some_and(|n| is_word(n) || is_string(n) || n == "(") {
            masks.push((Mask::Void, "`void`".to_string()));
            i += 1;
        } else if token == "as" && previous.is_some_and(ends_expression) && next.is_some() {
            let end = skip_type(tokens, i + 1);
            let cast = format!("as {}", tokens[i + 1..end].join(" "));
            match masks.last_mut() {
                // `as const` narrows a literal; it hides nothing.
                _ if next == Some("const") => {}
                Some((Mask::Cast, label)) if cast_end == Some(i) => *label = format!("{} {cast}`", label.trim_end_matches('`')),
                _ => masks.push((Mask::Cast, format!("`{cast}`"))),
            }
            cast_end = Some(end);
            i = end;
        } else if token == "!" && previous.is_some_and(|p| p == ")" || p == "]" || (is_word(p) && ends_expression(p))) {
            masks.push((Mask::NonNull, "a non-null `!`".to_string()));
            i += 1;
        } else if let Some(((from, to), end)) = (token == "try").then(|| empty_try(tokens, i)).flatten() {
            let (body, inner) = strip(&tokens[from..to]);
            out.extend(body);
            masks.push((Mask::EmptyCatch, "an empty `catch`".to_string()));
            masks.extend(inner);
            i = end;
        } else if let Some(end) = (token == ".").then(|| empty_catch_call(tokens, i)).flatten() {
            masks.push((Mask::EmptyCatch, "an empty `.catch`".to_string()));
            i = end;
        } else {
            if !matches!(token, "(" | ")" | ";") {
                out.push(token);
            }
            i += 1;
        }
    }
    (out, masks)
}

/// The index after the type that starts at `at`: names, generics, arrays, object and literal types, unions.
fn skip_type(tokens: &[&str], mut at: usize) -> usize {
    loop {
        while matches!(tokens.get(at), Some(&("keyof" | "typeof" | "readonly" | "unique"))) {
            at += 1;
        }
        match tokens.get(at) {
            Some(&("(" | "{" | "[")) => at = closing(tokens, at) + 1,
            Some(token) if is_word(token) || is_string(token) => {
                at += 1;
                while tokens.get(at) == Some(&".") && tokens.get(at + 1).is_some_and(|t| is_word(t)) {
                    at += 2;
                }
            }
            _ => return at,
        }
        if tokens.get(at) == Some(&"<") {
            at = closing(tokens, at) + 1;
        }
        while tokens.get(at) == Some(&"[") && tokens.get(at + 1) == Some(&"]") {
            at += 2;
        }
        match tokens.get(at) {
            Some(&("|" | "&")) => at += 1,
            _ => return at,
        }
    }
}

/// The index of the bracket that closes the one at `at`, or the last index.
fn closing(tokens: &[&str], at: usize) -> usize {
    let (open, close) = match tokens[at] {
        "(" => ("(", ")"),
        "{" => ("{", "}"),
        "[" => ("[", "]"),
        _ => ("<", ">"),
    };
    let mut depth = 0;
    for (k, &token) in tokens.iter().enumerate().skip(at) {
        if token == open {
            depth += 1;
        } else if token == close {
            depth -= 1;
            if depth == 0 {
                return k;
            }
        }
    }
    tokens.len() - 1
}

/// `try { … } catch (e) {}`: the body's token range and the index after the statement.
fn empty_try(tokens: &[&str], at: usize) -> Option<((usize, usize), usize)> {
    if tokens.get(at + 1) != Some(&"{") {
        return None;
    }
    let close = closing(tokens, at + 1);
    let mut k = close + 1;
    if tokens.get(k) != Some(&"catch") {
        return None;
    }
    k += 1;
    if tokens.get(k) == Some(&"(") {
        k = closing(tokens, k) + 1;
    }
    (tokens.get(k) == Some(&"{") && tokens.get(k + 1) == Some(&"}")).then_some(((at + 2, close), k + 2))
}

/// `.catch(() => {})`, `.catch((e) => undefined)`, `.catch(function () {})`: the index after it.
fn empty_catch_call(tokens: &[&str], at: usize) -> Option<usize> {
    if tokens.get(at + 1) != Some(&"catch") || tokens.get(at + 2) != Some(&"(") {
        return None;
    }
    let mut k = at + 3;
    let function = tokens.get(k) == Some(&"function");
    k += usize::from(function);
    match tokens.get(k) {
        Some(&"(") => k = closing(tokens, k) + 1,
        Some(token) if is_word(token) && !function => k += 1,
        _ => return None,
    }
    if !function {
        if tokens.get(k) != Some(&"=>") {
            return None;
        }
        k += 1;
    }
    match tokens.get(k) {
        Some(&"{") if tokens.get(k + 1) == Some(&"}") => k += 2,
        Some(&("undefined" | "null")) if !function => k += 1,
        _ => return None,
    }
    (tokens.get(k) == Some(&")")).then_some(k + 1)
}

#[cfg(test)]
mod tests {
    use super::{Mask, Span, directives, strip, tokens};

    /// The masks `head` adds over `base`, when nothing else differs.
    fn added(base: &str, head: &str) -> Option<Vec<Mask>> {
        let (base_tokens, base_masks) = strip(&tokens(base));
        let (head_tokens, head_masks) = strip(&tokens(head));
        (base_tokens == head_tokens).then(|| head_masks.iter().skip(base_masks.len()).map(|(kind, _)| *kind).collect())
    }

    #[test]
    fn each_mask_is_stripped_and_named() {
        assert_eq!(added("save()", "void save()"), Some(vec![Mask::Void]));
        assert_eq!(added("save()", "(save() as any)"), Some(vec![Mask::Cast]));
        assert_eq!(added("use(row)", "use(row as unknown as Row<string>[])"), Some(vec![Mask::Cast]));
        assert_eq!(added("user.name.length", "user!.name!.length"), Some(vec![Mask::NonNull, Mask::NonNull]));
        assert_eq!(added("save()", "try { save() } catch (e) {}"), Some(vec![Mask::EmptyCatch]));
        assert_eq!(added("save()", "save().catch(() => {})"), Some(vec![Mask::EmptyCatch]));
        assert_eq!(added("save()", "save().catch(function (e) {})"), Some(vec![Mask::EmptyCatch]));
        let (_, masks) = strip(&tokens("use(row as unknown as Row)"));
        assert_eq!(masks.iter().map(|(_, label)| label.as_str()).collect::<Vec<_>>(), ["`as unknown as Row`"]);
    }

    #[test]
    fn a_change_beside_the_mask_is_no_mask() {
        assert_eq!(added("save()", "await save()"), None);
        assert_eq!(added("save()", "save().catch((e) => log(e))"), None);
        assert_eq!(added("save()", "try { save() } catch { report() }"), None);
        assert_eq!(added("if (!ready) stop()", "if (ready) stop()"), None, "a negation is not a non-null assertion");
        assert_eq!(added("let x: void = f()", "let x: void = f()"), Some(vec![]), "a `void` type is not the operator");
        assert_eq!(added("const modes = ['a', 'b']", "const modes = ['a', 'b'] as const"), Some(vec![]));
    }

    #[test]
    fn directives_name_the_rule_they_hide() {
        let at = |text: &str| {
            let start = text.find("save()").unwrap() as u32;
            Span { start, end: start + 6, line: 2, column: 1 }
        };
        let kinds = |masks: Vec<(Mask, String)>| masks.into_iter().map(|(kind, _)| kind).collect::<Vec<_>>();
        let suppressed = "  // slopzero-ignore floating-promise: fire and forget\n  save()\n";
        assert_eq!(kinds(directives(suppressed, at(suppressed), "floating-promise")), [Mask::Suppression]);
        assert_eq!(kinds(directives(suppressed, at(suppressed), "console-log")), []);
        let ignored = "// @ts-expect-error\nsave()\n";
        assert_eq!(kinds(directives(ignored, at(ignored), "floating-promise")), [Mask::TypeCheckOff]);
    }
}
