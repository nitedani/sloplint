//! A rule's measure on a position, by rule id: whether a move clears a finding, leaves it or makes it worse.

use super::board::ModuleId;
use super::{Board, Edit};
use crate::config::Policy;
use crate::finding::{Finding, Span};
use crate::front::local::low_cohesion_module::module_lines;
use crate::front::{self, FileAnalysis, FilePolicy};
use crate::model::{DeclId, FileId, FileKind, ImportKind, JsxRuntime, Program, RefTarget, Resolution};
use crate::rules::{Run, module_cycle};
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Cleared,
    Stays(u32),
    Worse(u32),
}

type Recheck = fn(&Board, &Finding, &Policy) -> Verdict;

/// One entry per rule whose measure the Board can compute.
static RECHECKS: &[(&str, Recheck)] = &[
    ("boolean-state-soup", united),
    ("constant-parameter", removed),
    ("dead-default", removed),
    ("deps-bag", removed),
    ("duplicate-code", removed),
    ("duplicate-type-shape", removed),
    ("duplicate-union", removed),
    ("exclusive-optional-fields", united),
    ("filter-first", array_pass),
    ("god-module", god_module),
    ("impossible-states", united),
    ("low-cohesion-module", low_cohesion_module),
    ("module-cycle", module_cycle),
    ("package-cycle", package_cycle),
    ("phantom-option-member", removed),
    ("redundant-array-pass", array_pass),
    ("redundant-state-flag", united),
    ("speculative-option", removed),
    ("state-explosion", united),
    ("unnecessary-export-hop", removed),
    ("unpassed-prop", removed),
    ("unused-export", removed),
    ("unused-file", unused_file),
    ("unused-result", removed),
    ("write-only-field", removed),
];

/// `Cleared` when the move deletes the declaration around the finding; else the rule's entry, or
/// for a rule that reads one file's syntax, the rule run again on a rewritten span under `policy`,
/// the run's. `None` for any other rule: a move clears its finding only by deleting the finding's code.
pub fn recheck(board: &Board, finding: &Finding, policy: &Policy) -> Option<Verdict> {
    if enclosing_deleted(board, finding) {
        return Some(Verdict::Cleared);
    }
    if let Some((_, recheck)) = RECHECKS.iter().find(|(rule, _)| *rule == finding.rule.name()) {
        return Some(recheck(board, finding, policy));
    }
    matches!(finding.rule.rule().run, Run::Local(_) | Run::LocalAndMarkdown(..) | Run::Pack(_)).then(|| rewritten(board, finding, policy))
}

fn verdict(before: u32, after: Option<u32>) -> Verdict {
    match after {
        None => Verdict::Cleared,
        Some(after) if after > before => Verdict::Worse(after),
        Some(after) => Verdict::Stays(after),
    }
}

fn deleted(board: &Board) -> BTreeSet<DeclId> {
    let deletes = board.edits().iter().filter_map(|e| if let Edit::Delete { decls } = e { Some(decls) } else { None });
    deletes.flatten().copied().collect()
}

/// The declarations of `file`, by id.
fn decls_of(program: &Program, file: FileId) -> std::ops::Range<DeclId> {
    let decls = &program.symbols.decls;
    decls.partition_point(|(f, _)| *f < file)..decls.partition_point(|(f, _)| *f <= file)
}

fn enclosing_deleted(board: &Board, finding: &Finding) -> bool {
    let program = board.program();
    let Some(file) = program.file(&finding.path).filter(|_| finding.span.start < finding.span.end) else { return false };
    let deleted = deleted(board);
    decls_of(program, file)
        .any(|d| deleted.contains(&d) && program.files[file].decls[program.symbols.decls[d].1].span.contains(finding.span))
}

/// The modules that hold the code of `files` on the Board: each file, and every module one of its
/// declarations moved to.
fn holding(board: &Board, files: impl IntoIterator<Item = FileId>) -> BTreeSet<ModuleId> {
    let program = board.program();
    let deleted = deleted(board);
    let mut out = BTreeSet::new();
    for file in files {
        out.insert(file);
        out.extend(decls_of(program, file).filter(|d| !deleted.contains(d)).map(|d| board.home(d)));
    }
    out
}

/// Runtime cycles with the edges inside each, among the given edges: a component of two or
/// more modules, or a module that loads itself.
fn cycles(edges: &[Vec<ModuleId>]) -> Vec<(Vec<ModuleId>, u32)> {
    let components = module_cycle::components(edges, |m| *m);
    let inside = |c: &[ModuleId]| c.iter().map(|m| edges[*m].iter().filter(|t| c.contains(t)).count() as u32).sum::<u32>();
    components.into_iter().map(|c| (inside(&c), c)).filter(|(n, c)| c.len() > 1 || *n > 0).map(|(n, c)| (c, n)).collect::<Vec<_>>()
}

/// Imports between the modules that hold the cycle's code, after the move.
fn module_cycle(board: &Board, finding: &Finding, _: &Policy) -> Verdict {
    let program = board.program();
    let Some(file) = program.file(&finding.path) else { return Verdict::Stays(finding.measure) };
    let before: Vec<Vec<ModuleId>> = program.runtime_edges.iter().map(|e| e.iter().map(|e| e.to).collect()).collect();
    let Some((members, _)) = cycles(&before).into_iter().find(|(c, _)| c.contains(&file)) else { return Verdict::Stays(finding.measure) };
    let code = holding(board, members);
    let after = cycles(&board.runtime_edges()).into_iter().filter(|(c, _)| c.iter().any(|m| code.contains(m)));
    let edges = after.map(|(_, n)| n).reduce(|a, b| a + b);
    verdict(finding.measure, edges)
}

/// Packages in the cycle with the finding's package, after the move.
fn package_cycle(board: &Board, finding: &Finding, _: &Policy) -> Verdict {
    let program = board.program();
    let package = |file: FileId| {
        let package = program.workspace.package_of(&program.files[file].path)?;
        program.workspace.packages.binary_search_by(|p| p.dir.cmp(&package.dir)).ok()
    };
    let Some(own) = program.file(&finding.path).and_then(package) else { return Verdict::Stays(finding.measure) };
    let before: Vec<Vec<ModuleId>> = program.runtime_edges.iter().map(|e| e.iter().map(|e| e.to).collect()).collect();
    let packages_before = package_components(program, &before, &(0..program.files.len()).map(package).collect::<Vec<_>>(), &[]);
    let Some(cycle) = packages_before.into_iter().find(|c| c.contains(&own)) else { return Verdict::Stays(finding.measure) };
    let edges = board.runtime_edges();
    // A module a move creates belongs to the package of the first declaration it holds.
    let homes: Vec<Option<usize>> = (0..edges.len())
        .map(|m| match m < program.files.len() {
            true => package(m),
            false => board.members(m).first().and_then(|d| package(program.symbols.decls[*d].0)),
        })
        .collect();
    let cut: Vec<(FileId, usize)> =
        board.edits().iter().filter_map(|e| if let Edit::CutImport { file, import } = e { Some((*file, *import)) } else { None }).collect();
    let after = package_components(program, &edges, &homes, &cut);
    let sizes = after.into_iter().filter(|c| c.iter().any(|p| cycle.contains(p))).map(|c| c.len() as u32).reduce(|a, b| a + b);
    verdict(finding.measure, sizes)
}

/// The cycles of workspace packages, from the runtime edges of source modules and their dynamic
/// imports, as `package-cycle` reads them.
fn package_components(
    program: &Program,
    edges: &[Vec<ModuleId>],
    packages: &[Option<usize>],
    cut: &[(FileId, usize)],
) -> Vec<BTreeSet<usize>> {
    let mut graph: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); program.workspace.packages.len()];
    let source = |m: ModuleId| m >= program.files.len() || program.files[m].kind == FileKind::Source;
    for (from, heads) in edges.iter().enumerate().filter(|(m, _)| source(*m)) {
        let Some(from_package) = packages[from] else { continue };
        let mut dynamic = Vec::new();
        if from < program.files.len() {
            for (index, import) in program.files[from].imports.iter().enumerate() {
                if import.kind == ImportKind::Dynamic
                    && !import.type_only
                    && !cut.contains(&(from, index))
                    && let Resolution::File(path) = &program.resolutions[from][index]
                    && let Some(to) = program.file(path)
                {
                    dynamic.push(to);
                }
            }
        }
        graph[from_package].extend(heads.iter().chain(&dynamic).filter_map(|to| packages[*to]).filter(|to| *to != from_package));
    }
    let graph: Vec<Vec<usize>> = graph.into_iter().map(|s| s.into_iter().collect()).collect();
    module_cycle::components(&graph, |p| *p).into_iter().filter(|c| c.len() > 1).map(|c| c.into_iter().collect()).collect()
}

/// Code lines of the largest module that holds the file's code and still has the size of a god
/// module, by the rule's measure.
fn god_module(board: &Board, finding: &Finding, _: &Policy) -> Verdict {
    let program = board.program();
    let Some(file) = program.file(&finding.path) else { return Verdict::Stays(finding.measure) };
    let sizes = holding(board, [file]).into_iter().filter_map(|m| {
        let (lines, literals) = module_lines(&program.files[file], &module_text(board, m));
        (lines >= finding.measure as usize && literals <= lines / 2).then_some(lines as u32)
    });
    verdict(finding.measure, sizes.max())
}

/// The rule run again on each module that holds the file's code.
fn low_cohesion_module(board: &Board, finding: &Finding, policy: &Policy) -> Verdict {
    let program = board.program();
    let Some(file) = program.file(&finding.path) else { return Verdict::Stays(finding.measure) };
    let found = holding(board, [file]).into_iter().flat_map(|m| rerun(program, policy, file, &module_text(board, m), finding, None));
    verdict(finding.measure, found.reduce(|a, b| a.max(b)))
}

/// The text of a module on the Board: a file without the declarations that left it, then the
/// import statements the declarations that arrived use, then those declarations with their export
/// lists, each as written.
fn module_text(board: &Board, module: ModuleId) -> String {
    let program = board.program();
    let text_of = |file: FileId| program.snapshot.text(&program.files[file].path).map_or("", AsRef::as_ref);
    let members: BTreeSet<DeclId> = board.members(module).into_iter().collect();
    let mut out = String::new();
    if module < program.files.len() {
        let text = text_of(module);
        let mut at = 0;
        for decl in decls_of(program, module).filter(|d| !members.contains(d)) {
            let span = program.files[module].decls[program.symbols.decls[decl].1].span;
            out.push_str(&text[at..span.start as usize]);
            at = span.end as usize;
        }
        out.push_str(&text[at..]);
    }
    let arrived: Vec<DeclId> = members.into_iter().filter(|d| program.symbols.decls[*d].0 != module).collect();
    let imports: BTreeSet<(FileId, usize)> = arrived
        .iter()
        .map(|d| program.symbols.decls[*d])
        .flat_map(|(file, index)| program.files[file].decls[index].refs.iter().map(move |r| (file, &r.target)))
        .filter_map(|(file, target)| if let RefTarget::Import { import, .. } = target { Some((file, *import)) } else { None })
        .collect();
    for (file, import) in imports {
        out.push('\n');
        out.push_str(import_statement(text_of(file), program.files[file].imports[import].span));
    }
    // An `export { name }` written apart from the declaration goes with it, once per line.
    let mut lists: BTreeSet<(FileId, usize)> = BTreeSet::new();
    for decl in arrived {
        let (file, index) = program.symbols.decls[decl];
        let (text, decl) = (text_of(file), &program.files[file].decls[index]);
        for export in decl.exports.iter().map(|e| program.files[file].exports[*e].span).filter(|e| !decl.span.contains(*e)) {
            let start = text[..export.start as usize].rfind('\n').map_or(0, |i| i + 1);
            if lists.insert((file, start)) {
                let end = text[start..].find('\n').map_or(text.len(), |i| start + i);
                out.push('\n');
                out.push_str(&text[start..end]);
            }
        }
        out.push('\n');
        out.push_str(&text[decl.span.start as usize..decl.span.end as usize]);
    }
    out
}

/// The statement around an import's specifier: from the line that starts it with `import` or
/// `export` to the end of the specifier's line.
fn import_statement(text: &str, specifier: Span) -> &str {
    let before = &text[..specifier.start as usize];
    let start = before
        .match_indices('\n')
        .map(|(i, _)| i + 1)
        .chain([0])
        .filter(|i| ["import", "export"].iter().any(|k| before[*i..].trim_start().starts_with(k)))
        .max()
        .unwrap_or(0);
    let end = text[specifier.end as usize..].find('\n').map_or(text.len(), |i| specifier.end as usize + i);
    &text[start..end]
}

/// Every declaration of the file is deleted; a file of re-exports alone keeps its finding.
fn unused_file(board: &Board, finding: &Finding, _: &Policy) -> Verdict {
    let program = board.program();
    let Some(file) = program.file(&finding.path) else { return Verdict::Stays(finding.measure) };
    let deleted = deleted(board);
    let mut decls = decls_of(program, file).peekable();
    let gone = decls.peek().is_some() && decls.all(|d| deleted.contains(&d));
    verdict(finding.measure, (!gone).then_some(finding.measure))
}

/// Only credit the precise edit whose receiver and callback were checked.
/// The linked judge verifies the result again on the resulting snapshot.
fn array_pass(board: &Board, finding: &Finding, _: &Policy) -> Verdict {
    let program = board.program();
    if let Some(file) = program.file(&finding.path)
        && let Some(pass) = program.files[file].rewrites.get(&(finding.span.start, finding.span.end))
        && rewrites(board, finding).any(|(span, text)| span == pass.span && text == pass.replacement)
    {
        return Verdict::Cleared;
    }
    Verdict::Stays(finding.measure)
}

/// A graph estimate only. A change to the subject queues it for the full program judge.
fn removed(board: &Board, finding: &Finding, _: &Policy) -> Verdict {
    let program = board.program();
    let Some(file) = program.file(&finding.path) else { return Verdict::Stays(finding.measure) };
    let facts = &program.files[file];
    let decl = facts.decls.iter().find(|d| d.span.contains(finding.span));
    let changed = board.edits().iter().any(|e| match e {
        Edit::Rewrite { file: f, span, .. } if *f == file => {
            finding.span.contains(*span)
                || span.contains(finding.span)
                || decl.is_some_and(|d| d.span.contains(*span))
                || facts.functions.iter().any(|f| f.span.contains(*span) && f.span.contains(finding.span))
        }
        Edit::CutImport { file: f, import } if *f == file => facts
            .exports
            .iter()
            .any(|x| x.span == finding.span && matches!(x.source,crate::model::ExportSource::Reexport{import:i,..} if i==*import)),
        Edit::Retarget { via, .. } => *via == file && finding.rule.name() == "unnecessary-export-hop",
        _ => false,
    });
    verdict(finding.measure, (!changed).then_some(finding.measure))
}

/// A union over slots of the machine the finding is about: `state-explosion` counts the slots it
/// replaces; for the other rules, the states it describes can no longer be written.
fn united(board: &Board, finding: &Finding, policy: &Policy) -> Verdict {
    let program = board.program();
    let Some(file) = program.file(&finding.path) else { return Verdict::Stays(finding.measure) };
    let machines = &program.files[file].machines;
    let overlaps = |machine: usize| machines.get(machine).is_some_and(|m| m.span.contains(finding.span) || finding.span.contains(m.span));
    let merged: Vec<u32> = board
        .edits()
        .iter()
        .filter_map(|e| match e {
            Edit::Unite { file: f, machine, slots, .. } if *f == file && overlaps(*machine) => Some(slots.len().saturating_sub(1) as u32),
            _ => None,
        })
        .collect();
    if merged.is_empty() {
        return match finding.rule.rule().run {
            Run::Local(_) | Run::Pack(_) => rewritten(board, finding, policy),
            _ => Verdict::Stays(finding.measure),
        };
    }
    if finding.rule.rule().max.is_none() {
        return Verdict::Cleared;
    }
    let left = finding.measure.saturating_sub(merged.iter().sum());
    let max = policy.max(finding.rule.rule(), &finding.path);
    verdict(finding.measure, (left >= max).then_some(left))
}

/// The rule run again on the file's text with a rewrite around the finding applied: its findings
/// inside the rewritten span.
fn rewritten(board: &Board, finding: &Finding, policy: &Policy) -> Verdict {
    let program = board.program();
    let Some(file) = program.file(&finding.path) else { return Verdict::Stays(finding.measure) };
    let Some((span, replacement)) = rewrites(board, finding).find(|(span, _)| span.contains(finding.span)) else {
        return Verdict::Stays(finding.measure);
    };
    let text = program.snapshot.text(&finding.path).map_or("", AsRef::as_ref);
    let edited = format!("{}{replacement}{}", &text[..span.start as usize], &text[span.end as usize..]);
    let region = span.start..span.start + replacement.len() as u32;
    verdict(finding.measure, rerun(program, policy, file, &edited, finding, Some(region)).into_iter().reduce(|a, b| a + b))
}

/// The rewrites of the finding's file, in order.
fn rewrites<'b>(board: &'b Board, finding: &'b Finding) -> impl Iterator<Item = (Span, &'b str)> {
    let file = board.program().file(&finding.path);
    board.edits().iter().filter_map(move |e| match e {
        Edit::Rewrite { file: f, span, text } if Some(*f) == file => Some((*span, text.as_str())),
        _ => None,
    })
}

/// The measures of the finding's rule on `text` read as `file`, inside `region` when given.
fn rerun(
    program: &Program,
    policy: &Policy,
    file: FileId,
    text: &str,
    finding: &Finding,
    region: Option<std::ops::Range<u32>>,
) -> Vec<u32> {
    let analysis = analyze_as(program, policy, file, text);
    let rule = finding.rule;
    let inside = |span: Span| region.as_ref().is_none_or(|r| span.start < r.end && r.start < span.end.max(span.start + 1));
    analysis.findings.into_iter().filter(|f| f.rule == rule && inside(f.span)).map(|f| f.measure).collect()
}

/// `text` analyzed as the text of `file`.
pub fn analyze_as(program: &Program, policy: &Policy, file: FileId, text: &str) -> FileAnalysis {
    let facts = &program.files[file];
    let package = program.workspace.package_of(&facts.path);
    let jsx = package.map_or(JsxRuntime::Unknown, |p| p.jsx);
    let released = package.is_some_and(|p| p.released());
    front::analyze_file(
        &facts.path,
        text,
        &FilePolicy { kind: facts.kind, jsx, released, bin: program.workspace.is_bin(&facts.path), policy },
    )
}

fn diff_byte_range(before: &str, after: &str) -> (usize, usize) {
    let b = before.as_bytes();
    let a = after.as_bytes();
    let start = b.iter().zip(a.iter()).take_while(|(x, y)| x == y).count();
    let tail = b[start..].iter().rev().zip(a[start..].iter().rev()).take_while(|(x, y)| x == y).count();
    (start, b.len().saturating_sub(tail))
}

/// Exact base-file byte ranges edited by `patch` for `change.path`, avoiding the coarse bounding
/// box across unrelated hunks (e.g., top-of-file `import`/`const` insertions + body edits).
fn patch_op_ranges(patch: &Patch, change: &super::patch::FileChange) -> Vec<(usize, usize)> {
    let mut ranges: Vec<(usize, usize)> = patch
        .ops
        .iter()
        .filter_map(|op| match op {
            super::patch::FileOp::Replace(p, r, _) if p == &change.path => Some((r.start, r.end)),
            _ => None,
        })
        .collect();
    if ranges.is_empty() {
        if let (Some(b), Some(a)) = (change.before.as_deref(), change.after.as_deref()) {
            ranges.push(diff_byte_range(b, a));
        } else {
            ranges.push((0, usize::MAX));
        }
    }
    ranges
}

fn span_overlaps_ops(span: Span, ops: &[(usize, usize)]) -> bool {
    let s = span.start as usize;
    let e = span.end as usize;
    ops.iter().any(|&(ds, de)| if ds == de { ds > s && ds < e } else { s < de && e > ds })
}

fn touches_program_finding(patch: &Patch, change: &super::patch::FileChange, reported: &[crate::diff::Reported]) -> bool {
    let ops = patch_op_ranges(patch, change);
    reported.iter().any(|r| {
        r.finding.path == change.path
            && !matches!(r.finding.rule.rule().run, Run::Local(_) | Run::TypeAware(_))
            && span_overlaps_ops(r.finding.span, &ops)
    })
}

use super::patch::{Blocker, Patch};
use crate::finding::{Key, Status};
use crate::{closure, diff, gate, program};
use std::collections::BTreeMap;

pub(super) struct Judge<'a> {
    base: &'a Program,
    policy: &'a Policy,
    visible: Vec<Finding>,
    raw: BTreeMap<Key, usize>,
    delta_targets: Vec<Finding>,
}

pub(super) struct Checked {
    pub program: Program,
    raw: BTreeMap<Key, usize>,
    pub findings: Vec<Finding>,
    pub closed: BTreeMap<Key, usize>,
    pub regressions: Vec<(crate::model::RepoPath, String)>,
}

pub(super) struct FastChecked {
    pub closed: BTreeMap<Key, usize>,
    pub cycles_delta: i32,
    pub regressions: Vec<(crate::model::RepoPath, String)>,
}

pub(super) type GraphBatchOutcome = (BTreeMap<crate::model::RepoPath, String>, BTreeMap<Key, usize>);

/// Maximum number of surface-changing files handled by [`Judge::try_judge_scoped_cone`].
pub(super) const SCOPED_CONE_MAX_TOUCHED: usize = 24;

/// Maximum number of transitive importers checked by [`Judge::try_judge_scoped_cone`].
const SCOPED_CONE_MAX_IMPORTERS: usize = 128;

impl Checked {
    pub fn follow_up<'a>(&'a self, policy: &'a Policy) -> Judge<'a> {
        Judge { base: &self.program, policy, visible: self.findings.clone(), raw: self.raw.clone(), delta_targets: Vec::new() }
    }
}

fn counts(findings: &[Finding]) -> BTreeMap<Key, usize> {
    let mut keys = BTreeMap::new();
    for f in findings {
        *keys.entry(f.key()).or_default() += 1;
    }
    keys
}

impl<'a> Judge<'a> {
    pub fn at(base: &'a Program, policy: &'a Policy, raw: Vec<Finding>) -> Self {
        let keys = counts(&raw);
        let visible = gate::gate(base, raw, policy);
        Self { base, policy, visible, raw: keys, delta_targets: Vec::new() }
    }

    pub fn with_delta_targets(mut self, reported: &[crate::diff::Reported]) -> Self {
        self.delta_targets =
            reported.iter().filter(|r| matches!(r.finding.rule.rule().run, Run::Delta(_))).map(|r| r.finding.clone()).collect();
        self
    }

    pub fn judge(&self, patch: &Patch) -> Result<Checked, Blocker> {
        self.judge_impl(patch, program::RebuildMode::Full, false)
    }

    /// Like [`Self::judge`], but skips the PR-size `pr-oversized` gate when verifying an internal
    /// multi-move verification batch (where every individual move already fits within `pr-oversized`
    /// and the composed end-state is always certified with `judge`).
    pub fn judge_batch(&self, patch: &Patch) -> Result<Checked, Blocker> {
        self.judge_impl(patch, program::RebuildMode::Full, true)
    }

    /// Semantic whole-program Judge for Phase 1 batches whose aims are not `study/*` proof rules:
    /// runs full `semantics::solve`, `MachineIndex`, `flow::report`, TypeScript, and graph rules,
    /// while reusing cached unrelated `study/*` proof engines.
    pub fn judge_semantic(&self, patch: &Patch, ignore_oversized: bool) -> Result<Checked, Blocker> {
        self.judge_impl(patch, program::RebuildMode::Semantic, ignore_oversized)
    }

    /// Whether a single move + patch can be verified soundly via [`Self::try_judge_light`]
    /// (`program::rebuild_light`), running full incremental `extract`, `link`, `oracle`,
    /// `evolution`, `geometry`, `TypeAware`, `Delta`, and all ~65 fast `Run::Program` rules
    /// while skipping `semantics::solve`, `MachineIndex`, `flow::report`, and heavy `study/*`
    /// proof engines (which always run in full on the composed end-state).
    pub fn is_light_program_move(&self, mv: &super::Scored, patch: &Patch, reported: &[crate::diff::Reported]) -> bool {
        if patch.files.is_empty() || (mv.mv.aims.is_empty() && mv.payoff.cyclic_files >= 0) {
            return false;
        }
        if !mv.mv.aims.iter().all(|&aim| reported.get(aim).is_some_and(|r| !crate::program::is_heavy_program_rule(r.finding.rule.name()))) {
            return false;
        }
        let mut diff_ops: BTreeMap<FileId, Vec<(usize, usize)>> = BTreeMap::new();
        for c in &patch.files {
            let Some(id) = self.base.file(&c.path) else { continue };
            diff_ops.entry(id).or_default().extend(patch_op_ranges(patch, c));
        }
        if diff_ops.is_empty() {
            return true;
        }
        let overlaps = |file: FileId, span: Span| -> bool { diff_ops.get(&file).is_some_and(|ops| span_overlaps_ops(span, ops)) };
        for f in &self.visible {
            if let Some(id) = self.base.file(&f.path)
                && crate::program::is_heavy_program_rule(f.rule.name())
                && overlaps(id, f.span)
            {
                return false;
            }
        }
        true
    }

    /// Lightweight whole-program Judge for non-flow/non-machine/non-study Tier 3 moves.
    /// Returns `None` whenever preconditions fail or a single-move trial triggers a
    /// summary-dependent TypeAware rule (`floating-promise`, `misused-promise`,
    /// `unnecessary-condition`, `filter-first`) on a modified file so the caller falls back
    /// cleanly to full `self.judge(patch)`.
    pub fn try_judge_light(
        &self,
        patch: &Patch,
        moves: &[&super::Scored],
        reported: &[crate::diff::Reported],
    ) -> Option<Result<Checked, Blocker>> {
        if patch.files.is_empty() || moves.is_empty() {
            return None;
        }
        if !moves.iter().all(|mv| self.is_light_program_move(mv, patch, reported)) {
            return None;
        }
        let res = self.judge_impl(patch, program::RebuildMode::Light, moves.len() > 1);
        if moves.len() == 1
            && let Ok(checked) = &res
        {
            let changed_paths: BTreeSet<&crate::model::RepoPath> = patch.files.iter().map(|f| &f.path).collect();
            if checked.regressions.iter().any(|(path, msg)| {
                changed_paths.contains(path)
                    && ["floating-promise", "misused-promise", "unnecessary-condition", "filter-first"].iter().any(|r| msg.contains(r))
            }) {
                return None;
            }
        }
        Some(res)
    }

    fn judge_impl(&self, patch: &Patch, mode: program::RebuildMode, ignore_oversized: bool) -> Result<Checked, Blocker> {
        let mut profile = crate::program::profile::Clock::default();
        let snapshot = patch.apply(&self.base.snapshot)?;
        profile.mark("overlay");
        let paths = patch.files.iter().map(|f| f.path.clone()).collect();
        let changed_paths: BTreeSet<&crate::model::RepoPath> = patch.files.iter().map(|f| &f.path).collect();
        enum EarlyStop {
            Blocker(Blocker),
            Regressions(Vec<(crate::model::RepoPath, String)>),
        }
        let missing = |p: &Program, i: FileId| {
            let mut missing = BTreeMap::new();
            for (j, import) in p.files[i].imports.iter().enumerate() {
                if matches!(p.resolutions[i][j], Resolution::Unresolved) {
                    *missing.entry(import.specifier.clone()).or_insert(0usize) += 1;
                } else if let crate::model::Uses::Names(names) = &import.uses
                    && p.imports.target(i, j).is_some()
                {
                    for name in names {
                        if super::demand::declared(p, i, j, &name.name).is_none() {
                            *missing.entry(format!("{} from {}", name.name, import.specifier)).or_insert(0) += 1;
                        }
                    }
                }
            }
            missing
        };
        let early = |head: &Program| {
            for change in &patch.files {
                if change.after.is_none() && self.base.file(&change.path).is_some_and(|i| self.base.roots.contains(&i)) {
                    return Err(EarlyStop::Blocker(Blocker::Open(format!("removes entry point {}", change.path))));
                }
                if change.after.is_some() {
                    let Some(i) = head.file(&change.path) else {
                        return Err(EarlyStop::Blocker(Blocker::Source(change.path.clone())));
                    };
                    if !head.files[i].parsed {
                        return Err(EarlyStop::Blocker(Blocker::Regression(format!("cannot parse {}", change.path))));
                    }
                }
            }
            for change in &patch.files {
                if change.after.is_some()
                    && let Some(old_id) = self.base.file(&change.path)
                    && self.base.roots.contains(&old_id)
                    && let Some(new_id) = head.file(&change.path)
                {
                    let public = |facts: &crate::model::FileFacts| {
                        facts.exports.iter().map(|e| (e.name.clone(), e.type_only)).collect::<BTreeSet<_>>()
                    };
                    if public(&head.files[new_id]) != public(&self.base.files[old_id]) {
                        return Err(EarlyStop::Blocker(Blocker::Open(format!("changes entry point exports of {}", change.path))));
                    }
                }
            }
            let check_files = affected_importers(self.base, head, &changed_paths);
            let mut early_regressions = Vec::new();
            for f in check_files {
                let facts = &head.files[f];
                let old = self.base.file(&facts.path);
                let prior = old.map(|i| missing(self.base, i)).unwrap_or_default();
                for (name, count) in missing(head, f) {
                    if count > prior.get(&name).copied().unwrap_or_default() {
                        early_regressions.push((facts.path.clone(), format!("new unresolved import {name} in {}", facts.path)));
                    }
                }
                let prior_type_errors = self.base.checker.type_errors_for(&facts.path);
                for (code, count) in head.checker.type_errors_for(&facts.path) {
                    if count > prior_type_errors.get(&code).copied().unwrap_or_default() {
                        early_regressions.push((facts.path.clone(), format!("new TS{code} type error in {}", facts.path)));
                    }
                }
            }
            if !early_regressions.is_empty() {
                return Err(EarlyStop::Regressions(early_regressions));
            }
            Ok(())
        };
        let built = match mode {
            program::RebuildMode::Light => program::rebuild_light(self.base, &snapshot, self.policy, &paths, early),
            program::RebuildMode::Semantic => program::rebuild_semantic(self.base, &snapshot, self.policy, &paths, early),
            program::RebuildMode::Full | program::RebuildMode::GraphOnly => {
                program::rebuild_checked(self.base, &snapshot, self.policy, &paths, early)
            }
        }
        .map_err(Blocker::Unsupported)?;
        let (head, mut raw) = match built {
            program::RebuildOutcome::Full(head, raw) => (head, raw),
            program::RebuildOutcome::EarlyStop(head, EarlyStop::Regressions(regressions)) => {
                profile.mark("rebuild-early-fail");
                return Ok(Checked { program: head, raw: BTreeMap::new(), findings: Vec::new(), closed: BTreeMap::new(), regressions });
            }
            program::RebuildOutcome::EarlyStop(_, EarlyStop::Blocker(blocker)) => return Err(blocker),
        };
        profile.mark("rebuild");
        let mut regressions = Vec::new();
        let current = counts(&raw);
        let places = crate::correspondence::Correspondence::between(self.base, &head);
        for rule in crate::rules::RULES {
            if let Run::Delta(run) = rule.run {
                run(&places, &mut raw);
            }
        }
        let gated = gate::gate(&head, raw, self.policy);
        let (delta, findings): (Vec<Finding>, Vec<Finding>) = gated.into_iter().partition(|f| matches!(f.rule.rule().run, Run::Delta(_)));
        let changed = |p: &crate::model::RepoPath| self.base.snapshot.text(p) != snapshot.text(p);
        let (reported, closures) = judge_against(&head, &findings, delta, &places, &self.visible, self.policy, changed);
        for r in reported.into_iter().filter(|r| r.status != Status::Inherited) {
            let f = r.finding;
            let reason = format!("{:?} {} at {}:{}", r.status, f.rule.name(), f.path, f.span.line);
            if f.rule.name() == crate::rules::pr_oversized::RULE.id {
                if ignore_oversized {
                    continue;
                }
                return Err(Blocker::Oversized(reason));
            }
            regressions.push((f.path, reason));
        }
        let mut closed: BTreeMap<Key, usize> = BTreeMap::new();
        for c in closures {
            if c.verdict != closure::Verdict::Cured {
                continue;
            }
            if let Some(n) = self.raw.get(&c.key)
                && current.get(&c.key).copied().unwrap_or_default() >= *n
            {
                regressions.push((c.path, format!("newly masked {}", c.key.as_str())));
            } else {
                *closed.entry(c.key).or_default() += 1;
            }
        }
        // Credit `--diff` delta findings (`bolted-on-parameter`, `complexity-regression`) when
        // the patch directly reduces the regressed metric at the corresponding function.
        for df in &self.delta_targets {
            let Some(base_fn) = self.base.function_at(&df.path, df.span) else { continue };
            let Some((_, head_fn)) = places.functions().find(|&(b, _)| b == base_fn) else { continue };
            let cured = match df.rule.name() {
                "bolted-on-parameter" => head.function(head_fn).params.len() < self.base.function(base_fn).params.len(),
                "complexity-regression" => head.function(head_fn).cognitive < self.base.function(base_fn).cognitive,
                _ => false,
            };
            if cured {
                *closed.entry(df.key()).or_default() += 1;
            }
        }
        profile.mark("verify");
        Ok(Checked { program: head, raw: current, findings, closed, regressions })
    }

    /// Whether a single move + patch satisfies all preconditions of [`Self::try_judge_fast`]
    /// (local/type-aware aims, no overlapping `Run::Program` finding, and unchanged module surface).
    pub fn is_fast_move(&self, mv: &super::Scored, patch: &Patch, reported: &[crate::diff::Reported]) -> bool {
        if !patch.mapping.is_empty() || patch.files.is_empty() || mv.payoff.cyclic_files != 0 || mv.mv.aims.is_empty() {
            return false;
        }
        if !mv
            .mv
            .aims
            .iter()
            .all(|&aim| reported.get(aim).is_some_and(|r| matches!(r.finding.rule.rule().run, Run::Local(_) | Run::TypeAware(_))))
        {
            return false;
        }
        patch.files.iter().all(|change| {
            let Some(after) = change.after.as_deref() else { return false };
            let Some(file_id) = self.base.file(&change.path) else { return false };
            if touches_program_finding(patch, change, reported) {
                return false;
            }
            let analysis = analyze_as(self.base, self.policy, file_id, after);
            analysis.facts.parsed && same_module_surface(&self.base.files[file_id], &analysis.facts)
        })
    }

    /// Signature-stable single-file fast Judge: verifies local/type-aware rewrites that
    /// keep every edited file's imports, exports, and exported signatures unchanged by running
    /// only `front::analyze_file` + single-project `tsrs` on the edited file(s). Returns `None`
    /// to fall back to full `self.judge(patch)` whenever cross-file or program rules may be affected.
    /// The final composed end-state is always certified by full `self.judge`.
    pub fn try_judge_fast(
        &self,
        patch: &Patch,
        moves: &[&super::Scored],
        reported: &[crate::diff::Reported],
    ) -> Option<Result<FastChecked, Blocker>> {
        if !patch.mapping.is_empty() || patch.files.is_empty() || moves.is_empty() {
            return None;
        }
        for mv in moves {
            if mv.payoff.cyclic_files != 0 || mv.mv.aims.is_empty() {
                return None;
            }
            for &aim in &mv.mv.aims {
                let run = &reported.get(aim)?.finding.rule.rule().run;
                if !matches!(run, Run::Local(_) | Run::TypeAware(_)) {
                    return None;
                }
            }
        }
        let mut changed_ids = Vec::with_capacity(patch.files.len());
        let mut analyzed: Vec<(FileId, &crate::model::RepoPath, crate::front::FileAnalysis)> = Vec::with_capacity(patch.files.len());
        for change in &patch.files {
            let after = change.after.as_deref()?;
            if touches_program_finding(patch, change, reported) {
                return None;
            }
            let file_id = self.base.file(&change.path)?;
            let analysis = analyze_as(self.base, self.policy, file_id, after);
            if !analysis.facts.parsed {
                return Some(Err(Blocker::Regression(format!("cannot parse {}", change.path))));
            }
            if !same_module_surface(&self.base.files[file_id], &analysis.facts) {
                return None;
            }
            changed_ids.push(file_id);
            analyzed.push((file_id, &change.path, analysis));
        }
        let snapshot = match patch.apply(&self.base.snapshot) {
            Ok(s) => s,
            Err(e) => return Some(Err(e)),
        };
        let after_facts: BTreeMap<FileId, &crate::model::FileFacts> = analyzed.iter().map(|(id, _, a)| (*id, &a.facts)).collect();
        let (projects, typecheck_findings) =
            match crate::front::oracle::check_files_fast(self.base, &snapshot, self.policy, &changed_ids, &after_facts) {
                Ok(v) => v,
                Err(e) => return Some(Err(Blocker::Unsupported(e))),
            };
        let mut regressions = Vec::new();
        for &(_, path, _) in &analyzed {
            let prior_type_errors = self.base.checker.type_errors_for(path);
            for (code, count) in projects.type_errors_for(path) {
                if count > prior_type_errors.get(&code).copied().unwrap_or_default() {
                    regressions.push((path.clone(), format!("new TS{code} type error in {path}")));
                }
            }
        }
        let changed_paths: BTreeSet<&crate::model::RepoPath> = patch.files.iter().map(|f| &f.path).collect();
        let mut raw_after: Vec<Finding> = analyzed.iter().flat_map(|(_, _, a)| a.findings.iter().cloned()).collect();
        raw_after.extend(typecheck_findings.into_iter().filter(|f| changed_paths.contains(&f.path)));
        let raw_after_counts = counts(&raw_after);

        let active = |rule: crate::finding::RuleId, path: &crate::model::RepoPath| {
            self.policy.priority(rule, path, self.base.profile(path)).is_some()
        };
        raw_after.retain(|f| active(f.rule, &f.path));
        let shadowed = crate::gate::shadow(raw_after);
        let mut supps: BTreeMap<crate::model::RepoPath, Vec<crate::model::Suppression>> = BTreeMap::new();
        for (_, path, a) in &analyzed {
            if !a.facts.suppressions.is_empty() {
                supps.insert((*path).clone(), a.facts.suppressions.clone());
            }
        }
        let gated_after =
            crate::rules::suppression::apply(supps.iter().map(|(p, s)| (p, s.as_slice())), shadowed, |rule, path| active(rule, path));
        let mut after_counts: BTreeMap<Key, usize> = BTreeMap::new();
        let mut after_sample: BTreeMap<Key, &Finding> = BTreeMap::new();
        for f in &gated_after {
            let k = f.key();
            *after_counts.entry(k.clone()).or_default() += 1;
            after_sample.entry(k).or_insert(f);
        }
        let mut before_counts: BTreeMap<Key, usize> = BTreeMap::new();
        let mut before_path: BTreeMap<Key, &crate::model::RepoPath> = BTreeMap::new();
        for f in &self.visible {
            if changed_paths.contains(&f.path) && matches!(f.rule.rule().run, Run::Local(_) | Run::TypeAware(_)) {
                let k = f.key();
                *before_counts.entry(k.clone()).or_default() += 1;
                before_path.entry(k).or_insert(&f.path);
            }
        }
        for (key, &n_after) in &after_counts {
            let n_before = before_counts.get(key).copied().unwrap_or_default();
            if n_after > n_before
                && let Some(f) = after_sample.get(key)
            {
                regressions.push((f.path.clone(), format!("New {} at {}:{}", f.rule.name(), f.path, f.span.line)));
            }
        }
        let mut closed: BTreeMap<Key, usize> = BTreeMap::new();
        for (key, &n_before) in &before_counts {
            let n_after = after_counts.get(key).copied().unwrap_or_default();
            if n_after < n_before {
                let delta = n_before - n_after;
                let base_raw = self.raw.get(key).copied().unwrap_or_default();
                let cur_raw = raw_after_counts.get(key).copied().unwrap_or_default();
                if base_raw > 0 && cur_raw >= base_raw {
                    if let Some(p) = before_path.get(key) {
                        regressions.push(((*p).clone(), format!("newly masked {}", key.as_str())));
                    }
                } else {
                    *closed.entry(key.clone()).or_default() += delta;
                }
            }
        }
        Some(Ok(FastChecked { closed, cycles_delta: 0, regressions }))
    }

    /// 1-shot per-file independent verifier for a wave of file-disjoint, signature-stable
    /// single-file moves. Because every move preserves its file's exported module surface
    /// (`same_module_surface`), running one `oracle::check_files_fast` pass over all files in the
    /// wave yields exact, independent pass/fail verdicts per move with zero bisection.
    pub fn judge_fast_independent(
        &self,
        items: &[(usize, &super::Scored, &Patch)],
        reported: &[crate::diff::Reported],
    ) -> Vec<(usize, Option<Result<FastChecked, Blocker>>)> {
        let mut results: Vec<(usize, Option<Result<FastChecked, Blocker>>)> = items.iter().map(|&(id, _, _)| (id, None)).collect();
        struct Prepared<'a> {
            slot: usize,
            file_id: FileId,
            path: &'a crate::model::RepoPath,
            after_arc: std::sync::Arc<str>,
            analysis: FileAnalysis,
        }
        let mut eligible: Vec<(usize, FileId, &crate::model::RepoPath, &std::sync::Arc<str>)> = Vec::with_capacity(items.len());
        let mut seen_files: BTreeSet<FileId> = BTreeSet::new();
        for (slot, &(_, mv, patch)) in items.iter().enumerate() {
            if !patch.mapping.is_empty() || patch.files.len() != 1 || mv.payoff.cyclic_files != 0 || mv.mv.aims.is_empty() {
                continue;
            }
            if !mv
                .mv
                .aims
                .iter()
                .all(|&aim| reported.get(aim).is_some_and(|r| matches!(r.finding.rule.rule().run, Run::Local(_) | Run::TypeAware(_))))
            {
                continue;
            }
            let change = &patch.files[0];
            let Some(after_arc) = change.after.as_ref() else { continue };
            if touches_program_finding(patch, change, reported) {
                continue;
            }
            let Some(file_id) = self.base.file(&change.path) else { continue };
            if !seen_files.insert(file_id) {
                continue;
            }
            eligible.push((slot, file_id, &change.path, after_arc));
        }
        use rayon::prelude::*;
        let analyzed: Vec<_> = eligible
            .into_par_iter()
            .map(|(slot, file_id, path, after_arc)| {
                (slot, file_id, path, after_arc, analyze_as(self.base, self.policy, file_id, after_arc))
            })
            .collect();
        let mut ready: Vec<Prepared<'_>> = Vec::with_capacity(analyzed.len());
        for (slot, file_id, path, after_arc, analysis) in analyzed {
            if !analysis.facts.parsed {
                results[slot].1 = Some(Err(Blocker::Regression(format!("cannot parse {path}"))));
                continue;
            }
            if !same_module_surface(&self.base.files[file_id], &analysis.facts) {
                continue;
            }
            ready.push(Prepared { slot, file_id, path, after_arc: std::sync::Arc::clone(after_arc), analysis });
        }
        if ready.is_empty() {
            return results;
        }
        let combined_ops: Vec<super::patch::FileOp> = ready
            .iter()
            .map(|p| {
                let before_len = self.base.snapshot.text(p.path).map_or(0, |t| t.len());
                super::patch::FileOp::Replace(p.path.clone(), 0..before_len, std::sync::Arc::clone(&p.after_arc))
            })
            .collect();
        let Ok(merged_patch) = Patch::from_ops_lazy(&self.base.snapshot, combined_ops) else { return results };
        let Ok(snapshot) = merged_patch.apply(&self.base.snapshot) else { return results };
        let changed_ids: Vec<FileId> = ready.iter().map(|p| p.file_id).collect();
        let after_facts: BTreeMap<FileId, &crate::model::FileFacts> = ready.iter().map(|p| (p.file_id, &p.analysis.facts)).collect();
        let Ok((projects, typecheck_findings)) =
            crate::front::oracle::check_files_fast(self.base, &snapshot, self.policy, &changed_ids, &after_facts)
        else {
            return results;
        };
        let mut tc_by_path: BTreeMap<crate::model::RepoPath, Vec<Finding>> = BTreeMap::new();
        for f in typecheck_findings {
            tc_by_path.entry(f.path.clone()).or_default().push(f);
        }
        let mut visible_by_path: BTreeMap<&crate::model::RepoPath, Vec<&Finding>> = BTreeMap::new();
        for f in &self.visible {
            if matches!(f.rule.rule().run, Run::Local(_) | Run::TypeAware(_)) {
                visible_by_path.entry(&f.path).or_default().push(f);
            }
        }
        let active = |rule: crate::finding::RuleId, path: &crate::model::RepoPath| {
            self.policy.priority(rule, path, self.base.profile(path)).is_some()
        };
        for item in ready {
            let mut regressions = Vec::new();
            let prior_type_errors = self.base.checker.type_errors_for(item.path);
            for (code, count) in projects.type_errors_for(item.path) {
                if count > prior_type_errors.get(&code).copied().unwrap_or_default() {
                    regressions.push((item.path.clone(), format!("new TS{code} type error in {}", item.path)));
                }
            }
            let mut raw_after: Vec<Finding> = item.analysis.findings;
            if let Some(tc) = tc_by_path.remove(item.path) {
                raw_after.extend(tc);
            }
            let raw_after_counts = counts(&raw_after);
            raw_after.retain(|f| active(f.rule, &f.path));
            let shadowed = crate::gate::shadow(raw_after);
            let mut supps: BTreeMap<crate::model::RepoPath, Vec<crate::model::Suppression>> = BTreeMap::new();
            if !item.analysis.facts.suppressions.is_empty() {
                supps.insert(item.path.clone(), item.analysis.facts.suppressions.clone());
            }
            let gated_after =
                crate::rules::suppression::apply(supps.iter().map(|(p, s)| (p, s.as_slice())), shadowed, |rule, path| active(rule, path));
            let mut after_counts: BTreeMap<Key, usize> = BTreeMap::new();
            let mut after_sample: BTreeMap<Key, &Finding> = BTreeMap::new();
            for f in &gated_after {
                let k = f.key();
                *after_counts.entry(k.clone()).or_default() += 1;
                after_sample.entry(k).or_insert(f);
            }
            let mut before_counts: BTreeMap<Key, usize> = BTreeMap::new();
            for f in visible_by_path.get(item.path).into_iter().flatten() {
                *before_counts.entry(f.key()).or_default() += 1;
            }
            for (key, &n_after) in &after_counts {
                let n_before = before_counts.get(key).copied().unwrap_or_default();
                if n_after > n_before
                    && let Some(f) = after_sample.get(key)
                {
                    regressions.push((f.path.clone(), format!("New {} at {}:{}", f.rule.name(), f.path, f.span.line)));
                }
            }
            let mut closed: BTreeMap<Key, usize> = BTreeMap::new();
            for (key, &n_before) in &before_counts {
                let n_after = after_counts.get(key).copied().unwrap_or_default();
                if n_after < n_before {
                    let delta = n_before - n_after;
                    let base_raw = self.raw.get(key).copied().unwrap_or_default();
                    let cur_raw = raw_after_counts.get(key).copied().unwrap_or_default();
                    if base_raw > 0 && cur_raw >= base_raw {
                        regressions.push((item.path.clone(), format!("newly masked {}", key.as_str())));
                    } else {
                        *closed.entry(key.clone()).or_default() += delta;
                    }
                }
            }
            results[item.slot].1 = Some(Ok(FastChecked { closed, cycles_delta: 0, regressions }));
        }
        results
    }

    /// Exact transitive cone for a modify-only patch, parsing each modified file once so moves
    /// that keep `exported_surface_affects_importers == false` get a 1-file cone instead of
    /// expanding all transitive importers.
    pub fn exact_cone_files(&self, patch: &Patch) -> Option<BTreeSet<FileId>> {
        if patch.files.is_empty() || patch.files.len() > SCOPED_CONE_MAX_TOUCHED {
            return None;
        }
        let mut touched = BTreeSet::new();
        let mut expand = BTreeSet::new();
        for c in &patch.files {
            let after = c.after.as_deref()?;
            let id = self.base.file(&c.path)?;
            if self.base.files[id].kind != FileKind::Source || self.base.templated[id] {
                return None;
            }
            touched.insert(id);
            let analysis = analyze_as(self.base, self.policy, id, after);
            if analysis.facts.parsed && exported_surface_affects_importers(self.base, id, &analysis.facts) {
                expand.insert(id);
            }
        }
        if expand.is_empty() {
            return Some(touched);
        }
        let importers = transitive_importers(self.base, &expand, &touched);
        if importers.len() > SCOPED_CONE_MAX_IMPORTERS {
            return None;
        }
        touched.extend(importers);
        Some(touched)
    }

    /// Fast syntax-parse + exact `Run::Delta` + `god-module` / `cognitive-complexity` pre-filter
    /// (no TypeScript invocation), rejecting parse errors, signature regressions, and worsened
    /// file/function complexity in ~0.2ms before `tsrs` waves or full rebuilds.
    pub fn prefilter_parse_and_delta(&self, patch: &Patch) -> Option<Blocker> {
        let mut modified = Vec::new();
        for c in &patch.files {
            if let (Some(after), Some(id)) = (c.after.as_deref(), self.base.file(&c.path)) {
                let analysis = analyze_as(self.base, self.policy, id, after);
                if !analysis.facts.parsed {
                    return Some(Blocker::Regression(format!("cannot parse {}", c.path)));
                }
                if analysis.facts.suppressions.is_empty() {
                    let (lines, literals) = analysis.facts.lines;
                    let top_callables = analysis.facts.functions.iter().filter(|fn_| fn_.top_level).count();
                    let raw_lines = after.lines().count();
                    if top_callables >= 25
                        && raw_lines >= 600
                        && lines >= 600
                        && literals <= lines / 2
                        && let Some(old_god) = self.visible.iter().find(|f| f.path == c.path && f.rule.name() == "god-module")
                        && lines as u32 > old_god.measure
                    {
                        return Some(Blocker::Regression(format!("Worsened god-module at {}:1", c.path)));
                    }
                    let cc_active = crate::finding::RuleId::parse("cognitive-complexity")
                        .is_some_and(|r| self.policy.priority(r, &c.path, self.base.profile(&c.path)).is_some());
                    if cc_active {
                        for f in &analysis.findings {
                            if f.rule.name() != "cognitive-complexity" {
                                continue;
                            }
                            let matching_old: Vec<&Finding> = self
                                .visible
                                .iter()
                                .filter(|o| o.path == c.path && o.rule.name() == "cognitive-complexity" && o.anchor == f.anchor)
                                .collect();
                            if matching_old.len() == 1
                                && analysis
                                    .findings
                                    .iter()
                                    .filter(|n| n.rule.name() == "cognitive-complexity" && n.anchor == f.anchor)
                                    .count()
                                    == 1
                                && f.measure > matching_old[0].measure
                            {
                                return Some(Blocker::Regression(format!("Worsened cognitive-complexity at {}:{}", c.path, f.span.line)));
                            }
                        }
                    }
                }
                modified.push((id, analysis));
            }
        }
        if modified.is_empty() {
            return None;
        }
        let mod_map: BTreeMap<FileId, &FileAnalysis> = modified.iter().map(|(id, a)| (*id, a)).collect();
        if let DeltaCheck::Regression(msg) = check_delta_safety_refs(self.base, self.policy, &mod_map, &[]) {
            return Some(Blocker::Regression(msg));
        }
        None
    }

    /// Ultra-fast batched pure-graph pre-filter (~250ms per 24-move wave, zero `tsrs`, zero
    /// `externals::load`): runs `program::rebuild_graph_only` on a merged wave of `writes`-disjoint
    /// moves and returns `(reg_by_path, closed_keys)` so the caller can reject every isolated
    /// pure-graph culprit (`tangle`, `hub-module`, `duplicate-code`, `unused-export`, `deps-bag`,
    /// `unpassed-prop`, `dead-default`, `layer-inversion`, `hotspot-function`, unresolved imports)
    /// and every pure-graph `NoBenefit` move in 1 shot before TypeScript runs.
    pub fn prefilter_graph_batch(&self, patch: &Patch) -> Result<GraphBatchOutcome, Blocker> {
        let snapshot = patch.apply(&self.base.snapshot)?;
        let paths: BTreeSet<crate::model::RepoPath> = patch.files.iter().map(|f| f.path.clone()).collect();
        let changed_paths: BTreeSet<&crate::model::RepoPath> = patch.files.iter().map(|f| &f.path).collect();
        let missing = |p: &Program, i: FileId| {
            let mut missing = BTreeMap::new();
            for (j, import) in p.files[i].imports.iter().enumerate() {
                if matches!(p.resolutions[i][j], Resolution::Unresolved) {
                    *missing.entry(import.specifier.clone()).or_insert(0usize) += 1;
                } else if let crate::model::Uses::Names(names) = &import.uses
                    && p.imports.target(i, j).is_some()
                {
                    for name in names {
                        if super::demand::declared(p, i, j, &name.name).is_none() {
                            *missing.entry(format!("{} from {}", name.name, import.specifier)).or_insert(0) += 1;
                        }
                    }
                }
            }
            missing
        };
        let early = |head: &Program| -> Result<(), BTreeMap<crate::model::RepoPath, String>> {
            let mut errs = BTreeMap::new();
            for change in &patch.files {
                if change.after.is_none() && self.base.file(&change.path).is_some_and(|i| self.base.roots.contains(&i)) {
                    errs.entry(change.path.clone()).or_insert_with(|| format!("removes entry point {}", change.path));
                }
                if change.after.is_some() {
                    let Some(i) = head.file(&change.path) else {
                        errs.entry(change.path.clone()).or_insert_with(|| format!("missing {}", change.path));
                        continue;
                    };
                    if !head.files[i].parsed {
                        errs.entry(change.path.clone()).or_insert_with(|| format!("cannot parse {}", change.path));
                    }
                }
                if change.after.is_some()
                    && let Some(old_id) = self.base.file(&change.path)
                    && self.base.roots.contains(&old_id)
                    && let Some(new_id) = head.file(&change.path)
                {
                    let public = |facts: &crate::model::FileFacts| {
                        facts.exports.iter().map(|e| (e.name.clone(), e.type_only)).collect::<BTreeSet<_>>()
                    };
                    if public(&head.files[new_id]) != public(&self.base.files[old_id]) {
                        errs.entry(change.path.clone()).or_insert_with(|| format!("changes entry point exports of {}", change.path));
                    }
                }
            }
            for f in affected_importers(self.base, head, &changed_paths) {
                let facts = &head.files[f];
                let prior = self.base.file(&facts.path).map(|i| missing(self.base, i)).unwrap_or_default();
                for (name, count) in missing(head, f) {
                    if count > prior.get(&name).copied().unwrap_or_default() {
                        errs.entry(facts.path.clone()).or_insert_with(|| format!("new unresolved import {name} in {}", facts.path));
                    }
                }
            }
            if errs.is_empty() { Ok(()) } else { Err(errs) }
        };
        let built = program::rebuild_graph_only(self.base, &snapshot, self.policy, &paths, early).map_err(Blocker::Unsupported)?;
        let (head, mut raw) = match built {
            program::RebuildOutcome::Full(head, raw) => (head, raw),
            program::RebuildOutcome::EarlyStop(_, errs) => return Ok((errs, BTreeMap::new())),
        };
        let current = counts(&raw);
        let places = crate::correspondence::Correspondence::between(self.base, &head);
        for rule in crate::rules::RULES {
            if let Run::Delta(run) = rule.run {
                run(&places, &mut raw);
            }
        }
        let gated = gate::gate(&head, raw, self.policy);
        let (delta, findings): (Vec<Finding>, Vec<Finding>) = gated.into_iter().partition(|f| matches!(f.rule.rule().run, Run::Delta(_)));
        let changed = |p: &crate::model::RepoPath| self.base.snapshot.text(p) != snapshot.text(p);
        let (reported, closures) = judge_against(&head, &findings, delta, &places, &self.visible, self.policy, changed);
        const SHADOWED_BY_TYPEAWARE: &[&str] = &["type-assertion", "ignored-pure-return", "misused-promise", "unsafe-template-value"];
        let mut reg_by_path: BTreeMap<crate::model::RepoPath, String> = BTreeMap::new();
        for r in reported.into_iter().filter(|r| r.status != Status::Inherited) {
            let f = r.finding;
            let name = f.rule.name();
            if name == crate::rules::pr_oversized::RULE.id {
                continue;
            }
            if !matches!(f.rule.rule().run, Run::TypeAware(_)) && !SHADOWED_BY_TYPEAWARE.contains(&name) {
                let reason = format!("{:?} {} at {}:{}", r.status, name, f.path, f.span.line);
                reg_by_path.entry(f.path).or_insert(reason);
            }
        }
        let mut closed: BTreeMap<Key, usize> = BTreeMap::new();
        for c in closures {
            if c.verdict != closure::Verdict::Cured {
                continue;
            }
            let rule_name = c.key.as_str().split(':').next().unwrap_or("");
            let is_ta = crate::finding::RuleId::parse(rule_name)
                .is_some_and(|r| matches!(r.rule().run, Run::TypeAware(_)) || crate::program::is_heavy_program_rule(r.name()));
            if is_ta {
                continue;
            }
            if let Some(n) = self.raw.get(&c.key)
                && current.get(&c.key).copied().unwrap_or_default() >= *n
            {
                reg_by_path.entry(c.path).or_insert_with(|| format!("newly masked {}", c.key.as_str()));
            } else {
                *closed.entry(c.key).or_default() += 1;
            }
        }
        Ok((reg_by_path, closed))
    }

    /// Fast single-tsconfig TypeScript check for `target` under `patch` (~0.25s instead of a full
    /// whole-program rebuild), used by `choose()` to binary-search the exact culprit move behind
    /// a cross-package `new TS<code> type error in <target>`.
    pub fn has_ts_regression_in_file(&self, patch: &Patch, target: &crate::model::RepoPath) -> bool {
        let Some(target_id) = self.base.file(target) else { return false };
        let Ok(snapshot) = patch.apply(&self.base.snapshot) else { return false };
        let Ok(after) = crate::front::oracle::type_errors_for_file(self.base, &snapshot, target_id) else {
            return false;
        };
        let prior = self.base.checker.type_errors_for(target);
        after.into_iter().any(|(code, count)| count > prior.get(&code).copied().unwrap_or_default())
    }

    /// 1-shot parallel TypeScript type-error pre-filter for a wave of cone-disjoint modify-only
    /// Tier 3 candidates. Runs ONE `oracle::check_files_fast` pass over the merged wave and
    /// returns `Some(Blocker::Regression("new TS..."))` for any candidate whose cone introduces a
    /// new TypeScript error, rejecting broken candidates before they poison full-rebuild batches.
    pub fn prefilter_type_errors(&self, items: &[(usize, &Patch, &BTreeSet<FileId>)]) -> Vec<(usize, Option<Blocker>)> {
        let mut out: Vec<(usize, Option<Blocker>)> = items.iter().map(|&(id, _, _)| (id, None)).collect();
        if items.is_empty() {
            return out;
        }
        struct PreItem<'a> {
            slot: usize,
            cone_paths: Vec<&'a crate::model::RepoPath>,
            modified: Vec<(FileId, FileAnalysis)>,
        }
        let mut ready: Vec<PreItem<'_>> = Vec::with_capacity(items.len());
        let mut used: BTreeSet<FileId> = BTreeSet::new();
        let mut combined_ops = Vec::new();
        let mut all_cone_ids = Vec::new();
        for (slot, &(_, patch, cone)) in items.iter().enumerate() {
            if !cone.is_disjoint(&used) {
                continue;
            }
            let mut modified = Vec::with_capacity(patch.files.len());
            let mut parse_err = None;
            let mut ok = true;
            for c in &patch.files {
                let (Some(after), Some(id)) = (c.after.as_ref(), self.base.file(&c.path)) else {
                    ok = false;
                    break;
                };
                let analysis = analyze_as(self.base, self.policy, id, after);
                if !analysis.facts.parsed {
                    parse_err = Some(Blocker::Regression(format!("cannot parse {}", c.path)));
                    break;
                }
                modified.push((id, analysis));
            }
            if let Some(err) = parse_err {
                out[slot].1 = Some(err);
                continue;
            }
            if !ok {
                continue;
            }
            let mod_map: BTreeMap<FileId, FileAnalysis> = modified.into_iter().collect();
            if let DeltaCheck::Regression(msg) = check_delta_safety(self.base, self.policy, &mod_map, &[]) {
                out[slot].1 = Some(Blocker::Regression(msg));
                continue;
            }
            let modified: Vec<(FileId, FileAnalysis)> = mod_map.into_iter().collect();
            for c in &patch.files {
                let Some(after) = c.after.as_ref() else { continue };
                let before_len = self.base.snapshot.text(&c.path).map_or(0, |t| t.len());
                combined_ops.push(super::patch::FileOp::Replace(c.path.clone(), 0..before_len, std::sync::Arc::clone(after)));
            }
            let cone_paths: Vec<&crate::model::RepoPath> = cone.iter().map(|&id| &self.base.files[id].path).collect();
            used.extend(cone.iter().copied());
            all_cone_ids.extend(cone.iter().copied());
            ready.push(PreItem { slot, cone_paths, modified });
        }
        if ready.is_empty() {
            return out;
        }
        all_cone_ids.sort_unstable();
        all_cone_ids.dedup();
        let Ok(merged_patch) = Patch::from_ops_lazy(&self.base.snapshot, combined_ops) else { return out };
        let Ok(merged_snapshot) = merged_patch.apply(&self.base.snapshot) else { return out };
        let after_facts: BTreeMap<FileId, &crate::model::FileFacts> =
            ready.iter().flat_map(|item| item.modified.iter().map(|(id, a)| (*id, &a.facts))).collect();
        let Ok((projects, _)) =
            crate::front::oracle::check_files_fast(self.base, &merged_snapshot, self.policy, &all_cone_ids, &after_facts)
        else {
            return out;
        };
        for item in ready {
            'paths: for path in item.cone_paths {
                let prior = self.base.checker.type_errors_for(path);
                for (code, count) in projects.type_errors_for(path) {
                    if count > prior.get(&code).copied().unwrap_or_default() {
                        out[item.slot].1 = Some(Blocker::Regression(format!("new TS{code} type error in {path}")));
                        break 'paths;
                    }
                }
            }
        }
        out
    }

    /// Fast single-move TypeScript error pre-filter for Tier 3 moves with large importer cones or
    /// created files. Compiles only the `tsconfig` project(s) of the modified existing base files
    /// against the patched snapshot and rejects immediately if any modified base file gets a new
    /// TS error.
    pub fn prefilter_single_type_errors(&self, patch: &Patch) -> Option<Blocker> {
        let mut modified = Vec::new();
        for c in &patch.files {
            if let (Some(after), Some(id)) = (c.after.as_deref(), self.base.file(&c.path)) {
                let analysis = analyze_as(self.base, self.policy, id, after);
                if !analysis.facts.parsed {
                    return Some(Blocker::Regression(format!("cannot parse {}", c.path)));
                }
                modified.push((id, &c.path, analysis));
            }
        }
        if modified.is_empty() {
            return None;
        }
        let mod_map: BTreeMap<FileId, &FileAnalysis> = modified.iter().map(|(id, _, a)| (*id, a)).collect();
        if let DeltaCheck::Regression(msg) = check_delta_safety_refs(self.base, self.policy, &mod_map, &[]) {
            return Some(Blocker::Regression(msg));
        }
        let snapshot = patch.apply(&self.base.snapshot).ok()?;
        let changed_ids: Vec<FileId> = modified.iter().map(|(id, _, _)| *id).collect();
        let after_facts: BTreeMap<FileId, &crate::model::FileFacts> = modified.iter().map(|(id, _, a)| (*id, &a.facts)).collect();
        let (projects, _) = crate::front::oracle::check_files_fast(self.base, &snapshot, self.policy, &changed_ids, &after_facts).ok()?;
        for &(_, path, _) in &modified {
            let prior = self.base.checker.type_errors_for(path);
            for (code, count) in projects.type_errors_for(path) {
                if count > prior.get(&code).copied().unwrap_or_default() {
                    return Some(Blocker::Regression(format!("new TS{code} type error in {path}")));
                }
            }
        }
        None
    }

    /// 1-shot per-cone independent verifier for a wave of cone-disjoint modify-only `ScopedCone`
    /// moves (`created.is_empty() && deleted.is_empty()`). Each move's `GraphOverlay` runs
    /// independently; all surviving cones share ONE `oracle::check_files_fast` pass and diff
    /// local/type-aware findings independently per cone with zero bisection.
    pub fn judge_scoped_cone_independent(
        &self,
        items: &[(usize, &super::Scored, &Patch)],
        reported: &[crate::diff::Reported],
    ) -> Vec<(usize, Option<Result<FastChecked, Blocker>>)> {
        let mut results: Vec<(usize, Option<Result<FastChecked, Blocker>>)> = items.iter().map(|&(id, _, _)| (id, None)).collect();
        if !self.delta_targets.is_empty() || items.is_empty() {
            return results;
        }
        struct ConeItem<'a> {
            slot: usize,
            patch: &'a Patch,
            modified: BTreeMap<FileId, FileAnalysis>,
            importer_cone: BTreeSet<FileId>,
            cone_paths: BTreeSet<crate::model::RepoPath>,
            surviving_god_modules: BTreeSet<crate::model::RepoPath>,
            cycles_delta: i32,
            regressions: Vec<(crate::model::RepoPath, String)>,
            closed: BTreeMap<Key, usize>,
        }
        let mut ready: Vec<ConeItem<'_>> = Vec::with_capacity(items.len());
        let mut used_cone: BTreeSet<FileId> = BTreeSet::new();
        let empty_created: Vec<(crate::model::RepoPath, FileAnalysis)> = Vec::new();
        let empty_deleted: BTreeSet<FileId> = BTreeSet::new();

        enum ConePrep<'a> {
            Skip,
            Early(Result<FastChecked, Blocker>),
            Ready(ConeItem<'a>, BTreeSet<FileId>),
        }
        use rayon::prelude::*;
        let prepared: Vec<(usize, ConePrep<'_>)> = items
            .par_iter()
            .enumerate()
            .map(|(slot, &(_, mv, patch))| {
                if patch.files.is_empty() || patch.files.len() > SCOPED_CONE_MAX_TOUCHED {
                    return (slot, ConePrep::Skip);
                }
                if mv.mv.aims.is_empty() && mv.payoff.cyclic_files >= 0 {
                    return (slot, ConePrep::Skip);
                }
                if !mv.mv.aims.iter().all(|&aim| reported.get(aim).is_some_and(|r| is_scoped_cone_aim(r.finding.rule.rule()))) {
                    return (slot, ConePrep::Skip);
                }
                for change in &patch.files {
                    if is_manifest_path(&change.path) || !crate::workspace::is_source(&change.path) || self.policy.is_excluded(&change.path)
                    {
                        return (slot, ConePrep::Skip);
                    }
                    if change.after.is_none()
                        || !self
                            .base
                            .file(&change.path)
                            .is_some_and(|id| self.base.files[id].kind == FileKind::Source && !self.base.templated[id])
                    {
                        return (slot, ConePrep::Skip);
                    }
                }
                let Ok(item_snapshot) = patch.apply(&self.base.snapshot) else { return (slot, ConePrep::Skip) };
                let mut modified: BTreeMap<FileId, FileAnalysis> = BTreeMap::new();
                let mut surface_changed_base: BTreeSet<FileId> = BTreeSet::new();
                for change in &patch.files {
                    let Some(id) = self.base.file(&change.path) else { return (slot, ConePrep::Skip) };
                    let Some(after) = change.after.as_deref() else { return (slot, ConePrep::Skip) };
                    let analysis = analyze_as(self.base, self.policy, id, after);
                    if !analysis.facts.parsed {
                        return (slot, ConePrep::Early(Err(Blocker::Regression(format!("cannot parse {}", change.path)))));
                    }
                    if analysis.facts.kind != FileKind::Source {
                        return (slot, ConePrep::Skip);
                    }
                    if self.base.roots.contains(&id) && public_exports(&analysis.facts) != public_exports(&self.base.files[id]) {
                        return (slot, ConePrep::Early(Err(Blocker::Open(format!("changes entry point exports of {}", change.path)))));
                    }
                    if exported_surface_affects_importers(self.base, id, &analysis.facts) {
                        surface_changed_base.insert(id);
                    }
                    modified.insert(id, analysis);
                }
                if surface_changed_base.len() > SCOPED_CONE_MAX_TOUCHED {
                    return (slot, ConePrep::Skip);
                }
                let touched_base: BTreeSet<FileId> = modified.keys().copied().collect();
                if has_risky_semantic_state(self.base, patch, &[mv], reported, &touched_base, &self.visible, self.policy) {
                    return (slot, ConePrep::Skip);
                }
                match check_delta_safety(self.base, self.policy, &modified, &empty_created) {
                    DeltaCheck::Ok => {}
                    DeltaCheck::Regression(msg) => return (slot, ConePrep::Early(Err(Blocker::Regression(msg)))),
                    DeltaCheck::Ambiguous => return (slot, ConePrep::Skip),
                }
                let importer_cone = transitive_importers(self.base, &surface_changed_base, &touched_base);
                if importer_cone.len() > SCOPED_CONE_MAX_IMPORTERS {
                    return (slot, ConePrep::Skip);
                }
                let new_bare = modified.iter().any(|(&id, a)| {
                    let old_bare: BTreeSet<&str> = self.base.files[id]
                        .imports
                        .iter()
                        .map(|i| i.specifier.as_str())
                        .filter(|s| !s.starts_with('.') && !s.starts_with('/'))
                        .collect();
                    a.facts
                        .imports
                        .iter()
                        .any(|i| !i.specifier.starts_with('.') && !i.specifier.starts_with('/') && !old_bare.contains(i.specifier.as_str()))
                });
                if new_bare {
                    return (slot, ConePrep::Skip);
                }
                let Some(overlay) =
                    GraphOverlay::build(self.base, &item_snapshot, &modified, &empty_created, &empty_deleted, &surface_changed_base)
                else {
                    return (slot, ConePrep::Skip);
                };
                let mut regressions = Vec::new();
                let mut closed: BTreeMap<Key, usize> = BTreeMap::new();
                overlay.check_missing_imports(&mut regressions, &mut closed, &self.visible);
                if !regressions.is_empty() {
                    return (slot, ConePrep::Early(Ok(FastChecked { closed, cycles_delta: 0, regressions })));
                }
                let Some(cycles_delta) = overlay.check_cycles(self.policy, &self.visible, &mut regressions, &mut closed) else {
                    return (slot, ConePrep::Skip);
                };
                let Some(surviving_god_modules) = overlay.check_structural_rules(self.policy, &self.visible, &mut regressions, &mut closed)
                else {
                    return (slot, ConePrep::Skip);
                };
                let mut cone_paths = BTreeSet::new();
                let mut cone_ids = BTreeSet::new();
                for &id in modified.keys().chain(&importer_cone) {
                    cone_paths.insert(self.base.files[id].path.clone());
                    cone_ids.insert(id);
                }
                (
                    slot,
                    ConePrep::Ready(
                        ConeItem {
                            slot,
                            patch,
                            modified,
                            importer_cone,
                            cone_paths,
                            surviving_god_modules,
                            cycles_delta,
                            regressions,
                            closed,
                        },
                        cone_ids,
                    ),
                )
            })
            .collect();
        for (slot, prep) in prepared {
            match prep {
                ConePrep::Skip => {}
                ConePrep::Early(res) => results[slot].1 = Some(res),
                ConePrep::Ready(item, cone_ids) => {
                    if cone_ids.is_disjoint(&used_cone) {
                        used_cone.extend(cone_ids);
                        ready.push(item);
                    }
                }
            }
        }
        if ready.is_empty() {
            return results;
        }
        let mut combined_ops = Vec::new();
        let mut all_cone_ids = Vec::new();
        for item in &ready {
            for change in &item.patch.files {
                let Some(after) = change.after.as_ref() else { continue };
                let before_len = self.base.snapshot.text(&change.path).map_or(0, |t| t.len());
                combined_ops.push(super::patch::FileOp::Replace(change.path.clone(), 0..before_len, std::sync::Arc::clone(after)));
            }
            all_cone_ids.extend(item.modified.keys().copied());
            all_cone_ids.extend(item.importer_cone.iter().copied());
        }
        all_cone_ids.sort_unstable();
        all_cone_ids.dedup();
        let Ok(merged_patch) = Patch::from_ops_lazy(&self.base.snapshot, combined_ops) else { return results };
        let Ok(merged_snapshot) = merged_patch.apply(&self.base.snapshot) else { return results };
        let after_facts: BTreeMap<FileId, &crate::model::FileFacts> =
            ready.iter().flat_map(|item| item.modified.iter().map(|(&id, a)| (id, &a.facts))).collect();
        let Ok((projects, typecheck_findings)) =
            crate::front::oracle::check_files_fast(self.base, &merged_snapshot, self.policy, &all_cone_ids, &after_facts)
        else {
            return results;
        };
        let mut tc_by_path: BTreeMap<crate::model::RepoPath, Vec<Finding>> = BTreeMap::new();
        for f in typecheck_findings {
            tc_by_path.entry(f.path.clone()).or_default().push(f);
        }
        for mut item in ready {
            for path in &item.cone_paths {
                let prior_type_errors = self.base.checker.type_errors_for(path);
                for (code, count) in projects.type_errors_for(path) {
                    if count > prior_type_errors.get(&code).copied().unwrap_or_default() {
                        item.regressions.push((path.clone(), format!("new TS{code} type error in {path}")));
                    }
                }
            }
            let mut item_tc = Vec::new();
            for path in &item.cone_paths {
                if let Some(tc) = tc_by_path.remove(path) {
                    item_tc.extend(tc);
                }
            }
            self.diff_cone_local_and_type_findings(
                item.patch,
                &item.modified,
                &empty_created,
                &empty_deleted,
                &item.importer_cone,
                &item.cone_paths,
                item_tc,
                &item.surviving_god_modules,
                &mut item.regressions,
                &mut item.closed,
            );
            results[item.slot].1 =
                Some(Ok(FastChecked { closed: item.closed, cycles_delta: item.cycles_delta, regressions: item.regressions }));
        }
        results
    }

    /// Fast metadata check: whether a single move + patch can be judged by
    /// [`Self::try_judge_scoped_cone`] without a full `program::rebuild`.
    pub fn is_scoped_cone_move(&self, mv: &super::Scored, patch: &Patch, reported: &[crate::diff::Reported]) -> bool {
        if patch.files.is_empty() || patch.files.len() > SCOPED_CONE_MAX_TOUCHED || !self.delta_targets.is_empty() {
            return false;
        }
        if mv.mv.aims.is_empty() && mv.payoff.cyclic_files >= 0 {
            return false;
        }
        if !mv.mv.aims.iter().all(|&aim| reported.get(aim).is_some_and(|r| is_scoped_cone_aim(r.finding.rule.rule()))) {
            return false;
        }
        if !patch.files.iter().all(|c| {
            !is_manifest_path(&c.path)
                && crate::workspace::is_source(&c.path)
                && !self.policy.is_excluded(&c.path)
                && match self.base.file(&c.path) {
                    Some(id) => self.base.files[id].kind == FileKind::Source && !self.base.templated[id],
                    None => c.after.as_deref().is_some_and(|text| self.base.workspace.kind(&c.path, text) == FileKind::Source),
                }
        }) {
            return false;
        }
        let touched_base: BTreeSet<FileId> = patch.files.iter().filter_map(|c| self.base.file(&c.path)).collect();
        !has_risky_semantic_state(self.base, patch, &[mv], reported, &touched_base, &self.visible, self.policy)
    }

    /// Sound scoped-cone verifier for structural cross-file moves (`BreakCycle`, `SplitModule`,
    /// `SynthesizeUnion`, `Extract`, `CleanArchitecture`, `RefactorSignature`, `Demand`) and
    /// mixed structural + fast-local compositions.
    ///
    /// Re-analyzes only touched files, checks TypeScript types and type-aware rules over the
    /// touched files + transitive importer cone via incremental `oracle::check_files_fast`, and
    /// verifies import resolution, named exports, runtime/package cycles, and structural graph
    /// rules on the updated import graph. Returns `None` whenever any cross-program semantic
    /// effect is ambiguous so callers fall back cleanly to full `self.judge(patch)`.
    pub fn try_judge_scoped_cone(
        &self,
        patch: &Patch,
        moves: &[&super::Scored],
        reported: &[crate::diff::Reported],
    ) -> Option<Result<FastChecked, Blocker>> {
        if patch.files.is_empty() || moves.is_empty() || !self.delta_targets.is_empty() {
            return None;
        }
        for mv in moves {
            if mv.mv.aims.is_empty() && mv.payoff.cyclic_files >= 0 {
                return None;
            }
            for &aim in &mv.mv.aims {
                if !is_scoped_cone_aim(reported.get(aim)?.finding.rule.rule()) {
                    return None;
                }
            }
        }
        for change in &patch.files {
            if is_manifest_path(&change.path) || !crate::workspace::is_source(&change.path) || self.policy.is_excluded(&change.path) {
                return None;
            }
            if change.after.is_none() && self.base.file(&change.path).is_some_and(|i| self.base.roots.contains(&i)) {
                return Some(Err(Blocker::Open(format!("removes entry point {}", change.path))));
            }
            match self.base.file(&change.path) {
                Some(id) => {
                    if self.base.files[id].kind != FileKind::Source || self.base.templated[id] {
                        return None;
                    }
                }
                None => {
                    let after = change.after.as_deref()?;
                    if self.base.workspace.kind(&change.path, after) != FileKind::Source {
                        return None;
                    }
                }
            }
        }
        // Defer potentially oversized diffs to full `judge` so exact `pr-oversized` runs.
        let total_lines: usize = patch
            .files
            .iter()
            .map(|f| {
                crate::rules::pr_oversized::changed_lines(f.before.as_deref().unwrap_or_default(), f.after.as_deref().unwrap_or_default())
            })
            .sum();
        if patch.files.len() > crate::rules::pr_oversized::MAX_FILES || total_lines > crate::rules::pr_oversized::MAX_LINES {
            let pr_oversized_rule = crate::finding::RuleId::of(&crate::rules::pr_oversized::RULE);
            if patch.files.iter().any(|f| self.policy.priority(pr_oversized_rule, &f.path, self.base.profile(&f.path)).is_some()) {
                return None;
            }
        }

        let snapshot = match patch.apply(&self.base.snapshot) {
            Ok(s) => s,
            Err(e) => return Some(Err(e)),
        };

        // Parse & run Oxc syntax + local/pack rules on every modified and created file.
        let mut modified: BTreeMap<FileId, FileAnalysis> = BTreeMap::new();
        let mut created: Vec<(crate::model::RepoPath, FileAnalysis)> = Vec::new();
        let mut deleted: BTreeSet<FileId> = BTreeSet::new();
        let mut surface_changed_base: BTreeSet<FileId> = BTreeSet::new();

        for change in &patch.files {
            match (self.base.file(&change.path), change.after.as_deref()) {
                (Some(id), None) => {
                    deleted.insert(id);
                    surface_changed_base.insert(id);
                }
                (Some(id), Some(after)) => {
                    let analysis = analyze_as(self.base, self.policy, id, after);
                    if !analysis.facts.parsed {
                        return Some(Err(Blocker::Regression(format!("cannot parse {}", change.path))));
                    }
                    if analysis.facts.kind != FileKind::Source {
                        return None;
                    }
                    if self.base.roots.contains(&id) && public_exports(&analysis.facts) != public_exports(&self.base.files[id]) {
                        return Some(Err(Blocker::Open(format!("changes entry point exports of {}", change.path))));
                    }
                    if exported_surface_affects_importers(self.base, id, &analysis.facts) {
                        surface_changed_base.insert(id);
                    }
                    modified.insert(id, analysis);
                }
                (None, Some(after)) => {
                    let analysis = analyze_new_file(self.base, self.policy, &change.path, after);
                    if !analysis.facts.parsed {
                        return Some(Err(Blocker::Regression(format!("cannot parse {}", change.path))));
                    }
                    if analysis.facts.kind != FileKind::Source {
                        return None;
                    }
                    created.push((change.path.clone(), analysis));
                }
                (None, None) => return None,
            }
        }

        // Only surface-changing files (modified with changed surface, created, deleted) expand the
        // cross-file cone; signature-stable leaf edits check locally alongside the cone.
        let surface_count = surface_changed_base.len() + created.len();
        if surface_count > SCOPED_CONE_MAX_TOUCHED {
            return None;
        }
        let touched_base: BTreeSet<FileId> = modified.keys().copied().chain(deleted.iter().copied()).collect();
        if (!created.is_empty() || !deleted.is_empty())
            && glob_could_match(self.base, created.iter().map(|(p, _)| p).chain(deleted.iter().map(|&id| &self.base.files[id].path)))
        {
            return None;
        }
        if has_risky_semantic_state(self.base, patch, moves, reported, &touched_base, &self.visible, self.policy) {
            return None;
        }
        match check_delta_safety(self.base, self.policy, &modified, &created) {
            DeltaCheck::Ok => {}
            DeltaCheck::Regression(msg) => return Some(Err(Blocker::Regression(msg))),
            DeltaCheck::Ambiguous => return None,
        }

        // Compute the transitive importer cone from surface-changing base files.
        let importer_cone = transitive_importers(self.base, &surface_changed_base, &touched_base);
        if importer_cone.len() > SCOPED_CONE_MAX_IMPORTERS {
            return None;
        }

        // Build updated overlay graph for import resolution, named exports, cycles & graph rules.
        let overlay = GraphOverlay::build(self.base, &snapshot, &modified, &created, &deleted, &surface_changed_base)?;
        let mut regressions: Vec<(crate::model::RepoPath, String)> = Vec::new();
        let mut closed: BTreeMap<Key, usize> = BTreeMap::new();

        // 1. Check unresolved imports and missing named exports across affected importers + touched files.
        overlay.check_missing_imports(&mut regressions, &mut closed, &self.visible);
        if !regressions.is_empty() {
            return Some(Ok(FastChecked { closed, cycles_delta: 0, regressions }));
        }

        // 2. Check runtime module cycles and workspace package cycles.
        let cycles_delta = overlay.check_cycles(self.policy, &self.visible, &mut regressions, &mut closed)?;

        // 3. Check structural graph/module rules (`god-module`, `self-import`, `layer-inversion`,
        //    `type-only-import-export-leak`, `unused-file`, `unused-export`, `unnecessary-export-hop`).
        let surviving_god_modules = overlay.check_structural_rules(self.policy, &self.visible, &mut regressions, &mut closed)?;

        // If a modified file introduces a new bare (non-relative) workspace import specifier,
        // fall back to full `judge` so tsrs alias tables include the new specifier.
        if created.is_empty() && deleted.is_empty() {
            for (&id, a) in &modified {
                let old_bare: BTreeSet<&str> = self.base.files[id]
                    .imports
                    .iter()
                    .map(|i| i.specifier.as_str())
                    .filter(|s| !s.starts_with('.') && !s.starts_with('/'))
                    .collect();
                if a.facts
                    .imports
                    .iter()
                    .any(|i| !i.specifier.starts_with('.') && !i.specifier.starts_with('/') && !old_bare.contains(i.specifier.as_str()))
                {
                    return None;
                }
            }
        }

        // 4. Incremental TypeScript type-check + TypeAware lint over the entire cone
        //    (modified + created + transitive importers), using only affected tsconfig project(s).
        let mut cone_paths: BTreeSet<crate::model::RepoPath> = BTreeSet::new();
        for &id in modified.keys().chain(&importer_cone) {
            cone_paths.insert(self.base.files[id].path.clone());
        }
        for (path, _) in &created {
            cone_paths.insert(path.clone());
        }
        let (projects, typecheck_findings) = if cone_paths.is_empty() {
            (crate::front::oracle::Projects::default(), Vec::new())
        } else if created.is_empty() && deleted.is_empty() {
            let mut cone_ids: Vec<FileId> = modified.keys().copied().chain(importer_cone.iter().copied()).collect();
            cone_ids.sort_unstable();
            cone_ids.dedup();
            let after_facts: BTreeMap<FileId, &crate::model::FileFacts> = modified.iter().map(|(&id, a)| (id, &a.facts)).collect();
            match crate::front::oracle::check_files_fast(self.base, &snapshot, self.policy, &cone_ids, &after_facts) {
                Ok(v) => v,
                Err(_) => return None,
            }
        } else {
            let cone_program = build_cone_program(self.base, &snapshot, &overlay, &modified, &created, &importer_cone);
            let cone_ids: Vec<FileId> = (0..cone_program.files.len()).collect();
            let empty_after = BTreeMap::new();
            match crate::front::oracle::check_files_fast(&cone_program, &snapshot, self.policy, &cone_ids, &empty_after) {
                Ok(v) => v,
                Err(_) => return None,
            }
        };

        for path in &cone_paths {
            let prior_type_errors = self.base.checker.type_errors_for(path);
            for (code, count) in projects.type_errors_for(path) {
                if count > prior_type_errors.get(&code).copied().unwrap_or_default() {
                    regressions.push((path.clone(), format!("new TS{code} type error in {path}")));
                }
            }
        }

        // 5. Diff all Local / Pack / TypeAware findings across the cone, pairing moved declarations.
        let used_cone_program = !created.is_empty() || !deleted.is_empty();
        self.diff_cone_local_and_type_findings(
            patch,
            &modified,
            &created,
            &deleted,
            &importer_cone,
            &cone_paths,
            typecheck_findings,
            &surviving_god_modules,
            &mut regressions,
            &mut closed,
        );

        // When using a cone-only `Program`, `filter_file` lacks whole-program call summaries for
        // the 4 program-filtered TypeAware rules; fall back to full `judge` rather than emit a
        // conservative false-positive regression.
        if used_cone_program
            && regressions.iter().any(|(_, msg)| {
                ["floating-promise", "misused-promise", "unnecessary-condition", "filter-first"].iter().any(|r| msg.contains(r))
            })
        {
            return None;
        }

        Some(Ok(FastChecked { closed, cycles_delta, regressions }))
    }

    #[allow(clippy::too_many_arguments)]
    fn diff_cone_local_and_type_findings(
        &self,
        patch: &Patch,
        modified: &BTreeMap<FileId, FileAnalysis>,
        created: &[(crate::model::RepoPath, FileAnalysis)],
        deleted: &BTreeSet<FileId>,
        importer_cone: &BTreeSet<FileId>,
        cone_paths: &BTreeSet<crate::model::RepoPath>,
        typecheck_findings: Vec<Finding>,
        surviving_god_modules: &BTreeSet<crate::model::RepoPath>,
        regressions: &mut Vec<(crate::model::RepoPath, String)>,
        closed: &mut BTreeMap<Key, usize>,
    ) {
        let mut raw_after: Vec<Finding> = Vec::new();
        for a in modified.values() {
            raw_after.extend(a.findings.iter().cloned());
        }
        for (_, a) in created {
            raw_after.extend(a.findings.iter().cloned());
        }
        for &id in importer_cone {
            if let Some(cached) = self.base.local.get(id) {
                raw_after.extend(cached.findings.iter().cloned());
            }
        }
        raw_after.extend(typecheck_findings.into_iter().filter(|f| cone_paths.contains(&f.path)));
        let raw_after_counts = counts(&raw_after);

        let active = |rule: crate::finding::RuleId, path: &crate::model::RepoPath| {
            self.policy.priority(rule, path, self.base.profile(path)).is_some()
        };
        raw_after.retain(|f| active(f.rule, &f.path));
        // A surviving `god-module` shadows `low-cohesion-module` on that file.
        if !surviving_god_modules.is_empty() {
            raw_after.retain(|f| !(f.rule.name() == "low-cohesion-module" && surviving_god_modules.contains(&f.path)));
        }
        let shadowed = crate::gate::shadow(raw_after);
        let mut supps: BTreeMap<crate::model::RepoPath, Vec<crate::model::Suppression>> = BTreeMap::new();
        for (&id, a) in modified {
            if !a.facts.suppressions.is_empty() {
                supps.insert(self.base.files[id].path.clone(), a.facts.suppressions.clone());
            }
        }
        for (path, a) in created {
            if !a.facts.suppressions.is_empty() {
                supps.insert(path.clone(), a.facts.suppressions.clone());
            }
        }
        for &id in importer_cone {
            let s = &self.base.files[id].suppressions;
            if !s.is_empty() {
                supps.insert(self.base.files[id].path.clone(), s.clone());
            }
        }
        let gated_after =
            crate::rules::suppression::apply(supps.iter().map(|(p, s)| (p, s.as_slice())), shadowed, |rule, path| active(rule, path));

        let mut all_before_paths: BTreeSet<&crate::model::RepoPath> = cone_paths.iter().collect();
        for &id in deleted {
            all_before_paths.insert(&self.base.files[id].path);
        }

        let mut after_by_key: BTreeMap<Key, Vec<&Finding>> = BTreeMap::new();
        for f in &gated_after {
            after_by_key.entry(f.key()).or_default().push(f);
        }
        let mut before_by_key: BTreeMap<Key, Vec<&Finding>> = BTreeMap::new();
        for f in &self.visible {
            if all_before_paths.contains(&f.path) && matches!(f.rule.rule().run, Run::Local(_) | Run::Pack(_) | Run::TypeAware(_)) {
                before_by_key.entry(f.key()).or_default().push(f);
            }
        }

        // Build allowed (from_path -> to_path) relocation pairs from `patch.mapping` so pre-existing
        // findings inside verbatim moved declarations are treated as Inherited, not regressions.
        let mut moved_pairs: BTreeSet<(&crate::model::RepoPath, &crate::model::RepoPath)> = BTreeSet::new();
        for (&decl_id, dest_path) in &patch.mapping {
            if let Some(&(from_file, _)) = self.base.symbols.decls.get(decl_id) {
                let from_path = &self.base.files[from_file].path;
                if from_path != dest_path {
                    moved_pairs.insert((from_path, dest_path));
                }
            }
        }

        let mut surplus_after: Vec<&Finding> = Vec::new();
        let mut vanished_before: Vec<&Finding> = Vec::new();
        let all_keys: BTreeSet<Key> = before_by_key.keys().chain(after_by_key.keys()).cloned().collect();
        for key in all_keys {
            let olds = before_by_key.get(&key).map_or(&[][..], Vec::as_slice);
            let news = after_by_key.get(&key).map_or(&[][..], Vec::as_slice);
            if news.len() > olds.len() {
                surplus_after.extend(&news[olds.len()..]);
            } else if olds.len() > news.len() {
                vanished_before.extend(&olds[news.len()..]);
            }
        }

        // Pair moved findings across `moved_pairs` by `(rule, subject, anchor)` with non-worsening measure.
        let mut matched_before = vec![false; vanished_before.len()];
        for new_f in surplus_after {
            let inherited = !moved_pairs.is_empty()
                && vanished_before.iter().enumerate().any(|(idx, old_f)| {
                    if !matched_before[idx]
                        && old_f.rule == new_f.rule
                        && old_f.content == new_f.content
                        && old_f.anchor == new_f.anchor
                        && old_f.measure >= new_f.measure
                        && moved_pairs.contains(&(&old_f.path, &new_f.path))
                    {
                        matched_before[idx] = true;
                        true
                    } else {
                        false
                    }
                });
            if !inherited {
                regressions.push((new_f.path.clone(), format!("New {} at {}:{}", new_f.rule.name(), new_f.path, new_f.span.line)));
            }
        }
        for (idx, old_f) in vanished_before.into_iter().enumerate() {
            if matched_before[idx] {
                continue;
            }
            let key = old_f.key();
            let base_raw = self.raw.get(&key).copied().unwrap_or_default();
            let cur_raw = raw_after_counts.get(&key).copied().unwrap_or_default();
            if base_raw > 0 && cur_raw >= base_raw {
                regressions.push((old_f.path.clone(), format!("newly masked {}", key.as_str())));
            } else {
                *closed.entry(key).or_default() += 1;
            }
        }
    }
}

fn public_exports(facts: &crate::model::FileFacts) -> BTreeSet<(String, bool)> {
    facts.exports.iter().map(|e| (e.name.clone(), e.type_only)).collect()
}

fn is_manifest_path(path: &crate::model::RepoPath) -> bool {
    matches!(path.file_name(), "package.json" | "pnpm-workspace.yaml" | "tsconfig.json" | ".gitignore")
        || path.as_str().ends_with(".openapi-generator/FILES")
        || path.as_str().ends_with(".json")
}

fn is_scoped_cone_aim(rule: &crate::rules::Rule) -> bool {
    matches!(rule.run, Run::Local(_) | Run::Pack(_) | Run::TypeAware(_))
        || matches!(
            rule.id,
            "module-cycle"
                | "package-cycle"
                | "god-module"
                | "unused-export"
                | "unused-file"
                | "unnecessary-export-hop"
                | "unresolved-import"
                | "self-import"
                | "type-only-import-export-leak"
                | "layer-inversion"
        )
}

fn analyze_new_file(base: &Program, policy: &Policy, path: &crate::model::RepoPath, text: &str) -> FileAnalysis {
    let kind = base.workspace.kind(path, text);
    let package = base.workspace.package_of(path);
    let jsx = package.map_or(JsxRuntime::Unknown, |p| p.jsx);
    let released = package.is_some_and(|p| p.released());
    front::analyze_file(path, text, &FilePolicy { kind, jsx, released, bin: base.workspace.is_bin(path), policy })
}

fn glob_could_match<'a>(base: &Program, mut paths: impl Iterator<Item = &'a crate::model::RepoPath>) -> bool {
    let globs: Vec<(&str, &str)> = base
        .files
        .iter()
        .flat_map(|f| {
            let dir = crate::workspace::parent(f.path.as_str());
            f.globs.iter().map(move |g| (dir, g.pattern.as_str()))
        })
        .collect();
    if globs.is_empty() {
        return false;
    }
    paths.any(|path| {
        let p = path.as_str();
        globs.iter().any(|&(dir, pattern)| {
            let Some(joined) = crate::workspace::join(dir, pattern) else { return true };
            let ext_ok =
                pattern.rsplit_once('.').is_none_or(|(_, ext)| ext.contains('*') || ext.contains('{') || p.ends_with(&format!(".{ext}")));
            if !ext_ok {
                return false;
            }
            globset::GlobBuilder::new(&joined).literal_separator(false).build().map_or(true, |g| g.compile_matcher().is_match(p))
        })
    })
}

/// Returns true when editing `touched_base` could interact with cross-program flow, clone,
/// `Run::Findings`, or shadowing program rules that scoped-cone verification does not re-solve.
/// Evaluated at diff-span granularity so unrelated functions in the same file stay fast.
fn has_risky_semantic_state(
    base: &Program,
    patch: &Patch,
    moves: &[&super::Scored],
    reported: &[crate::diff::Reported],
    touched_base: &BTreeSet<FileId>,
    visible: &[Finding],
    policy: &Policy,
) -> bool {
    if touched_base.is_empty() {
        return false;
    }
    let aims_findings = moves
        .iter()
        .any(|mv| mv.mv.aims.iter().any(|&aim| reported.get(aim).is_some_and(|r| matches!(r.finding.rule.rule().run, Run::Findings(_)))));
    if aims_findings {
        return true;
    }
    let mut diff_ops: BTreeMap<FileId, Vec<(usize, usize)>> = BTreeMap::new();
    for c in &patch.files {
        let Some(id) = base.file(&c.path) else { continue };
        diff_ops.entry(id).or_default().extend(patch_op_ranges(patch, c));
    }
    let overlaps = |file: FileId, span: Span| -> bool { diff_ops.get(&file).is_some_and(|ops| span_overlaps_ops(span, ops)) };
    if base.flow.findings.iter().any(|f| {
        base.calls
            .functions
            .get(f.function)
            .is_some_and(|&(file, idx)| touched_base.contains(&file) && overlaps(file, base.files[file].functions[idx].span))
    }) {
        return true;
    }
    let asym_active = crate::finding::RuleId::parse("asymmetric-clone-edit").is_some_and(|rule| {
        touched_base.iter().any(|&f| policy.priority(rule, &base.files[f].path, base.profile(&base.files[f].path)).is_some())
    });
    if asym_active
        && base.clones.iter().any(|c| {
            c.members.iter().any(|m| {
                base.calls
                    .functions
                    .get(m.function)
                    .is_some_and(|&(file, idx)| touched_base.contains(&file) && overlaps(file, base.files[file].functions[idx].span))
            })
        })
    {
        return true;
    }
    for f in visible {
        let Some(file) = base.file(&f.path) else { continue };
        if !touched_base.contains(&file) {
            continue;
        }
        let rule = f.rule.rule();
        if matches!(rule.run, Run::Program(_)) && !rule.shadows.is_empty() && rule.id != "god-module" && overlaps(file, f.span) {
            return true;
        }
    }
    false
}

enum DeltaCheck {
    Ok,
    Regression(String),
    Ambiguous,
}

/// Exact fast evaluation of active `Run::Delta` rules on modified/created files. Returns:
/// - `DeltaCheck::Regression(msg)` when a `Run::Delta` contract rule definitely fires and is not
///   suppressed (allowing immediate 0.1ms rejection without a full rebuild),
/// - `DeltaCheck::Ambiguous` when a delta rule might fire and needs full `Correspondence`,
/// - `DeltaCheck::Ok` when no active `Run::Delta` rule can fire.
fn check_delta_safety(
    base: &Program,
    policy: &Policy,
    modified: &BTreeMap<FileId, FileAnalysis>,
    created: &[(crate::model::RepoPath, FileAnalysis)],
) -> DeltaCheck {
    let refs: BTreeMap<FileId, &FileAnalysis> = modified.iter().map(|(&id, a)| (id, a)).collect();
    check_delta_safety_refs(base, policy, &refs, created)
}

fn check_delta_safety_refs(
    base: &Program,
    policy: &Policy,
    modified: &BTreeMap<FileId, &FileAnalysis>,
    created: &[(crate::model::RepoPath, FileAnalysis)],
) -> DeltaCheck {
    const WIDE: &[&str] = &["any", "unknown", "Function", "object", "{}", "Object", "Record<string,any>", "Record<string,unknown>"];
    let active = |id: &str, path: &crate::model::RepoPath| {
        crate::finding::RuleId::parse(id).is_some_and(|r| policy.priority(r, path, base.profile(path)).is_some())
    };
    for (path, analysis) in created {
        if !analysis.facts.suppressions.is_empty() && active("suppression-added", path) {
            return DeltaCheck::Ambiguous;
        }
    }
    let mut ambiguous = false;
    for (&id, analysis) in modified {
        let old = &base.files[id];
        let new = &analysis.facts;
        let path = &old.path;
        let has_supps = !new.suppressions.is_empty();
        if new.suppressions.len() > old.suppressions.len() && active("suppression-added", path) {
            ambiguous = true;
        }
        if active("surface-growth", path) {
            let added_exports = new.exports.iter().filter(|e| !old.exports.iter().any(|o| o.name == e.name)).count();
            if added_exports >= 3 {
                ambiguous = true;
            }
            for t in new.types.iter().filter(|t| !t.exported_as.is_empty()) {
                if let Some(ot) = old.types.iter().find(|o| o.name == t.name && !o.exported_as.is_empty()) {
                    let added_members = t.members.iter().filter(|m| !ot.members.contains(m)).count();
                    if added_members >= 3 {
                        ambiguous = true;
                    }
                }
            }
        }
        if active("optionality-regression", path) {
            for t in new.types.iter().filter(|t| !t.exported_as.is_empty()) {
                if let Some(ot) = old.types.iter().find(|o| o.name == t.name && !o.exported_as.is_empty()) {
                    for field in &t.fields {
                        if !field.optional && ot.fields.iter().any(|f| f.name == field.name && f.optional) {
                            if !has_supps {
                                return DeltaCheck::Regression(format!("New optionality-regression at {path}:{}", t.span.line));
                            }
                            ambiguous = true;
                        }
                    }
                }
            }
        }
        for nf in &new.functions {
            let Some(name) = nf.name.as_deref() else { continue };
            let old_matches: Vec<&crate::model::Function> =
                old.functions.iter().filter(|f| f.name.as_deref() == Some(name) && f.class == nf.class).collect();
            let Some(&of) = old_matches.first() else {
                continue;
            };
            let unique_match = old_matches.len() == 1
                && new.functions.iter().filter(|f| f.name.as_deref() == Some(name) && f.class == nf.class).count() == 1;
            if nf.throws < of.throws
                && (nf.warnings > of.warnings || nf.empty_returns > of.empty_returns)
                && active("softened-failure", path)
            {
                ambiguous = true;
            }
            if nf.cognitive > of.cognitive && active("complexity-regression", path) {
                ambiguous = true;
            }
            if nf.params.len() > of.params.len() && active("bolted-on-parameter", path) {
                ambiguous = true;
            }
            if !nf.exported_as.is_empty() && !of.exported_as.is_empty() {
                if !of.is_async && nf.is_async && active("sync-to-async", path) {
                    if unique_match && !has_supps {
                        return DeltaCheck::Regression(format!("New sync-to-async at {path}:{}", nf.span.line));
                    }
                    ambiguous = true;
                }
                let opt_active = active("optionality-regression", path);
                let def_active = active("default-changed", path);
                let wide_active = active("type-widening-regression", path);
                if opt_active || def_active || wide_active {
                    let widened = |o: Option<&String>, n: Option<&String>| {
                        o.is_some_and(|x| !WIDE.contains(&x.as_str())) && n.is_some_and(|x| WIDE.contains(&x.as_str()))
                    };
                    if wide_active && widened(of.returns.as_ref(), nf.returns.as_ref()) {
                        if unique_match && !has_supps {
                            return DeltaCheck::Regression(format!("New type-widening-regression at {path}:{}", nf.span.line));
                        }
                        ambiguous = true;
                    }
                    for (op, np) in crate::correspondence::params(of, nf) {
                        if opt_active && op.optional && !np.optional {
                            if unique_match && !has_supps {
                                return DeltaCheck::Regression(format!("New optionality-regression at {path}:{}", nf.span.line));
                            }
                            ambiguous = true;
                        }
                        if def_active
                            && let (Some(od), Some(nd)) = (&op.default, &np.default)
                            && od != nd
                        {
                            if unique_match && !has_supps {
                                return DeltaCheck::Regression(format!("New default-changed at {path}:{}", nf.span.line));
                            }
                            ambiguous = true;
                        }
                        if wide_active && widened(op.type_text.as_ref(), np.type_text.as_ref()) {
                            if unique_match && !has_supps {
                                return DeltaCheck::Regression(format!("New type-widening-regression at {path}:{}", nf.span.line));
                            }
                            ambiguous = true;
                        }
                    }
                }
            }
        }
    }
    if ambiguous { DeltaCheck::Ambiguous } else { DeltaCheck::Ok }
}

/// All surviving base files (excluding `touched_base`) that directly or transitively depend on
/// `seeds`, resolving through pure re-export barrels by imported symbol name so editing a single
/// module behind a monorepo barrel does not fan out to hundreds of unrelated sibling consumers.
fn transitive_importers(base: &Program, seeds: &BTreeSet<FileId>, touched_base: &BTreeSet<FileId>) -> BTreeSet<FileId> {
    if seeds.is_empty() {
        return BTreeSet::new();
    }
    let mut rev: Vec<Vec<FileId>> = vec![Vec::new(); base.files.len()];
    for from in 0..base.files.len() {
        if crate::program::dependencies::is_pure_barrel(&base.files[from]) {
            if seeds.contains(&from) {
                for (_, to, _) in base.imports.of(from) {
                    rev[to].push(from);
                }
            }
            continue;
        }
        for to in crate::program::dependencies::precise_file_deps(base, from) {
            rev[to].push(from);
        }
        for (_, to, _) in base.imports.of(from) {
            if crate::program::dependencies::is_pure_barrel(&base.files[to]) && seeds.contains(&to) {
                rev[to].push(from);
            }
        }
    }
    let mut visited: BTreeSet<FileId> = seeds.clone();
    let mut stack: Vec<FileId> = seeds.iter().copied().collect();
    while let Some(cur) = stack.pop() {
        for &imp in &rev[cur] {
            if visited.insert(imp) {
                stack.push(imp);
            }
        }
    }
    visited.into_iter().filter(|id| !touched_base.contains(id)).collect()
}

/// Minimal import-graph overlay over `base` + patched files, used by [`Judge::try_judge_scoped_cone`]
/// to re-verify resolutions, named exports, runtime/package cycles, and structural graph rules in <1ms.
struct GraphOverlay<'a> {
    base: &'a Program,
    snapshot: &'a crate::snapshot::Snapshot,
    modified: &'a BTreeMap<FileId, FileAnalysis>,
    created: &'a [(crate::model::RepoPath, FileAnalysis)],
    deleted: &'a BTreeSet<FileId>,
    path_to_id: BTreeMap<&'a crate::model::RepoPath, usize>,
    updated_resolutions: BTreeMap<usize, Vec<Resolution>>,
    affected_files: BTreeSet<usize>,
    dirty_base: Vec<bool>,
    after_runtime_edges: Vec<Vec<usize>>,
}

impl<'a> GraphOverlay<'a> {
    fn build(
        base: &'a Program,
        snapshot: &'a crate::snapshot::Snapshot,
        modified: &'a BTreeMap<FileId, FileAnalysis>,
        created: &'a [(crate::model::RepoPath, FileAnalysis)],
        deleted: &'a BTreeSet<FileId>,
        surface_changed_base: &BTreeSet<FileId>,
    ) -> Option<Self> {
        let base_len = base.files.len();
        let total = base_len + created.len();
        let mut path_to_id: BTreeMap<&'a crate::model::RepoPath, usize> = BTreeMap::new();
        for (i, facts) in base.files.iter().enumerate() {
            if !deleted.contains(&i) {
                path_to_id.insert(&facts.path, i);
            }
        }
        for (k, (path, _)) in created.iter().enumerate() {
            path_to_id.insert(path, base_len + k);
        }

        let surface_vec: Vec<FileId> = surface_changed_base.iter().copied().collect();
        let dirty_base = propagate_reexports(base, &surface_vec);

        // Files whose resolutions or runtime edges may have changed: modified, created,
        // immediate importers of any dirty base file, and any base file that previously had an
        // unresolved import when new files are created.
        let mut relink: BTreeSet<usize> = BTreeSet::new();
        for &id in modified.keys() {
            relink.insert(id);
        }
        for k in 0..created.len() {
            relink.insert(base_len + k);
        }
        for (bf, edges) in base.imports.edges.iter().enumerate() {
            if !deleted.contains(&bf) && (dirty_base[bf] || edges.iter().any(|e| e.is_some_and(|(to, _)| dirty_base[to]))) {
                relink.insert(bf);
            }
        }
        if !created.is_empty() {
            for (bf, res) in base.resolutions.iter().enumerate() {
                if !deleted.contains(&bf) && res.iter().any(|r| matches!(r, Resolution::Unresolved)) {
                    relink.insert(bf);
                }
            }
        }

        let resolver = front::Resolver::new(snapshot, &base.workspace);
        let mut updated_resolutions: BTreeMap<usize, Vec<Resolution>> = BTreeMap::new();
        for &id in &relink {
            let facts =
                if id < base_len { modified.get(&id).map_or(&base.files[id], |a| &a.facts) } else { &created[id - base_len].1.facts };
            let res = facts.imports.iter().map(|imp| resolver.resolve_import(&facts.path, imp)).collect();
            updated_resolutions.insert(id, res);
        }

        // Also propagate re-export chains in the new graph starting from modified/created files
        // so `affected_files` covers every importer of a newly re-exported symbol.
        let mut affected_files = relink.clone();
        let mut reexporters: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for id in 0..total {
            if deleted.contains(&id) {
                continue;
            }
            let facts =
                if id < base_len { modified.get(&id).map_or(&base.files[id], |a| &a.facts) } else { &created[id - base_len].1.facts };
            let res = updated_resolutions.get(&id).map_or_else(|| &base.resolutions[id][..], Vec::as_slice);
            for (imp, r) in facts.imports.iter().zip(res) {
                if imp.kind == ImportKind::ReExport
                    && let Resolution::File(p) = r
                    && let Some(&to) = path_to_id.get(p)
                {
                    reexporters.entry(to).or_default().push(id);
                }
            }
        }
        let mut dirty_new = vec![false; total];
        let mut stack: Vec<usize> = modified.keys().copied().chain((0..created.len()).map(|k| base_len + k)).collect();
        for &s in &stack {
            dirty_new[s] = true;
        }
        while let Some(cur) = stack.pop() {
            if let Some(parents) = reexporters.get(&cur) {
                for &p in parents {
                    if !std::mem::replace(&mut dirty_new[p], true) {
                        stack.push(p);
                        affected_files.insert(p);
                    }
                }
            }
        }
        for (id, base_res) in base.resolutions.iter().enumerate() {
            if deleted.contains(&id) || affected_files.contains(&id) {
                continue;
            }
            let res = updated_resolutions.get(&id).map_or_else(|| base_res.as_slice(), Vec::as_slice);
            if res.iter().any(|r| matches!(r, Resolution::File(p) if path_to_id.get(p).is_some_and(|&to| dirty_new[to]))) {
                affected_files.insert(id);
            }
        }

        let mut overlay = Self {
            base,
            snapshot,
            modified,
            created,
            deleted,
            path_to_id,
            updated_resolutions,
            affected_files,
            dirty_base,
            after_runtime_edges: vec![Vec::new(); total],
        };
        overlay.compute_runtime_edges();
        Some(overlay)
    }

    fn total(&self) -> usize {
        self.base.files.len() + self.created.len()
    }

    fn facts(&self, id: usize) -> &crate::model::FileFacts {
        let base_len = self.base.files.len();
        if id < base_len { self.modified.get(&id).map_or(&self.base.files[id], |a| &a.facts) } else { &self.created[id - base_len].1.facts }
    }

    fn resolutions(&self, id: usize) -> &[Resolution] {
        self.updated_resolutions.get(&id).map_or_else(|| &self.base.resolutions[id][..], Vec::as_slice)
    }

    fn target(&self, id: usize, import_idx: usize) -> Option<usize> {
        let Resolution::File(path) = self.resolutions(id).get(import_idx)? else {
            return None;
        };
        self.path_to_id.get(path).copied()
    }

    /// Traces whether `name` resolves to at least one declared export starting at `module`.
    fn resolves_export(&self, module: usize, name: &str) -> bool {
        let mut seen = BTreeSet::new();
        self.trace_export(module, name, &mut seen)
    }

    fn trace_export(&self, module: usize, name: &str, seen: &mut BTreeSet<usize>) -> bool {
        if !seen.insert(module) || self.deleted.contains(&module) {
            return false;
        }
        let facts = self.facts(module);
        for export in &facts.exports {
            if export.name != name {
                continue;
            }
            match &export.source {
                crate::model::ExportSource::Local { .. } | crate::model::ExportSource::Namespace { .. } => return true,
                crate::model::ExportSource::Reexport { import, name: orig } => {
                    return match self.target(module, *import) {
                        Some(next) => self.trace_export(next, orig, seen),
                        // Target outside program (e.g., node_modules package): treat as external.
                        None => !matches!(self.resolutions(module).get(*import), Some(Resolution::Unresolved)),
                    };
                }
            }
        }
        for &star_import in &facts.stars {
            if let Some(next) = self.target(module, star_import) {
                if self.trace_export(next, name, seen) {
                    return true;
                }
            } else if !matches!(self.resolutions(module).get(star_import), Some(Resolution::Unresolved)) {
                return true;
            }
        }
        false
    }

    fn reexports_a_value(&self, file: usize, import_idx: usize, seen: &mut BTreeSet<(usize, usize)>) -> bool {
        if !seen.insert((file, import_idx)) {
            return false;
        }
        let facts = self.facts(file);
        for export in &facts.exports {
            if export.type_only {
                continue;
            }
            match &export.source {
                crate::model::ExportSource::Namespace { import } if *import == import_idx => return true,
                crate::model::ExportSource::Reexport { import, name } if *import == import_idx => {
                    let Some(target) = self.target(file, import_idx) else { return true };
                    if self.export_is_value(target, name, &mut BTreeSet::new()) {
                        return true;
                    }
                }
                _ => {}
            }
        }
        facts.stars.contains(&import_idx)
    }

    fn export_is_value(&self, module: usize, name: &str, seen: &mut BTreeSet<usize>) -> bool {
        if !seen.insert(module) || self.deleted.contains(&module) {
            return false;
        }
        let facts = self.facts(module);
        for export in &facts.exports {
            if export.name != name {
                continue;
            }
            if export.type_only {
                return false;
            }
            match &export.source {
                crate::model::ExportSource::Local { .. } | crate::model::ExportSource::Namespace { .. } => return true,
                crate::model::ExportSource::Reexport { import, name: orig } => {
                    return self.target(module, *import).is_none_or(|next| self.export_is_value(next, orig, seen));
                }
            }
        }
        facts.stars.iter().any(|&s| self.target(module, s).is_none_or(|next| self.export_is_value(next, name, seen)))
    }

    fn import_edge_kind(&self, file: usize, idx: usize) -> crate::model::EdgeKind {
        use crate::model::{EdgeKind, Uses};
        let facts = self.facts(file);
        let imp = &facts.imports[idx];
        let verbatim = self.base.workspace.package_of(&facts.path).is_some_and(|p| p.verbatim);
        let takes_value = match &imp.uses {
            Uses::Nothing => true,
            Uses::Names(uses) => uses.iter().any(|u| u.value),
            Uses::All { type_only } => !type_only,
        };
        match imp.kind {
            ImportKind::Mock => EdgeKind::Mock,
            _ if imp.type_only => EdgeKind::Type,
            ImportKind::Dynamic => EdgeKind::Dynamic,
            ImportKind::Require => EdgeKind::Load,
            ImportKind::Static if verbatim || takes_value => EdgeKind::Load,
            ImportKind::ReExport if verbatim || self.reexports_a_value(file, idx, &mut BTreeSet::new()) => EdgeKind::Load,
            ImportKind::Static | ImportKind::ReExport => EdgeKind::Type,
        }
    }

    fn compute_runtime_edges(&mut self) {
        let base_len = self.base.files.len();
        let total = self.total();
        for id in 0..total {
            if self.deleted.contains(&id) {
                continue;
            }
            if id < base_len && !self.affected_files.contains(&id) {
                self.after_runtime_edges[id] = self.base.runtime_edges[id].iter().map(|e| e.to).collect();
                continue;
            }
            let facts = self.facts(id);
            let mut targets = BTreeSet::new();
            for idx in 0..facts.imports.len() {
                if self.import_edge_kind(id, idx) == crate::model::EdgeKind::Load
                    && let Some(to) = self.target(id, idx)
                {
                    targets.insert(to);
                }
            }
            self.after_runtime_edges[id] = targets.into_iter().collect();
        }
    }

    fn missing_in_overlay(&self, id: usize) -> BTreeMap<String, usize> {
        let mut missing = BTreeMap::new();
        let facts = self.facts(id);
        let res = self.resolutions(id);
        for (j, import) in facts.imports.iter().enumerate() {
            if matches!(res.get(j), Some(Resolution::Unresolved)) {
                *missing.entry(import.specifier.clone()).or_insert(0usize) += 1;
            } else if let crate::model::Uses::Names(names) = &import.uses
                && let Some(target) = self.target(id, j)
            {
                for name in names {
                    if !self.resolves_export(target, &name.name) {
                        *missing.entry(format!("{} from {}", name.name, import.specifier)).or_insert(0) += 1;
                    }
                }
            }
        }
        missing
    }

    fn missing_in_base(&self, id: FileId) -> BTreeMap<String, usize> {
        let mut missing = BTreeMap::new();
        for (j, import) in self.base.files[id].imports.iter().enumerate() {
            if matches!(self.base.resolutions[id][j], Resolution::Unresolved) {
                *missing.entry(import.specifier.clone()).or_insert(0usize) += 1;
            } else if let crate::model::Uses::Names(names) = &import.uses
                && self.base.imports.target(id, j).is_some()
            {
                for name in names {
                    if super::demand::declared(self.base, id, j, &name.name).is_none() {
                        *missing.entry(format!("{} from {}", name.name, import.specifier)).or_insert(0) += 1;
                    }
                }
            }
        }
        missing
    }

    fn check_missing_imports(
        &self,
        regressions: &mut Vec<(crate::model::RepoPath, String)>,
        closed: &mut BTreeMap<Key, usize>,
        visible: &[Finding],
    ) {
        let base_len = self.base.files.len();
        for &id in &self.affected_files {
            if self.deleted.contains(&id) {
                continue;
            }
            let facts = self.facts(id);
            let prior = if id < base_len { self.missing_in_base(id) } else { BTreeMap::new() };
            let cur = self.missing_in_overlay(id);
            for (name, count) in &cur {
                if *count > prior.get(name).copied().unwrap_or_default() {
                    regressions.push((facts.path.clone(), format!("new unresolved import {name} in {}", facts.path)));
                }
            }
        }
        // Credit base `unresolved-import` findings that now resolve cleanly.
        for f in visible.iter().filter(|f| f.rule.name() == "unresolved-import") {
            if let Some(&id) = self.path_to_id.get(&f.path)
                && self.affected_files.contains(&id)
            {
                let still = self.facts(id).imports.iter().zip(self.resolutions(id)).any(|(imp, r)| {
                    matches!(r, Resolution::Unresolved)
                        && imp.anchor == f.anchor
                        && imp.specifier == f.message.split('`').nth(1).unwrap_or("")
                });
                if !still {
                    *closed.entry(f.key()).or_default() += 1;
                }
            }
        }
    }

    fn check_cycles(
        &self,
        policy: &Policy,
        visible: &[Finding],
        regressions: &mut Vec<(crate::model::RepoPath, String)>,
        closed: &mut BTreeMap<Key, usize>,
    ) -> Option<i32> {
        let base_edges: Vec<Vec<usize>> = self.base.runtime_edges.iter().map(|e| e.iter().map(|x| x.to).collect()).collect();
        let base_sccs: Vec<(Vec<usize>, u32)> =
            cycles(&base_edges).into_iter().filter(|(c, _)| !c.iter().all(|&m| self.base.files[m].kind == FileKind::Generated)).collect();
        let after_sccs: Vec<(Vec<usize>, u32)> = cycles(&self.after_runtime_edges)
            .into_iter()
            .filter(|(c, _)| !c.iter().all(|&m| self.facts(m).kind == FileKind::Generated))
            .collect();

        let base_cyclic: i32 = base_sccs.iter().map(|(c, _)| c.len() as i32).sum();
        let after_cyclic: i32 = after_sccs.iter().map(|(c, _)| c.len() as i32).sum();
        let cycles_delta = after_cyclic - base_cyclic;

        // Map each SCC to its canonical reporting path (lexicographically smallest member path).
        let base_by_path: BTreeMap<&crate::model::RepoPath, u32> =
            base_sccs.iter().filter_map(|(c, n)| Some((c.iter().map(|&m| &self.base.files[m].path).min()?, *n))).collect();
        let after_by_path: BTreeMap<&crate::model::RepoPath, u32> =
            after_sccs.iter().filter_map(|(c, n)| Some((c.iter().map(|&m| &self.facts(m).path).min()?, *n))).collect();

        let cycle_rule = crate::finding::RuleId::parse("module-cycle");
        for (&path, &after_n) in &after_by_path {
            let active = cycle_rule.is_some_and(|r| policy.priority(r, path, self.base.profile(path)).is_some());
            if !active {
                continue;
            }
            match base_by_path.get(path) {
                Some(&base_n) if after_n <= base_n => {}
                Some(_) => regressions.push((path.clone(), format!("Worsened module-cycle at {path}"))),
                None => regressions.push((path.clone(), format!("New module-cycle at {path}"))),
            }
        }
        for f in visible.iter().filter(|f| f.rule.name() == "module-cycle") {
            if !after_by_path.contains_key(&f.path) {
                *closed.entry(f.key()).or_default() += 1;
            }
        }

        // Check workspace package cycles if the repo has multiple packages.
        if self.base.workspace.packages.len() > 1 {
            let pkg_of = |path: &crate::model::RepoPath| {
                let package = self.base.workspace.package_of(path)?;
                self.base.workspace.packages.binary_search_by(|p| p.dir.cmp(&package.dir)).ok()
            };
            let base_homes: Vec<Option<usize>> = self.base.files.iter().map(|f| pkg_of(&f.path)).collect();
            let base_pkg = package_components(self.base, &base_edges, &base_homes, &[]);
            let after_pkg = self.after_package_components(&pkg_of);
            if after_pkg.len() > base_pkg.len() || after_pkg.iter().any(|c| !base_pkg.iter().any(|b| c.is_subset(b))) {
                let first_path = self
                    .modified
                    .keys()
                    .next()
                    .map(|&id| self.base.files[id].path.clone())
                    .or_else(|| self.created.first().map(|(p, _)| p.clone()))
                    .unwrap_or_else(|| crate::model::RepoPath::new("package.json"));
                regressions.push((first_path, "New or worsened package-cycle".into()));
            }
            for f in visible.iter().filter(|f| f.rule.name() == "package-cycle") {
                if let Some(pkg) = pkg_of(&f.path)
                    && !after_pkg.iter().any(|c| c.contains(&pkg))
                {
                    *closed.entry(f.key()).or_default() += 1;
                }
            }
        }

        Some(cycles_delta)
    }

    fn after_package_components(&self, pkg_of: &impl Fn(&crate::model::RepoPath) -> Option<usize>) -> Vec<BTreeSet<usize>> {
        let mut graph: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); self.base.workspace.packages.len()];
        let total = self.total();
        let homes: Vec<Option<usize>> =
            (0..total).map(|id| if self.deleted.contains(&id) { None } else { pkg_of(&self.facts(id).path) }).collect();
        for (from, heads) in self.after_runtime_edges.iter().enumerate() {
            if self.deleted.contains(&from) || self.facts(from).kind != FileKind::Source {
                continue;
            }
            let Some(from_pkg) = homes[from] else { continue };
            let facts = self.facts(from);
            let mut targets: Vec<usize> = heads.clone();
            for (idx, imp) in facts.imports.iter().enumerate() {
                if imp.kind == ImportKind::Dynamic
                    && !imp.type_only
                    && let Some(to) = self.target(from, idx)
                {
                    targets.push(to);
                }
            }
            graph[from_pkg].extend(targets.into_iter().filter_map(|to| homes[to]).filter(|&to| to != from_pkg));
        }
        let graph: Vec<Vec<usize>> = graph.into_iter().map(|s| s.into_iter().collect()).collect();
        module_cycle::components(&graph, |p| *p).into_iter().filter(|c| c.len() > 1).map(|c| c.into_iter().collect()).collect()
    }

    /// Checks structural graph/module rules on touched files and returns the set of paths whose
    /// `god-module` finding survived (used to keep `low-cohesion-module` shadowed).
    fn check_structural_rules(
        &self,
        policy: &Policy,
        visible: &[Finding],
        regressions: &mut Vec<(crate::model::RepoPath, String)>,
        closed: &mut BTreeMap<Key, usize>,
    ) -> Option<BTreeSet<crate::model::RepoPath>> {
        let base_len = self.base.files.len();
        let active = |id: &str, path: &crate::model::RepoPath| {
            crate::finding::RuleId::parse(id).is_some_and(|r| policy.priority(r, path, self.base.profile(path)).is_some())
        };

        // 1. `god-module`
        let mut surviving_god = BTreeSet::new();
        for f in visible.iter().filter(|f| f.rule.name() == "god-module") {
            let Some(&id) = self.path_to_id.get(&f.path) else {
                // Deleted file: cleared.
                *closed.entry(f.key()).or_default() += 1;
                continue;
            };
            if !self.modified.contains_key(&id) {
                surviving_god.insert(f.path.clone());
                continue;
            }
            let facts = self.facts(id);
            let text = self.snapshot.text(&f.path).map_or("", AsRef::as_ref);
            let top_callables = facts.functions.iter().filter(|fn_| fn_.top_level).count();
            let (lines, literals) = facts.lines;
            if top_callables < 25 || text.lines().count() < 600 || lines < 600 || literals > lines / 2 {
                *closed.entry(f.key()).or_default() += 1;
            } else if lines as u32 > f.measure {
                return None;
            } else {
                surviving_god.insert(f.path.clone());
            }
        }
        // Check if any modified/created file could newly become a `god-module`.
        for (&id, a) in self.modified {
            let path = &self.base.files[id].path;
            if !surviving_god.contains(path) && active("god-module", path) {
                let text = self.snapshot.text(path).map_or("", AsRef::as_ref);
                let (lines, literals) = a.facts.lines;
                let top_callables = a.facts.functions.iter().filter(|fn_| fn_.top_level).count();
                if top_callables >= 25 && text.lines().count() >= 600 && lines >= 600 && literals <= lines / 2 {
                    return None;
                }
            }
        }
        for (path, a) in self.created {
            if active("god-module", path) {
                let text = self.snapshot.text(path).map_or("", AsRef::as_ref);
                let (lines, literals) = a.facts.lines;
                let top_callables = a.facts.functions.iter().filter(|fn_| fn_.top_level).count();
                if top_callables >= 25 && text.lines().count() >= 600 && lines >= 600 && literals <= lines / 2 {
                    return None;
                }
            }
        }

        // 2. `self-import`
        let touched_ids: Vec<usize> = self.modified.keys().copied().chain((0..self.created.len()).map(|k| base_len + k)).collect();
        for &id in &touched_ids {
            let facts = self.facts(id);
            let after_self: BTreeSet<&str> = facts
                .imports
                .iter()
                .enumerate()
                .filter(|&(j, _)| self.target(id, j) == Some(id))
                .map(|(_, imp)| imp.specifier.as_str())
                .collect();
            let before_self: Vec<&Finding> = visible.iter().filter(|f| f.path == facts.path && f.rule.name() == "self-import").collect();
            if active("self-import", &facts.path) && after_self.len() > before_self.len() {
                regressions.push((facts.path.clone(), format!("New self-import at {}", facts.path)));
            }
            for f in before_self {
                if after_self.is_empty() {
                    *closed.entry(f.key()).or_default() += 1;
                }
            }
        }

        // 3. `layer-inversion`
        for &id in &touched_ids {
            let facts = self.facts(id);
            let mut after_inversions = 0usize;
            for (j, imp) in facts.imports.iter().enumerate() {
                let kind = self.import_edge_kind(id, j);
                if !matches!(kind, crate::model::EdgeKind::Load | crate::model::EdgeKind::Dynamic) {
                    continue;
                }
                let Some(to) = self.target(id, j) else { continue };
                if is_layer_inversion(self.base, &facts.path, imp, &self.facts(to).path, self.facts(to).kind) {
                    after_inversions += 1;
                }
            }
            let before_inversions: Vec<&Finding> =
                visible.iter().filter(|f| f.path == facts.path && f.rule.name() == "layer-inversion").collect();
            if active("layer-inversion", &facts.path) && after_inversions > before_inversions.len() {
                regressions.push((facts.path.clone(), format!("New layer-inversion at {}", facts.path)));
            } else if after_inversions < before_inversions.len() {
                let cleared = before_inversions.len() - after_inversions;
                for f in before_inversions.into_iter().take(cleared) {
                    *closed.entry(f.key()).or_default() += 1;
                }
            }
        }

        // 4. `type-only-import-export-leak`
        for &id in &touched_ids {
            let facts = self.facts(id);
            let verbatim = self.base.workspace.package_of(&facts.path).is_some_and(|p| p.verbatim);
            let mut after_leaks = 0usize;
            if verbatim {
                for (j, imp) in facts.imports.iter().enumerate() {
                    let types_only = match &imp.uses {
                        crate::model::Uses::Names(names) => !names.is_empty() && names.iter().all(|n| !n.value),
                        crate::model::Uses::All { type_only } => *type_only,
                        crate::model::Uses::Nothing => false,
                    };
                    if imp.kind != ImportKind::Static || imp.type_only || !types_only {
                        continue;
                    }
                    let Some(target) = self.target(id, j) else { continue };
                    let effect = self.facts(target).decls.iter().any(|d| d.init == crate::model::Init::Effect);
                    if effect || self.reaches_runtime(target, id) {
                        after_leaks += 1;
                    }
                }
            }
            let before_leaks: Vec<&Finding> =
                visible.iter().filter(|f| f.path == facts.path && f.rule.name() == "type-only-import-export-leak").collect();
            if active("type-only-import-export-leak", &facts.path) && after_leaks > before_leaks.len() {
                regressions.push((facts.path.clone(), format!("New type-only-import-export-leak at {}", facts.path)));
            } else if after_leaks < before_leaks.len() {
                let cleared = before_leaks.len() - after_leaks;
                for f in before_leaks.into_iter().take(cleared) {
                    *closed.entry(f.key()).or_default() += 1;
                }
            }
        }

        // 5. `unused-file` + liveness-drop guard on surviving targets that lost an import edge.
        for &del_id in self.deleted {
            let del_path = &self.base.files[del_id].path;
            for f in visible.iter().filter(|f| &f.path == del_path && f.rule.name() == "unused-file") {
                *closed.entry(f.key()).or_default() += 1;
            }
        }
        // Check surviving non-root files that lost an incoming import from a modified/deleted file.
        let mut lost_targets: BTreeSet<usize> = BTreeSet::new();
        for &id in self.modified.keys().chain(self.deleted.iter()) {
            for (_, to, _) in self.base.imports.of(id) {
                if !self.deleted.contains(&to) && !self.base.roots.contains(&to) {
                    lost_targets.insert(to);
                }
            }
        }
        if !lost_targets.is_empty() {
            let mut has_incoming = BTreeSet::new();
            for from in 0..self.total() {
                if self.deleted.contains(&from) {
                    continue;
                }
                for r in self.resolutions(from) {
                    if let Resolution::File(p) = r
                        && let Some(&to) = self.path_to_id.get(p)
                        && lost_targets.contains(&to)
                    {
                        has_incoming.insert(to);
                    }
                }
            }
            for &target in &lost_targets {
                let was_live = matches!(self.base.liveness[target], crate::model::Liveness::Production | crate::model::Liveness::TestOnly);
                if was_live && !has_incoming.contains(&target) && active("unused-file", &self.base.files[target].path) {
                    return None;
                }
                // If any export of `target` lost its only referrer, fall back to exact `unused-export`.
                if active("unused-export", &self.base.files[target].path) && !self.all_prev_referenced_exports_still_used(target) {
                    return None;
                }
            }
        }

        // 6. `unused-export` and `unnecessary-export-hop` on modified & created files.
        for &id in &touched_ids {
            let facts = self.facts(id);
            let path = &facts.path;
            let is_root = id < base_len && self.base.roots.contains(&id);
            if !is_root && active("unused-export", path) {
                let before_unused: BTreeMap<(&str, u64), &Finding> = visible
                    .iter()
                    .filter(|f| &f.path == path && f.rule.name() == "unused-export")
                    .map(|f| ((f.anchor.as_str(), f.content), f))
                    .collect();
                let mut still_unused = BTreeSet::new();
                for export in &facts.exports {
                    let used = self.export_has_referrer(id, &export.name);
                    if !used {
                        if let Some(old_f) = before_unused.get(&(export.anchor.as_str(), export.content)) {
                            still_unused.insert(old_f.key());
                        } else if id < base_len
                            && self.base.files[id].exports.iter().any(|e| e.name == export.name && e.content == export.content)
                            && !self
                                .base
                                .referrers
                                .contains_key(&(id, self.base.files[id].exports.iter().position(|e| e.name == export.name).unwrap()))
                        {
                            // Already unreferenced in base (e.g., exposed type or shadowed).
                        } else {
                            // Potentially new `unused-export` (or exposed type) — fall back to full judge.
                            return None;
                        }
                    }
                }
                for f in before_unused.into_values() {
                    if !still_unused.contains(&f.key()) {
                        *closed.entry(f.key()).or_default() += 1;
                    }
                }
            }
            if !is_root && active("unnecessary-export-hop", path) {
                let before_hops: Vec<&Finding> =
                    visible.iter().filter(|f| &f.path == path && f.rule.name() == "unnecessary-export-hop").collect();
                let old_reexports: BTreeSet<&str> = if id < base_len {
                    self.base.files[id]
                        .exports
                        .iter()
                        .filter(|e| matches!(e.source, crate::model::ExportSource::Reexport { .. }) && !e.type_only)
                        .map(|e| e.name.as_str())
                        .collect()
                } else {
                    BTreeSet::new()
                };
                let new_reexports: BTreeSet<&str> = facts
                    .exports
                    .iter()
                    .filter(|e| matches!(e.source, crate::model::ExportSource::Reexport { .. }) && !e.type_only)
                    .map(|e| e.name.as_str())
                    .collect();
                if new_reexports.iter().any(|name| !old_reexports.contains(name)) {
                    return None;
                }
                for f in before_hops {
                    let still = facts
                        .exports
                        .iter()
                        .any(|e| matches!(e.source, crate::model::ExportSource::Reexport { .. }) && !e.type_only && e.anchor == f.anchor);
                    if !still {
                        *closed.entry(f.key()).or_default() += 1;
                    }
                }
            }
        }

        Some(surviving_god)
    }

    fn reaches_runtime(&self, from: usize, goal: usize) -> bool {
        let mut seen = BTreeSet::from([from]);
        let mut stack = vec![from];
        while let Some(cur) = stack.pop() {
            for &next in &self.after_runtime_edges[cur] {
                if next == goal {
                    return true;
                }
                if seen.insert(next) {
                    stack.push(next);
                }
            }
        }
        false
    }

    fn export_has_referrer(&self, target: usize, export_name: &str) -> bool {
        for from in 0..self.total() {
            if self.deleted.contains(&from) || from == target {
                continue;
            }
            let facts = self.facts(from);
            for (j, imp) in facts.imports.iter().enumerate() {
                if self.target(from, j) != Some(target) {
                    continue;
                }
                match &imp.uses {
                    crate::model::Uses::All { .. } => return true,
                    crate::model::Uses::Names(names) if names.iter().any(|n| n.name == export_name) => return true,
                    crate::model::Uses::Nothing
                        if facts.stars.contains(&j)
                            || facts.exports.iter().any(|e| match &e.source {
                                crate::model::ExportSource::Reexport { import, name } => *import == j && name == export_name,
                                crate::model::ExportSource::Namespace { import } => *import == j,
                                _ => false,
                            }) =>
                    {
                        return true;
                    }
                    _ => {}
                }
            }
        }
        false
    }

    fn all_prev_referenced_exports_still_used(&self, target: FileId) -> bool {
        let current_exports = &self.facts(target).exports;
        for (exp_idx, export) in self.base.files[target].exports.iter().enumerate() {
            // An export removed or moved out of `target` cannot become a newly unused export.
            if !current_exports.iter().any(|e| e.name == export.name) {
                continue;
            }
            let Some(refs) = self.base.referrers.get(&(target, exp_idx)) else { continue };
            if refs.is_empty() {
                continue;
            }
            // If at least one base referrer is completely untouched, the export is still referenced.
            let has_untouched_ref =
                refs.iter().any(|r| !self.modified.contains_key(&r.file) && !self.deleted.contains(&r.file) && !self.dirty_base[r.file]);
            if !has_untouched_ref && !self.export_has_referrer(target, &export.name) {
                return false;
            }
        }
        true
    }
}

fn is_layer_inversion(
    base: &Program,
    from: &crate::model::RepoPath,
    import: &crate::model::Import,
    to: &crate::model::RepoPath,
    to_kind: FileKind,
) -> bool {
    let layer = |path: &crate::model::RepoPath| base.layers.iter().position(|l| l.contains(path));
    if let (Some(own), Some(target)) = (layer(from), layer(to))
        && target < own
    {
        return true;
    }
    let workspace = &base.workspace;
    let Some(package) = workspace.package_of(to) else { return false };
    let own = workspace.package_of(from);
    if own.is_some_and(|p| p.dir == package.dir) || package.dir.is_empty() || to_kind != FileKind::Source {
        return false;
    }
    let Some(name) = package.name.as_deref() else { return false };
    let Some(exports) = package.manifest.get("exports") else { return false };
    let subpath = if import.specifier.starts_with('.') {
        None
    } else {
        import.specifier.strip_prefix(name).and_then(|s| s.strip_prefix('/')).map(|s| format!("./{s}"))
    };
    if let Some(sub) = subpath
        && let serde_json::Value::Object(map) = exports
        && map.keys().any(|key| match key.split_once('*') {
            Some((prefix, suffix)) => sub.starts_with(prefix) && sub.ends_with(suffix),
            None => key == &sub,
        })
    {
        return false;
    }
    true
}

/// Constructs a lightweight cone-only `Program` (containing only modified + created + transitive
/// importer files) so `front::oracle::check_files_fast` can type-check newly created files and
/// exclude deleted files without rebuilding the entire repository.
fn build_cone_program(
    base: &Program,
    snapshot: &crate::snapshot::Snapshot,
    overlay: &GraphOverlay<'_>,
    modified: &BTreeMap<FileId, FileAnalysis>,
    created: &[(crate::model::RepoPath, FileAnalysis)],
    importer_cone: &BTreeSet<FileId>,
) -> Program {
    let base_len = base.files.len();
    let mut entries: Vec<(crate::model::FileFacts, Vec<Resolution>)> = Vec::new();
    for (&id, a) in modified {
        entries.push((a.facts.clone(), overlay.resolutions(id).to_vec()));
    }
    for (k, (_, a)) in created.iter().enumerate() {
        entries.push((a.facts.clone(), overlay.resolutions(base_len + k).to_vec()));
    }
    for &id in importer_cone {
        entries.push((base.files[id].clone(), overlay.resolutions(id).to_vec()));
    }
    entries.sort_by(|a, b| a.0.path.cmp(&b.0.path));
    let (files, resolutions): (Vec<_>, Vec<_>) = entries.into_iter().unzip();
    Program {
        workspace: base.workspace.clone(),
        files,
        local: Vec::new(),
        checker: Default::default(),
        machines: Default::default(),
        resolutions,
        imports: Default::default(),
        roots: BTreeSet::new(),
        referrers: BTreeMap::new(),
        liveness: Vec::new(),
        templated: Vec::new(),
        runtime_edges: Vec::new(),
        calls: Default::default(),
        implementers: BTreeMap::new(),
        clones: Vec::new(),
        receiver_types: Vec::new(),
        layers: base.layers.clone(),
        snapshot: snapshot.clone(),
        docs: Vec::new(),
        evolution: Default::default(),
        geometry: Default::default(),
        frontier: Default::default(),
        demand: Default::default(),
        symbols: Default::default(),
        summaries: Vec::new(),
        installed: Default::default(),
        flow: Default::default(),
        ci_findings: std::sync::Arc::from([]),
        program_rule_findings: Default::default(),
    }
}

fn same_uses(a: &crate::model::Uses, b: &crate::model::Uses) -> bool {
    use crate::model::Uses;
    match (a, b) {
        (Uses::Nothing, Uses::Nothing) => true,
        (Uses::All { type_only: x }, Uses::All { type_only: y }) => x == y,
        (Uses::Names(xs), Uses::Names(ys)) => {
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| x.name == y.name && x.value == y.value)
        }
        _ => false,
    }
}

/// True when `after` keeps the exact same import edges, exported names, and exported function
/// signatures as `before` — so no other file's imports or type checks can break.
fn same_module_surface(before: &crate::model::FileFacts, after: &crate::model::FileFacts) -> bool {
    if before.imports.len() != after.imports.len() || before.exports.len() != after.exports.len() {
        return false;
    }
    let same_imports = before
        .imports
        .iter()
        .zip(&after.imports)
        .all(|(a, b)| a.specifier == b.specifier && a.kind == b.kind && a.type_only == b.type_only && same_uses(&a.uses, &b.uses));
    if !same_imports {
        return false;
    }
    let same_exports = before.exports.iter().zip(&after.exports).all(|(a, b)| a.name == b.name && a.type_only == b.type_only);
    if !same_exports {
        return false;
    }
    #[derive(PartialEq, Eq)]
    struct ExportedSig<'a> {
        name: Option<&'a str>,
        is_async: bool,
        is_generator: bool,
        returns: Option<&'a str>,
        params: Vec<Option<&'a str>>,
    }
    fn exported_sigs(facts: &crate::model::FileFacts) -> Vec<ExportedSig<'_>> {
        facts
            .functions
            .iter()
            .filter(|f| !f.exported_as.is_empty())
            .map(|f| ExportedSig {
                name: f.name.as_deref(),
                is_async: f.is_async,
                is_generator: f.is_generator,
                returns: f.returns.as_deref(),
                params: f.params.iter().map(|p| p.type_text.as_deref()).collect(),
            })
            .collect()
    }
    exported_sigs(before) == exported_sigs(after)
}

fn has_star_consumer(base: &Program, target: FileId) -> bool {
    for (from, edges) in base.imports.edges.iter().enumerate() {
        for (idx, edge) in edges.iter().enumerate() {
            if edge.is_some_and(|(to, _)| to == target) {
                let imp = &base.files[from].imports[idx];
                if matches!(imp.uses, crate::model::Uses::All { .. })
                    || imp.kind == ImportKind::Dynamic
                    || base.files[from].stars.contains(&idx)
                {
                    return true;
                }
            }
        }
    }
    false
}

/// Whether modifying `id` to `after` can affect any importer of `id`. Returns `false` when the
/// module surface is unchanged OR when the only export change is removing export(s) with zero
/// named referrers and zero star/namespace/dynamic consumers.
fn exported_surface_affects_importers(base: &Program, id: FileId, after: &crate::model::FileFacts) -> bool {
    let before = &base.files[id];
    if same_module_surface(before, after) {
        return false;
    }
    if has_star_consumer(base, id) {
        return true;
    }
    if before.imports.len() != after.imports.len()
        || !before
            .imports
            .iter()
            .zip(&after.imports)
            .all(|(a, b)| a.specifier == b.specifier && a.kind == b.kind && a.type_only == b.type_only && same_uses(&a.uses, &b.uses))
    {
        return true;
    }
    let after_exports: BTreeSet<(&str, bool)> = after.exports.iter().map(|e| (e.name.as_str(), e.type_only)).collect();
    let before_exports: BTreeSet<(&str, bool)> = before.exports.iter().map(|e| (e.name.as_str(), e.type_only)).collect();
    // Any newly added export or changed type_only flag can affect importers.
    if !after_exports.is_subset(&before_exports) {
        return true;
    }
    // Every removed export must have zero referrers in `base.referrers`.
    for (old_idx, e) in before.exports.iter().enumerate() {
        if !after_exports.contains(&(e.name.as_str(), e.type_only)) && base.referrers.contains_key(&(id, old_idx)) {
            return true;
        }
    }
    let surviving_names: BTreeSet<&str> = after.exports.iter().map(|e| e.name.as_str()).collect();
    #[derive(PartialEq, Eq)]
    struct ExportedSig<'a> {
        name: Option<&'a str>,
        is_async: bool,
        is_generator: bool,
        returns: Option<&'a str>,
        params: Vec<Option<&'a str>>,
    }
    fn sigs<'a>(facts: &'a crate::model::FileFacts, surviving_names: &BTreeSet<&str>) -> Vec<ExportedSig<'a>> {
        facts
            .functions
            .iter()
            .filter(|f| f.exported_as.iter().any(|n| surviving_names.contains(n.as_str())))
            .map(|f| ExportedSig {
                name: f.name.as_deref(),
                is_async: f.is_async,
                is_generator: f.is_generator,
                returns: f.returns.as_deref(),
                params: f.params.iter().map(|p| p.type_text.as_deref()).collect(),
            })
            .collect()
    }
    sigs(before, &surviving_names) != sigs(after, &surviving_names)
}

/// Files whose `missing()` import diagnostics can differ between `base` and `head`: changed files,
/// their importers, and importers of any barrel chain re-exporting from them.
fn affected_importers(base: &Program, head: &Program, changed: &BTreeSet<&crate::model::RepoPath>) -> Vec<FileId> {
    if changed.iter().any(|p| base.file(p).is_none() && head.file(p).is_none()) {
        return (0..head.files.len()).collect();
    }
    let changed_base: Vec<FileId> = changed.iter().filter_map(|p| base.file(p)).collect();
    let changed_head: Vec<FileId> = changed.iter().filter_map(|p| head.file(p)).collect();
    let dirty_base = propagate_reexports(base, &changed_base);
    let dirty_head = propagate_reexports(head, &changed_head);
    let mut affected = BTreeSet::new();
    for (bf, edges) in base.imports.edges.iter().enumerate() {
        if (dirty_base[bf] || edges.iter().any(|e| e.is_some_and(|(to, _)| dirty_base[to])))
            && let Some(hf) = head.file(&base.files[bf].path)
        {
            affected.insert(hf);
        }
    }
    for (hf, edges) in head.imports.edges.iter().enumerate() {
        if dirty_head[hf] || edges.iter().any(|e| e.is_some_and(|(to, _)| dirty_head[to])) {
            affected.insert(hf);
        }
    }
    affected.extend(changed_head);
    affected.into_iter().collect()
}

fn propagate_reexports(program: &Program, initial: &[FileId]) -> Vec<bool> {
    let mut dirty = vec![false; program.files.len()];
    let mut stack = Vec::new();
    for &f in initial {
        if !std::mem::replace(&mut dirty[f], true) {
            stack.push(f);
        }
    }
    if stack.is_empty() {
        return dirty;
    }
    let mut reexporters: BTreeMap<FileId, Vec<FileId>> = BTreeMap::new();
    for (from, facts) in program.files.iter().enumerate() {
        for (j, imp) in facts.imports.iter().enumerate() {
            if imp.kind == ImportKind::ReExport
                && let Some(to) = program.imports.target(from, j)
            {
                reexporters.entry(to).or_default().push(from);
            }
        }
    }
    while let Some(target) = stack.pop() {
        if let Some(parents) = reexporters.get(&target) {
            for &parent in parents {
                if !std::mem::replace(&mut dirty[parent], true) {
                    stack.push(parent);
                }
            }
        }
    }
    dirty
}

/// Same subtraction as `diff::against`, reusing an already-computed `Correspondence` and emitting
/// only non-inherited findings needed by `Judge`.
fn judge_against(
    program: &Program,
    findings: &[Finding],
    delta: Vec<Finding>,
    places: &crate::correspondence::Correspondence,
    originals: &[Finding],
    policy: &Policy,
    changed: impl Fn(&crate::model::RepoPath) -> bool,
) -> (Vec<diff::Reported>, Vec<closure::Closure>) {
    let priority = |f: &Finding| policy.priority(f.rule, &f.path, program.profile(&f.path));
    let make_reported = |finding: Finding, status: Status, base_measure: u32| diff::Reported {
        priority: priority(&finding).expect("the gate keeps only findings of active rules"),
        finding,
        status,
        base_measure,
    };
    let mut base_keys: BTreeMap<Key, Vec<&Finding>> = BTreeMap::new();
    for f in originals {
        base_keys.entry(f.key()).or_default().push(f);
    }
    let mut head_keys: BTreeMap<Key, Vec<&Finding>> = BTreeMap::new();
    for f in findings {
        head_keys.entry(f.key()).or_default().push(f);
    }
    type Share<'f> = (u32, &'f Finding);
    let mut reported = Vec::new();
    let mut vanished: BTreeMap<(crate::finding::RuleId, Option<u64>), Vec<Share<'_>>> = BTreeMap::new();
    for (key, mut instances) in head_keys {
        let olds = base_keys.remove(&key).unwrap_or_default();
        let base_count = olds.len() as u32;
        let base_measure: u32 = olds.iter().map(|f| f.measure).sum();
        let head_count = instances.len() as u32;
        let head_measure: u32 = instances.iter().map(|f| f.measure).sum();
        if base_count > head_count {
            let gone = vanished.entry((instances[0].rule, instances[0].subject())).or_default();
            gone.extend(olds[head_count as usize..].iter().map(|f| (base_measure / base_count, *f)));
        }
        let excess = match head_measure > base_measure {
            false => 0,
            true if head_count > base_count => head_count - base_count,
            true => 1,
        };
        if excess > 0 {
            let status = if base_count == 0 { Status::New } else { Status::Worsened };
            instances.sort_by(|a, b| (!changed(&a.path), &a.path, a.span).cmp(&(!changed(&b.path), &b.path, b.span)));
            for finding in instances.into_iter().take(excess as usize) {
                reported.push(make_reported(finding.clone(), status, base_measure));
            }
        }
    }
    for olds in base_keys.into_values() {
        let measure = olds.iter().map(|f| f.measure).sum::<u32>() / olds.len() as u32;
        vanished.entry((olds[0].rule, olds[0].subject())).or_default().extend(olds.iter().map(|f| (measure, *f)));
    }
    reported.sort_by(|a, b| (&a.finding.path, a.finding.span).cmp(&(&b.finding.path, b.finding.span)));
    for r in reported.iter_mut().filter(|r| r.status == Status::New) {
        let Some(gone) = vanished.get_mut(&(r.finding.rule, r.finding.subject())) else { continue };
        if let Some(i) = gone.iter().position(|(measure, old)| *measure >= r.finding.measure && places.corresponds(old, &r.finding)) {
            gone.swap_remove(i);
            r.status = Status::Inherited;
        }
    }
    let closed: Vec<&Finding> = vanished.into_values().flatten().map(|(_, f)| f).collect();
    let audit = closure::audit(places, &closed);
    for r in reported.iter_mut().filter(|r| r.status != Status::Inherited) {
        if let Some(rewitness) = r.finding.rule.rule().rewitness {
            rewitness(places, &mut r.finding);
        }
    }
    for reopened in audit.reopened {
        if let Some(prio) = priority(&reopened.finding) {
            let closure::Reopened { finding, status, base_measure } = reopened;
            reported.push(diff::Reported { finding, priority: prio, status, base_measure });
        }
    }
    reported.extend(delta.into_iter().map(|finding| make_reported(finding, Status::New, 0)));
    (reported, audit.closures)
}

#[cfg(test)]
mod tests {
    use super::{RECHECKS, Verdict, recheck};
    use crate::config::{Filters, Policy};
    use crate::finding::Finding;
    use crate::model::{DeclId, FileId, MachineKind, Program, RepoPath, StateMachine};
    use crate::plan::{Board, Edit};
    use crate::snapshot::Snapshot;

    #[test]
    fn proof_rejects_malformed_edits_even_when_only_unused_export_is_enabled() {
        use crate::plan::patch::{Blocker, FileOp, Patch};
        let snapshot = Snapshot::from_texts(&[("a.ts", "export const x = 1")]);
        let policy =
            Policy::load(&snapshot, &Filters { strict: false, only: &["unused-export".into()], ignore: &[], allow: None }).unwrap();
        let (program, raw) = crate::program::build(&snapshot, &policy).unwrap();
        let judge = super::Judge::at(&program, &policy, raw);
        let patch = Patch::from_ops(&snapshot, vec![FileOp::Replace(RepoPath::new("a.ts"), 0..18, "const = )".into())]).unwrap();
        assert!(matches!(judge.judge(&patch), Err(Blocker::Regression(why)) if why.contains("parse")));
    }

    #[test]
    fn a_full_review_can_still_surface_an_alternative_for_an_unedited_file() {
        use crate::plan::patch::{Blocker, FileOp, Patch};
        let snapshot = Snapshot::from_texts(&[
            ("package.json", r#"{"private":true,"main":"main.ts"}"#),
            ("main.ts", "import { read } from './values'\nconsole.log(read())\n"),
            ("values.ts", "export const x = 1\nexport function read() { return x }\n"),
        ]);
        let policy = Policy::load(
            &snapshot,
            &Filters { strict: false, only: &["unused-export".into(), "pr-oversized".into()], ignore: &[], allow: None },
        )
        .unwrap();
        let (program, raw) = crate::program::build(&snapshot, &policy).unwrap();
        let judge = super::Judge::at(&program, &policy, raw);
        let full = (0..100).map(|i| FileOp::Create(RepoPath::new(format!("part{i}.ts")), "export {}\n".into())).collect();
        let selected = judge.judge(&Patch::from_ops(&snapshot, full).unwrap()).unwrap();
        let edit = FileOp::Replace(RepoPath::new("values.ts"), 0..7, "".into());
        let next = &selected.program.snapshot;
        let patch = Patch::from_ops(next, vec![edit.clone()]).unwrap();
        let whole = Patch::between(&snapshot, &patch.apply(next).unwrap()).unwrap();
        assert!(matches!(judge.judge(&whole), Err(Blocker::Oversized(_))));
        let extra = selected.follow_up(&policy).judge(&patch).unwrap();
        let alone = judge.judge(&Patch::from_ops(&snapshot, vec![edit]).unwrap()).unwrap();
        assert!(extra.regressions.is_empty() && alone.regressions.is_empty());
        assert_eq!(extra.closed.len(), 1);
        assert_eq!(extra.closed, alone.closed);
    }

    /// The program of `files` and its findings of `rule`.
    fn analyze(files: &[(&str, &str)], rule: &str) -> (Program, Vec<Finding>) {
        let snapshot = Snapshot::from_texts(files);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let analysis = crate::program::analyze(&snapshot, &policy).unwrap();
        let findings = analysis.findings.into_iter().filter(|f| f.rule.name() == rule).collect();
        (analysis.program, findings)
    }

    /// The policy a run without flags loads.
    fn policy(program: &Program) -> Policy {
        Policy::load(&program.snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap()
    }

    fn file(program: &Program, path: &str) -> FileId {
        program.file(&RepoPath::new(path)).unwrap()
    }

    fn decl(program: &Program, path: &str, name: &str) -> DeclId {
        let symbols = &program.symbols;
        let found = (0..symbols.decls.len()).find(|d| {
            let (file, index) = symbols.decls[*d];
            program.files[file].path.as_str() == path && program.files[file].decls[index].names.iter().any(|n| n == name)
        });
        found.unwrap()
    }

    /// The verdict on the only finding after `edits`.
    fn after(program: &Program, finding: &Finding, edits: Vec<Edit>) -> Option<Verdict> {
        let mut board = Board::new(program);
        edits.into_iter().for_each(|e| board.apply(e));
        recheck(&board, finding, &policy(program))
    }

    const MAIN: (&str, &str) = ("src/main.ts", "import { x } from './a'\nimport { live } from './live'\n\nconsole.log(x(), live)\n");
    const PACKAGE: (&str, &str) =
        ("package.json", "{ \"name\": \"app\", \"private\": true, \"type\": \"module\", \"main\": \"src/main.ts\" }\n");
    /// `a.ts` and `b.ts` import each other.
    const A: (&str, &str) = ("src/a.ts", "import { y } from './b'\nexport const z = 1\nexport const x = () => y()\n");
    const B: (&str, &str) = ("src/b.ts", "import { z } from './a'\nexport const y = () => z\n");

    /// `count` exported functions of `statements + 3` lines each.
    fn big(prefix: &str, count: usize, statements: usize) -> String {
        let function = |i: usize| {
            let body: String = (0..statements).map(|j| format!("  const v{j} = x * {j} + {i}\n")).collect();
            format!("export function {prefix}{i}(x: number) {{\n{body}  return v0 + v1\n}}\n\n")
        };
        (0..count).map(function).collect()
    }

    #[test]
    fn every_recheck_agrees_with_its_rule_on_the_unedited_board() {
        let god = big("f", 30, 20);
        let hook = format!(
            "import {{ useState }} from 'react'\n\nexport function useForm() {{\n{}  return a0\n}}\n",
            (0..10).map(|i| format!("  const [a{i}, setA{i}] = useState(0)\n")).collect::<String>()
        );
        let files = [
            PACKAGE,
            MAIN,
            A,
            B,
            ("src/god.ts", &god),
            ("src/dead.ts", "export const dead = 1\n"),
            ("src/forward.ts", "export { dead } from './dead'\n"),
            ("src/live.ts", "export const live = 1\nexport const unused = 2\n"),
            ("src/form.ts", &hook),
            ("src/cast.ts", "export const c = (x: unknown) => x as unknown as number[]\n"),
        ];
        let rules = ["module-cycle", "god-module", "unused-file", "unused-export", "state-explosion", "double-cast"];
        for rule in rules {
            let (program, findings) = analyze(&files, rule);
            assert!(!findings.is_empty(), "{rule} reports nothing on the fixture");
            for finding in &findings {
                assert_eq!(recheck(&Board::new(&program), finding, &policy(&program)), Some(Verdict::Stays(finding.measure)), "{rule}");
            }
        }
        assert!(RECHECKS.windows(2).all(|w| w[0].0 < w[1].0), "the table is sorted by rule id");
        for (rule, _) in RECHECKS {
            assert!(crate::finding::RuleId::parse(rule).is_some(), "{rule} is a rule");
        }
    }

    #[test]
    fn a_cycle_clears_when_a_move_or_inversion_breaks_it_and_not_when_code_only_relocates() {
        // `a.ts` takes `y` through the barrel `index.ts`; `b.ts` takes `z` from `a.ts`.
        let cycle = [
            ("src/a.ts", "import { y } from './index'\nexport const z = 1\nexport const x = () => y\n"),
            ("src/b.ts", "import { z } from './a'\nexport const y = () => z\n"),
            ("src/index.ts", "export { y } from './b'\n"),
        ];
        let (program, findings) = analyze(&cycle, "module-cycle");
        let [finding] = &findings[..] else { panic!("{findings:?}") };
        let (a, index, modules) = (file(&program, "src/a.ts"), file(&program, "src/index.ts"), program.files.len());
        let (x, y, z) = (decl(&program, "src/a.ts", "x"), decl(&program, "src/b.ts", "y"), decl(&program, "src/a.ts", "z"));
        assert_eq!(after(&program, finding, vec![]), Some(Verdict::Stays(3)));
        assert_eq!(after(&program, finding, vec![Edit::Move { decls: vec![z], from: a, to: modules }]), Some(Verdict::Cleared));
        assert_eq!(after(&program, finding, vec![Edit::Invert { user: y, target: z }]), Some(Verdict::Cleared));
        let retarget = Edit::Retarget { importer: a, via: index, decls: vec![y] };
        assert_eq!(after(&program, finding, vec![retarget]), Some(Verdict::Stays(2)), "the barrel leaves the cycle");
        let everything = Edit::Move { decls: vec![x, z], from: a, to: modules };
        assert_eq!(after(&program, finding, vec![everything]), Some(Verdict::Stays(3)), "the cycle moved to the new module");
    }

    #[test]
    fn a_move_that_pulls_another_module_into_the_cycle_makes_it_worse() {
        let a = ("src/a.ts", "import { y } from './b'\nexport const z = 1\nexport const x = () => y()\nexport const u = () => x()\n");
        let main = ("src/main.ts", "import { u } from './a'\n\nconsole.log(u())\n");
        let (program, findings) = analyze(&[main, a, B], "module-cycle");
        let [finding] = &findings[..] else { panic!("{findings:?}") };
        let x = decl(&program, "src/a.ts", "x");
        let split = Edit::Move { decls: vec![x], from: file(&program, "src/a.ts"), to: program.files.len() };
        assert_eq!(after(&program, finding, vec![split]), Some(Verdict::Worse(3)));
    }

    #[test]
    fn a_god_module_clears_when_split_in_halves_stays_when_moved_whole_and_worsens_when_it_grows() {
        // 25 functions of 22 lines, the 25 imports they read and their 25 export lists: 600 code lines.
        let count = 25;
        let constants: String = (0..count).map(|i| format!("export const k{i} = {i}\n")).collect();
        let imports: String = (0..count).map(|i| format!("import {{ k{i} }} from './k'\n")).collect();
        let lists: String = (0..count).map(|i| format!("export {{ f{i} }}\n")).collect();
        let god = format!("{lists}{imports}\n{}", big("f", count, 19).replace("export function", "function"));
        let god = (0..count).fold(god, |god, i| god.replacen(&format!("x * 18 + {i}\n"), &format!("x * 18 + k{i}\n"), 1));
        let extra = big("g", 6, 20);
        let (program, findings) = analyze(&[("src/god.ts", &god), ("src/extra.ts", &extra), ("src/k.ts", &constants)], "god-module");
        let [finding] = &findings[..] else { panic!("{findings:?}") };
        assert_eq!(finding.measure, 600);
        let (from, to) = (file(&program, "src/god.ts"), program.files.len());
        let names = |prefix: &str, range: std::ops::Range<usize>| range.map(|i| format!("{prefix}{i}")).collect::<Vec<_>>();
        let decls = |path: &str, names: Vec<String>| names.iter().map(|n| decl(&program, path, n)).collect::<Vec<_>>();
        let half = Edit::Move { decls: decls("src/god.ts", names("f", 12..count)), from, to };
        assert_eq!(after(&program, finding, vec![half]), Some(Verdict::Cleared));
        let whole = Edit::Move { decls: decls("src/god.ts", names("f", 0..count)), from, to };
        assert_eq!(after(&program, finding, vec![whole]), Some(Verdict::Stays(600)), "the code moved with its imports and export lists");
        let grow = Edit::Move { decls: decls("src/extra.ts", names("g", 0..6)), from: file(&program, "src/extra.ts"), to: from };
        let Some(Verdict::Worse(lines)) = after(&program, finding, vec![grow]) else { panic!("growing the module is no worse") };
        assert!(lines > finding.measure);
    }

    #[test]
    fn deleting_the_code_clears_a_finding_and_moving_it_does_not() {
        let files = [PACKAGE, MAIN, A, B, ("src/live.ts", "export const live = 1\nexport const unused = 2\n")];
        let (program, findings) = analyze(&files, "unused-export");
        let finding = findings.iter().find(|f| f.path.as_str() == "src/live.ts").unwrap();
        let unused = decl(&program, "src/live.ts", "unused");
        assert_eq!(after(&program, finding, vec![Edit::Delete { decls: vec![unused] }]), Some(Verdict::Cleared));
        let moved = Edit::Move { decls: vec![unused], from: file(&program, "src/live.ts"), to: program.files.len() };
        assert_eq!(after(&program, finding, vec![moved]), Some(Verdict::Stays(1)));
    }

    #[test]
    fn relocating_a_clone_does_not_remove_it() {
        let body = "(items: number[]) {\n  let total = 0\n  for (const item of items) {\n    total += item * 2\n  }\n  const mean = total / items.length\n  \
            if (mean > 10) {\n    console.log(mean)\n  }\n  const rounded = Math.round(mean)\n  return rounded + total\n}\n";
        let (one, two) = (format!("export function sum{body}"), format!("export function twin{body}"));
        let (program, findings) = analyze(&[("src/one.ts", &one), ("src/two.ts", &two)], "duplicate-code");
        let [finding] = &findings[..] else { panic!("{findings:?}") };
        let sum = decl(&program, "src/one.ts", "sum");
        let moved = Edit::Move { decls: vec![sum], from: file(&program, "src/one.ts"), to: program.files.len() };
        assert_eq!(after(&program, finding, vec![moved]), Some(Verdict::Stays(finding.measure)));
        assert_eq!(after(&program, finding, vec![Edit::Delete { decls: vec![sum] }]), Some(Verdict::Cleared));
    }

    #[test]
    fn a_rewrite_of_a_local_finding_runs_the_rule_again_on_the_new_text() {
        let text = "export const c = (x: unknown) => x as unknown as number[]\n";
        let (program, findings) = analyze(&[("src/cast.ts", text)], "double-cast");
        let [finding] = &findings[..] else { panic!("{findings:?}") };
        let cast = |replacement: &str| Edit::Rewrite { file: 0, span: finding.span, text: replacement.to_string() };
        assert_eq!(after(&program, finding, vec![cast("(Array.isArray(x) ? x : [])")]), Some(Verdict::Cleared));
        assert_eq!(after(&program, finding, vec![cast("x as unknown as number[]")]), Some(Verdict::Stays(1)));
        assert_eq!(after(&program, finding, vec![]), Some(Verdict::Stays(1)));
    }

    #[test]
    fn uniting_slots_of_a_machine_lowers_the_cells_it_counts() {
        let hook = format!(
            "import {{ useState }} from 'react'\n\nexport function useForm() {{\n{}  return a0\n}}\n",
            (0..10).map(|i| format!("  const [a{i}, setA{i}] = useState(0)\n")).collect::<String>()
        );
        let (mut program, findings) = analyze(&[("src/form.ts", &hook)], "state-explosion");
        let [finding] = &findings[..] else { panic!("{findings:?}") };
        let machine = StateMachine {
            kind: MachineKind::Component,
            name: "useForm".to_string(),
            anchor: finding.anchor.clone(),
            span: finding.span,
            slots: Vec::new(),
            batches: Vec::new(),
            constructed: Vec::new(),
            coarse: false,
        };
        program.files[0].machines.push(machine);
        let unite = |slots: Vec<usize>| Edit::Unite { file: 0, machine: 0, slots, variants: 2 };
        assert_eq!(after(&program, finding, vec![unite(vec![0, 1])]), Some(Verdict::Stays(9)));
        assert_eq!(after(&program, finding, vec![unite(vec![0, 1, 2])]), Some(Verdict::Cleared));
        let elsewhere = Edit::Unite { file: 0, machine: 1, slots: vec![0, 1, 2], variants: 2 };
        assert_eq!(after(&program, finding, vec![elsewhere]), Some(Verdict::Stays(10)));
    }

    #[test]
    fn a_package_cycle_clears_when_an_import_is_cut() {
        let files = [
            ("package.json", r#"{"workspaces":["packages/*"]}"#),
            ("packages/api/package.json", r#"{"name":"api","main":"index.ts"}"#),
            ("packages/api/index.ts", "import { ui } from 'ui'\nexport const api = () => ui\n"),
            ("packages/ui/package.json", r#"{"name":"ui","main":"index.ts"}"#),
            ("packages/ui/index.ts", "import { api } from 'api'\nexport const ui = 1\nexport const both = () => api()\n"),
        ];
        let (program, findings) = analyze(&files, "package-cycle");
        let [finding] = &findings[..] else { panic!("{findings:?}") };
        assert_eq!(after(&program, finding, vec![]), Some(Verdict::Stays(2)));
        let cut = Edit::CutImport { file: file(&program, "packages/ui/index.ts"), import: 0 };
        assert_eq!(after(&program, finding, vec![cut]), Some(Verdict::Cleared));
    }

    #[test]
    fn scoped_cone_accepts_valid_break_cycle_and_rejects_broken_importer_type_or_import() {
        use crate::plan::patch::{FileOp, Patch};
        use crate::plan::{Move, MoveKind, Payoff, Proof, Scored};

        let a_src = "import { y } from './b'\nexport const z: number = 1\nexport function x(): number { return y() }\n";
        let b_src = "import { z } from './a'\nexport function y(): number { return z }\n";
        let main_src = "import { x } from './a'\nconst out: number = x()\nconsole.log(out)\n";
        let snapshot = Snapshot::from_texts(&[
            ("package.json", r#"{"name":"app","private":true,"type":"module","main":"src/main.ts"}"#),
            ("src/main.ts", main_src),
            ("src/a.ts", a_src),
            ("src/b.ts", b_src),
        ]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let (program, raw) = crate::program::build(&snapshot, &policy).unwrap();
        let gated = crate::gate::gate(&program, raw.clone(), &policy);
        let reported = crate::diff::full_scan(&program, gated, &policy);
        let cycle_aim = reported.iter().position(|r| r.finding.rule.name() == "module-cycle").expect("module-cycle finding");
        let cycle_key = reported[cycle_aim].finding.key();
        let judge = super::Judge::at(&program, &policy, raw);

        let mv = Scored {
            mv: Move {
                kind: MoveKind::BreakCycle,
                edits: Vec::new(),
                aims: vec![cycle_aim],
                proof: Proof::Acyclic { before: 2, after: 0, searched: 1, exhaustive: true },
                steps: Vec::new(),
                text: None,
            },
            clears: vec![cycle_aim],
            payoff: Payoff { cyclic_files: -2, ..Default::default() },
            touches: Vec::new(),
            carries: Vec::new(),
            explanation: String::new(),
        };

        // 1. Valid cross-file BreakCycle move: extract `z` into new `src/shared.ts` and update `src/a.ts` + `src/b.ts`.
        let valid_patch = Patch::from_ops(
            &snapshot,
            vec![
                FileOp::Create(RepoPath::new("src/shared.ts"), "export const z: number = 1\n".into()),
                FileOp::Replace(
                    RepoPath::new("src/a.ts"),
                    0..a_src.len(),
                    "import { y } from './b'\nexport function x(): number { return y() }\n".into(),
                ),
                FileOp::Replace(
                    RepoPath::new("src/b.ts"),
                    0..b_src.len(),
                    "import { z } from './shared'\nexport function y(): number { return z }\n".into(),
                ),
            ],
        )
        .unwrap();
        assert!(judge.is_scoped_cone_move(&mv, &valid_patch, &reported));
        let checked = judge
            .try_judge_scoped_cone(&valid_patch, &[&mv], &reported)
            .expect("scoped cone should handle valid BreakCycle")
            .expect("valid BreakCycle should not return a Blocker");
        assert!(checked.regressions.is_empty(), "unexpected regressions: {:?}", checked.regressions);
        assert_eq!(checked.cycles_delta, -2);
        assert!(checked.closed.contains_key(&cycle_key), "expected module-cycle key to close: {:?}", checked.closed);

        // 2. Broken importer type: `src/shared.ts` exports `z: string`, breaking `src/b.ts`'s `: number` return type.
        let bad_type_patch = Patch::from_ops(
            &snapshot,
            vec![
                FileOp::Create(RepoPath::new("src/shared.ts"), "export const z: string = 'wrong'\n".into()),
                FileOp::Replace(
                    RepoPath::new("src/a.ts"),
                    0..a_src.len(),
                    "import { y } from './b'\nexport function x(): number { return y() }\n".into(),
                ),
                FileOp::Replace(
                    RepoPath::new("src/b.ts"),
                    0..b_src.len(),
                    "import { z } from './shared'\nexport function y(): number { return z }\n".into(),
                ),
            ],
        )
        .unwrap();
        let bad_type = judge
            .try_judge_scoped_cone(&bad_type_patch, &[&mv], &reported)
            .expect("scoped cone should run on broken-type patch")
            .expect("returns FastChecked with regressions");
        assert!(
            bad_type.regressions.iter().any(|(p, why)| p.as_str() == "src/b.ts" && why.contains("type error")),
            "expected TS type error regression in src/b.ts, got {:?}",
            bad_type.regressions
        );

        // 3. Broken import: `src/b.ts` imports a missing module/export.
        let bad_import_patch = Patch::from_ops(
            &snapshot,
            vec![
                FileOp::Create(RepoPath::new("src/shared.ts"), "export const other: number = 1\n".into()),
                FileOp::Replace(
                    RepoPath::new("src/a.ts"),
                    0..a_src.len(),
                    "import { y } from './b'\nexport function x(): number { return y() }\n".into(),
                ),
                FileOp::Replace(
                    RepoPath::new("src/b.ts"),
                    0..b_src.len(),
                    "import { z } from './missing'\nexport function y(): number { return z }\n".into(),
                ),
            ],
        )
        .unwrap();
        let bad_import = judge
            .try_judge_scoped_cone(&bad_import_patch, &[&mv], &reported)
            .expect("scoped cone should run on unresolved-import patch")
            .expect("returns FastChecked with regressions");
        assert!(
            bad_import.regressions.iter().any(|(p, why)| p.as_str() == "src/b.ts" && why.contains("unresolved import")),
            "expected unresolved import regression in src/b.ts, got {:?}",
            bad_import.regressions
        );

        // 3b. Broken named export: `src/b.ts` imports `{ missingName }` from `./shared` which only exports `z`.
        let bad_named_patch = Patch::from_ops(
            &snapshot,
            vec![
                FileOp::Create(RepoPath::new("src/shared.ts"), "export const z: number = 1\n".into()),
                FileOp::Replace(
                    RepoPath::new("src/a.ts"),
                    0..a_src.len(),
                    "import { y } from './b'\nexport function x(): number { return y() }\n".into(),
                ),
                FileOp::Replace(
                    RepoPath::new("src/b.ts"),
                    0..b_src.len(),
                    "import { missingName } from './shared'\nexport function y(): number { return missingName }\n".into(),
                ),
            ],
        )
        .unwrap();
        let bad_named = judge
            .try_judge_scoped_cone(&bad_named_patch, &[&mv], &reported)
            .expect("scoped cone should catch missing named export")
            .expect("returns FastChecked with regressions");
        assert!(
            bad_named.regressions.iter().any(|(p, why)| p.as_str() == "src/b.ts" && why.contains("missingName from ./shared")),
            "expected missing named export regression in src/b.ts, got {:?}",
            bad_named.regressions
        );

        // 4. Type error inside newly created file itself (`src/shared.ts`).
        let bad_new_file_patch = Patch::from_ops(
            &snapshot,
            vec![
                FileOp::Create(RepoPath::new("src/shared.ts"), "export const z: number = 'oops'\n".into()),
                FileOp::Replace(
                    RepoPath::new("src/a.ts"),
                    0..a_src.len(),
                    "import { y } from './b'\nexport function x(): number { return y() }\n".into(),
                ),
                FileOp::Replace(
                    RepoPath::new("src/b.ts"),
                    0..b_src.len(),
                    "import { z } from './shared'\nexport function y(): number { return z }\n".into(),
                ),
            ],
        )
        .unwrap();
        let bad_new = judge
            .try_judge_scoped_cone(&bad_new_file_patch, &[&mv], &reported)
            .expect("scoped cone should check newly created file")
            .expect("returns FastChecked with regressions");
        assert!(
            bad_new.regressions.iter().any(|(p, why)| p.as_str() == "src/shared.ts" && why.contains("type error")),
            "expected TS type error regression in src/shared.ts, got {:?}",
            bad_new.regressions
        );
    }
}
