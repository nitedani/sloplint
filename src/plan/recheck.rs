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
    pub regressions: Vec<(crate::model::RepoPath, String)>,
}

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
        let mut profile = crate::program::profile::Clock::default();
        let snapshot = patch.apply(&self.base.snapshot)?;
        profile.mark("overlay");
        let paths = patch.files.iter().map(|f| f.path.clone()).collect();
        let (head, mut raw) = program::rebuild(self.base, &snapshot, self.policy, &paths).map_err(Blocker::Unsupported)?;
        profile.mark("rebuild");
        let mut regressions = Vec::new();
        for change in &patch.files {
            if change.after.is_none() && self.base.file(&change.path).is_some_and(|i| self.base.roots.contains(&i)) {
                return Err(Blocker::Open(format!("removes entry point {}", change.path)));
            }
            if change.after.is_some() {
                let Some(i) = head.file(&change.path) else {
                    return Err(Blocker::Source(change.path.clone()));
                };
                if !head.files[i].parsed {
                    return Err(Blocker::Regression(format!("cannot parse {}", change.path)));
                }
            }
        }
        let changed_paths: BTreeSet<&crate::model::RepoPath> = patch.files.iter().map(|f| &f.path).collect();
        for change in &patch.files {
            if change.after.is_some()
                && let Some(old_id) = self.base.file(&change.path)
                && self.base.roots.contains(&old_id)
                && let Some(new_id) = head.file(&change.path)
            {
                let public =
                    |facts: &crate::model::FileFacts| facts.exports.iter().map(|e| (e.name.clone(), e.type_only)).collect::<BTreeSet<_>>();
                if public(&head.files[new_id]) != public(&self.base.files[old_id]) {
                    return Err(Blocker::Open(format!("changes entry point exports of {}", change.path)));
                }
            }
        }
        let check_files = affected_importers(self.base, &head, &changed_paths);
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
        for f in check_files {
            let facts = &head.files[f];
            let old = self.base.file(&facts.path);
            let prior = old.map(|i| missing(self.base, i)).unwrap_or_default();
            for (name, count) in missing(&head, f) {
                if count > prior.get(&name).copied().unwrap_or_default() {
                    regressions.push((facts.path.clone(), format!("new unresolved import {name} in {}", facts.path)));
                }
            }
            let prior_type_errors = self.base.checker.type_errors_for(&facts.path);
            for (code, count) in head.checker.type_errors_for(&facts.path) {
                if count > prior_type_errors.get(&code).copied().unwrap_or_default() {
                    regressions.push((facts.path.clone(), format!("new TS{code} type error in {}", facts.path)));
                }
            }
        }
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
                return Err(Blocker::Oversized(reason));
            }
            regressions.push((f.path, reason));
        }
        let mut closed = BTreeMap::new();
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
    /// (syntax-rewrite kind, local/type-aware aims, and unchanged module import/export surface).
    pub fn is_fast_move(&self, mv: &super::Scored, patch: &Patch, reported: &[crate::diff::Reported]) -> bool {
        if !patch.mapping.is_empty() || patch.files.is_empty() || mv.payoff.cyclic_files != 0 || mv.mv.aims.is_empty() {
            return false;
        }
        if !matches!(
            mv.mv.kind,
            super::MoveKind::RepairAsync
                | super::MoveKind::RepairSafety
                | super::MoveKind::RepairResource
                | super::MoveKind::TightenTypes
                | super::MoveKind::ProtectMutation
                | super::MoveKind::FlattenControlFlow
                | super::MoveKind::PruneLocal
                | super::MoveKind::ReplaceChunk
        ) {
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
            let analysis = analyze_as(self.base, self.policy, file_id, after);
            analysis.facts.parsed && same_module_surface(&self.base.files[file_id], &analysis.facts)
        })
    }

    /// Signature-stable single-file fast Judge: verifies local/type-aware syntax rewrites that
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
        // Only syntax-rewrite local/type/async/safety/expr moves with no cycle or Run::Program aims.
        for mv in moves {
            if mv.payoff.cyclic_files != 0 {
                return None;
            }
            if !matches!(
                mv.mv.kind,
                super::MoveKind::RepairAsync
                    | super::MoveKind::RepairSafety
                    | super::MoveKind::RepairResource
                    | super::MoveKind::TightenTypes
                    | super::MoveKind::ProtectMutation
                    | super::MoveKind::FlattenControlFlow
                    | super::MoveKind::PruneLocal
                    | super::MoveKind::ReplaceChunk
            ) {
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
        let mut closed = BTreeMap::new();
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
        Some(Ok(FastChecked { closed, regressions }))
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
}
