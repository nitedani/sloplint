//! Refactor Targets: the shape findings about one top-level declaration or one file, shown as one
//! item that holds the local findings inside it, and the share of production lines they cover.

use crate::diff::Reported;
use crate::finding::{MODULE_ANCHOR, Span};
use crate::impact::{self, CauseSet, Effects};
use crate::model::{FileKind, Program, RepoPath};
use crate::plan::Cost;
use crate::rules::{Lane, Priority};
use crate::snapshot::Snapshot;
use crate::view::lane;
use std::cmp::Reverse;
use std::collections::BTreeMap;

pub struct RefactorTarget {
    /// `path#subject`, the same in every run.
    pub id: String,
    pub path: RepoPath,
    /// The top-level declaration, or `<module>` for the whole file.
    pub subject: String,
    /// The best priority among its causes.
    pub priority: Priority,
    /// `Σ impact` of its causes and the local findings inside it.
    pub score: u64,
    pub lines: u32,
    /// Its shape findings, by index into the reported findings.
    pub causes: Vec<usize>,
    /// The local findings inside it, counted by rule.
    pub inside_local: BTreeMap<&'static str, usize>,
    /// Each cause rule's help, once.
    pub help: Vec<&'static str>,
}

impl RefactorTarget {
    pub fn inside_total(&self) -> usize {
        self.inside_local.values().sum()
    }
}

pub struct Targets {
    /// The highest score first.
    pub list: Vec<RefactorTarget>,
    /// Per reported finding, the target it causes or sits inside, by index into `list`.
    pub of: Vec<Option<usize>>,
    /// `100 × (1 − production lines inside a target ÷ production lines)`; `None` without production lines.
    pub health: Option<u32>,
}

/// The sizes targets are measured in, read from the head program.
#[derive(Default)]
pub struct Extents {
    /// Lines of each top-level declaration, by file and name.
    declarations: BTreeMap<(RepoPath, String), u32>,
    /// Lines of each shown file, and whether it is production source.
    files: BTreeMap<RepoPath, (u32, bool)>,
}

impl Extents {
    pub fn of(program: &Program, shown: impl Fn(&RepoPath) -> bool) -> Extents {
        let mut extents = Extents::default();
        for file in program.files.iter().filter(|f| shown(&f.path)) {
            let Some(text) = program.snapshot.text(&file.path) else { continue };
            extents.files.insert(file.path.clone(), (text.lines().count() as u32, file.kind == FileKind::Source));
            let functions = file.functions.iter().filter(|f| f.top_level).map(|f| (&f.anchor, f.span));
            let types = file.types.iter().filter(|t| !t.anchor.contains('.')).map(|t| (&t.anchor, t.span));
            for (anchor, span) in functions.chain(types) {
                let lines = span_lines(text, span);
                let entry = extents.declarations.entry((file.path.clone(), subject(anchor).to_string())).or_default();
                *entry = (*entry).max(lines);
            }
        }
        extents
    }
}

/// The top-level declaration an anchor is in.
fn subject(anchor: &str) -> &str {
    anchor.split('.').next().unwrap_or(MODULE_ANCHOR)
}

fn span_lines(text: &str, span: Span) -> u32 {
    let body = text.get(span.start as usize..span.end as usize).unwrap_or("");
    body.matches('\n').count() as u32 + 1
}

/// Groups the shape findings into targets and folds the local findings inside each into it.
pub fn synthesize(reported: &[Reported], impacts: &[u64], extents: &Extents, head: &Snapshot) -> Targets {
    let mut groups: BTreeMap<(&RepoPath, &str), Vec<usize>> = BTreeMap::new();
    for (i, r) in reported.iter().enumerate().filter(|(_, r)| lane(r) == Lane::Shape) {
        groups.entry((&r.finding.path, subject(&r.finding.anchor))).or_default().push(i);
    }
    let mut list: Vec<RefactorTarget> = groups
        .into_iter()
        .map(|((path, subject), mut causes)| {
            causes.sort_by_key(|&i| (reported[i].priority, Reverse(impacts[i]), reported[i].finding.rule, reported[i].finding.span));
            let mut help: Vec<&'static str> = Vec::new();
            for &i in &causes {
                let text = reported[i].finding.rule.rule().help;
                if !help.contains(&text) {
                    help.push(text);
                }
            }
            let lines = match (subject, extents.declarations.get(&(path.clone(), subject.to_string()))) {
                (_, Some(lines)) => *lines,
                (MODULE_ANCHOR, None) => extents.files.get(path).map_or(1, |(lines, _)| *lines),
                _ => {
                    let text = head.text(path).map_or("", |t| t);
                    causes.iter().map(|&i| span_lines(text, reported[i].finding.span)).max().unwrap_or(1)
                }
            };
            RefactorTarget {
                id: format!("{path}#{subject}"),
                path: path.clone(),
                subject: subject.to_string(),
                priority: causes.iter().map(|&i| reported[i].priority).min().expect("a target has a cause"),
                score: causes.iter().map(|&i| impacts[i]).sum(),
                lines,
                causes,
                inside_local: BTreeMap::new(),
                help,
            }
        })
        .collect();

    let index = |list: &[RefactorTarget]| -> BTreeMap<(RepoPath, String), usize> {
        list.iter().enumerate().map(|(t, target)| ((target.path.clone(), target.subject.clone()), t)).collect()
    };
    let at = index(&list);
    for (i, r) in reported.iter().enumerate().filter(|(_, r)| lane(r) == Lane::Local) {
        if let Some(t) = target_of(&at, r) {
            *list[t].inside_local.entry(r.finding.rule.name()).or_default() += 1;
            list[t].score += impacts[i];
        }
    }
    list.sort_by_cached_key(|t| {
        let causes = CauseSet {
            band: impact::severity(t.priority),
            value: t.score,
            source: t.id.clone(),
            count: t.causes.len(),
            ..Default::default()
        };
        Reverse(impact::score(&causes, &Effects::default(), &Cost::default()))
    });
    let at = index(&list);
    let of = reported.iter().map(|r| target_of(&at, r)).collect();
    let health = health(&list, extents);
    Targets { list, of, health }
}

/// The target a finding causes, or the one it sits inside: its declaration's, else its file's.
fn target_of(at: &BTreeMap<(RepoPath, String), usize>, r: &Reported) -> Option<usize> {
    let path = &r.finding.path;
    let own = at.get(&(path.clone(), subject(&r.finding.anchor).to_string())).copied();
    match lane(r) {
        Lane::Shape => own,
        Lane::Local => own.or_else(|| at.get(&(path.clone(), MODULE_ANCHOR.to_string())).copied()),
    }
}

/// A file target covers its whole file; declaration targets add up, at most to the file's lines.
fn health(list: &[RefactorTarget], extents: &Extents) -> Option<u32> {
    let production: u64 = extents.files.values().filter(|(_, production)| *production).map(|(lines, _)| u64::from(*lines)).sum();
    if production == 0 {
        return None;
    }
    let mut inside: BTreeMap<&RepoPath, u32> = BTreeMap::new();
    for target in list {
        let Some(&(file_lines, true)) = extents.files.get(&target.path) else { continue };
        let lines = inside.entry(&target.path).or_default();
        *lines = match target.subject.as_str() {
            MODULE_ANCHOR => file_lines,
            _ => (*lines + target.lines).min(file_lines),
        };
    }
    let inside: u64 = inside.values().map(|&l| u64::from(l)).sum();
    Some((100 * (production - inside.min(production)) / production) as u32)
}
