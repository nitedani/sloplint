//! The blunder filter: a candidate is dropped when the position after it is worse on any check.

use super::search::{Outcome, Position};
use super::{Edit, ModuleId, Move, MoveKind, PlanCx, legality, recheck};
use crate::finding::Span;
use crate::model::{Callee, DeclId, FileFacts, Program, RepoPath};
use crate::workspace::join;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Blunder {
    /// A runtime cycle appears or grows, in files.
    CycleGrows { before: u32, after: u32 },
    /// A rechecked rule reports worse.
    RuleWorsens { rule: &'static str },
    /// Code moved and nothing fell: no finding cleared, no file left a cycle, no state cut.
    OnlyMoves,
    /// A new export on a root's interface.
    Widens { name: String },
    /// A moved declaration runs code at load, and another module reads it at load.
    LoadOrder { name: String },
    /// A rewrite needs an API the package's targets lack.
    Environment { api: &'static str },
    /// A split's code stays reached from its module alone: it relocates, `legality::relocates`.
    Satellite,
    /// A rewrite changes what a function it edits throws, awaits, returns or writes.
    BehaviorChanged { name: String, what: &'static str },
}

impl Blunder {
    pub fn as_str(&self) -> &'static str {
        match self {
            Blunder::CycleGrows { .. } => "cycle-grows",
            Blunder::RuleWorsens { .. } => "rule-worsens",
            Blunder::OnlyMoves => "only-moves",
            Blunder::Widens { .. } => "widens",
            Blunder::LoadOrder { .. } => "load-order",
            Blunder::Environment { .. } => "environment",
            Blunder::Satellite => "satellite",
            Blunder::BehaviorChanged { .. } => "behavior-changed",
        }
    }

    /// What the rejected moves would do, after a count: "4 would grow a cycle".
    pub fn would(&self) -> &'static str {
        match self {
            Blunder::CycleGrows { .. } => "would grow a cycle",
            Blunder::RuleWorsens { .. } => "would make a finding worse",
            Blunder::OnlyMoves => "only move code",
            Blunder::Widens { .. } => "widen an interface",
            Blunder::LoadOrder { .. } => "may change load order",
            Blunder::Environment { .. } => "need an API the target lacks",
            Blunder::Satellite => "split off a satellite",
            Blunder::BehaviorChanged { .. } => "change what a function does",
        }
    }

    /// Why this move was rejected, in a sentence's words.
    pub fn reason(&self) -> String {
        match self {
            Blunder::CycleGrows { before, after } => format!("it would grow a runtime cycle from {before} to {after} files"),
            Blunder::RuleWorsens { rule } => format!("it would make a {rule} finding worse"),
            Blunder::OnlyMoves => "it moves code and clears nothing".to_string(),
            Blunder::Widens { name } => format!("it would export `{name}` from an entry point"),
            Blunder::LoadOrder { name } => format!("it moves `{name}`, which runs code at load that another module reads at load"),
            Blunder::Environment { api } => format!("it needs `{api}`, which the package's tsconfig target or lib lacks"),
            Blunder::Satellite => "only the original module reaches the new parts".to_string(),
            Blunder::BehaviorChanged { name, what } => format!("it changes what `{name}` {what}"),
        }
    }
}

/// Why the move from `before` to `after` is a blunder, if it is one; `outcome` is the move's on `before`.
pub fn check(before: &Position, after: &Position, candidate: &Move, outcome: &Outcome, cx: &PlanCx) -> Option<Blunder> {
    let program = cx.program;
    let moved = moved(candidate);
    cycle_grows(before, after)
        .or_else(|| outcome.worse.map(|rule| Blunder::RuleWorsens { rule }))
        .or_else(|| widens(after, candidate, program))
        .or_else(|| load_order(after, &moved, program))
        .or_else(|| environment(candidate, program))
        .or_else(|| satellite(after, candidate, program))
        .or_else(|| behavior_kept(candidate, cx))
        .or_else(|| only_moves(&moved, outcome))
}

/// Declarations the move re-homes, in order.
fn moved(candidate: &Move) -> Vec<DeclId> {
    candidate.edits.iter().filter_map(|e| if let Edit::Move { decls, .. } = e { Some(decls) } else { None }).flatten().copied().collect()
}

/// B1: more files in cycles, or a cycle with more files than the cycles its modules came from.
fn cycle_grows(before: &Position, after: &Position) -> Option<Blunder> {
    let (was, now) = (before.cyclic_files(), after.cyclic_files());
    if now > was {
        return Some(Blunder::CycleGrows { before: was, after: now });
    }
    let files = after.board.program().files.len();
    let mut origin: BTreeMap<ModuleId, ModuleId> = BTreeMap::new();
    for edit in after.board.edits() {
        if let Edit::Move { from, to, .. } = edit
            && *to >= files
        {
            let root = origin.get(from).copied().unwrap_or(*from);
            origin.entry(*to).or_insert(root);
        }
    }
    after.cycles.iter().find_map(|cycle| {
        let sources: BTreeSet<usize> = cycle
            .iter()
            .filter_map(|m| {
                let m = origin.get(m).copied().unwrap_or(*m);
                before.cycles.iter().position(|c| c.binary_search(&m).is_ok())
            })
            .collect();
        let was: u32 = sources.iter().map(|&c| before.cycles[c].len() as u32).sum();
        (cycle.len() as u32 > was).then_some(Blunder::CycleGrows { before: was, after: cycle.len() as u32 })
    })
}

/// B3: declarations moved, and no finding cleared, no file left a cycle and no state was cut.
fn only_moves(moved: &[DeclId], outcome: &Outcome) -> Option<Blunder> {
    (!moved.is_empty() && !outcome.gains()).then_some(Blunder::OnlyMoves)
}

/// B4: a root module the move edits exports a name it did not: one moved in with its `export`, or
/// one a declaration now in another module needs.
fn widens(after: &Position, candidate: &Move, program: &Program) -> Option<Blunder> {
    let board = &after.board;
    let symbols = &program.symbols;
    let roots: BTreeSet<ModuleId> = candidate
        .edits
        .iter()
        .filter_map(|e| if let Edit::Move { from, to, .. } = e { Some([*from, *to]) } else { None })
        .flatten()
        .filter(|m| program.roots.contains(m))
        .collect();
    roots.iter().flat_map(|&root| board.members(root)).find_map(|d| {
        let (file, index) = symbols.decls[d];
        let decl = &program.files[file].decls[index];
        let arrived = file != board.home(d) && !decl.exports.is_empty();
        let needed = decl.exports.is_empty() && symbols.users[d].iter().any(|&u| board.home(u) != board.home(d));
        (arrived || needed).then(|| Blunder::Widens { name: name(&decl.names) })
    })
}

/// B5: a moved declaration whose value depends on when its module loads, read at load by a module
/// other than its new home (`legality::load_order_blocks`, which the solvers prune by).
fn load_order(after: &Position, moved: &[DeclId], program: &Program) -> Option<Blunder> {
    let symbols = &program.symbols;
    let board = &after.board;
    moved.iter().find_map(|&d| {
        let (file, index) = symbols.decls[d];
        let decl = &program.files[file].decls[index];
        let blocks = |u: DeclId| symbols.uses[u].iter().any(|r| r.target == Some(d) && legality::load_order_blocks(decl, r));
        let elsewhere = symbols.users[d].iter().any(|&u| board.home(u) != board.home(d) && blocks(u));
        elsewhere.then(|| Blunder::LoadOrder { name: name(&decl.names) })
    })
}

/// APIs a rewrite may use, the ECMAScript edition that added each, and the text that calls it.
const APIS: &[(&str, u16, &str)] = &[
    ("String.prototype.replaceAll", 2021, ".replaceAll("),
    ("Array.prototype.at", 2022, ".at("),
    ("Object.hasOwn", 2022, "Object.hasOwn("),
    ("Array.prototype.findLast", 2023, ".findLast("),
    ("Array.prototype.findLastIndex", 2023, ".findLastIndex("),
    ("Array.prototype.toSorted", 2023, ".toSorted("),
    ("Array.prototype.toReversed", 2023, ".toReversed("),
    ("Array.prototype.toSpliced", 2023, ".toSpliced("),
    ("Promise.withResolvers", 2024, "Promise.withResolvers("),
    ("Object.groupBy", 2024, "Object.groupBy("),
];

/// B6: a rewrite calls an API newer than the edition its package's tsconfig targets.
fn environment(candidate: &Move, program: &Program) -> Option<Blunder> {
    candidate.edits.iter().find_map(|edit| {
        let Edit::Rewrite { file, text, .. } = edit else { return None };
        let package = program.workspace.package_of(&program.files[*file].path)?;
        let edition = edition(program, &package.dir)?;
        APIS.iter().find(|(_, added, call)| *added > edition && text.contains(call)).map(|(api, ..)| Blunder::Environment { api })
    })
}

/// The newest ECMAScript edition the package's tsconfig `lib` holds, else its `target`; `None`
/// when neither is set, following relative `extends`.
fn edition(program: &Program, dir: &str) -> Option<u16> {
    let path = RepoPath::new(join(dir, "tsconfig.json")?);
    let options = program.snapshot.configs.options.get(&path)?;
    let libs = options.get("lib").as_array().into_iter().flatten().filter_map(|l| l.as_str().and_then(year));
    libs.max().or_else(|| options.get("target").as_str().and_then(year))
}

/// `es2022` and `ES2022.Array` are 2022, `es6` 2015, `esnext` the newest; `dom` and the like none.
fn year(name: &str) -> Option<u16> {
    let name = name.to_ascii_lowercase();
    let edition = name.split('.').next()?.strip_prefix("es")?;
    match edition {
        "next" => Some(u16::MAX),
        "3" | "5" => Some(2009),
        "6" => Some(2015),
        year => year.parse().ok(),
    }
}

/// B7: a split whose new modules only the module they came from and
/// each other reach: it relocates the code (`legality::relocates`, the split solver's own audit).
fn satellite(after: &Position, candidate: &Move, program: &Program) -> Option<Blunder> {
    if candidate.kind != MoveKind::SplitModule {
        return None;
    }
    let board = &after.board;
    let files = program.files.len();
    let mut members: BTreeSet<ModuleId> = BTreeSet::new();
    let mut parts: BTreeSet<ModuleId> = BTreeSet::new();
    for edit in &candidate.edits {
        if let Edit::Move { from, to, .. } = edit {
            members.insert(*from);
            if *to >= files {
                parts.insert(*to);
            }
        }
    }
    let symbols = &program.symbols;
    // A part another module reaches: a declaration outside the members uses it, or a file's own code does.
    let reached = |part: ModuleId, members: &BTreeSet<ModuleId>| {
        let decls = board.members(part);
        let by_decl = decls.iter().any(|&d| symbols.users[d].iter().any(|&u| !members.contains(&board.home(u))));
        let by_file = symbols
            .file_uses
            .iter()
            .enumerate()
            .any(|(f, uses)| !members.contains(&f) && uses.iter().any(|u| u.target.is_some_and(|t| decls.binary_search(&t).is_ok())));
        by_decl || by_file
    };
    let siblings: BTreeSet<ModuleId> = members.union(&parts).copied().collect();
    loop {
        let joined: Vec<ModuleId> = parts.iter().copied().filter(|p| !members.contains(p) && !reached(*p, &members)).collect();
        if joined.is_empty() {
            break;
        }
        members.extend(joined);
    }
    let lines = |m: &ModuleId| board.members(*m).iter().map(|d| board.lines(*d)).sum::<u32>();
    let (kept, total) = (members.iter().map(lines).sum(), siblings.iter().map(lines).sum());
    (!parts.is_empty() && legality::relocates(kept, total)).then_some(Blunder::Satellite)
}

/// B8: a rewrite that changes what a function it edits throws, awaits, returns or writes, read
/// from the lowered bodies before and after it and the summaries of the functions they call.
/// Bug-fixing moves (`RepairAsync`, `RepairSafety`, `RepairResource`, `ProtectMutation`)
/// intentionally repair buggy awaits/throws/cleanups/mutations and are verified by `Judge::judge`.
fn behavior_kept(candidate: &Move, cx: &PlanCx) -> Option<Blunder> {
    if matches!(
        candidate.kind,
        MoveKind::RepairAsync | MoveKind::RepairSafety | MoveKind::RepairResource | MoveKind::ProtectMutation | MoveKind::TightenTypes
    ) {
        return None;
    }
    let program = cx.program;
    let mut by_file: Vec<(crate::model::FileId, Vec<(Span, &str)>)> = Vec::new();
    for edit in &candidate.edits {
        if let Edit::Rewrite { file, span, text } = edit {
            if let Some((_, list)) = by_file.iter_mut().find(|(f, _)| f == file) {
                list.push((*span, text.as_str()));
            } else {
                by_file.push((*file, vec![(*span, text.as_str())]));
            }
        }
    }
    for (file, mut rewrites) in by_file {
        let facts = &program.files[file];
        if !rewrites.iter().any(|(span, _)| legality::around(facts, *span).is_some()) {
            continue;
        }
        let Some(source) = program.snapshot.text(&facts.path) else { continue };
        rewrites.sort_by_key(|(span, _)| (span.start, span.end));
        let mut edited = String::with_capacity(source.len());
        let mut mapped = Vec::with_capacity(rewrites.len());
        let mut cursor = 0usize;
        let mut valid = true;
        for &(span, text) in &rewrites {
            let (start, end) = (span.start as usize, span.end as usize);
            if start < cursor || end < start || end > source.len() || !source.is_char_boundary(start) || !source.is_char_boundary(end) {
                valid = false;
                break;
            }
            edited.push_str(&source[cursor..start]);
            let new_start = edited.len() as u32;
            edited.push_str(text);
            let new_end = edited.len() as u32;
            mapped.push((span, Span { start: new_start, end: new_end, ..span }));
            cursor = end;
        }
        if valid {
            edited.push_str(&source[cursor..]);
            if let Some(blunder) = check_rewritten_file(program, cx, file, &edited, &mapped) {
                return Some(blunder);
            }
            continue;
        }
        for (span, text) in rewrites {
            let Some(prefix) = source.get(..span.start as usize) else { continue };
            let Some(suffix) = source.get(span.end as usize..) else { continue };
            let single = format!("{prefix}{text}{suffix}");
            let written = Span { end: span.start + text.len() as u32, ..span };
            if let Some(blunder) = check_rewritten_file(program, cx, file, &single, &[(span, written)]) {
                return Some(blunder);
            }
        }
    }
    None
}

fn check_rewritten_file(
    program: &Program,
    cx: &PlanCx,
    file: crate::model::FileId,
    edited: &str,
    mapped: &[(Span, Span)],
) -> Option<Blunder> {
    let facts = &program.files[file];
    let first = program.functions_of(file).start;
    let analysis = recheck::analyze_as(program, cx.policy, file, edited);
    let new = &analysis.facts;
    // A call keeps the callee of the call it was before the rewrite: the same name, calling the same way.
    let callee = |f: usize, site: u32| {
        let call = &new.functions[f].calls[site as usize];
        let old = (first..program.functions_of(file).end).find_map(|id| {
            let calls = &facts.functions[id - first].calls;
            let at = calls.iter().position(|c| c.name == call.name && same_callee(facts, &c.callee, new, &call.callee))?;
            Some(program.calls.targets[id].get(at).copied().flatten())
        });
        old.flatten()
    };
    let mut checked = BTreeSet::new();
    for &(old_span, written) in mapped {
        let Some(mut index) = legality::around(facts, old_span) else { continue };
        let Some(index_after) = legality::around(new, written) else { continue };
        // Replacing an entire nested callback expression with an extracted helper name resolves
        // `around(facts, old_span)` to the inner callback while `around(new, written)` resolves to its parent.
        if facts.functions[index].span == old_span && new.functions[index_after].span != written {
            let Some(parent) = facts.functions[index].parent else { continue };
            index = parent;
        }
        if !checked.insert((index, index_after)) {
            continue;
        }
        let Some(before) =
            legality::behavior(program, facts, index, |f, site| program.calls.targets[first + f].get(site as usize).copied().flatten())
        else {
            continue;
        };
        let Some(after) = legality::behavior(program, new, index_after, callee) else { continue };
        if let Some(what) = before.changed(&after) {
            let name = facts.functions[index].name.clone().unwrap_or_else(|| "the function".to_string());
            return Some(Blunder::BehaviorChanged { name, what });
        }
    }
    None
}

/// Two calls' static callees, of a file before and after a rewrite, are one: the same kind, and a
/// local function of the same name.
fn same_callee(before: &FileFacts, a: &Callee, after: &FileFacts, b: &Callee) -> bool {
    match (a, b) {
        (Callee::Local(x), Callee::Local(y)) => before.functions[*x].name == after.functions[*y].name,
        (a, b) => a == b,
    }
}

fn name(names: &[String]) -> String {
    names.first().cloned().unwrap_or_else(|| "default".to_string())
}
