//! The blunder filter: a candidate is dropped when the position after it is worse on any check.

use super::search::{Outcome, Position};
use super::{Edit, ModuleId, Move, MoveKind, PlanCx};
use crate::model::{DeclId, Init, Program, RepoPath};
use crate::workspace::{join, parent, parse_jsonc};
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
    /// No new part of a split is imported from outside its siblings.
    Satellite,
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
            Blunder::Satellite => "nothing outside the split imports its new modules".to_string(),
        }
    }
}

/// Why the move from `before` to `after` is a blunder, if it is one; `outcome` is the move's on `before`.
pub fn check(before: &Position, after: &Position, candidate: &Move, outcome: &Outcome, cx: &PlanCx) -> Option<Blunder> {
    let program = cx.program;
    let moved = moved(candidate);
    cycle_grows(before, after)
        .or_else(|| outcome.worse.map(|rule| Blunder::RuleWorsens { rule }))
        .or_else(|| only_moves(&moved, outcome))
        .or_else(|| widens(after, candidate, program))
        .or_else(|| load_order(after, &moved, program))
        .or_else(|| environment(candidate, program))
        .or_else(|| satellite(after, candidate, program))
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

/// B5: a moved `const` or `let` whose initializer runs code, read at load by a module other than
/// its new home. An inert initializer, or a call the effect pass proves pure (`Init::Creates`), is safe.
fn load_order(after: &Position, moved: &[DeclId], program: &Program) -> Option<Blunder> {
    let symbols = &program.symbols;
    let board = &after.board;
    moved.iter().find_map(|&d| {
        let (file, index) = symbols.decls[d];
        let decl = &program.files[file].decls[index];
        let read_at_load = |u: DeclId| symbols.uses[u].iter().any(|r| r.target == Some(d) && r.value && r.at_load);
        let elsewhere = symbols.users[d].iter().any(|&u| board.home(u) != board.home(d) && read_at_load(u));
        (decl.init == Init::Effect && elsewhere).then(|| Blunder::LoadOrder { name: name(&decl.names) })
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
    let mut next = join(dir, "tsconfig.json");
    for _ in 0..8 {
        let path = next.take()?;
        let config = parse_jsonc(program.snapshot.text(&RepoPath::new(path.as_str()))?).ok()?;
        let options = &config["compilerOptions"];
        let libs: Vec<u16> = options["lib"].as_array().into_iter().flatten().filter_map(|l| l.as_str().and_then(year)).collect();
        if let Some(newest) = libs.into_iter().max() {
            return Some(newest);
        }
        if let Some(target) = options["target"].as_str().and_then(year) {
            return Some(target);
        }
        let extends = config["extends"].as_str().filter(|e| e.starts_with('.'))?;
        let file = if extends.ends_with(".json") { extends.to_string() } else { format!("{extends}.json") };
        next = join(parent(&path), &file);
    }
    None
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

/// B7: a split none of whose new modules a module outside the split uses.
fn satellite(after: &Position, candidate: &Move, program: &Program) -> Option<Blunder> {
    if candidate.kind != MoveKind::SplitModule {
        return None;
    }
    let board = &after.board;
    let files = program.files.len();
    let mut siblings: BTreeSet<ModuleId> = BTreeSet::new();
    let mut parts: BTreeSet<ModuleId> = BTreeSet::new();
    for edit in &candidate.edits {
        if let Edit::Move { from, to, .. } = edit {
            siblings.extend([*from, *to]);
            if *to >= files {
                parts.insert(*to);
            }
        }
    }
    let symbols = &program.symbols;
    let members: BTreeSet<DeclId> = parts.iter().flat_map(|&p| board.members(p)).collect();
    let by_decl = members.iter().any(|&d| symbols.users[d].iter().any(|&u| !siblings.contains(&board.home(u))));
    let by_file = symbols
        .file_uses
        .iter()
        .enumerate()
        .any(|(f, uses)| !siblings.contains(&f) && uses.iter().any(|u| u.target.is_some_and(|t| members.contains(&t))));
    (!parts.is_empty() && !by_decl && !by_file).then_some(Blunder::Satellite)
}

fn name(names: &[String]) -> String {
    names.first().cloned().unwrap_or_else(|| "default".to_string())
}
