//! The blunder filter: a candidate is dropped when the position after it is worse on any check.

use super::search::{Outcome, Position};
use super::{Edit, ModuleId, Move, MoveKind, PlanCx, legality, recheck};
use crate::finding::Span;
use crate::model::{
    Callee, CalleeRef, DeclId, DeclKind, FileFacts, FileId, FlowBody, Local, Op, Owner, Program, RefTarget, RepoPath, Slot, Term, Test,
    TopDecl,
};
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

/// B8: behavior-preservation proofs on rewritten files:
/// - broken `this` binding (extracting a `this`-using method to standalone top-level, or swapping `function` <-> arrow);
/// - dropped `await` on `return await` inside `try/catch` or `try/finally`;
/// - module-level TDZ inversions and local shadowing of outer referenced symbols;
/// - dropped exported symbols with un-updated in-repo importers, and live `throw` statements silently replaced with empty returns/no-ops;
/// - plus full `legality::behavior` diff for non-bug-repair moves.
fn behavior_kept(candidate: &Move, cx: &PlanCx) -> Option<Blunder> {
    let program = cx.program;
    let mut by_file: Vec<(FileId, Vec<(Span, &str)>)> = Vec::new();
    let mut touched_files: BTreeSet<FileId> = BTreeSet::new();
    let mut moved_decls: BTreeSet<DeclId> = BTreeSet::new();
    for edit in &candidate.edits {
        match edit {
            Edit::Rewrite { file, span, text } => {
                touched_files.insert(*file);
                if let Some((_, list)) = by_file.iter_mut().find(|(f, _)| f == file) {
                    list.push((*span, text.as_str()));
                } else {
                    by_file.push((*file, vec![(*span, text.as_str())]));
                }
            }
            Edit::CutImport { file, .. } | Edit::Unite { file, .. } => {
                touched_files.insert(*file);
            }
            Edit::Move { decls, from, to } => {
                if *from < program.files.len() {
                    touched_files.insert(*from);
                }
                if *to < program.files.len() {
                    touched_files.insert(*to);
                }
                moved_decls.extend(decls.iter().copied());
            }
            Edit::Retarget { importer, .. } => {
                if *importer < program.files.len() {
                    touched_files.insert(*importer);
                }
            }
            Edit::Invert { user, target } => {
                touched_files.insert(program.symbols.decls[*user].0);
                touched_files.insert(program.symbols.decls[*target].0);
            }
            Edit::Delete { decls } => {
                for &d in decls {
                    touched_files.insert(program.symbols.decls[d].0);
                }
            }
            Edit::Create { .. } => {}
        }
    }
    if by_file.is_empty() {
        return None;
    }
    for (file, mut rewrites) in by_file {
        let facts = &program.files[file];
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
            if edited == source.as_ref() {
                continue;
            }
            if let Some(blunder) =
                check_rewritten_file(program, cx, candidate, &touched_files, &moved_decls, file, source, &edited, &mapped)
            {
                return Some(blunder);
            }
            continue;
        }
        for (span, text) in rewrites {
            let Some(prefix) = source.get(..span.start as usize) else { continue };
            let Some(suffix) = source.get(span.end as usize..) else { continue };
            let single = format!("{prefix}{text}{suffix}");
            if single == source.as_ref() {
                continue;
            }
            let written = Span { end: span.start + text.len() as u32, ..span };
            if let Some(blunder) =
                check_rewritten_file(program, cx, candidate, &touched_files, &moved_decls, file, source, &single, &[(span, written)])
            {
                return Some(blunder);
            }
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn check_rewritten_file(
    program: &Program,
    cx: &PlanCx,
    candidate: &Move,
    touched_files: &BTreeSet<FileId>,
    moved_decls: &BTreeSet<DeclId>,
    file: FileId,
    source: &str,
    edited: &str,
    mapped: &[(Span, Span)],
) -> Option<Blunder> {
    let facts = &program.files[file];
    let analysis = recheck::analyze_as(program, cx.policy, file, edited);
    let new = &analysis.facts;
    if !new.parsed {
        return None;
    }

    let function_pairs = matched_enclosing_functions(facts, new, mapped);

    // 1. Broken `this`-binding check.
    if let Some(blunder) = check_this_binding(facts, new, mapped, &function_pairs) {
        return Some(blunder);
    }
    // 2. Dropped `await` on `return await` inside `try/catch` or `try/finally`.
    if let Some(blunder) = check_return_await_in_try(facts, new, mapped, &function_pairs) {
        return Some(blunder);
    }
    // 3. TDZ and local binding capture / shadowing hazards.
    if let Some(blunder) = check_tdz(facts, source, new, edited) {
        return Some(blunder);
    }
    if let Some(blunder) = check_capture_collision(candidate, facts, new, &function_pairs) {
        return Some(blunder);
    }
    // 4. Altered exported symbol and live `throw` contract guards.
    if let Some(blunder) = check_dropped_exports(program, cx, candidate, touched_files, moved_decls, file, facts, new) {
        return Some(blunder);
    }
    if let Some(blunder) = check_throw_contract(candidate, cx, facts, new, edited, mapped, &function_pairs) {
        return Some(blunder);
    }

    // Bug-fixing moves (`RepairAsync`, `RepairSafety`, `RepairResource`, `ProtectMutation`, `TightenTypes`)
    // intentionally repair buggy awaits/throws/cleanups/mutations and are verified by `Judge::judge`.
    // Multi-file retry-protocol consolidation factors awaits into a newly synthesized `writeCycle`
    // helper that single-function `legality::behavior` cannot trace; `Judge::judge` verifies the patch.
    if matches!(
        candidate.kind,
        MoveKind::RepairAsync | MoveKind::RepairSafety | MoveKind::RepairResource | MoveKind::ProtectMutation | MoveKind::TightenTypes
    ) || matches!(
        candidate.proof,
        super::Proof::Semantic {
            strategy: "consolidate-retry-protocol"
                | "consolidate-constructor-projection"
                | "consolidate-regexp-language"
                | "consolidate-index-policy"
                | "consolidate-import-emission"
                | "consolidate-issue-path"
                | "consolidate-generated-encoder"
                | "drop-unused-result"
                | "flatten-then-pyramid-to-async",
            ..
        }
    ) {
        return None;
    }

    let first = program.functions_of(file).start;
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
    for &(index, index_after) in &function_pairs {
        let Some(before) =
            legality::behavior(program, facts, index, |f, site| program.calls.targets[first + f].get(site as usize).copied().flatten())
        else {
            continue;
        };
        let Some(after) = legality::behavior(program, new, index_after, callee) else { continue };
        if let Some(what) = before.changed(&after) {
            return Some(Blunder::BehaviorChanged { name: fn_name(facts, index), what });
        }
    }
    None
}

fn enclosing_function(facts: &FileFacts, span: Span) -> Option<usize> {
    if span.start == span.end {
        // A zero-width insertion at a function's exact start or exclusive end sits outside that function.
        return facts
            .functions
            .iter()
            .enumerate()
            .filter(|(_, f)| f.span.start < span.start && span.end < f.span.end)
            .min_by_key(|(_, f)| f.span.end - f.span.start)
            .map(|(i, _)| i);
    }
    legality::around(facts, span)
}

fn function_depth(facts: &FileFacts, mut index: usize) -> usize {
    let mut depth = 0;
    while let Some(parent) = facts.functions[index].parent {
        depth += 1;
        index = parent;
    }
    depth
}

fn matched_enclosing_functions(facts: &FileFacts, new: &FileFacts, mapped: &[(Span, Span)]) -> Vec<(usize, usize)> {
    let mut seen = BTreeSet::new();
    let mut pairs = Vec::new();
    for &(old_span, written) in mapped {
        let Some(mut index) = enclosing_function(facts, old_span) else { continue };
        let Some(mut index_after) = enclosing_function(new, written) else { continue };
        // Replacing an entire nested callback expression with an extracted helper name resolves
        // `enclosing_function(facts, old_span)` to the inner callback while `enclosing_function(new, written)` resolves to its parent;
        // symmetrically, inserting a brand-new nested callback expression resolves `index_after` to the inserted callback.
        if facts.functions[index].span == old_span && new.functions[index_after].span != written {
            let Some(parent) = facts.functions[index].parent else { continue };
            index = parent;
        } else if new.functions[index_after].span == written && facts.functions[index].span != old_span {
            let Some(parent) = new.functions[index_after].parent else { continue };
            index_after = parent;
        }
        if seen.insert((index, index_after)) {
            pairs.push((index, index_after));
        }
    }
    pairs
}

fn fn_name(facts: &FileFacts, index: usize) -> String {
    facts.functions[index].name.clone().unwrap_or_else(|| "the function".to_string())
}

fn spans_overlap(a: Span, b: Span) -> bool {
    if a.start == a.end {
        return b.start <= a.start && a.start <= b.end;
    }
    if b.start == b.end {
        return a.start <= b.start && b.start <= a.end;
    }
    a.start < b.end && b.start < a.end
}

fn strictly_encloses(outer: Span, inner: Span) -> bool {
    outer.start < inner.start && inner.end < outer.end
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ThisBinding {
    None,
    /// Non-arrow function or method binding its own `this`.
    Dynamic {
        in_class: bool,
    },
    /// Arrow function capturing an enclosing function's `this` or module-level `this`.
    Lexical {
        captured_from_enclosing: bool,
    },
}

fn this_binding(facts: &FileFacts, idx: usize) -> ThisBinding {
    let func = &facts.functions[idx];
    if let Some(body) = facts.flows.get(idx).and_then(Option::as_ref).filter(|b| !b.opaque) {
        let this_local = body.this();
        let uses_own_this = body.ops.iter().any(|op| op.uses().contains(&this_local))
            || body.blocks.iter().any(|b| match &b.term {
                Term::Return(Some(l)) | Term::Throw(l) => *l == this_local,
                Term::Branch { on, test, .. } => {
                    *on == this_local
                        || matches!(
                            test,
                            Test::Eq { other, .. } | Test::Compare(_, other) | Test::InstanceOf(other) if *other == this_local
                        )
                        || matches!(test, Test::In { key } if *key == this_local)
                }
                _ => false,
            });
        if uses_own_this {
            return ThisBinding::Dynamic { in_class: func.class.is_some() };
        }
        for op in &body.ops {
            if let Op::LoadOuter { slot, .. } | Op::StoreOuter { slot, .. } = op {
                match slot {
                    Slot::Captured { function, local } => {
                        if facts.flows.get(*function).and_then(Option::as_ref).is_some_and(|parent| *local == parent.this()) {
                            return ThisBinding::Lexical { captured_from_enclosing: true };
                        }
                    }
                    Slot::Global(atom) if facts.atoms.get(*atom as usize).is_some_and(|s| s == "this") => {
                        return ThisBinding::Lexical { captured_from_enclosing: false };
                    }
                    _ => {}
                }
            }
        }
        return ThisBinding::None;
    }
    let uses_this = func.calls.iter().any(|c| matches!(c.callee, Callee::This(_)) || c.receiver == Owner::This)
        || func.writes.iter().any(|w| w.target == Owner::This);
    if uses_this { ThisBinding::Dynamic { in_class: func.class.is_some() } } else { ThisBinding::None }
}

/// Proof 1: reject patches that alter `this` binding (extracting a `this`-using method/function to
/// standalone top-level, or converting between `function` and arrow while referencing `this`).
fn check_this_binding(facts: &FileFacts, new: &FileFacts, mapped: &[(Span, Span)], function_pairs: &[(usize, usize)]) -> Option<Blunder> {
    for &(old_idx, new_idx) in function_pairs {
        let (b_old, b_new) = (this_binding(facts, old_idx), this_binding(new, new_idx));
        if b_old != ThisBinding::None && b_new != ThisBinding::None && b_old != b_new {
            return Some(Blunder::BehaviorChanged { name: fn_name(new, new_idx), what: "binds as `this`" });
        }
    }
    for &(old_span, written) in mapped {
        let old_inside: Vec<usize> = facts
            .functions
            .iter()
            .enumerate()
            .filter(|(_, f)| spans_overlap(f.span, old_span) && !strictly_encloses(f.span, old_span))
            .map(|(i, _)| i)
            .collect();
        let new_inside: Vec<usize> = new
            .functions
            .iter()
            .enumerate()
            .filter(|(_, f)| spans_overlap(f.span, written) && !strictly_encloses(f.span, written))
            .map(|(i, _)| i)
            .collect();
        for (pos, &new_idx) in new_inside.iter().enumerate() {
            let b_new = this_binding(new, new_idx);
            if b_new == ThisBinding::None {
                continue;
            }
            let new_fn = &new.functions[new_idx];
            let matched_old = new_fn
                .name
                .as_deref()
                .and_then(|n| old_inside.iter().copied().find(|&o| facts.functions[o].name.as_deref() == Some(n)))
                .or_else(|| (old_inside.len() == new_inside.len()).then(|| old_inside[pos]))
                .or_else(|| (old_inside.len() == 1 && new_inside.len() == 1).then(|| old_inside[0]));
            if let Some(old_idx) = matched_old {
                let b_old = this_binding(facts, old_idx);
                if b_old != ThisBinding::None && b_old != b_new {
                    return Some(Blunder::BehaviorChanged { name: fn_name(new, new_idx), what: "binds as `this`" });
                }
                if b_old == ThisBinding::None && new_fn.class.is_none() && new_fn.parent.is_none() {
                    return Some(Blunder::BehaviorChanged { name: fn_name(new, new_idx), what: "binds as `this`" });
                }
            } else {
                // Newly introduced function referencing `this`: standalone top-level or nested dynamic `function` breaks binding.
                let standalone_top = new_fn.class.is_none() && new_fn.parent.is_none();
                let nested_dynamic = matches!(b_new, ThisBinding::Dynamic { in_class: false });
                if standalone_top || nested_dynamic {
                    return Some(Blunder::BehaviorChanged { name: fn_name(new, new_idx), what: "binds as `this`" });
                }
            }
        }
    }
    None
}

/// Counts `(protected_return_awaits, unawaited_try_returns)` in one lowered function body.
fn return_await_stats(body: &FlowBody) -> (usize, usize) {
    let mut def_of: BTreeMap<Local, (usize, usize)> = BTreeMap::new();
    for (bi, block) in body.blocks.iter().enumerate() {
        for oi in block.ops.clone() {
            if let Some(def) = body.ops[oi as usize].defines() {
                def_of.insert(def, (bi, oi as usize));
            }
        }
    }
    let has_try = body.blocks.iter().any(|b| b.unwind.is_some());
    let mut protected_awaits = 0usize;
    let mut unawaited_try_returns = 0usize;
    for block in &body.blocks {
        let Term::Return(Some(mut ret)) = block.term else { continue };
        let mut producer = None;
        for _ in 0..body.ops.len() {
            let Some(&(bi, oi)) = def_of.get(&ret) else { break };
            match &body.ops[oi] {
                Op::Copy { from, .. } | Op::Assert { from, .. } => ret = *from,
                op => {
                    producer = Some((bi, op));
                    break;
                }
            }
        }
        match producer {
            Some((bi, Op::Await { .. })) if body.blocks[bi].unwind.is_some() => {
                protected_awaits += 1;
            }
            Some((bi, Op::Const { .. })) if body.blocks[bi].unwind.is_some() => {}
            Some((bi, _)) if body.blocks[bi].unwind.is_some() => {
                unawaited_try_returns += 1;
            }
            None if block.unwind.is_some() || has_try => {
                unawaited_try_returns += 1;
            }
            _ => {}
        }
    }
    (protected_awaits, unawaited_try_returns)
}

/// Proof 2: reject patches that drop `await` from a `return await` inside a `try/catch` or `try/finally`.
fn check_return_await_in_try(
    facts: &FileFacts,
    new: &FileFacts,
    mapped: &[(Span, Span)],
    function_pairs: &[(usize, usize)],
) -> Option<Blunder> {
    let mut pairs: BTreeSet<(usize, usize)> = function_pairs.iter().copied().collect();
    for &(old_span, written) in mapped {
        let old_inside: Vec<usize> = facts
            .functions
            .iter()
            .enumerate()
            .filter(|(_, f)| spans_overlap(f.span, old_span) && !strictly_encloses(f.span, old_span))
            .map(|(i, _)| i)
            .collect();
        let new_inside: Vec<usize> = new
            .functions
            .iter()
            .enumerate()
            .filter(|(_, f)| spans_overlap(f.span, written) && !strictly_encloses(f.span, written))
            .map(|(i, _)| i)
            .collect();
        if old_inside.len() == new_inside.len() {
            for (&o, &n) in old_inside.iter().zip(&new_inside) {
                pairs.insert((o, n));
            }
        }
    }
    for (old_idx, new_idx) in pairs {
        let Some(before_body) = facts.flows.get(old_idx).and_then(Option::as_ref).filter(|b| !b.opaque) else { continue };
        let Some(after_body) = new.flows.get(new_idx).and_then(Option::as_ref).filter(|b| !b.opaque) else { continue };
        let (b_awaits, b_unawaited) = return_await_stats(before_body);
        let (a_awaits, a_unawaited) = return_await_stats(after_body);
        if a_awaits < b_awaits && a_unawaited > b_unawaited {
            return Some(Blunder::BehaviorChanged { name: fn_name(facts, old_idx), what: "catches from `return await`" });
        }
    }
    None
}

fn is_tdz_decl(decl: &TopDecl, source: &str) -> bool {
    match decl.kind {
        DeclKind::Const | DeclKind::Class | DeclKind::Enum => true,
        DeclKind::Let => {
            // `DeclKind::Let` covers both `let` and `var`; only `let` has a TDZ.
            let slice = source.get(decl.span.start as usize..decl.span.end as usize).unwrap_or_default().trim_start();
            let rest = slice.strip_prefix("export").map_or(slice, |s| s.trim_start());
            !rest.starts_with("var") || rest.as_bytes().get(3).is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_' || *b == b'$')
        }
        _ => false,
    }
}

fn tdz_targets(facts: &FileFacts, source: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for (user_idx, user) in facts.decls.iter().enumerate() {
        for r in &user.refs {
            if !r.value || !r.at_load {
                continue;
            }
            let RefTarget::Local(target_idx) = r.target else { continue };
            if target_idx <= user_idx {
                continue;
            }
            let target = &facts.decls[target_idx];
            if is_tdz_decl(target, source) {
                out.insert(name(&target.names));
            }
        }
    }
    out
}

/// Proof 3A: reject patches that move a `const`/`let`/`class`/`enum` below a top-level reference in the same module.
fn check_tdz(facts: &FileFacts, source: &str, new: &FileFacts, edited: &str) -> Option<Blunder> {
    let before = tdz_targets(facts, source);
    let after = tdz_targets(new, edited);
    after
        .difference(&before)
        .next()
        .map(|target| Blunder::BehaviorChanged { name: target.clone(), what: "reads before initialization (TDZ)" })
}

fn family_of(facts: &FileFacts, root: usize) -> Vec<usize> {
    let inside = |mut f: usize| loop {
        if f == root {
            return true;
        }
        match facts.functions[f].parent {
            Some(parent) => f = parent,
            None => return false,
        }
    };
    (0..facts.functions.len()).filter(|f| inside(*f)).collect()
}

fn outer_referenced_names(facts: &FileFacts, root: usize) -> BTreeSet<String> {
    let family = family_of(facts, root);
    let mut names = BTreeSet::new();
    for &f in &family {
        let Some(body) = facts.flows.get(f).and_then(Option::as_ref).filter(|b| !b.opaque) else { continue };
        for op in &body.ops {
            match op {
                Op::LoadOuter { slot, .. } | Op::StoreOuter { slot, .. } => match slot {
                    Slot::Module(a) | Slot::Global(a) | Slot::Import { name: a, .. } => {
                        if let Some(s) = facts.atoms.get(*a as usize) {
                            names.insert(s.clone());
                        }
                    }
                    Slot::Captured { function, local } if !family.contains(function) => {
                        if let Some(atom) = facts
                            .flows
                            .get(*function)
                            .and_then(Option::as_ref)
                            .and_then(|b| b.locals.get(*local as usize))
                            .and_then(|l| l.name)
                            && let Some(s) = facts.atoms.get(atom as usize)
                        {
                            names.insert(s.clone());
                        }
                    }
                    _ => {}
                },
                Op::Call { callee: CalleeRef::Global(a), .. } => {
                    if let Some(s) = facts.atoms.get(*a as usize) {
                        names.insert(s.clone());
                    }
                }
                Op::Call { callee: CalleeRef::Site(site), .. } => {
                    if let Some(call) = facts.functions[f].calls.get(*site as usize)
                        && matches!(call.callee, Callee::Local(_) | Callee::Import { .. })
                    {
                        names.insert(call.root.clone().unwrap_or_else(|| call.name.clone()));
                    }
                }
                _ => {}
            }
        }
    }
    names
}

fn local_names(facts: &FileFacts, index: usize, skip_params: bool) -> BTreeSet<String> {
    let Some(body) = facts.flows.get(index).and_then(Option::as_ref).filter(|b| !b.opaque) else {
        return BTreeSet::new();
    };
    let start = if skip_params { usize::from(body.params) } else { 0 };
    body.locals
        .iter()
        .enumerate()
        .skip(start)
        .filter_map(|(_, info)| info.name.and_then(|a| facts.atoms.get(a as usize)).cloned())
        .collect()
}

/// Proof 3B: reject patches that introduce a local binding colliding with an outer referenced symbol in the edited scope.
fn check_capture_collision(candidate: &Move, facts: &FileFacts, new: &FileFacts, function_pairs: &[(usize, usize)]) -> Option<Blunder> {
    let skip_params = matches!(candidate.kind, MoveKind::RefactorSignature | MoveKind::CleanArchitecture);
    for &(old_idx, new_idx) in function_pairs {
        if function_depth(facts, old_idx) != function_depth(new, new_idx) {
            continue;
        }
        let before_outer = outer_referenced_names(facts, old_idx);
        if before_outer.is_empty() {
            continue;
        }
        let before_locals = local_names(facts, old_idx, false);
        let after_locals = local_names(new, new_idx, skip_params);
        if let Some(colliding) = after_locals.difference(&before_locals).find(|n| before_outer.contains(*n)) {
            return Some(Blunder::BehaviorChanged { name: colliding.clone(), what: "captures from an outer binding" });
        }
    }
    None
}

fn aims_any_rule(candidate: &Move, cx: &PlanCx, rules: &[&str]) -> bool {
    candidate.aims.iter().filter_map(|&idx| cx.reported.get(idx)).any(|r| rules.contains(&r.finding.rule.name()))
}

/// Proof 4A: reject non-dead-code moves that drop an exported symbol without updating all in-repo importers.
#[allow(clippy::too_many_arguments)]
fn check_dropped_exports(
    program: &Program,
    cx: &PlanCx,
    candidate: &Move,
    touched_files: &BTreeSet<FileId>,
    moved_decls: &BTreeSet<DeclId>,
    file: FileId,
    facts: &FileFacts,
    new: &FileFacts,
) -> Option<Blunder> {
    if candidate.kind == MoveKind::Delete || aims_any_rule(candidate, cx, &["unused-export", "unused-file"]) {
        return None;
    }
    let after_exports: BTreeSet<&str> = new.exports.iter().map(|e| e.name.as_str()).collect();
    let moved_exports: BTreeSet<usize> = program
        .decls_of(file)
        .filter(|d| moved_decls.contains(d))
        .flat_map(|d| facts.decls[program.symbols.decls[d].1].exports.iter().copied())
        .collect();
    for (exp_idx, export) in facts.exports.iter().enumerate() {
        if moved_exports.contains(&exp_idx) || after_exports.contains(export.name.as_str()) {
            continue;
        }
        let Some(referrers) = program.referrers.get(&(file, exp_idx)) else { continue };
        if referrers.iter().any(|r| !r.interface && r.file != file && !touched_files.contains(&r.file)) {
            return Some(Blunder::BehaviorChanged { name: export.name.clone(), what: "exports to in-repo importers" });
        }
    }
    None
}

fn reachable_throw_spans(facts: &FileFacts, index: usize) -> Vec<Span> {
    if let Some(body) = facts.flows.get(index).and_then(Option::as_ref).filter(|b| !b.opaque) {
        return body
            .order
            .iter()
            .filter_map(|&(bid, _)| {
                let block = &body.blocks[bid as usize];
                matches!(block.term, Term::Throw(_)).then_some(block.span)
            })
            .collect();
    }
    vec![facts.functions[index].span; facts.functions[index].throws as usize]
}

fn is_noop_replacement(text: &str) -> bool {
    let trimmed = text.trim();
    if trimmed.is_empty() || matches!(trimmed, ";" | "{}" | "void 0" | "void 0;" | "undefined" | "undefined;") {
        return true;
    }
    if let Some(inner) = trimmed.strip_prefix('{').and_then(|s| s.strip_suffix('}'))
        && matches!(inner.trim(), "" | ";")
    {
        return true;
    }
    trimmed.starts_with("if") && (trimmed.ends_with("{}") || trimmed.ends_with("{ }") || trimmed.ends_with(") ;"))
}

/// Proof 4B: reject patches that silently replace a live `throw` statement with an empty return or no-op.
fn check_throw_contract(
    candidate: &Move,
    cx: &PlanCx,
    facts: &FileFacts,
    new: &FileFacts,
    edited: &str,
    mapped: &[(Span, Span)],
    function_pairs: &[(usize, usize)],
) -> Option<Blunder> {
    let allows_removal = candidate.kind == MoveKind::Delete
        || aims_any_rule(
            candidate,
            cx,
            &[
                "unreachable-code",
                "rethrow-only-catch",
                "finally-overrides-error",
                "unused-binding",
                "unused-export",
                "unused-file",
                "dead-default",
            ],
        );
    for &(old_idx, new_idx) in function_pairs {
        let before_throws = reachable_throw_spans(facts, old_idx);
        let after_throws = reachable_throw_spans(new, new_idx);
        if after_throws.len() >= before_throws.len() {
            continue;
        }
        if new.functions[new_idx].empty_returns > facts.functions[old_idx].empty_returns {
            return Some(Blunder::BehaviorChanged { name: fn_name(facts, old_idx), what: "throws (replaced with empty return)" });
        }
        if !allows_removal {
            let replaced_with_noop = mapped.iter().any(|&(old_span, written)| {
                before_throws.iter().any(|&t| spans_overlap(old_span, t))
                    && edited.get(written.start as usize..written.end as usize).is_some_and(is_noop_replacement)
            });
            if replaced_with_noop {
                return Some(Blunder::BehaviorChanged { name: fn_name(facts, old_idx), what: "throws" });
            }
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

#[cfg(test)]
mod tests {
    use super::{Blunder, check};
    use crate::config::{Filters, Policy};
    use crate::diff::{self, Reported};
    use crate::finding::Span;
    use crate::model::Program;
    use crate::plan::search::{Outcome, Position};
    use crate::plan::{Board, Budget, Edit, Move, MoveKind, PlanCx, Proof};
    use crate::snapshot::Snapshot;
    use crate::targets::Targets;

    struct Fixture {
        program: Program,
        policy: Policy,
        reported: Vec<Reported>,
        targets: Targets,
    }

    impl Fixture {
        fn new(files: &[(&str, &str)]) -> Self {
            let snapshot = Snapshot::from_texts(files);
            let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
            let analysis = crate::program::analyze(&snapshot, &policy).unwrap();
            let reported = diff::full_scan(&analysis.program, analysis.findings, &policy);
            let targets = Targets { list: Vec::new(), of: vec![None; reported.len()], health: None };
            Self { program: analysis.program, policy, reported, targets }
        }

        fn cx(&self) -> PlanCx<'_> {
            PlanCx {
                program: &self.program,
                policy: &self.policy,
                reported: &self.reported,
                targets: &self.targets,
                budget: Budget::unlimited(),
            }
        }

        fn file(&self, path: &str) -> usize {
            self.program.files.iter().position(|f| f.path.as_str() == path).unwrap()
        }

        fn rewrite_edit(&self, path: &str, needle: &str, replacement: &str) -> Edit {
            let file = self.file(path);
            let src = self.program.snapshot.text(&self.program.files[file].path).unwrap();
            let start = src.find(needle).unwrap_or_else(|| panic!("needle `{needle}` not found in {path}"));
            let span = Span { start: start as u32, end: (start + needle.len()) as u32, line: 1, column: 1 };
            Edit::Rewrite { file, span, text: replacement.to_string() }
        }

        fn run_check(&self, candidate: &Move) -> Option<Blunder> {
            let before = Position::new(Board::new(&self.program));
            let after = before.after(candidate);
            let outcome = Outcome { clears: vec![0], ..Outcome::default() };
            check(&before, &after, candidate, &outcome, &self.cx())
        }
    }

    fn mv(kind: MoveKind, edits: Vec<Edit>, aims: Vec<usize>) -> Move {
        Move { kind, edits, aims, proof: Proof::OrderKept, steps: Vec::new(), text: None }
    }

    #[test]
    fn rejects_broken_this_binding_and_allows_safe_conversions() {
        // 1a. Extracting a method referencing `this` to a standalone top-level function.
        let src = "export class Counter {\n  count = 0\n  inc() {\n    this.count += 1\n  }\n}\n";
        let fx = Fixture::new(&[("src/counter.ts", src)]);
        let extracted = mv(
            MoveKind::Extract,
            vec![fx.rewrite_edit(
                "src/counter.ts",
                src,
                "export class Counter {\n  count = 0\n  inc() {\n    incHelper()\n  }\n}\nfunction incHelper() {\n  this.count += 1\n}\n",
            )],
            Vec::new(),
        );
        assert_eq!(fx.run_check(&extracted), Some(Blunder::BehaviorChanged { name: "incHelper".to_string(), what: "binds as `this`" }));

        // 1b. Converting a `function` referencing `this` to an arrow function.
        let obj_src = "export const box = {\n  value: 1,\n  get: function () {\n    return this.value\n  },\n}\n";
        let fx = Fixture::new(&[("src/box.ts", obj_src)]);
        let to_arrow = mv(
            MoveKind::ReplaceChunk,
            vec![fx.rewrite_edit("src/box.ts", "function () {\n    return this.value\n  }", "() => {\n    return this.value\n  }")],
            Vec::new(),
        );
        assert!(matches!(fx.run_check(&to_arrow), Some(Blunder::BehaviorChanged { what: "binds as `this`", .. })));

        // 1c. Converting an arrow callback capturing `this` inside a class method to `function ()`.
        let cb_src = "export class Timer {\n  ms = 10\n  start() {\n    return [1].map(() => this.ms)\n  }\n}\n";
        let fx = Fixture::new(&[("src/timer.ts", cb_src)]);
        let to_fn = mv(
            MoveKind::ReplaceChunk,
            vec![fx.rewrite_edit("src/timer.ts", "() => this.ms", "function () { return this.ms }")],
            Vec::new(),
        );
        assert!(matches!(fx.run_check(&to_fn), Some(Blunder::BehaviorChanged { what: "binds as `this`", .. })));

        // 1d. Converting a `function` NOT using `this` to an arrow function is allowed.
        let safe_src = "export function double(xs: number[]) {\n  return xs.map(function (x) { return x * 2 })\n}\n";
        let fx = Fixture::new(&[("src/double.ts", safe_src)]);
        let safe_arrow =
            mv(MoveKind::ReplaceChunk, vec![fx.rewrite_edit("src/double.ts", "function (x) { return x * 2 }", "(x) => x * 2")], Vec::new());
        assert_eq!(fx.run_check(&safe_arrow), None);

        // 1e. Editing inside a class method while preserving `this` in the method is allowed.
        let method_src = "export class Store {\n  items: string[][] = []\n  all() {\n    return this.items.map((g) => g).flat()\n  }\n}\n";
        let fx = Fixture::new(&[("src/store.ts", method_src)]);
        let safe_method = mv(
            MoveKind::ReplaceChunk,
            vec![fx.rewrite_edit("src/store.ts", "this.items.map((g) => g).flat()", "this.items.flatMap((g) => g)")],
            Vec::new(),
        );
        assert_eq!(fx.run_check(&safe_method), None);
    }

    #[test]
    fn rejects_dropped_return_await_inside_try_and_allows_outside_try() {
        // 2a. Dropping `await` on `return await` inside `try/catch` (even with another `await` and under RepairAsync).
        let try_catch = "export async function load(prep: () => Promise<void>, run: () => Promise<string>) {\n  await prep()\n  try {\n    return await run()\n  } catch {\n    return 'fallback'\n  }\n}\n";
        let fx = Fixture::new(&[("src/load.ts", try_catch)]);
        let dropped_catch =
            mv(MoveKind::RepairAsync, vec![fx.rewrite_edit("src/load.ts", "return await run()", "return run()")], Vec::new());
        assert_eq!(
            fx.run_check(&dropped_catch),
            Some(Blunder::BehaviorChanged { name: "load".to_string(), what: "catches from `return await`" })
        );

        // 2b. Dropping `await` on `return await` inside `try/finally`.
        let try_finally = "export async function load(run: () => Promise<string>, done: () => void) {\n  try {\n    return await run()\n  } finally {\n    done()\n  }\n}\n";
        let fx = Fixture::new(&[("src/fin.ts", try_finally)]);
        let dropped_fin = mv(MoveKind::RepairAsync, vec![fx.rewrite_edit("src/fin.ts", "return await run()", "return run()")], Vec::new());
        assert_eq!(
            fx.run_check(&dropped_fin),
            Some(Blunder::BehaviorChanged { name: "load".to_string(), what: "catches from `return await`" })
        );

        // 2c. Dropping `await` on `return await` OUTSIDE any `try` is allowed for RepairAsync.
        let outside = "export async function load(run: () => Promise<string>) {\n  return await run()\n}\n";
        let fx = Fixture::new(&[("src/plain.ts", outside)]);
        let allowed = mv(MoveKind::RepairAsync, vec![fx.rewrite_edit("src/plain.ts", "return await run()", "return run()")], Vec::new());
        assert_eq!(fx.run_check(&allowed), None);

        // 2d. Simplifying `const v = await run(); return v` into `return await run()` inside `try/catch` is allowed.
        let tmp = "export async function load(run: () => Promise<string>) {\n  try {\n    const v = await run()\n    return v\n  } catch {\n    return 'fallback'\n  }\n}\n";
        let fx = Fixture::new(&[("src/tmp.ts", tmp)]);
        let keep_await = mv(
            MoveKind::PruneLocal,
            vec![fx.rewrite_edit("src/tmp.ts", "const v = await run()\n    return v", "return await run()")],
            Vec::new(),
        );
        assert_eq!(fx.run_check(&keep_await), None);
    }

    #[test]
    fn rejects_tdz_reordering_and_outer_binding_shadowing() {
        // 3a. Moving a `const` below a top-level initializer reading it -> TDZ.
        let mod_src = "const BASE = 10\nexport const TOTAL = BASE + 1\n";
        let fx = Fixture::new(&[("src/mod.ts", mod_src)]);
        let tdz_const = mv(
            MoveKind::ReplaceChunk,
            vec![fx.rewrite_edit("src/mod.ts", mod_src, "export const TOTAL = BASE + 1\nconst BASE = 10\n")],
            Vec::new(),
        );
        assert_eq!(
            fx.run_check(&tdz_const),
            Some(Blunder::BehaviorChanged { name: "BASE".to_string(), what: "reads before initialization (TDZ)" })
        );

        // 3a (class). Moving a `class` below top-level `new Widget()` -> TDZ.
        let cls_src = "class Widget {}\nexport const widget = new Widget()\n";
        let fx = Fixture::new(&[("src/cls.ts", cls_src)]);
        let tdz_cls = mv(
            MoveKind::ReplaceChunk,
            vec![fx.rewrite_edit("src/cls.ts", cls_src, "export const widget = new Widget()\nclass Widget {}\n")],
            Vec::new(),
        );
        assert_eq!(
            fx.run_check(&tdz_cls),
            Some(Blunder::BehaviorChanged { name: "Widget".to_string(), what: "reads before initialization (TDZ)" })
        );

        // 3b. Moving a `const` below a function reading it inside its body (not at load) is allowed.
        let deferred_src = "const BASE = 10\nexport function getTotal() {\n  return BASE + 1\n}\n";
        let fx = Fixture::new(&[("src/def.ts", deferred_src)]);
        let safe_reorder = mv(
            MoveKind::ReplaceChunk,
            vec![fx.rewrite_edit("src/def.ts", deferred_src, "export function getTotal() {\n  return BASE + 1\n}\nconst BASE = 10\n")],
            Vec::new(),
        );
        assert_eq!(fx.run_check(&safe_reorder), None);

        // 3c. Introducing a local binding that shadows an outer referenced symbol.
        let cap_src = "const count = 10\nexport function compute(x: number) {\n  return x + count\n}\n";
        let fx = Fixture::new(&[("src/cap.ts", cap_src)]);
        let shadowed = mv(
            MoveKind::ReplaceChunk,
            vec![fx.rewrite_edit("src/cap.ts", "return x + count", "const count = x * 2\n  return x + count")],
            Vec::new(),
        );
        assert_eq!(
            fx.run_check(&shadowed),
            Some(Blunder::BehaviorChanged { name: "count".to_string(), what: "captures from an outer binding" })
        );

        // 3d. Introducing a fresh non-colliding local is allowed.
        let fresh_local = mv(
            MoveKind::ReplaceChunk,
            vec![fx.rewrite_edit("src/cap.ts", "return x + count", "const scaled = x * 2\n  return scaled + count")],
            Vec::new(),
        );
        assert_eq!(fx.run_check(&fresh_local), None);
    }

    #[test]
    fn rejects_dropped_exports_with_importers_and_silenced_throws() {
        // 4a. Non-dead-code rewrite dropping an export without updating in-repo importers.
        let lib = "export function calc(x: number) {\n  return x + 1\n}\n";
        let app = "import { calc } from './lib'\nexport const result = calc(1)\n";
        let fx = Fixture::new(&[("src/lib.ts", lib), ("src/app.ts", app)]);
        let drop_only_lib =
            mv(MoveKind::ReplaceChunk, vec![fx.rewrite_edit("src/lib.ts", "export function calc", "function calc")], Vec::new());
        assert_eq!(
            fx.run_check(&drop_only_lib),
            Some(Blunder::BehaviorChanged { name: "calc".to_string(), what: "exports to in-repo importers" })
        );

        // 4b. Updating the importer alongside the export rename is allowed.
        let update_both = mv(
            MoveKind::ReplaceChunk,
            vec![
                fx.rewrite_edit("src/lib.ts", "export function calc", "export function compute"),
                fx.rewrite_edit(
                    "src/app.ts",
                    "import { calc } from './lib'\nexport const result = calc(1)",
                    "import { compute } from './lib'\nexport const result = compute(1)",
                ),
            ],
            Vec::new(),
        );
        assert_eq!(fx.run_check(&update_both), None);

        // 4b (unused export). Dropping an export with no in-repo importers is allowed.
        let unused_lib = "export function unused(x: number) {\n  return x + 1\n}\n";
        let fx_unused = Fixture::new(&[("src/unused.ts", unused_lib)]);
        let drop_unused = mv(
            MoveKind::ReplaceChunk,
            vec![fx_unused.rewrite_edit("src/unused.ts", "export function unused", "function unused")],
            Vec::new(),
        );
        assert_eq!(fx_unused.run_check(&drop_unused), None);

        // 4c. Replacing one of two live `throw` statements with an empty `return` (even under RepairSafety).
        let thr_src = "export function validate(x: number) {\n  if (x < 0) throw new Error('neg')\n  if (x > 100) throw new Error('big')\n  return x\n}\n";
        let fx = Fixture::new(&[("src/val.ts", thr_src)]);
        let empty_ret = mv(MoveKind::RepairSafety, vec![fx.rewrite_edit("src/val.ts", "throw new Error('neg')", "return")], Vec::new());
        assert_eq!(
            fx.run_check(&empty_ret),
            Some(Blunder::BehaviorChanged { name: "validate".to_string(), what: "throws (replaced with empty return)" })
        );

        // 4d. Replacing a live `throw` statement with an empty no-op block.
        let noop_throw = mv(MoveKind::RepairSafety, vec![fx.rewrite_edit("src/val.ts", "throw new Error('neg')", "{}")], Vec::new());
        assert_eq!(fx.run_check(&noop_throw), Some(Blunder::BehaviorChanged { name: "validate".to_string(), what: "throws" }));

        // 4e. Preserving the `throw` with a refined error type is allowed.
        let keep_throw = mv(
            MoveKind::RepairSafety,
            vec![fx.rewrite_edit("src/val.ts", "throw new Error('neg')", "throw new RangeError('neg')")],
            Vec::new(),
        );
        assert_eq!(fx.run_check(&keep_throw), None);
    }
}
