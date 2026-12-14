//! `delete`, `inline` and `extract`: moves that follow from the Demand pass and the clone classes.
//! A move's edits are what it does to the Board's import graph; steps say the rest.

use super::board::ModuleId;
use super::{Board, Edit, Generator, Move, MoveKind, PlanCx, Proof, Step};
use crate::finding::{Finding, Span};
use crate::front::rewrite::{FileRewriteCx, arch};
use crate::model::{ArgShape, DeclId, ExportSource, FileId, Function, FunctionId, ImportKind, Program, Resolution};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

mod clones;
mod rewrites;
mod shapes;

pub struct Demand;

impl Generator for Demand {
    fn seeds(&self, cx: &PlanCx) -> Vec<Move> {
        let program = cx.program;
        let mut moves = Vec::new();
        let mut dead = BTreeMap::new();
        let mut edges_cache: Option<Vec<Vec<ModuleId>>> = None;
        for (aim, reported) in cx.reported.iter().enumerate() {
            let finding = &reported.finding;
            let Some(file) = program.file(&finding.path) else { continue };
            let at = At { program, aim, file, finding };
            moves.extend(match finding.rule.name() {
                "unused-file" => {
                    dead.insert(file, aim);
                    None
                }
                "unused-export" => at.unused_export(),
                "speculative-option" | "dead-default" | "constant-parameter" => at.unpassed_parameter(),
                "unpassed-prop" => at.unpassed_prop(),
                "phantom-option-member" | "write-only-field" => Some(at.unused_member()),
                "unnecessary-export-hop" => at.export_hop(),
                "duplicate-union" | "duplicate-type-shape" => at.duplicate_type(),
                "duplicate-code" => {
                    let edges = edges_cache.get_or_insert_with(|| Board::new(program).runtime_edges());
                    at.duplicate_code_anti_unify(edges)
                }
                _ => None,
            });
        }
        moves.extend(dead_files(program, &dead));
        moves
    }

    /// A forwarder's head moves to where its end lives now, and a shared copy goes where no runtime
    /// cycle closes now: both read the position.
    fn on(&self, board: &Board, cx: &PlanCx) -> Vec<Move> {
        self.generate(board, cx, None)
    }

    fn on_line(&self, board: &Board, cx: &PlanCx, line: &super::search::Continuation) -> Vec<Move> {
        self.generate(board, cx, Some(line))
    }
}

impl Demand {
    fn generate(&self, board: &Board, cx: &PlanCx, line: Option<&super::search::Continuation>) -> Vec<Move> {
        let program = cx.program;
        let mut moves = Vec::new();
        let mut runtime_edges: Option<Vec<Vec<ModuleId>>> = None;
        for (aim, reported) in cx.reported.iter().enumerate() {
            let finding = &reported.finding;
            if line.is_some_and(|l| l.solved.contains(&aim)) {
                continue;
            }
            let rule = finding.rule.name();
            if !matches!(rule, "pure-forwarder" | "forwarding-chain" | "duplicate-code" | "sibling-adapter-clone") {
                continue;
            }
            let Some(file) = program.file(&finding.path) else { continue };
            let at = At { program, aim, file, finding };
            moves.extend(match rule {
                "pure-forwarder" | "forwarding-chain" => {
                    if line.is_some_and(|l| !at.forwarder_interacts(l)) {
                        None
                    } else {
                        at.forwarder(board)
                    }
                }
                "duplicate-code" => {
                    if line.is_some_and(|l| !at.duplicate_code_interacts(l)) {
                        None
                    } else {
                        let edges = runtime_edges.get_or_insert_with(|| board.runtime_edges());
                        at.duplicate_code(edges)
                    }
                }
                "sibling-adapter-clone" => {
                    if line.is_some_and(|l| !at.duplicate_code_interacts(l)) {
                        None
                    } else {
                        let edges = runtime_edges.get_or_insert_with(|| board.runtime_edges());
                        at.sibling_adapter_clone(edges)
                    }
                }
                _ => None,
            });
        }
        moves
    }
}

/// One reported finding, in the file it names.
struct At<'a, 'p> {
    program: &'p Program,
    aim: usize,
    file: FileId,
    finding: &'a Finding,
}

impl<'p> At<'_, 'p> {
    fn program(&self) -> &'p Program {
        self.program
    }

    fn place(&self, span: Span) -> String {
        place(self.program(), self.file, span)
    }

    fn step(&self, text: String, span: Span) -> Step {
        Step { text, at: Some((self.file, span)) }
    }

    fn delete(&self, edits: Vec<Edit>, sites: u32, steps: Vec<Step>) -> Move {
        Move { kind: MoveKind::Delete, edits, aims: vec![self.aim], proof: Proof::Demand { sites }, steps, text: None }
    }

    /// `delete` for a local export nothing reads, `export` dropped for one only its module reads,
    /// and the re-export statement cut for a re-export nothing imports.
    fn unused_export(&self) -> Option<Move> {
        let program = self.program();
        let facts = &program.files[self.file];
        let (index, export) = facts.exports.iter().enumerate().find(|(_, e)| e.span == self.finding.span)?;
        if program.roots.contains(&self.file) || program.referrers.contains_key(&(self.file, index)) {
            return None;
        }
        let name = &export.name;
        match &export.source {
            ExportSource::Local { used_locally } => {
                let decl = decls_in(program, self.file).find(|d| top(program, *d).exports.contains(&index))?;
                let top = top(program, decl);
                if top.names.len() != 1 || top.exports.len() != 1 {
                    return None;
                }
                // `export { name }` apart from the declaration: the list loses the name too.
                let listed = !top.span.contains(export.span);
                let unlist = || self.step(format!("remove `{name}` from the export list at {}", self.place(export.span)), export.span);
                let text = program.snapshot.text(&facts.path)?;
                let entry = listed.then(|| list_entry(text, export.span).or_else(|| rewrites::unlist(text, export.span))).flatten();
                let cut = entry.map(|span| Edit::Rewrite { file: self.file, span, text: String::new() });
                if !used_locally {
                    let decls = BTreeSet::from([decl]);
                    let mut steps =
                        vec![self.step(format!("delete `{name}` ({}): nothing imports or uses it", self.place(top.span)), top.span)];
                    steps.extend(listed.then(unlist));
                    let edits = std::iter::once(Edit::Delete { decls: vec![decl] }).chain(cut).collect();
                    return deletable(program, &decls, &BTreeSet::new()).then(|| self.delete(edits, 0, steps));
                }
                if listed {
                    return Some(self.delete(cut.into_iter().collect(), 0, vec![unlist()]));
                }
                let keyword = export_keyword(text, top.span)?;
                let edit = Edit::Rewrite { file: self.file, span: keyword, text: String::new() };
                let step = self.step(format!("drop `export` from `{name}` ({}): only this module reads it", self.place(top.span)), keyword);
                Some(self.delete(vec![edit], 0, vec![step]))
            }
            ExportSource::Reexport { import, .. } | ExportSource::Namespace { import } => {
                let cut = self.cut_export(index, *import)?;
                let step = self.step(
                    format!("remove the re-export of `{name}` ({}): no module imports it through here", self.place(export.span)),
                    export.span,
                );
                Some(self.delete(vec![cut], 0, vec![step]))
            }
        }
    }

    /// `speculative-option`, `dead-default`, `constant-parameter`: a parameter every call of a closed
    /// function treats alike, with the calls the Demand pass counted.
    fn unpassed_parameter(&self) -> Option<Move> {
        let program = self.program();
        let id = function_with_span(program, self.file, self.finding.span)?;
        let function = program.function(id);
        let sites = &program.demand.callers[id];
        let (position, name) = parameter(function, self.finding.content)?;
        if sites.len() as u32 != self.finding.measure {
            return None;
        }
        let (label, count, at) = (function.label(), sites.len(), self.place(function.span));
        let mut steps = Vec::new();
        let mut edits = Vec::new();
        match self.finding.rule.name() {
            "speculative-option" => steps.push(self.step(
                format!("remove `{name}` from `{label}` ({at}): none of its {count} calls passes it; where the body reads it, keep what leaving it out gives"),
                function.span,
            )),
            "dead-default" => {
                steps.push(self.step(format!("drop the default of `{name}` in `{label}` ({at}): all {count} calls pass it"), function.span));
                edits.extend(dead_default(program, self.file, function, position));
            }
            _ => {
                let shape = |&(caller, call): &(FunctionId, usize)| program.function(caller).calls[call].shapes.get(position);
                let Some(ArgShape::Literal(literal)) = sites.first().and_then(shape) else { return None };
                steps.push(self.step(format!("in `{label}` ({at}), use `{literal}` where it reads `{name}` and remove the parameter"), function.span));
                let mut calls: Vec<(FileId, Span)> =
                    sites.iter().map(|&(caller, call)| (program.calls.functions[caller].0, program.function(caller).calls[call].span)).collect();
                calls.sort();
                let drop = |(file, span): (FileId, Span)| Step { text: format!("drop the argument `{literal}` at {}", place(program, file, span)), at: Some((file, span)) };
                steps.extend(calls.into_iter().map(drop));
            }
        }
        if edits.is_empty() {
            edits = self.signature(id, position).unwrap_or_default();
        }
        Some(self.delete(edits, count as u32, steps))
    }

    /// A prop no JSX site of a closed component passes.
    fn unpassed_prop(&self) -> Option<Move> {
        let program = self.program();
        let id = program.function_at(&self.finding.path, self.finding.span)?;
        let function = program.function(id);
        let prop = function.params.first()?.members.iter().find(|m| m.span == self.finding.span)?;
        let sites = program.demand.renders[id].len();
        if sites as u32 != self.finding.measure || content(function, &prop.name) != self.finding.content {
            return None;
        }
        let text = format!(
            "remove the prop `{}` from `<{}>` ({}): none of its {sites} render sites passes it",
            prop.name,
            function.label(),
            self.place(prop.span)
        );
        Some(self.delete(self.property().unwrap_or_default(), sites as u32, vec![self.step(text, prop.span)]))
    }

    /// `phantom-option-member`, `write-only-field`: a member of a closed type one side never uses.
    fn unused_member(&self) -> Move {
        let span = self.finding.span;
        let text = format!("remove the member at {} and the code that uses it: {}", self.place(span), self.finding.message);
        self.delete(self.property().unwrap_or_default(), self.finding.measure, vec![self.step(text, span)])
    }

    /// `unnecessary-export-hop`: the importers take the name from the module that declares it.
    fn export_hop(&self) -> Option<Move> {
        let program = self.program();
        let facts = &program.files[self.file];
        let (index, export) = facts.exports.iter().enumerate().find(|(_, e)| e.span == self.finding.span)?;
        let ExportSource::Reexport { import, name } = &export.source else { return None };
        let decl = declared(program, self.file, *import, name)?;
        let referrers = program.referrers.get(&(self.file, index))?;
        let home = program.symbols.decls[decl].0;
        let dynamically_loaded = program.files.iter().enumerate().any(|(file, facts)| {
            facts
                .imports
                .iter()
                .enumerate()
                .any(|(i, imp)| imp.kind == crate::model::ImportKind::Dynamic && program.imports.target(file, i) == Some(self.file))
        });
        if program.roots.contains(&self.file) || referrers.iter().any(|r| r.interface) || home == self.file || dynamically_loaded {
            return None;
        }
        // Referrers include consumers further along the re-export chain.
        // Retarget its immediate edges too, even when no declaration owns them.
        let mut importers: BTreeSet<FileId> = referrers.iter().map(|r| r.file).collect();
        for (file, facts) in program.files.iter().enumerate() {
            if facts.exports.iter().any(|e| {
                matches!(&e.source, ExportSource::Reexport { import, name }
                if program.imports.target(file, *import) == Some(self.file) && *name == export.name)
            }) {
                importers.insert(file);
            }
        }
        let mut edits: Vec<Edit> =
            importers.iter().map(|&importer| Edit::Retarget { importer, via: self.file, decls: vec![decl] }).collect();
        let home_path = &program.files[home].path;
        let mut referrers = referrers.clone();
        referrers.sort_by_key(|r| (r.file, r.span));
        let mut steps: Vec<Step> = referrers
            .iter()
            .map(|r| Step {
                text: format!("import `{}` from {home_path} at {}", export.name, place(program, r.file, r.span)),
                at: Some((r.file, r.span)),
            })
            .collect();
        let at = self.place(export.span);
        match alone_in_statement(program, self.file, index, *import) {
            Some(alone) => {
                edits.push(Edit::CutImport { file: self.file, import: alone });
                steps.push(self.step(format!("remove the re-export at {at}"), export.span));
            }
            None => {
                edits.push(self.cut_export(index, *import)?);
                steps.push(self.step(format!("remove `{}` from the re-export at {at}", export.name), export.span));
            }
        }
        Some(Move {
            kind: MoveKind::Inline,
            edits,
            aims: vec![self.aim],
            proof: Proof::Demand { sites: referrers.len() as u32 },
            steps,
            text: None,
        })
    }

    /// `pure-forwarder`, `forwarding-chain`: the callers call the end of the chain, and the forwarders
    /// go. Caller imports keep their local names so call arguments and evaluation order are unchanged.
    fn forwarder(&self, board: &Board) -> Option<Move> {
        let program = self.program();
        let head = function_with_span(program, self.file, self.finding.span)?;
        let sites = program.demand.callers[head].len();
        let end = match self.finding.rule.name() {
            "pure-forwarder" => program.calls.forwards[head]?,
            _ => program.summaries[head].forwards_to?,
        };
        let mut hops = vec![head];
        while let Some(next) = program.calls.forwards[*hops.last()?].filter(|n| *n != end && !hops.contains(n)) {
            hops.push(next);
        }
        let decls: Vec<DeclId> = hops.iter().map(|hop| declaring(program, *hop)).collect::<Option<_>>()?;
        let (end_file, end_index) = program.calls.functions[end];
        let end_decl = decl_at(program, end_file, program.files[end_file].functions[end_index].span)?;
        let gone: BTreeSet<DeclId> = decls[1..].iter().copied().collect();
        let only_inside = gone.iter().all(|d| program.symbols.users[*d].iter().all(|u| decls.contains(u)));
        // A closed function is no root's export and its calls are all known, so its sites count them all.
        let as_is = hops.iter().all(|h| program.frontier.closed[*h] && forwards_as_is(program, *h));
        if sites == 0 || !as_is || !only_inside || decls.contains(&end_decl) {
            return None;
        }
        if decls.iter().chain([&end_decl]).any(|&d| board.home(d) != program.symbols.decls[d].0) {
            return None;
        }
        let callers = program.demand.callers[head].iter().map(|&(caller, _)| program.calls.functions[caller].0).collect();
        let mut edits = super::patch::forward(program, decls[0], end_decl, &callers)?;
        edits.push(Edit::Delete { decls });
        let (name, end_name) = (program.function(head).label(), program.function(end).label());
        let mut steps = vec![self.step(
            format!("call `{end_name}` directly in the {sites} call(s) of `{name}`; the arguments stay as they are"),
            self.finding.span,
        )];
        for hop in &hops {
            let (file, index) = program.calls.functions[*hop];
            let span = program.files[file].functions[index].span;
            steps.push(Step {
                text: format!("delete `{}` ({})", program.function(*hop).label(), place(program, file, span)),
                at: Some((file, span)),
            });
        }
        Some(Move { kind: MoveKind::Inline, edits, aims: vec![self.aim], proof: Proof::Demand { sites: sites as u32 }, steps, text: None })
    }

    /// Whether a forwarder candidate could interact with `line` (same cluster, finding file, any hop, or any caller).
    fn forwarder_interacts(&self, line: &super::search::Continuation) -> bool {
        if line.related(self.aim) || line.modules.contains(&self.file) {
            return true;
        }
        let program = self.program();
        let Some(head) = function_with_span(program, self.file, self.finding.span) else { return false };
        if program.demand.callers[head].iter().any(|&(caller, _)| line.modules.contains(&program.calls.functions[caller].0)) {
            return true;
        }
        let end = match self.finding.rule.name() {
            "pure-forwarder" => program.calls.forwards[head],
            _ => program.summaries[head].forwards_to,
        };
        let Some(end) = end else { return false };
        let mut hops = vec![head];
        while let Some(next) = program.calls.forwards[*hops.last().unwrap()].filter(|n| *n != end && !hops.contains(n)) {
            if line.modules.contains(&program.calls.functions[next].0) {
                return true;
            }
            hops.push(next);
        }
        false
    }

    /// Whether a duplicate-code candidate could interact with `line` (same cluster or any clone file).
    fn duplicate_code_interacts(&self, line: &super::search::Continuation) -> bool {
        let program = self.program();
        line.related(self.aim)
            || line.modules.contains(&self.file)
            || self.finding.witness.iter().any(|w| program.file(&w.path).is_some_and(|f| line.modules.contains(&f)))
    }

    /// Prefer an existing export with few additional import edges. A shared
    /// copy must not draw effectful code into another module or close a cycle.
    fn duplicate_code(&self, edges: &[Vec<ModuleId>]) -> Option<Move> {
        let program = self.program();
        let members = self.members()?;
        let mut modules: Vec<ModuleId> = Vec::new();
        for (file, _, _) in &members {
            if !modules.contains(file) {
                modules.push(*file);
            }
        }
        let home = modules
            .iter()
            .copied()
            .filter(|m| !program.roots.contains(m) && reach(edges, *m).iter().all(|r| !modules.contains(r) || r == m))
            .min_by_key(|&m| {
                let exported = members
                    .iter()
                    .find(|s| s.0 == m)
                    .and_then(|s| decl_at(program, m, s.1))
                    .is_some_and(|d| !program.decl(d).exports.is_empty());
                let imports = modules.iter().filter(|&&u| u != m && !edges[u].contains(&m)).count();
                (!clones::inert(program, m), !exported, imports, m)
            })?;
        let home_path = &program.files[home].path;
        let mut steps = vec![Step {
            text: format!("keep one copy of the {} as a function in {home_path}", members.len()),
            at: members.iter().find(|(f, _, _)| *f == home).map(|(f, s, _)| (*f, *s)),
        }];
        steps.extend(
            members
                .iter()
                .map(|(file, span, _)| Step { text: format!("call it at {}", place(program, *file, *span)), at: Some((*file, *span)) }),
        );
        Some(self.extract(members.len(), steps, self.merge(home, &members).unwrap_or_default()))
    }

    /// When exact `merge` returns `None` on `duplicate-code`, fall back to AST anti-unification
    /// (lifting 1–3 differing pure sub-expressions into typed parameters).
    fn duplicate_code_anti_unify(&self, edges: &[Vec<ModuleId>]) -> Option<Move> {
        let program = self.program();
        let members = self.members()?;
        let mut modules: Vec<ModuleId> = Vec::new();
        for (file, _, _) in &members {
            if !modules.contains(file) {
                modules.push(*file);
            }
        }
        let home = modules
            .iter()
            .copied()
            .filter(|m| !program.roots.contains(m) && reach(edges, *m).iter().all(|r| !modules.contains(r) || r == m))
            .min_by_key(|&m| {
                let exported = members
                    .iter()
                    .find(|s| s.0 == m)
                    .and_then(|s| decl_at(program, m, s.1))
                    .is_some_and(|d| !program.decl(d).exports.is_empty());
                let imports = modules.iter().filter(|&&u| u != m && !edges[u].contains(&m)).count();
                (!clones::inert(program, m), !exported, imports, m)
            })?;
        if self.merge(home, &members).is_some() {
            return None;
        }
        self.anti_unify(home, &members, "anti-unify-duplicate-code")
    }

    /// AST anti-unification fallback when clone sites differ in 1–3 pure sub-expressions.
    fn anti_unify(&self, home: FileId, members: &[(FileId, Span, Option<String>)], strategy: &'static str) -> Option<Move> {
        let program = self.program();
        let home_idx = members.iter().position(|(f, _, _)| *f == home)?;
        let home_path = &program.files[home].path;
        let mut sites = Vec::with_capacity(members.len());
        for &(file, span, _) in members {
            let facts = &program.files[file];
            let text = program.snapshot.text(&facts.path)?;
            let import_spec_to_home = (file != home).then(|| {
                let style = facts.imports.iter().find(|i| i.specifier.starts_with('.')).map_or(".js", |i| i.specifier.as_str());
                super::patch::imports::relative(&facts.path, home_path, style)
            });
            sites.push(arch::CloneSite {
                cx: FileRewriteCx { file, path: &facts.path, text: text.as_ref(), facts },
                span,
                import_spec_to_home,
            });
        }
        let cand = arch::anti_unify_clones(home_idx, &sites, strategy)?;
        super::semantic_move(program, MoveKind::Extract, vec![self.aim], cand)
    }

    /// `sibling-adapter-clone`: pair similar functions across sibling adapter files and apply
    /// exact merge or AST anti-unification into an acyclic non-root home module.
    fn sibling_adapter_clone(&self, edges: &[Vec<ModuleId>]) -> Option<Move> {
        let program = self.program();
        let mut pairs: Vec<(FileId, FileId)> = Vec::new();
        for w in &self.finding.witness {
            // Note format: "`left_path` ↔ `right_path`: N% similar"
            let mut parts = w.note.split('`');
            let _ = parts.next();
            let left_str = parts.next()?;
            let _ = parts.next();
            let right_str = parts.next()?;
            let left = program.file(&crate::model::RepoPath::new(left_str))?;
            let right = program.file(&crate::model::RepoPath::new(right_str))?;
            let pkg = |f: FileId| program.workspace.package_of(&program.files[f].path).map(|p| &p.dir);
            if pkg(left) == pkg(right) {
                pairs.push((left, right));
            }
        }
        for (left, right) in pairs {
            let modules = [left, right];
            let Some(home) = modules
                .iter()
                .copied()
                .find(|m| !program.roots.contains(m) && reach(edges, *m).iter().all(|r| !modules.contains(r) || r == m))
            else {
                continue;
            };
            let (lf, rf) = (&program.files[left], &program.files[right]);
            for f_left in &lf.functions {
                if !f_left.top_level || f_left.elements.len() < 2 {
                    continue;
                }
                let Some(name) = f_left.name.as_deref() else { continue };
                let Some(f_right) = rf.functions.iter().find(|f| f.top_level && f.name.as_deref() == Some(name)) else {
                    continue;
                };
                let members = vec![(left, f_left.span, None), (right, f_right.span, None)];
                if let Some(edits) = self.merge(home, &members) {
                    let steps = vec![Step {
                        text: format!("factor shared `{name}` from {} and {} into {}", lf.path, rf.path, program.files[home].path),
                        at: Some((home, f_left.span)),
                    }];
                    return Some(self.extract(2, steps, edits));
                }
                if let Some(mv) = self.anti_unify(home, &members, "anti-unify-sibling-adapter") {
                    return Some(mv);
                }
            }
        }
        None
    }

    /// `duplicate-union`, `duplicate-type-shape`: one type, kept where the first member not in a root
    /// declares it. A type import loads nothing, so no cycle can close.
    fn duplicate_type(&self) -> Option<Move> {
        let program = self.program();
        let mut members = self.members()?;
        members.sort_by_key(|&(file, span, _)| {
            let named = program.files[file].types.iter().any(|t| t.span == span);
            (program.roots.contains(&file), !named, std::cmp::Reverse(span.end - span.start))
        });
        let (home, home_span, _) = members.iter().find(|(file, _, _)| !program.roots.contains(file))?;
        let mut steps = vec![Step {
            text: format!("keep the type at {} and export it", place(program, *home, *home_span)),
            at: Some((*home, *home_span)),
        }];
        for (file, span, note) in members.iter().filter(|(f, s, _)| (f, s) != (home, home_span)) {
            let instead = note.as_deref().map_or_else(String::new, |n| format!(" ({n})"));
            steps.push(Step {
                text: format!("import it in place of the copy at {}{instead}", place(program, *file, *span)),
                at: Some((*file, *span)),
            });
        }
        Some(self.extract(members.len(), steps, self.share_record(*home, &members).unwrap_or_default()))
    }

    fn extract(&self, sites: usize, steps: Vec<Step>, edits: Vec<Edit>) -> Move {
        Move { kind: MoveKind::Extract, edits, aims: vec![self.aim], proof: Proof::Demand { sites: sites as u32 }, steps, text: None }
    }

    /// The finding's own location, then its witnesses', each with its note, when all are in one
    /// package: one package importing another's module is no extraction the Board can check.
    fn members(&self) -> Option<Vec<(FileId, Span, Option<String>)>> {
        let program = self.program();
        let mut members = vec![(self.file, self.finding.span, None)];
        for w in &self.finding.witness {
            members.push((program.file(&w.path)?, w.span, Some(w.note.clone())));
        }
        let package = |file: FileId| program.workspace.package_of(&program.files[file].path).map(|p| &p.dir);
        (members.len() > 1 && members.iter().all(|(file, _, _)| package(*file) == package(self.file))).then_some(members)
    }
}

/// `unused-file`: the dead files, deleted together with the dead files they reference or that
/// reference them, so no import of a deleted name is left.
fn dead_files(program: &Program, dead: &BTreeMap<FileId, usize>) -> Vec<Move> {
    let symbols = &program.symbols;
    let mut near: BTreeMap<FileId, BTreeSet<FileId>> = BTreeMap::new();
    for &file in dead.keys() {
        let mut touched = BTreeSet::new();
        for decl in decls_in(program, file) {
            touched.extend(symbols.users[decl].iter().map(|u| symbols.decls[*u].0));
            touched.extend(symbols.uses[decl].iter().map(|u| u.via));
        }
        touched.extend(symbols.file_uses[file].iter().map(|u| u.via));
        for other in touched.into_iter().filter(|f| *f != file && dead.contains_key(f)) {
            near.entry(file).or_default().insert(other);
            near.entry(other).or_default().insert(file);
        }
    }
    let mut seen = BTreeSet::new();
    let mut moves = Vec::new();
    for &start in dead.keys() {
        if !seen.insert(start) {
            continue;
        }
        let mut group = BTreeSet::from([start]);
        let mut queue = vec![start];
        while let Some(file) = queue.pop() {
            for &next in near.get(&file).into_iter().flatten() {
                if group.insert(next) {
                    seen.insert(next);
                    queue.push(next);
                }
            }
        }
        let decls: BTreeSet<DeclId> = group.iter().flat_map(|f| decls_in(program, *f)).collect();
        if group.iter().any(|f| program.roots.contains(f)) || !deletable(program, &decls, &group) {
            continue;
        }
        let mut edits = vec![Edit::Delete { decls: decls.into_iter().collect() }];
        let cuts = group.iter().flat_map(|f| (0..program.files[*f].imports.len()).map(|import| Edit::CutImport { file: *f, import }));
        edits.extend(cuts);
        let top_of_file = Span { start: 0, end: 0, line: 1, column: 1 };
        let steps = group
            .iter()
            .map(|f| Step {
                text: format!("delete {}: no entry point, script or test reaches it", program.files[*f].path),
                at: Some((*f, top_of_file)),
            })
            .collect();
        let aims = group.iter().map(|f| dead[f]).collect();
        moves.push(Move { kind: MoveKind::Delete, edits, aims, proof: Proof::Demand { sites: 0 }, steps, text: None });
    }
    moves
}

/// Whether deleting `decls` leaves no reference to them behind: every user is deleted too, no import
/// outside `files` names them, and no root exports them.
fn deletable(program: &Program, decls: &BTreeSet<DeclId>, files: &BTreeSet<FileId>) -> bool {
    let symbols = &program.symbols;
    let used_outside = decls.iter().any(|d| symbols.users[*d].iter().any(|u| !decls.contains(u)));
    let reexported = symbols
        .file_uses
        .iter()
        .enumerate()
        .any(|(file, uses)| !files.contains(&file) && uses.iter().any(|u| u.target.is_some_and(|t| decls.contains(&t))));
    let imported = decls.iter().any(|d| {
        let file = symbols.decls[*d].0;
        let referrers = top(program, *d).exports.iter().flat_map(|e| program.referrers.get(&(file, *e))).flatten();
        program.roots.contains(&file) && !top(program, *d).exports.is_empty()
            || referrers.into_iter().any(|r| r.interface || !files.contains(&r.file))
    });
    !used_outside && !reexported && !imported
}

/// The import statement of re-export `index` when the statement re-exports nothing else.
fn alone_in_statement(program: &Program, file: FileId, index: usize, import: usize) -> Option<usize> {
    let facts = &program.files[file];
    let shares = |(i, e): (usize, &crate::model::Export)| {
        i != index && matches!(&e.source, ExportSource::Reexport { import: j, .. } | ExportSource::Namespace { import: j } if *j == import)
    };
    let alone = facts.imports[import].kind == ImportKind::ReExport
        && !facts.exports.iter().enumerate().any(shares)
        && !facts.stars.contains(&import);
    alone.then_some(import)
}

/// The declaration `name` of what `imports[import]` of `file` names reaches, through re-exports.
pub(super) fn declared(program: &Program, file: FileId, import: usize, name: &str) -> Option<DeclId> {
    let (mut file, mut import, mut name) = (file, import, name.to_string());
    let mut seen = BTreeSet::new();
    while seen.insert((file, import, name.clone())) {
        let Resolution::File(path) = program.resolutions[file].get(import)? else { return None };
        let target = program.file(path)?;
        let index = program.files[target].exports.iter().position(|e| e.name == name)?;
        match &program.files[target].exports[index].source {
            ExportSource::Local { .. } => return decls_in(program, target).find(|d| top(program, *d).exports.contains(&index)),
            ExportSource::Reexport { import: next, name: next_name } => (file, import, name) = (target, *next, next_name.clone()),
            ExportSource::Namespace { .. } => return None,
        }
    }
    None
}

/// The name at `span` in an `export { … }` list, with the comma that parts it from a neighbour;
/// `None` when it is alone in the list or the list holds more than names.
fn list_entry(text: &str, span: Span) -> Option<Span> {
    let (start, end) = (span.start as usize, span.end as usize);
    let open = text.get(..start)?.rfind([',', '{'])?;
    let close = end + text.get(end..)?.find([',', '}'])?;
    let plain = |s: &str| s.chars().all(|c| c.is_alphanumeric() || c.is_whitespace() || c == '_' || c == '$');
    if !plain(&text[open + 1..close]) {
        return None;
    }
    let (from, to) = match (&text[open..=open], &text[close..=close]) {
        (",", _) => (open, end),
        ("{", ",") => {
            let next = close + 1 + text[close + 1..].len() - text[close + 1..].trim_start().len();
            (open + 1 + text[open + 1..].len() - text[open + 1..].trim_start().len(), next)
        }
        _ => return None,
    };
    Some(super::syntax::span(text, from..to))
}

/// The span of `export ` before or at the start of the declaration at `span`, when it is a named export.
fn export_keyword(text: &str, span: Span) -> Option<Span> {
    let at = span.start as usize;
    if text.get(at..)?.starts_with("export ") && !text[at..].starts_with("export default") {
        return Some(super::syntax::span(text, at..at + "export ".len()));
    }
    let before = text.get(..at)?.trim_end();
    let start = before.strip_suffix("export")?.len();
    let word = |c: char| c.is_alphanumeric() || c == '_' || c == '$';
    (!before[..start].ends_with(word)).then(|| super::syntax::span(text, start..at))
}

/// The edit that removes the literal default of the parameter at `position`, when the text of its
/// list holds it exactly once and no optional parameter comes before it.
fn dead_default(program: &Program, file: FileId, function: &Function, position: usize) -> Option<Edit> {
    let param = &function.params[position];
    let (Some(name), Some(default), Some(written)) = (&param.name, &param.default, &param.type_text) else { return None };
    if function.params[..position].iter().any(|p| p.optional) {
        return None;
    }
    let text = program.snapshot.text(&program.files[file].path)?;
    let start = function.span.start as usize;
    let body = text.get(start..function.span.end as usize)?;
    let mut found = Vec::new();
    for (at, _) in body.match_indices(name.as_str()) {
        let before = body[..at].trim_end();
        let rest = &body[at + name.len()..];
        if !(before.ends_with('(') || before.ends_with(',')) {
            continue;
        }
        let Some(typed) = past_type(rest, written) else { continue };
        let Some(value) = rest[typed..].trim_start().strip_prefix('=').filter(|v| !v.starts_with(['=', '>'])) else { continue };
        let Some(after) = value.trim_start().strip_prefix(default.as_str()) else { continue };
        if after.trim_start().starts_with([',', ')']) {
            found.push((start + at + name.len() + typed, start + body.len() - after.len()));
        }
    }
    let [(from, to)] = found[..] else { return None };
    Some(Edit::Rewrite { file, span: super::syntax::span(text, from..to), text: String::new() })
}

/// The length of `: <type>` at the start of `rest`, whose type reads `written` without whitespace.
fn past_type(rest: &str, written: &str) -> Option<usize> {
    let colon = rest.len() - rest.trim_start().len();
    let after = rest[colon..].strip_prefix(':')?;
    let mut seen = String::new();
    for (i, c) in after.char_indices() {
        if seen == written {
            return Some(colon + 1 + i);
        }
        if !c.is_whitespace() {
            seen.push(c);
            if !written.starts_with(&seen) {
                return None;
            }
        }
    }
    None
}

/// Whether a call of forwarder `id` means the same call of its target: no parameter a caller may
/// leave out, whose default the target may not share, no type argument the call adds, and nothing
/// done to the result, such as `!` or `as`.
fn forwards_as_is(program: &Program, id: FunctionId) -> bool {
    let function = program.function(id);
    let (file, _) = program.calls.functions[id];
    let (Some(text), Some(call)) = (program.snapshot.text(&program.files[file].path), function.calls.first()) else { return false };
    let callee = text.get(call.span.start as usize..call.span.end as usize).and_then(|c| c.split_once('(')).map(|(callee, _)| callee);
    let after = text.get(call.span.end as usize..function.span.end as usize).unwrap_or("!");
    !function.params.iter().any(|p| p.optional && !p.rest)
        && callee.is_some_and(|c| !c.contains('<'))
        && after.chars().all(|c| c.is_whitespace() || matches!(c, ';' | '}' | ')'))
}

/// The parameter a function finding is about: its position and its name, by the finding's content.
fn parameter(function: &Function, finding_content: u64) -> Option<(usize, String)> {
    function.params.iter().enumerate().find_map(|(i, p)| {
        let name = p.name.clone().unwrap_or_else(|| format!("parameter {}", i + 1));
        (content(function, &name) == finding_content).then_some((i, name))
    })
}

fn content(function: &Function, name: &str) -> u64 {
    xxhash_rust::xxh3::xxh3_64(format!("{}\n{name}", function.content).as_bytes())
}

/// The modules `from` loads, directly or not.
fn reach(edges: &[Vec<ModuleId>], from: ModuleId) -> BTreeSet<ModuleId> {
    let mut seen = BTreeSet::new();
    let mut queue = vec![from];
    while let Some(module) = queue.pop() {
        for next in &edges[module] {
            if seen.insert(*next) {
                queue.push(*next);
            }
        }
    }
    seen
}

fn decls_in(program: &Program, file: FileId) -> Range<DeclId> {
    let decls = &program.symbols.decls;
    decls.partition_point(|(f, _)| *f < file)..decls.partition_point(|(f, _)| *f <= file)
}

fn top(program: &Program, decl: DeclId) -> &crate::model::TopDecl {
    let (file, index) = program.symbols.decls[decl];
    &program.files[file].decls[index]
}

fn decl_at(program: &Program, file: FileId, span: Span) -> Option<DeclId> {
    decls_in(program, file).find(|d| top(program, *d).span.contains(span))
}

/// The declaration that is exactly the function `id`, binding one name.
fn declaring(program: &Program, id: FunctionId) -> Option<DeclId> {
    let (file, index) = program.calls.functions[id];
    decls_in(program, file).find(|d| top(program, *d).function == Some(index) && top(program, *d).names.len() == 1)
}

fn function_with_span(program: &Program, file: FileId, span: Span) -> Option<FunctionId> {
    let first = program.calls.functions.partition_point(|(f, _)| *f < file);
    program.files[file].functions.iter().position(|f| f.span == span).map(|index| first + index)
}

fn place(program: &Program, file: FileId, span: Span) -> String {
    format!("{}:{}", program.files[file].path, span.line)
}

#[cfg(test)]
mod tests {
    use super::super::{Board, Edit, Generator, Move, MoveKind, PlanCx, Proof};
    use super::Demand;
    use crate::config::{Filters, Policy};
    use crate::model::Program;
    use crate::snapshot::Snapshot;
    use crate::targets::Targets;

    const APP: (&str, &str) = ("package.json", r#"{ "name": "app", "private": true, "main": "src/main.ts" }"#);

    /// The program, the rule of each reported finding, and the moves the Demand pass makes from them.
    fn moves(files: &[(&str, &str)]) -> (Program, Vec<String>, Vec<Move>) {
        let snapshot = Snapshot::from_texts(files);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let analysis = crate::program::analyze(&snapshot, &policy).unwrap();
        let reported = crate::diff::full_scan(&analysis.program, analysis.findings, &policy);
        let targets = Targets { list: Vec::new(), of: vec![None; reported.len()], health: None };
        let cx = PlanCx {
            program: &analysis.program,
            policy: &policy,
            reported: &reported,
            targets: &targets,
            budget: crate::plan::Budget::unlimited(),
        };
        let moves = [Demand.seeds(&cx), Demand.on(&Board::new(&analysis.program), &cx)].concat();
        let rules = reported.iter().map(|r| r.finding.rule.name().to_string()).collect();
        (analysis.program, rules, moves)
    }

    fn steps(m: &Move) -> Vec<&str> {
        m.steps.iter().map(|s| s.text.as_str()).collect()
    }

    fn of(moves: &[Move], kind: MoveKind) -> Vec<&Move> {
        moves.iter().filter(|m| m.kind == kind).collect()
    }

    /// The paths each module loads once `edits` apply.
    fn loads(program: &Program, edits: &[Edit]) -> Vec<(String, Vec<String>)> {
        let mut board = Board::new(program);
        for edit in edits {
            board.apply(edit.clone());
        }
        let path = |m: usize| program.files[m].path.to_string();
        (0..program.files.len()).map(|m| (path(m), board.heads(m).into_iter().map(path).collect())).collect()
    }

    #[test]
    fn an_export_nothing_reads_is_deleted_and_dead_files_go_together() {
        let main = ("src/main.ts", "import { used } from './a'\nconsole.log(used())\n");
        let a = ("src/a.ts", "export function used() {\n  return 1\n}\nexport function unused() {\n  return 2\n}\n");
        let dead = ("src/old.ts", "import { helper } from './old-helper'\nexport const old = () => helper()\n");
        let helper = ("src/old-helper.ts", "export const helper = () => 3\n");
        let (program, rules, moves) = moves(&[APP, main, a, dead, helper]);
        assert_eq!(rules.iter().filter(|r| *r == "unused-file").count(), 2, "{rules:?}");
        let deletes = of(&moves, MoveKind::Delete);
        let summary: Vec<Vec<&str>> = deletes.iter().map(|m| steps(m)).collect();
        assert_eq!(
            summary,
            [
                vec!["delete `unused` (src/a.ts:4): nothing imports or uses it"],
                vec![
                    "delete src/old-helper.ts: no entry point, script or test reaches it",
                    "delete src/old.ts: no entry point, script or test reaches it"
                ],
            ]
        );
        assert!(deletes.iter().all(|m| matches!(m.proof, Proof::Demand { sites: 0 })));
        let after = loads(&program, &deletes[1].edits);
        assert!(after.iter().all(|(path, heads)| !path.starts_with("src/old") || heads.is_empty()), "{after:?}");
    }

    #[test]
    fn an_export_only_its_module_reads_loses_the_keyword() {
        let main = ("src/main.ts", "import type { Helper } from './a'\nconst h: Helper = () => 1\nconsole.log(h())\n");
        let a = ("src/a.ts", "export function helper() {\n  return 1\n}\nexport type Helper = typeof helper\n");
        let (_, rules, moves) = moves(&[APP, main, a]);
        let deletes = of(&moves, MoveKind::Delete);
        let [drop] = deletes[..] else { panic!("{rules:?}: {moves:?}") };
        assert_eq!(steps(drop), ["drop `export` from `helper` (src/a.ts:1): only this module reads it"]);
        let [Edit::Rewrite { span, text, .. }] = &drop.edits[..] else { panic!("{drop:?}") };
        assert_eq!((span.start, span.end, text.as_str()), (0, "export ".len() as u32, ""));
    }

    #[test]
    fn a_listed_export_loses_its_entry_and_comma() {
        let main = ("src/main.ts", "import { keep } from './a'\nconsole.log(keep())\n");
        let edited = |list: &str| {
            let a = format!("function keep() {{\n  return spare()\n}}\nfunction spare() {{\n  return 1\n}}\nexport {list}\n");
            let (_, _, moves) = moves(&[APP, main, ("src/a.ts", &a)]);
            let unlist: Vec<&Move> = of(&moves, MoveKind::Delete);
            let [one] = unlist[..] else { panic!("{moves:?}") };
            assert_eq!(steps(one), ["remove `spare` from the export list at src/a.ts:7"]);
            one.edits.iter().find_map(|e| match e {
                Edit::Rewrite { span, text, .. } => Some(format!("{}{text}{}", &a[..span.start as usize], &a[span.end as usize..])),
                _ => None,
            })
        };
        let last = |edited: Option<String>| edited.map(|t| t.lines().last().unwrap().to_string());
        assert_eq!(last(edited("{ keep, spare }")).as_deref(), Some("export { keep }"));
        assert_eq!(last(edited("{ spare, keep }")).as_deref(), Some("export { keep }"));
        assert_eq!(last(edited("{ spare }")).as_deref(), Some("export {  }"));
    }

    const BAR: (&str, &str) = (
        "src/bar.ts",
        "export function quotaBar(used: number, total: number, band?: number, label: string = 'quota') {\n  return `${label}${used}/${total}${band ?? ''}`\n}\n",
    );

    #[test]
    fn options_every_call_treats_alike_cite_their_calls() {
        let calls = "import { quotaBar } from './bar'\nexport function show() {\n  return [quotaBar(1, 2, undefined, 'a'), quotaBar(3, 4, undefined, 'a'), quotaBar(5, 6, undefined, 'a')]\n}\n";
        let main = ("src/main.ts", "import { show } from './a'\nconsole.log(show())\n");
        let (program, rules, moves) = moves(&[APP, BAR, ("src/a.ts", calls), main]);
        let mut found: Vec<(Vec<&str>, Option<String>)> = of(&moves, MoveKind::Delete)
            .into_iter()
            .map(|m| {
                assert!(matches!(m.proof, Proof::Demand { sites: 3 }), "{rules:?}");
                let rewritten = (!m.edits.is_empty()).then(|| {
                    let patch = crate::plan::patch::materialize(&program, &m.edits).unwrap();
                    let bar = patch.files.iter().find(|f| f.path.as_str() == "src/bar.ts").unwrap();
                    bar.after.as_deref().unwrap().lines().next().unwrap().to_string()
                });
                (steps(m), rewritten)
            })
            .collect();
        found.sort();
        assert_eq!(
            found,
            [
                (vec!["drop the default of `label` in `quotaBar` (src/bar.ts:1): all 3 calls pass it"], None),
                (
                    vec![
                        "in `quotaBar` (src/bar.ts:1), use `'a'` where it reads `label` and remove the parameter",
                        "drop the argument `'a'` at src/a.ts:3",
                        "drop the argument `'a'` at src/a.ts:3",
                        "drop the argument `'a'` at src/a.ts:3",
                    ],
                    Some("export function quotaBar(used: number, total: number, band?: number) {".into())
                ),
                (
                    vec![
                        "remove `band` from `quotaBar` (src/bar.ts:1): none of its 3 calls passes it; where the body reads it, keep what leaving it out gives"
                    ],
                    Some("export function quotaBar(used: number, total: number, label: string = 'quota') {".into())
                ),
            ]
        );
    }

    #[test]
    fn a_default_every_call_overrides_is_cut_from_the_signature() {
        let pad = ("src/pad.ts", "export function pad(text: string, width: number = 8) {\n  return text.padStart(width)\n}\n");
        let calls = "import { pad } from './pad'\nexport function show() {\n  return [pad('a', 2), pad('b', 3), pad('c', 4)]\n}\n";
        let main = ("src/main.ts", "import { show } from './a'\nconsole.log(show())\n");
        let (program, rules, moves) = moves(&[APP, ("src/a.ts", calls), main, pad]);
        let edits: Vec<&Edit> = moves.iter().flat_map(|m| &m.edits).collect();
        let [Edit::Rewrite { span, text, .. }] = edits[..] else { panic!("{rules:?}: {moves:?}") };
        let source = program.snapshot.text(&crate::model::RepoPath::new("src/pad.ts")).unwrap();
        let after = format!("{}{text}{}", &source[..span.start as usize], &source[span.end as usize..]);
        assert_eq!(after.lines().next(), Some("export function pad(text: string, width: number) {"));
    }

    #[test]
    fn a_hop_is_skipped_by_its_importers() {
        let main = ("src/main.ts", "import { run } from './use'\nconsole.log(run())\n");
        let user = ("src/use.ts", "import { core } from './hop'\nexport const run = () => core()\n");
        let hop = ("src/hop.ts", "export { core } from './core'\nexport const other = 1\n");
        let core = ("src/core.ts", "export const core = () => 1\n");
        let (program, rules, moves) = moves(&[APP, core, hop, main, user]);
        let inlines = of(&moves, MoveKind::Inline);
        let [hop_move] = inlines[..] else { panic!("{rules:?}: {moves:?}") };
        assert_eq!(steps(hop_move), ["import `core` from src/core.ts at src/use.ts:1", "remove the re-export at src/hop.ts:1"]);
        let user_loads = |edits: &[Edit]| loads(&program, edits).into_iter().find(|(p, _)| p == "src/use.ts").unwrap().1;
        assert_eq!((user_loads(&[]), user_loads(&hop_move.edits)), (vec!["src/hop.ts".to_string()], vec!["src/core.ts".to_string()]));
    }

    #[test]
    fn a_forwarder_is_inlined_unless_a_root_exports_it() {
        let forward = ("src/forward.ts", "import { save } from './store'\nexport function persist(key: string) {\n  return save(key)\n}\n");
        let store = ("src/store.ts", "export function save(key: string) {\n  return key.length\n}\n");
        let main =
            ("src/main.ts", "import { persist } from './forward'\nfunction start() {\n  return persist('a')\n}\nconsole.log(start())\n");
        let (program, rules, moves) = moves(&[APP, forward, main, store]);
        let inlines = of(&moves, MoveKind::Inline);
        let [inline] = inlines[..] else { panic!("{rules:?}: {moves:?}") };
        assert_eq!(
            steps(inline),
            ["call `save` directly in the 1 call(s) of `persist`; the arguments stay as they are", "delete `persist` (src/forward.ts:2)"]
        );
        let patch = crate::plan::patch::materialize(&program, &inline.edits).unwrap();
        let snapshot = patch.apply(&program.snapshot).unwrap();
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let after = crate::program::analyze(&snapshot, &policy).unwrap();
        assert!(!after.findings.iter().any(|f| matches!(f.rule.name(), "pure-forwarder" | "unused-file")));
        let main_loads = loads(&after.program, &[]).into_iter().find(|(p, _)| p == "src/main.ts").unwrap().1;
        assert_eq!(main_loads, ["src/store.ts"]);

        let typed = ("src/forward.ts", "import { save } from './store'\nexport const persist = (key: string) => save<number>(key)\n");
        let defaulted = (
            "src/forward.ts",
            "import { save } from './store'\nconst KEY = 'k'\nexport function persist(key: string = KEY) {\n  return save(key)\n}\n",
        );
        let generic = ("src/store.ts", "export function save<T>(key: string): T | string {\n  return key\n}\n");
        let asserted = ("src/forward.ts", "import { save } from './store'\nexport const persist = (key: string) => save(key)!\n");
        for case in [[APP, typed, main, generic], [APP, defaulted, main, store], [APP, asserted, main, store]] {
            let (_, rules, moves) = self::moves(&case);
            assert!(rules.contains(&"pure-forwarder".to_string()) && of(&moves, MoveKind::Inline).is_empty(), "{rules:?}: {moves:?}");
        }

        let library = ("package.json", r#"{ "name": "lib", "version": "1.0.0", "exports": "./src/main.ts" }"#);
        let public = (
            "src/main.ts",
            "export { persist } from './forward'\nimport { persist } from './forward'\nexport function start() {\n  return persist('a')\n}\n",
        );
        let (_, rules, moves) = self::moves(&[library, forward, public, store]);
        assert!(rules.contains(&"pure-forwarder".to_string()) && of(&moves, MoveKind::Inline).is_empty(), "{rules:?}: {moves:?}");
    }

    #[test]
    fn a_copy_goes_where_importing_it_closes_no_cycle() {
        let body = "  const parts = key.split(':')\n  const head = parts[0] ?? ''\n  const tail = parts.slice(1).join(':')\n  const left = head.trim().toLowerCase()\n  const right = tail.trim().toUpperCase()\n  return `${left}/${right}`\n";
        let a = format!(
            "import {{ fromB }} from './b'\nexport function fromA(key: string) {{\n{body}}}\nexport const both = () => fromB('x')\n"
        );
        let b = format!("export function fromB(key: string) {{\n{body}}}\n");
        let main = ("src/main.ts", "import { both, fromA } from './a'\nconsole.log(both(), fromA('y'))\n");
        let (_, rules, moves) = moves(&[APP, ("src/a.ts", &a), ("src/b.ts", &b), main]);
        let extracts = of(&moves, MoveKind::Extract);
        let [extract] = extracts[..] else { panic!("{rules:?}: {moves:?}") };
        assert_eq!(steps(extract), ["keep one copy of the 2 as a function in src/b.ts", "call it at src/a.ts:3", "call it at src/b.ts:2"]);
    }

    #[test]
    fn a_repeated_union_is_kept_once() {
        let a = ("src/a.ts", "export type Status = 'open' | 'done' | 'gone'\nexport const a: Status = 'open'\n");
        let b = ("src/b.ts", "export type State = 'open' | 'done' | 'gone'\nexport const b: State = 'done'\n");
        let main = ("src/main.ts", "import { a } from './a'\nimport { b } from './b'\nconsole.log(a, b)\n");
        let (_, rules, moves) = moves(&[APP, a, b, main]);
        let extracts = of(&moves, MoveKind::Extract);
        let [extract] = extracts[..] else { panic!("{rules:?}: {moves:?}") };
        assert_eq!(
            steps(extract),
            ["keep the type at src/a.ts:1 and export it", "import it in place of the copy at src/b.ts:1 (as `State`)"]
        );
    }
}
