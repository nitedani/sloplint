//! The causal finding graph: each reported finding linked to the declarations it is about, by
//! typed relations read from facts, and the clusters those links form.

use super::{Board, Cluster, Link, PlanCx, Relation};
use crate::finding::{Finding, MODULE_ANCHOR, Span};
use crate::model::{DeclId, ExportSource, FileFacts, FileId, FunctionId, Program, Resolution, TypeRef, Uses};
use crate::rules::Category;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

/// Every finding of every rule, linked by each relation whose fact lies where the finding is: a
/// cast, call or member read inside an expression-sized finding, a parameter's type for a finding
/// on a signature, a witness in another file, a clone member, a runtime cycle. Sorted, unique.
pub fn links(board: &Board, cx: &PlanCx) -> Vec<Link> {
    let program = cx.program;
    let decls = Decls::new(program);
    let cyclic = cyclic_roots(board, &decls);
    // Per file, each clone member's span and the declaration of its class's first member.
    let mut shapes: BTreeMap<FileId, Vec<(Span, DeclId)>> = BTreeMap::new();
    for class in &program.clones {
        let Some(root) = decls.function(class.members[0].function) else { continue };
        for member in &class.members {
            shapes.entry(program.calls.functions[member.function].0).or_default().push((member.span, root));
        }
    }
    let mut out: BTreeSet<(usize, Relation, DeclId)> = BTreeSet::new();
    for (index, reported) in cx.reported.iter().enumerate() {
        let finding = &reported.finding;
        let Some(file) = program.file(&finding.path) else { continue };
        let mut link = |relation: Relation, root: Option<DeclId>| {
            if let Some(root) = root {
                out.insert((index, relation, root));
            }
        };
        let text = program.snapshot.text(&finding.path).map_or("", AsRef::as_ref);
        let on = decls.around(file, finding.span);
        link(Relation::On, on);
        for (relation, root) in witnessed(&decls, finding, file) {
            link(relation, Some(root));
        }
        // Each declaration a flow finding's trace passes through, from its source to its sink.
        for step in &finding.trace {
            let passes = program.file(&step.path).and_then(|f| decls.around(f, step.span)).filter(|d| Some(*d) != on);
            link(Relation::Flows, passes);
        }
        let category = finding.rule.rule().category;
        // A finding on the module itself: on an import, or on the whole file.
        if category == Category::Architecture && finding.anchor == MODULE_ANCHOR && decls.around(file, finding.span).is_none() {
            link(Relation::InCycle, cyclic.get(&file).copied());
        }
        for (span, root) in shapes.get(&file).into_iter().flatten() {
            if about(text, finding.span, *span) {
                link(Relation::SameShape, Some(*root));
            }
        }
        let function = program.function_at(&finding.path, finding.span);
        if let Some(function) = function {
            for root in taken(&decls, file, function, finding) {
                link(Relation::Takes, Some(root));
            }
        }
        if !expression_sized(&decls, file, function, finding) {
            continue;
        }
        let facts = &program.files[file];
        for cast in facts.casts.iter().filter(|c| about(text, finding.span, c.span)) {
            link(Relation::CastsTo, decls.type_ref(file, &cast.target));
        }
        for escape in facts.seams.escapes.iter().filter(|e| about(text, finding.span, e.span)) {
            for read in &escape.reads {
                link(Relation::CastsTo, decls.type_ref(file, read));
            }
        }
        for (read, receiver) in facts.member_reads.iter().zip(&program.receiver_types[file]) {
            if let Some((declaring, index)) = receiver.filter(|_| about(text, finding.span, read.span)) {
                link(Relation::ReadsField, decls.type_decl(declaring, index));
            }
        }
        let Some(function) = function else { continue };
        let calls = program.function(function).calls.iter().zip(&program.calls.targets[function]);
        for (_, target) in calls.filter(|(c, _)| about(text, finding.span, c.span)) {
            link(Relation::Calls, target.and_then(|t| decls.function(t)));
        }
    }
    out.into_iter().map(|(finding, relation, root)| Link { finding, relation, root }).collect()
}

/// Root declarations with three or more findings from two or more files through one causal relation.
pub fn clusters(cx: &PlanCx, links: &[Link]) -> Vec<Cluster> {
    let mut groups: BTreeMap<(DeclId, Relation), BTreeSet<usize>> = BTreeMap::new();
    for link in links.iter().filter(|l| l.relation != Relation::On) {
        groups.entry((link.root, link.relation)).or_default().insert(link.finding);
    }
    let mut out: Vec<Cluster> = groups
        .into_iter()
        .filter_map(|((root, relation), findings)| {
            let files: BTreeSet<_> = findings.iter().map(|f| &cx.reported[*f].finding.path).collect();
            let files = files.len() as u32;
            (findings.len() >= 3 && files >= 2).then(|| Cluster { root, relation, findings: findings.into_iter().collect(), files })
        })
        .collect();
    out.sort_by(|a, b| {
        let impact = b.files.cmp(&a.files).then(b.findings.len().cmp(&a.findings.len()));
        impact.then(a.root.cmp(&b.root)).then(a.relation.cmp(&b.relation))
    });
    out
}

/// A fact the finding is about: one it starts or ends with, inside it or around it, or any
/// inside a finding of one line. A block's finding is not about each call or cast in it.
fn about(text: &str, finding: Span, fact: Span) -> bool {
    let one_line = text.get(finding.start as usize..finding.end as usize).is_some_and(|t| !t.contains('\n'));
    let inside = finding.contains(fact) && (fact.start == finding.start || fact.end == finding.end || one_line);
    inside || (fact.contains(finding) && fact.start == finding.start)
}

/// A finding on an expression, not on a whole function, declaration or file.
fn expression_sized(decls: &Decls, file: FileId, function: Option<FunctionId>, finding: &Finding) -> bool {
    let span = finding.span;
    if span.start == span.end {
        return false;
    }
    match function {
        Some(function) => decls.program.function(function).span != span,
        None => !decls.of(file).any(|d| span.contains(decls.decl(d).span)),
    }
}

/// The declarations the types of a function's parameters name, for a finding on the whole
/// function or on its signature, before its body: the parameters its message names in backticks,
/// or for a rule on signatures, every parameter.
fn taken(decls: &Decls, file: FileId, function: FunctionId, finding: &Finding) -> Vec<DeclId> {
    let program = decls.program;
    let facts = &program.files[file];
    let index = program.calls.functions[function].1;
    let f = &facts.functions[index];
    let nested = facts.functions.iter().filter(|g| g.parent == Some(index)).map(|g| g.span.start);
    let body = f.elements.iter().map(|e| e.span.start).chain(f.calls.iter().map(|c| c.span.start));
    let body = body.chain(f.writes.iter().map(|w| w.span.start)).chain(nested).min().unwrap_or(f.span.end);
    if finding.span != f.span && !(f.span.contains(finding.span) && finding.span.end <= body) {
        return Vec::new();
    }
    let named = |p: &&crate::model::Param| p.name.as_ref().is_some_and(|n| finding.message.contains(&format!("`{n}`")));
    let mut params: Vec<&crate::model::Param> = f.params.iter().filter(named).collect();
    if params.is_empty() && finding.rule.rule().category == Category::Contracts {
        params = f.params.iter().collect();
    }
    let types = params.into_iter().flat_map(|p| p.type_text.iter()).flat_map(|t| identifiers(t));
    let mut out: Vec<DeclId> = types.filter_map(|name| decls.named_here(file, name)).collect();
    out.sort_unstable();
    out.dedup();
    out
}

/// The names a type as written refers to; of `ns.Type`, the namespace.
fn identifiers(text: &str) -> impl Iterator<Item = &str> {
    let words = text.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '$' || c == '.'));
    words.filter_map(|w| w.split('.').next()).filter(|w| w.starts_with(|c: char| c.is_alphabetic() || c == '_' || c == '$'))
}

/// Links read from the finding's witnesses in other files: the declaration around each one, or
/// for a witness that names a whole file, the declaration there that changed most often.
fn witnessed(decls: &Decls, finding: &Finding, file: FileId) -> Vec<(Relation, DeclId)> {
    let program = decls.program;
    let mut out = Vec::new();
    for witness in &finding.witness {
        let Some(other) = program.file(&witness.path).filter(|f| *f != file) else { continue };
        if witness.span.start < witness.span.end {
            out.extend(decls.around(other, witness.span).map(|d| (Relation::Cites, d)));
            continue;
        }
        let lineages = program.evolution.lineages.get(other).into_iter().flatten();
        let changed = lineages.filter_map(|l| Some((l.steps.len(), decls.around(other, l.span)?)));
        if let Some((_, root)) = changed.max_by(|a, b| a.0.cmp(&b.0).then(b.1.cmp(&a.1))) {
            out.push((Relation::CoChange, root));
        }
    }
    out
}

/// Per file inside a runtime cycle of the Board, the cycle's first declaration.
fn cyclic_roots(board: &Board, decls: &Decls) -> BTreeMap<FileId, DeclId> {
    let files = decls.program.files.len();
    let mut out = BTreeMap::new();
    for component in board.components() {
        let Some(root) = component.iter().flat_map(|m| board.members(*m).first().copied()).min() else { continue };
        out.extend(component.into_iter().filter(|m| *m < files).map(|m| (m, root)));
    }
    out
}

/// The program's declarations, found by position, name and export.
struct Decls<'p> {
    program: &'p Program,
    /// Per file, its first declaration.
    first: Vec<DeclId>,
}

impl<'p> Decls<'p> {
    fn new(program: &'p Program) -> Self {
        let decls = &program.symbols.decls;
        Decls { program, first: (0..=program.files.len()).map(|f| decls.partition_point(|(d, _)| *d < f)).collect() }
    }

    fn of(&self, file: FileId) -> Range<DeclId> {
        self.first[file]..self.first[file + 1]
    }

    fn decl(&self, decl: DeclId) -> &'p crate::model::TopDecl {
        let (file, index) = self.program.symbols.decls[decl];
        &self.program.files[file].decls[index]
    }

    /// The top-level declaration of `file` around a non-empty span.
    fn around(&self, file: FileId, span: Span) -> Option<DeclId> {
        (span.start < span.end).then(|| self.of(file).find(|d| self.decl(*d).span.contains(span))).flatten()
    }

    /// The declaration a name means in `file`: its own, or the one an import of that name reaches.
    fn named_here(&self, file: FileId, name: &str) -> Option<DeclId> {
        if let Some(own) = self.of(file).find(|d| self.decl(*d).names.iter().any(|n| n == name)) {
            return Some(own);
        }
        let facts = &self.program.files[file];
        let import = facts.imports.iter().position(|i| matches!(&i.uses, Uses::Names(names) if names.iter().any(|n| n.name == name)))?;
        self.imported(file, import, name, &mut BTreeSet::new())
    }

    fn type_ref(&self, file: FileId, reference: &TypeRef) -> Option<DeclId> {
        match &reference.import {
            Some((import, name)) => self.imported(file, *import, name, &mut BTreeSet::new()),
            None => self.of(file).find(|d| self.decl(*d).names.contains(&reference.name)),
        }
    }

    /// The declaration that import `import` of `file` names as `name`, through re-exports; `seen`
    /// holds the exports already followed, so a chain that loops ends.
    fn imported(&self, file: FileId, import: usize, name: &str, seen: &mut BTreeSet<(FileId, String)>) -> Option<DeclId> {
        let Resolution::File(path) = self.program.resolutions[file].get(import)? else { return None };
        let target = self.program.file(path)?;
        seen.insert((target, name.to_string())).then(|| self.exported(target, name, seen)).flatten()
    }

    fn exported(&self, file: FileId, name: &str, seen: &mut BTreeSet<(FileId, String)>) -> Option<DeclId> {
        let facts: &FileFacts = &self.program.files[file];
        if let Some((index, export)) = facts.exports.iter().enumerate().find(|(_, e)| e.name == name) {
            return match &export.source {
                ExportSource::Local { .. } => self.of(file).find(|d| self.decl(*d).exports.contains(&index)),
                ExportSource::Reexport { import, name } => self.imported(file, *import, name, seen),
                ExportSource::Namespace { .. } => None,
            };
        }
        facts.stars.iter().find_map(|star| self.imported(file, *star, name, seen))
    }

    /// The declaration a function is, or is written in.
    fn function(&self, function: FunctionId) -> Option<DeclId> {
        let (file, index) = self.program.calls.functions[function];
        let own = self.of(file).find(|d| self.decl(*d).function == Some(index));
        own.or_else(|| self.around(file, self.program.files[file].functions[index].span))
    }

    fn type_decl(&self, file: FileId, index: usize) -> Option<DeclId> {
        let own = self.of(file).find(|d| self.decl(*d).type_decl == Some(index));
        own.or_else(|| self.around(file, self.program.files[file].types[index].span))
    }
}

#[cfg(test)]
mod tests {
    use super::{clusters, links};
    use crate::config::{Filters, Policy};
    use crate::diff::{self, Reported};
    use crate::model::{DeclId, Program};
    use crate::plan::{Board, Cluster, Link, PlanCx, Relation};
    use crate::snapshot::Snapshot;
    use crate::targets::Targets;

    /// The program of `files` and its findings of `rule`, as reported.
    fn analyze(files: &[(&str, &str)], rule: &str) -> (Program, Vec<Reported>) {
        let snapshot = Snapshot::from_texts(files);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let analysis = crate::program::analyze(&snapshot, &policy).unwrap();
        let findings = analysis.findings.into_iter().filter(|f| f.rule.name() == rule).collect();
        let reported = diff::full_scan(&analysis.program, findings, &policy);
        (analysis.program, reported)
    }

    fn graph(program: &Program, reported: &[Reported]) -> (Vec<Link>, Vec<Cluster>) {
        let targets = Targets { list: Vec::new(), of: Vec::new(), health: None };
        let policy = Policy::load(&program.snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let cx = PlanCx { program, policy: &policy, reported, targets: &targets, budget: crate::plan::Budget::unlimited() };
        let links = links(&Board::new(program), &cx);
        let clusters = clusters(&cx, &links);
        (links, clusters)
    }

    fn decl(program: &Program, path: &str, name: &str) -> DeclId {
        let symbols = &program.symbols;
        let found = (0..symbols.decls.len()).find(|d| {
            let (file, index) = symbols.decls[*d];
            program.files[file].path.as_str() == path && program.files[file].decls[index].names.iter().any(|n| n == name)
        });
        found.unwrap()
    }

    /// `(finding, root)` of each link through `relation`.
    fn rooted(links: &[Link], relation: Relation) -> Vec<(usize, DeclId)> {
        links.iter().filter(|l| l.relation == relation).map(|l| (l.finding, l.root)).collect()
    }

    fn shape(cluster: &Cluster) -> (DeclId, Relation, Vec<usize>, u32) {
        (cluster.root, cluster.relation, cluster.findings.clone(), cluster.files)
    }

    const SPAWN: (&str, &str) = ("src/spawn.ts", "export interface Spawn {\n  kill(): void\n}\n");

    fn caster(name: &str) -> String {
        format!("import type {{ Spawn }} from './spawn'\n\nexport function {name}(x: unknown) {{\n  return x as unknown as Spawn\n}}\n")
    }

    #[test]
    fn casts_to_one_type_from_three_files_form_one_cluster_at_the_type() {
        let (a, b, c) = (caster("a"), caster("b"), caster("c"));
        let (program, reported) = analyze(&[SPAWN, ("src/a.ts", &a), ("src/b.ts", &b), ("src/c.ts", &c)], "double-cast");
        let spawn = decl(&program, "src/spawn.ts", "Spawn");
        let (links, clusters) = graph(&program, &reported);
        assert_eq!(rooted(&links, Relation::CastsTo), [(0, spawn), (1, spawn), (2, spawn)]);
        assert_eq!(clusters.iter().map(shape).collect::<Vec<_>>(), [(spawn, Relation::CastsTo, vec![0, 1, 2], 3)]);
    }

    #[test]
    fn three_findings_in_one_file_form_no_cluster() {
        let one = format!(
            "{}export const b = (x: unknown) => x as unknown as Spawn\nexport const c = (x: unknown) => x as unknown as Spawn\n",
            caster("a")
        );
        let (program, reported) = analyze(&[SPAWN, ("src/a.ts", &one)], "double-cast");
        let spawn = decl(&program, "src/spawn.ts", "Spawn");
        let (links, clusters) = graph(&program, &reported);
        assert_eq!(rooted(&links, Relation::CastsTo), [(0, spawn), (1, spawn), (2, spawn)]);
        assert!(clusters.is_empty());
    }

    #[test]
    fn a_signature_finding_takes_the_types_its_parameters_name() {
        let runner = ("src/runner.ts", "export type Runner = (args: string[]) => string\n");
        let open = |name: &str| {
            format!(
                "export function {name}(run: Runner | undefined, a: string, b: string, c: string, d: string) {{\n  return run?.([a, b, c, d])\n}}\n"
            )
        };
        let p = format!("import type {{ Runner }} from './runner'\n\n{}{}", open("open"), open("close"));
        let q = format!("import type {{ Runner }} from './runner'\n\n{}", open("push"));
        let (program, reported) = analyze(&[runner, ("src/p.ts", &p), ("src/q.ts", &q)], "too-many-positional");
        let root = decl(&program, "src/runner.ts", "Runner");
        let (links, clusters) = graph(&program, &reported);
        assert_eq!(rooted(&links, Relation::Takes), [(0, root), (1, root), (2, root)]);
        assert_eq!(clusters.iter().map(shape).collect::<Vec<_>>(), [(root, Relation::Takes, vec![0, 1, 2], 2)]);
    }

    #[test]
    fn a_finding_on_a_call_links_the_function_called_and_one_on_a_member_read_the_type_read() {
        let flags = ("src/flags.ts", "export function configure(a: boolean, b: boolean) {\n  return a && b\n}\n");
        let box_ = ("src/box.ts", "export class Box {\n  size?: number\n}\n");
        let user = "import { configure } from './flags'\nimport { Box } from './box'\n\n\
            export const run = () => configure(true, false)\n\
            export function area(box: Box) {\n  return box.size! * 2\n}\n";
        let (program, calls) = analyze(&[flags, box_, ("src/use.ts", user)], "boolean-positional-args");
        assert_eq!(rooted(&graph(&program, &calls).0, Relation::Calls), [(0, decl(&program, "src/flags.ts", "configure"))]);
        let block = "import { configure } from './flags'\n\nexport function pick(x: boolean) {\n  let out = 0\n  if (x) {\n    return configure(x, x)\n  } else {\n    const doubled = Number(x) * 2\n    out = doubled\n  }\n  return out\n}\n";
        let (program, blocks) = analyze(&[flags, ("src/block.ts", block)], "else-after-exit");
        assert_eq!(
            (blocks.len(), rooted(&graph(&program, &blocks).0, Relation::Calls)),
            (1, vec![]),
            "a block is not about the calls in it"
        );
        let (program, reads) = analyze(&[flags, box_, ("src/use.ts", user)], "non-null-assertion");
        assert_eq!(rooted(&graph(&program, &reads).0, Relation::ReadsField), [(0, decl(&program, "src/box.ts", "Box"))]);
    }

    #[test]
    fn flow_findings_whose_traces_pass_one_helper_cluster_at_the_helper() {
        let parse = (
            "src/parse.ts",
            "const PARAMETER = /;\\s*([^;=\\s]+)\\s*=\\s*([^\";]*?)\\s*(?=;|$)/g\n\n\
            export function parse(value: string) {\n  return [...value.matchAll(PARAMETER)].length\n}\n",
        );
        let route = |path: &str| {
            format!(
                "import express from 'express'\nimport {{ parse }} from './parse'\n\nconst app = express()\n\
                app.get('/{path}', (req, res) => {{\n  res.send(String(parse(String(req.query.type))))\n}})\n"
            )
        };
        let (a, b, c) = (route("a"), route("b"), route("c"));
        let (program, reported) = analyze(&[parse, ("src/a.ts", &a), ("src/b.ts", &b), ("src/c.ts", &c)], "catastrophic-regex");
        let helper = decl(&program, "src/parse.ts", "parse");
        let (links, clusters) = graph(&program, &reported);
        assert_eq!(rooted(&links, Relation::Flows), [(0, helper), (1, helper), (2, helper)]);
        let flows = clusters.iter().filter(|c| c.relation == Relation::Flows).map(shape).collect::<Vec<_>>();
        assert_eq!(flows, [(helper, Relation::Flows, vec![0, 1, 2], 3)]);
    }

    #[test]
    fn a_cycle_finding_links_its_component_and_a_clone_its_class_and_the_twin_it_cites() {
        let cycle = [
            ("src/a.ts", "import { y } from './b'\nexport const z = 1\nexport const x = () => y\n"),
            ("src/b.ts", "import { z } from './a'\nexport const y = () => z\n"),
        ];
        let (program, reported) = analyze(&cycle, "module-cycle");
        assert_eq!(rooted(&graph(&program, &reported).0, Relation::InCycle), [(0, decl(&program, "src/a.ts", "z"))]);
        let body = "(items: number[]) {\n  let total = 0\n  for (const item of items) {\n    total += item * 2\n  }\n  const mean = total / items.length\n  \
            if (mean > 10) {\n    console.log(mean)\n  }\n  const rounded = Math.round(mean)\n  return rounded + total\n}\n";
        let (one, two) = (format!("export function sum{body}"), format!("export function twin{body}"));
        let (program, reported) = analyze(&[("src/one.ts", &one), ("src/two.ts", &two)], "duplicate-code");
        let (sum, twin) = (decl(&program, "src/one.ts", "sum"), decl(&program, "src/two.ts", "twin"));
        let (links, _) = graph(&program, &reported);
        assert_eq!((rooted(&links, Relation::SameShape), rooted(&links, Relation::Cites)), (vec![(0, sum)], vec![(0, twin)]));
    }
}
