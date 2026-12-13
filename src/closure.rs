//! What closed each base finding the head no longer has: a fix, a mask over the same code, or the
//! same code moved into helpers. A masked or relocated finding is reported again under its own
//! rule and priority, so hiding or splitting code cannot pass the gate a real fix has to pass.

use crate::correspondence::Correspondence;
use crate::finding::{Finding, Key, Span, Status, Witness};
use crate::front::local::low_cohesion_module::module_lines;
use crate::model::{Element, FileFacts, FileId, FileKind, FunctionId, Mask, Program, RepoPath, Resolution};
use crate::plan::legality;
use std::collections::{BTreeMap, BTreeSet};
use std::mem::discriminant;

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

/// Above this many cells the alignment falls back to matching statements by hash alone.
const MAX_ALIGN_CELLS: usize = 1 << 22;

/// `closed` holds the base findings whose key the head lost and that no head finding inherited;
/// `places` goes from the base to the head.
pub fn audit(places: &Correspondence, closed: &[&Finding]) -> Audit {
    let mut cx = Cx { places, incoming: None };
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

struct Cx<'c, 'p> {
    places: &'c Correspondence<'p>,
    /// Per function of the head and of the base, its call sites in the whole program; built on first use.
    incoming: Option<(Vec<u32>, Vec<u32>)>,
}

impl Cx<'_, '_> {
    /// `Ok` with the finding placed at the head when a mask replaced its statement; `Err` with
    /// whether its function was rewritten otherwise.
    fn masked(&mut self, f: &Finding) -> Result<Finding, bool> {
        let (base, head) = (self.places.before(), self.places.after());
        let rule = f.rule.name();
        let mut around = base.function_at(&f.path, f.span);
        while let Some(id) = around {
            let elements = &base.function(id).elements;
            let Some(i) = smallest_around(elements, f.span) else {
                around = base.function(id).parent.map(|parent| id - base.calls.functions[id].1 + parent);
                continue;
            };
            let image = self.places.function(id).ok_or(false)?;
            let head_elements = &head.function(image).elements;
            let (candidates, kept) = candidates(elements, head_elements, i);
            for j in candidates {
                if let Some(mask) = mask_over(rule, &elements[i], &head_elements[j]) {
                    let (path, anchor) = (head.function_path(image), &head.function(image).anchor);
                    return Ok(reopen_masked(f, path, head_elements[j].span, anchor, &mask, elements[i].span));
                }
            }
            return Err(kept * 2 < elements.len());
        }
        let path = self.places.file(&f.path).ok_or(false)?;
        let statements = &base.files[base.file(&f.path).ok_or(false)?].statements;
        let head_statements = &head.files[head.file(path).ok_or(false)?].statements;
        let i = smallest_around(statements, Span { end: f.span.start, ..f.span }).ok_or(false)?;
        for j in candidates(statements, head_statements, i).0 {
            if let Some(mask) = mask_over(rule, &statements[i], &head_statements[j]) {
                return Ok(reopen_masked(f, path, head_statements[j].span, &f.anchor, &mask, statements[i].span));
            }
        }
        Err(false)
    }

    fn incoming(&mut self, at_head: bool) -> &[u32] {
        let (head, base) = (self.places.after(), self.places.before());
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
        let (base, head) = (self.places.before(), self.places.after());
        let base_root = base.function_at(&f.path, f.span)?;
        let head_root = self.places.function(base_root)?;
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
        let (base, head) = (self.places.before(), self.places.after());
        let base_file = base.file(&f.path)?;
        let head_path = self.places.file(&f.path)?;
        let head_file = head.file(head_path)?;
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
                let added = self.places.origin_file(&facts.path).is_none() && facts.kind == FileKind::Source;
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
        let mut finding = reopen_relocated(f, head_path, f.span, &f.anchor, base_sum, &parts);
        for (&file, (_, n)) in members.iter().zip(&parts).skip(1) {
            let span = Span { start: 0, end: 0, line: 1, column: 1 };
            let note = format!("{n} code lines, imported only from this module");
            finding.witness.push(Witness { path: head.files[file].path.clone(), span, note });
        }
        Some((finding, base_sum))
    }
}

/// The head only relocated the base measure, and its helpers took a larger share of it.
fn kept(base_sum: u32, head_sum: u32, base_helpers: u32, head_helpers: u32) -> bool {
    base_sum > 0 && legality::relocates(head_sum, base_sum) && head_helpers > base_helpers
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
fn smallest_around(elements: &[Element], span: Span) -> Option<usize> {
    let holds = |e: &Element| !is_marker(e) && e.span.start <= span.start && span.end <= e.span.end;
    (0..elements.len()).filter(|&i| holds(&elements[i])).min_by_key(|&i| (elements[i].span.end - elements[i].span.start, i))
}

/// The element marks a place in a compound statement, such as its end.
fn is_marker(element: &Element) -> bool {
    element.span.start >= element.span.end
}

fn sorted_hashes(elements: &[Element]) -> Vec<u64> {
    let mut sorted: Vec<u64> = elements.iter().map(|e| e.hash).collect();
    sorted.sort_unstable();
    sorted
}

/// Per base element, the head element it aligns with: the longest common subsequence of hashes
/// after the common prefix and suffix. `None` when the rest is too large to align.
fn align(base: &[Element], head: &[Element]) -> Option<Vec<Option<usize>>> {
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

/// The head elements that may have replaced base element `i`, and how many base elements the head
/// kept. An aligned element is replaced by its match and the new elements around it, such as a
/// `try` wrapping it; any other by the new elements between its aligned neighbours.
fn candidates(base: &[Element], head: &[Element], i: usize) -> (Vec<usize>, usize) {
    let Some(matches) = align(base, head) else {
        let base_hashes: BTreeSet<u64> = base.iter().map(|e| e.hash).collect();
        let replaced =
            (0..head.len()).filter(|&j| !is_marker(&head[j]) && (!base_hashes.contains(&head[j].hash) || head[j].hash == base[i].hash));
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
    (replaced.into_iter().filter(|&j| !is_marker(&head[j])).collect(), kept)
}

/// The mask the head element adds over the base element, when nothing else in it changed.
fn mask_over(rule: &str, base: &Element, head: &Element) -> Option<String> {
    if base.bare != head.bare {
        return None;
    }
    let count =
        |masks: &[Mask], kind: &Mask| masks.iter().filter(|m| discriminant(*m) == discriminant(kind) && label(m, rule).is_some()).count();
    let added = head.masks.iter().find(|m| count(&head.masks, m) > count(&base.masks, m));
    added.and_then(|m| label(m, rule))
}

/// How `mask` reads in a message about a finding of `rule`; `None` for a directive naming other rules.
fn label(mask: &Mask, rule: &str) -> Option<String> {
    Some(match mask {
        Mask::Void => "`void`".to_string(),
        Mask::Cast(cast) => format!("`{cast}`"),
        Mask::NonNull => "a non-null `!`".to_string(),
        Mask::EmptyCatch { call: false } => "an empty `catch`".to_string(),
        Mask::EmptyCatch { call: true } => "an empty `.catch`".to_string(),
        Mask::TypeCheckOff(marker) => format!("`// {marker}`"),
        Mask::Suppression(rules) if rules.iter().any(|r| r == rule) => format!("`// slopzero-ignore {rule}`"),
        Mask::Suppression(_) => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::{MEASURED, mask_over};
    use crate::config::{Filters, Policy};
    use crate::front::FilePolicy;
    use crate::model::{Element, FileFacts, FileKind, JsxRuntime, Mask, RepoPath};
    use crate::rules::RULES;
    use crate::snapshot::Snapshot;

    fn facts(text: &str) -> FileFacts {
        let snapshot = Snapshot::from_texts(&[("src/a.ts", text)]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let file = FilePolicy { kind: FileKind::Source, jsx: JsxRuntime::Unknown, released: false, bin: false, policy: &policy };
        crate::front::facts(&RepoPath::new("src/a.ts"), text, &file).unwrap()
    }

    /// The first statement of a function whose body is `body`.
    fn statement(body: &str) -> Element {
        facts(&format!("async function run(user: any, row: any, ready: boolean) {{\n  {body}\n}}\n")).functions[0].elements[0].clone()
    }

    /// The masks `head` adds over `base`, when nothing else differs.
    fn added(base: &str, head: &str) -> Option<Vec<Mask>> {
        let (base, head) = (statement(base), statement(head));
        (base.bare == head.bare).then(|| head.masks[base.masks.len()..].to_vec())
    }

    #[test]
    fn each_mask_is_a_fact_of_its_statement() {
        let cast = |written: &str| Mask::Cast(written.to_string());
        assert_eq!(added("save()", "void save()"), Some(vec![Mask::Void]));
        assert_eq!(added("save()", "(save() as any)"), Some(vec![cast("as any")]));
        assert_eq!(added("use(row)", "use(row as unknown as Row<string>[])"), Some(vec![cast("as unknown as Row<string>[]")]));
        assert_eq!(added("use(row)", "use(<Row>row)"), Some(vec![cast("<Row>")]));
        assert_eq!(added("user.name.length", "user!.name!.length"), Some(vec![Mask::NonNull, Mask::NonNull]));
        assert_eq!(added("save()", "try { save() } catch (e) {}"), Some(vec![Mask::EmptyCatch { call: false }]));
        assert_eq!(added("save()", "save().catch(() => {})"), Some(vec![Mask::EmptyCatch { call: true }]));
        assert_eq!(added("save()", "save().catch(function (e) {})"), Some(vec![Mask::EmptyCatch { call: true }]));
        let label = mask_over("unsafe-argument", &statement("use(row)"), &statement("use(row as unknown as Row)"));
        assert_eq!(label.as_deref(), Some("`as unknown as Row`"));
    }

    #[test]
    fn a_change_beside_the_mask_is_no_mask() {
        assert_eq!(added("save()", "await save()"), None);
        assert_eq!(added("save()", "save().catch((e) => log(e))"), None);
        assert_eq!(added("save()", "try { save() } catch { report() }"), None);
        assert_eq!(added("save(1)", "void save(2)"), None, "a literal is part of the code");
        assert_eq!(added("if (!ready) stop()", "if (ready) stop()"), None, "a negation is not a non-null assertion");
        assert_eq!(added("let x: void = f()", "let x: void = f()"), Some(vec![]), "a `void` type is not the operator");
        assert_eq!(added("const modes = ['a', 'b']", "const modes = ['a', 'b'] as const"), Some(vec![]));
    }

    #[test]
    fn directives_name_the_rule_they_hide() {
        let suppressed = statement("// slopzero-ignore floating-promise: fire and forget\n  save()");
        assert_eq!(suppressed.masks, [Mask::Suppression(vec!["floating-promise".to_string()])]);
        let label = |rule: &str| mask_over(rule, &statement("save()"), &suppressed);
        assert_eq!(label("floating-promise").as_deref(), Some("`// slopzero-ignore floating-promise`"));
        assert_eq!(label("console-log"), None);
        let ignored = statement("// @ts-expect-error\n  save()");
        assert_eq!(ignored.masks, [Mask::TypeCheckOff("@ts-expect-error")]);
        assert_eq!(statement("save() // @ts-ignore").masks, [Mask::TypeCheckOff("@ts-ignore")]);
        let after_code = facts("function run() {\n  stop() // @ts-ignore\n  save()\n}\n").functions[0].elements[1].clone();
        assert_eq!(after_code.masks, [], "a directive after other code is that code's");
    }

    #[test]
    fn module_statements_carry_masks_without_function_bodies() {
        let statements = &facts("void save()\nexport function run() {\n  save() as any\n}\n").statements;
        assert_eq!(statements.iter().map(|s| s.masks.clone()).collect::<Vec<_>>(), [vec![Mask::Void], vec![]]);
    }

    #[test]
    fn measured_rules_exist() {
        for id in MEASURED {
            assert!(RULES.iter().any(|r| r.id == id), "{id} is no rule");
        }
    }
}
