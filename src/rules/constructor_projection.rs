//! Whole-program rule (`duplicate-constructor-projection`) for repeated constructor calls across
//! 3+ source files in the same package that build the same resolved class with the same ordered
//! object-literal key projection while each caller keeps its own argument expressions.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{ConstructorCalleeOrigin, ExportSource, FileId, FileKind, ImportKind, Program, Resolution, Uses};
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "duplicate-constructor-projection",
    summary: "Three or more source files construct the same class with the same ordered object-literal key projection",
    help: "extract one shared factory helper beside the class (re-exported by name through any internal barrel) while keeping each caller's default expressions at the call site",
    profile: None,
    priority: Priority::P3,
    category: Category::Duplication,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

const MIN_DISTINCT_FILES: usize = 3;

/// One resolved member site participating in a constructor-projection family.
#[derive(Clone, Debug)]
pub struct ProjectionMember {
    pub file: FileId,
    pub site_index: usize,
    /// Ordered internal barrel hops `(barrel_file, next_target_file)` from the caller's import target
    /// to `decl_file`. Empty when the caller imports `decl_file` directly or is `decl_file`.
    pub barrel_hops: Vec<(FileId, FileId)>,
}

/// One proven multi-file family of repeated `new C({ k1: E1, ... }, M1, ...)` constructions.
#[derive(Clone, Debug)]
pub struct ConstructorProjectionFamily {
    pub decl_file: FileId,
    pub class_index: usize,
    pub class_name: String,
    pub keys: Vec<String>,
    pub extra_arity: usize,
    /// All participating sites across `>= 3` distinct source files, sorted by `(path, span.start)`.
    pub members: Vec<ProjectionMember>,
    /// Distinct internal barrel hops `(barrel_file, next_target_file)` needing a direct named re-export.
    pub barrel_reexports: Vec<(FileId, FileId)>,
}

#[derive(Clone, Debug)]
struct ResolvedClassTarget {
    decl_file: FileId,
    class_index: usize,
    barrel_hops: Vec<(FileId, FileId)>,
}

enum ResolveOutcome {
    Resolved(ResolvedClassTarget),
    Ambiguous,
    Unresolved,
}

/// Detect all provably shareable constructor-projection families across `program`.
pub fn detect(program: &Program) -> Vec<ConstructorProjectionFamily> {
    let observable = observable_namespace_files(program);
    let runtime_adj = runtime_adjacency(program);

    type GroupKey = (String, FileId, usize, Vec<String>, usize);
    let mut groups: BTreeMap<GroupKey, Vec<ProjectionMember>> = BTreeMap::new();

    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source || !facts.parsed {
            continue;
        }
        let cp = &facts.constructor_projection;
        if cp.sites.is_empty() || cp.has_reflection_hazard {
            continue;
        }
        let pkg_dir = package_dir(program, file);

        for (site_index, site) in cp.sites.iter().enumerate() {
            let ResolveOutcome::Resolved(target) = resolve_site_target(program, file, &site.callee_origin) else {
                continue;
            };
            // Keep everything inside one package and never widen public entry points or observable namespaces.
            if package_dir(program, target.decl_file) != pkg_dir {
                continue;
            }
            if observable.contains(&target.decl_file) {
                continue;
            }
            if target.barrel_hops.iter().any(|&(b, _)| package_dir(program, b) != pkg_dir || observable.contains(&b)) {
                continue;
            }
            if program.files[target.decl_file].constructor_projection.has_reflection_hazard {
                continue;
            }
            if target.barrel_hops.iter().any(|&(b, _)| program.files[b].constructor_projection.has_reflection_hazard) {
                continue;
            }

            let cls = &program.files[target.decl_file].constructor_projection.classes[target.class_index];
            if !is_eligible_class(cls) {
                continue;
            }

            // Guarantee TDZ-free stable constructor binding and cycle-free module initialization order.
            if in_runtime_cycle(&runtime_adj, target.decl_file) {
                continue;
            }
            if target.barrel_hops.iter().any(|&(b, _)| in_runtime_cycle(&runtime_adj, b)) {
                continue;
            }
            if file != target.decl_file && reaches_in(&runtime_adj, target.decl_file, file) {
                continue;
            }
            if target.barrel_hops.iter().any(|&(b, _)| file != b && reaches_in(&runtime_adj, b, file)) {
                continue;
            }

            let key = (pkg_dir.clone(), target.decl_file, target.class_index, site.keys.clone(), site.extra_args.len());
            groups.entry(key).or_default().push(ProjectionMember { file, site_index, barrel_hops: target.barrel_hops });
        }
    }

    let mut families = Vec::new();
    for ((_, decl_file, class_index, keys, extra_arity), mut members) in groups {
        let distinct_files: BTreeSet<FileId> = members.iter().map(|m| m.file).collect();
        if distinct_files.len() < MIN_DISTINCT_FILES {
            continue;
        }
        members.sort_by(|a, b| {
            let pa = program.files[a.file].path.as_str();
            let pb = program.files[b.file].path.as_str();
            let sa = program.files[a.file].constructor_projection.sites[a.site_index].new_span.0;
            let sb = program.files[b.file].constructor_projection.sites[b.site_index].new_span.0;
            (pa, sa).cmp(&(pb, sb))
        });

        let mut barrel_set: BTreeSet<(FileId, FileId)> = BTreeSet::new();
        for m in &members {
            for &hop in &m.barrel_hops {
                barrel_set.insert(hop);
            }
        }
        // Reject if one barrel would need to re-export the same helper from two different targets.
        let mut by_barrel: BTreeMap<FileId, FileId> = BTreeMap::new();
        let mut barrel_conflict = false;
        for &(barrel, next) in &barrel_set {
            if let Some(&prev) = by_barrel.get(&barrel)
                && prev != next
            {
                barrel_conflict = true;
                break;
            }
            by_barrel.insert(barrel, next);
        }
        if barrel_conflict {
            continue;
        }

        let class_name = program.files[decl_file].constructor_projection.classes[class_index].name.clone();
        families.push(ConstructorProjectionFamily {
            decl_file,
            class_index,
            class_name,
            keys,
            extra_arity,
            members,
            barrel_reexports: barrel_set.into_iter().collect(),
        });
    }

    families.sort_by(|a, b| {
        let pa = program.files[a.members[0].file].path.as_str();
        let pb = program.files[b.members[0].file].path.as_str();
        let sa = program.files[a.members[0].file].constructor_projection.sites[a.members[0].site_index].new_span.0;
        let sb = program.files[b.members[0].file].constructor_projection.sites[b.members[0].site_index].new_span.0;
        (pa, sa, &a.class_name, &a.keys, a.extra_arity).cmp(&(pb, sb, &b.class_name, &b.keys, b.extra_arity))
    });
    families
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    for family in detect(program) {
        let primary = &family.members[0];
        let primary_facts = &program.files[primary.file];
        let primary_site = &primary_facts.constructor_projection.sites[primary.site_index];
        let decl_path = &program.files[family.decl_file].path;
        let distinct_files: BTreeSet<FileId> = family.members.iter().map(|m| m.file).collect();
        let extra_suffix = if family.extra_arity == 0 {
            String::new()
        } else if family.extra_arity == 1 {
            ", arg".to_string()
        } else {
            format!(", +{} args", family.extra_arity)
        };
        let keys_joined = family.keys.join(", ");
        let message = format!(
            "{} files repeat `new {}({{ {keys_joined} }}{extra_suffix})` with the same ordered option keys",
            distinct_files.len(),
            family.class_name,
        );
        let subject = format!("{}::{}::({keys_joined})+{}", decl_path.as_str(), family.class_name, family.extra_arity);
        let mut finding = Finding::new(&RULE, &primary_facts.path, primary_site.span, &primary_site.anchor, &subject, message);
        finding.measure = (family.members.len() - 1) as u32;
        for sibling in &family.members[1..] {
            let sib_facts = &program.files[sibling.file];
            let sib_site = &sib_facts.constructor_projection.sites[sibling.site_index];
            finding.witness.push(Witness {
                path: sib_facts.path.clone(),
                span: sib_site.span,
                note: format!("matching `new {}({{ {keys_joined} }}{extra_suffix})`", family.class_name),
            });
        }
        out.push(finding);
    }
}

fn is_eligible_class(cls: &crate::model::ConstructorClassFact) -> bool {
    !cls.decorated && !cls.is_abstract && !cls.has_type_params && !cls.is_reassigned && !cls.has_constructor_overloads
}

fn package_dir(program: &Program, file: FileId) -> String {
    program.workspace.package_of(&program.files[file].path).map_or_else(String::new, |p| p.dir.clone())
}

fn resolve_site_target(program: &Program, file: FileId, origin: &ConstructorCalleeOrigin) -> ResolveOutcome {
    match origin {
        ConstructorCalleeOrigin::LocalClass { class_name } => {
            let Some(class_index) = program.files[file].constructor_projection.classes.iter().position(|c| c.name == *class_name) else {
                return ResolveOutcome::Unresolved;
            };
            ResolveOutcome::Resolved(ResolvedClassTarget { decl_file: file, class_index, barrel_hops: Vec::new() })
        }
        ConstructorCalleeOrigin::Imported { import_index, imported_name, .. } => {
            let Some(Resolution::File(path)) = program.resolutions[file].get(*import_index) else {
                return ResolveOutcome::Unresolved;
            };
            let Some(target) = program.file(path) else {
                return ResolveOutcome::Unresolved;
            };
            let mut visited = BTreeSet::new();
            resolve_export_in_file(program, target, imported_name, &mut visited)
        }
    }
}

fn resolve_export_in_file(program: &Program, file: FileId, export_name: &str, visited: &mut BTreeSet<(FileId, String)>) -> ResolveOutcome {
    if !visited.insert((file, export_name.to_string())) {
        return ResolveOutcome::Unresolved;
    }
    let facts = &program.files[file];
    if facts.kind != FileKind::Source || !facts.parsed {
        return ResolveOutcome::Unresolved;
    }

    // 1. Direct named/default value exports on `file`.
    let direct: Vec<&crate::model::Export> = facts.exports.iter().filter(|e| !e.type_only && e.name == export_name).collect();
    if direct.len() > 1 {
        return ResolveOutcome::Ambiguous;
    }
    if let [exp] = direct.as_slice() {
        return match &exp.source {
            ExportSource::Local { .. } => {
                let local_name = facts
                    .constructor_projection
                    .local_value_exports
                    .iter()
                    .find(|(exported, _)| exported == export_name)
                    .map_or(export_name, |(_, local)| local.as_str());
                let Some(class_index) = facts.constructor_projection.classes.iter().position(|c| c.name == local_name) else {
                    return ResolveOutcome::Unresolved;
                };
                ResolveOutcome::Resolved(ResolvedClassTarget { decl_file: file, class_index, barrel_hops: Vec::new() })
            }
            ExportSource::Reexport { import, name } => {
                let Some(Resolution::File(path)) = program.resolutions[file].get(*import) else {
                    return ResolveOutcome::Unresolved;
                };
                let Some(next_file) = program.file(path) else {
                    return ResolveOutcome::Unresolved;
                };
                match resolve_export_in_file(program, next_file, name, visited) {
                    ResolveOutcome::Resolved(mut resolved) => {
                        resolved.barrel_hops.insert(0, (file, next_file));
                        ResolveOutcome::Resolved(resolved)
                    }
                    other => other,
                }
            }
            ExportSource::Namespace { .. } => ResolveOutcome::Unresolved,
        };
    }

    // 2. Wildcard `export * from '...'`: resolve every star target and reject ambiguity (> 1 hit).
    let mut found: Option<ResolvedClassTarget> = None;
    for &star_idx in &facts.stars {
        if facts.imports[star_idx].type_only {
            continue;
        }
        let Some(Resolution::File(path)) = program.resolutions[file].get(star_idx) else {
            continue;
        };
        let Some(next_file) = program.file(path) else {
            continue;
        };
        let mut branch_visited = visited.clone();
        match resolve_export_in_file(program, next_file, export_name, &mut branch_visited) {
            ResolveOutcome::Ambiguous => return ResolveOutcome::Ambiguous,
            ResolveOutcome::Resolved(mut resolved) => {
                resolved.barrel_hops.insert(0, (file, next_file));
                if found.is_some() {
                    return ResolveOutcome::Ambiguous;
                }
                found = Some(resolved);
            }
            ResolveOutcome::Unresolved => {}
        }
    }

    match found {
        Some(resolved) => ResolveOutcome::Resolved(resolved),
        None => ResolveOutcome::Unresolved,
    }
}

/// Every file whose export surface cannot be widened safely:
/// - public entry points (`program.roots`) and files transitively `export *`'d by them,
/// - any file whose module namespace is enumerated, escaped, `export * as ns`'d, or dynamically loaded,
/// - and any file transitively `export *`'d by an observable-namespace file.
fn observable_namespace_files(program: &Program) -> BTreeSet<FileId> {
    let mut observable = program.roots.clone();
    for (file, facts) in program.files.iter().enumerate() {
        for (imp_idx, imp) in facts.imports.iter().enumerate() {
            let Some(Resolution::File(path)) = program.resolutions[file].get(imp_idx) else { continue };
            let Some(target) = program.file(path) else { continue };
            if matches!(imp.uses, Uses::All { type_only: false })
                || facts.constructor_projection.namespace_enumerated_imports.contains(&imp_idx)
            {
                observable.insert(target);
            }
        }
        for exp in &facts.exports {
            if !exp.type_only
                && let ExportSource::Namespace { import } = &exp.source
                && let Some(Resolution::File(path)) = program.resolutions[file].get(*import)
                && let Some(target) = program.file(path)
            {
                observable.insert(target);
            }
        }
    }

    // Propagate through `export * from` edges so widening an inner module cannot leak into
    // an outer observable namespace or public entry point.
    let mut stack: Vec<FileId> = observable.iter().copied().collect();
    while let Some(file) = stack.pop() {
        for &star_idx in &program.files[file].stars {
            if program.files[file].imports[star_idx].type_only {
                continue;
            }
            if let Some(target) = program.imports.target(file, star_idx)
                && observable.insert(target)
            {
                stack.push(target);
            }
        }
    }
    observable
}

fn runtime_adjacency(program: &Program) -> Vec<Vec<FileId>> {
    let mut adj = vec![Vec::new(); program.files.len()];
    for (file, facts) in program.files.iter().enumerate() {
        for (imp_idx, imp) in facts.imports.iter().enumerate() {
            if imp.type_only || !matches!(imp.kind, ImportKind::Static | ImportKind::ReExport | ImportKind::Require) {
                continue;
            }
            if let Some(Resolution::File(path)) = program.resolutions[file].get(imp_idx)
                && let Some(target) = program.file(path)
            {
                adj[file].push(target);
            }
        }
        adj[file].sort_unstable();
        adj[file].dedup();
    }
    adj
}

fn in_runtime_cycle(adj: &[Vec<FileId>], start: FileId) -> bool {
    reaches_in(adj, start, start)
}

fn reaches_in(adj: &[Vec<FileId>], start: FileId, goal: FileId) -> bool {
    let mut stack = adj[start].clone();
    let mut visited = BTreeSet::new();
    while let Some(cur) = stack.pop() {
        if cur == goal {
            return true;
        }
        if visited.insert(cur) {
            stack.extend(adj[cur].iter().copied());
        }
    }
    false
}
