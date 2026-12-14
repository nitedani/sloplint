//! Whole-program prover and rule (`duplicate-literal-catalog`) for string-literal union type
//! aliases that manually duplicate an immutable runtime catalog array in the same package.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{FileId, FileKind, LiteralCatalogFact, Program};
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "duplicate-literal-catalog",
    summary: "A string-literal union type alias repeats the exact set of literals already listed in an immutable runtime catalog array",
    help: "derive the known literal union from the catalog with `(typeof catalog)[number]` and import it with `import type`",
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

const MAX_LITERALS_PER_PACKAGE: usize = 4_096;
const MAX_ALIASES_PER_CATALOG: usize = 64;

/// How a matched union alias derives its known literal set from the catalog without widening
/// any public entry point or adding runtime imports.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DerivationPlan {
    /// Same file, reusing an existing local or exported `(typeof catalog)[number]` alias.
    SameFileExistingProjection { helper_name: String },
    /// Same file, projecting `(typeof catalog)[number]` directly.
    SameFileDirectProjection,
    /// Cross-file, importing an existing exported `(typeof catalog)[number]` alias via `import type`.
    CrossFileExistingProjection { helper_name: String },
    /// Cross-file, adding `export type <Helper> = (typeof <catalog>)[number]` in an internal
    /// catalog module and importing it via `import type`.
    CrossFileSynthesizeHelper,
    /// Cross-file where the catalog file is publicly exposed, but the catalog itself is already
    /// exported: `import type { <exported_name> }` and project `(typeof <local>)[number]`.
    CrossFileTypeofExportedCatalog { exported_name: String },
}

/// One proven match between a string-literal union alias and its owning immutable catalog.
#[derive(Clone, Debug)]
pub struct LiteralCatalogMatch {
    pub catalog_file: FileId,
    pub catalog_index: usize,
    pub alias_file: FileId,
    pub alias_index: usize,
    pub plan: DerivationPlan,
}

/// Detect all provably derivable `(catalog, union-alias)` matches across `program`.
pub fn detect(program: &Program) -> Vec<LiteralCatalogMatch> {
    let public_files = public_surface_files(program);

    // Group eligible TypeScript source files by package directory.
    let mut packages: BTreeMap<String, Vec<FileId>> = BTreeMap::new();
    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source || !facts.parsed {
            continue;
        }
        if facts.literal_catalog.catalogs.is_empty() && facts.literal_catalog.aliases.is_empty() {
            continue;
        }
        let pkg_dir = program.workspace.package_of(&facts.path).map_or_else(String::new, |p| p.dir.clone());
        packages.entry(pkg_dir).or_default().push(file);
    }

    let mut matches = Vec::new();
    for (pkg_dir, pkg_files) in packages {
        // Index immutable catalogs in this package by canonical sorted literal set (bounded at 4,096 literals).
        let mut by_literals: BTreeMap<Vec<String>, Vec<(FileId, usize)>> = BTreeMap::new();
        let mut indexed_literals = 0usize;
        for &file in &pkg_files {
            for (cat_idx, cat) in program.files[file].literal_catalog.catalogs.iter().enumerate() {
                if cat.unique_sorted.len() < 2 {
                    continue;
                }
                if indexed_literals + cat.literals.len() > MAX_LITERALS_PER_PACKAGE {
                    continue;
                }
                indexed_literals += cat.literals.len();
                by_literals.entry(cat.unique_sorted.clone()).or_default().push((file, cat_idx));
            }
        }
        if by_literals.is_empty() {
            continue;
        }

        // All files belonging to `pkg_dir` (including non-catalog files like providers/models)
        // for same-package import/co-consumer disambiguation.
        let pkg_file_set: BTreeSet<FileId> = (0..program.files.len())
            .filter(|&f| {
                program.files[f].kind == FileKind::Source
                    && program.files[f].parsed
                    && program.workspace.package_of(&program.files[f].path).map_or("", |p| p.dir.as_str()) == pkg_dir.as_str()
            })
            .collect();

        let mut per_catalog_count: BTreeMap<(FileId, usize), usize> = BTreeMap::new();

        for &alias_file in &pkg_files {
            for (alias_index, alias) in program.files[alias_file].literal_catalog.aliases.iter().enumerate() {
                let Some(candidates) = by_literals.get(&alias.unique_sorted) else { continue };
                let Some((catalog_file, catalog_index)) = disambiguate_catalog(program, alias_file, candidates, &pkg_file_set) else {
                    continue;
                };

                let cat = &program.files[catalog_file].literal_catalog.catalogs[catalog_index];
                let Some(plan) = plan_derivation(program, &public_files, catalog_file, cat, alias_file, &alias.name) else {
                    continue;
                };

                let count = per_catalog_count.entry((catalog_file, catalog_index)).or_default();
                if *count >= MAX_ALIASES_PER_CATALOG {
                    continue;
                }
                *count += 1;

                matches.push(LiteralCatalogMatch { catalog_file, catalog_index, alias_file, alias_index, plan });
            }
        }
    }

    matches.sort_by(|a, b| {
        let pa = program.files[a.alias_file].path.as_str();
        let pb = program.files[b.alias_file].path.as_str();
        let sa = program.files[a.alias_file].literal_catalog.aliases[a.alias_index].span.start;
        let sb = program.files[b.alias_file].literal_catalog.aliases[b.alias_index].span.start;
        (pa, sa).cmp(&(pb, sb))
    });
    matches
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    for m in detect(program) {
        let alias = &program.files[m.alias_file].literal_catalog.aliases[m.alias_index];
        let catalog = &program.files[m.catalog_file].literal_catalog.catalogs[m.catalog_index];
        let alias_path = &program.files[m.alias_file].path;
        let catalog_path = &program.files[m.catalog_file].path;
        let count = alias.unique_sorted.len();

        let message = if m.alias_file == m.catalog_file {
            format!("`{}` repeats {count} string literals already listed in `{}`", alias.name, catalog.name)
        } else {
            format!("`{}` repeats {count} string literals already listed in `{}` in `{}`", alias.name, catalog.name, catalog_path.as_str())
        };
        let subject = format!("{}::{}::{}", catalog_path.as_str(), catalog.name, alias.name);
        let mut finding = Finding::new(&RULE, alias_path, alias.span, &alias.anchor, &subject, message);
        finding.measure = count as u32;
        finding.witness.push(Witness {
            path: catalog_path.clone(),
            span: catalog.span,
            note: format!("immutable catalog `{}` ({count} literals)", catalog.name),
        });
        out.push(finding);
    }
}

/// Every file that is a public entry point or transitively re-exported via `export * from` by one.
fn public_surface_files(program: &Program) -> BTreeSet<FileId> {
    let mut exposed = program.roots.clone();
    let mut stack: Vec<FileId> = exposed.iter().copied().collect();
    while let Some(file) = stack.pop() {
        for &star_idx in &program.files[file].stars {
            if let Some(target) = program.imports.target(file, star_idx)
                && exposed.insert(target)
            {
                stack.push(target);
            }
        }
    }
    exposed
}

/// Pick the unique catalog matching `alias_file`, or return `None` if ambiguous.
fn disambiguate_catalog(
    program: &Program,
    alias_file: FileId,
    candidates: &[(FileId, usize)],
    pkg_files: &BTreeSet<FileId>,
) -> Option<(FileId, usize)> {
    if candidates.len() == 1 {
        return Some(candidates[0]);
    }
    if candidates.is_empty() {
        return None;
    }

    // Tier 1: direct same-file or direct import edge between alias module and catalog module.
    let direct: Vec<(FileId, usize)> = candidates
        .iter()
        .copied()
        .filter(|&(cat_file, _)| {
            cat_file == alias_file || program.imports.imports(alias_file, cat_file) || program.imports.imports(cat_file, alias_file)
        })
        .collect();
    if direct.len() == 1 {
        return Some(direct[0]);
    }
    if direct.len() > 1 {
        return None;
    }

    // Tier 2: same-package consumer module reaches both `alias_file` and `cat_file` within 2 hops.
    let co_consumed: Vec<(FileId, usize)> =
        candidates.iter().copied().filter(|&(cat_file, _)| shares_package_consumer(program, alias_file, cat_file, pkg_files)).collect();
    if co_consumed.len() == 1 { Some(co_consumed[0]) } else { None }
}

fn shares_package_consumer(program: &Program, alias_file: FileId, cat_file: FileId, pkg_files: &BTreeSet<FileId>) -> bool {
    for &consumer in pkg_files {
        if consumer == alias_file || consumer == cat_file {
            continue;
        }
        if reaches_within(program, consumer, alias_file, pkg_files, 2) && reaches_within(program, consumer, cat_file, pkg_files, 2) {
            return true;
        }
    }
    false
}

fn reaches_within(program: &Program, start: FileId, target: FileId, pkg_files: &BTreeSet<FileId>, max_hops: usize) -> bool {
    let mut frontier = vec![start];
    let mut visited = BTreeSet::from([start]);
    for _ in 0..max_hops {
        let mut next = Vec::new();
        for cur in frontier {
            for (_, to, _) in program.imports.of(cur) {
                if to == target {
                    return true;
                }
                if pkg_files.contains(&to) && visited.insert(to) {
                    next.push(to);
                }
            }
        }
        if next.is_empty() {
            break;
        }
        frontier = next;
    }
    false
}

fn plan_derivation(
    program: &Program,
    public_files: &BTreeSet<FileId>,
    catalog_file: FileId,
    catalog: &LiteralCatalogFact,
    alias_file: FileId,
    alias_name: &str,
) -> Option<DerivationPlan> {
    let cat_facts = &program.files[catalog_file].literal_catalog;

    if alias_file == catalog_file {
        if let Some(existing) = cat_facts.projections.iter().find(|p| p.catalog_name == catalog.name && p.name != alias_name) {
            return Some(DerivationPlan::SameFileExistingProjection { helper_name: existing.name.clone() });
        }
        return Some(DerivationPlan::SameFileDirectProjection);
    }

    if let Some(existing) = cat_facts.projections.iter().find(|p| p.exported && p.catalog_name == catalog.name) {
        return Some(DerivationPlan::CrossFileExistingProjection { helper_name: existing.name.clone() });
    }

    if !public_files.contains(&catalog_file) {
        return Some(DerivationPlan::CrossFileSynthesizeHelper);
    }

    // Catalog file is a public entry point (or star-reexported by one): never widen its exports,
    // but if the catalog binding itself is already exported, `import type` + `typeof` needs no
    // new export on the catalog file.
    catalog
        .exported_as
        .as_ref()
        .map(|exported_name| DerivationPlan::CrossFileTypeofExportedCatalog { exported_name: exported_name.clone() })
}
