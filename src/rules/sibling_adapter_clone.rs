use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{FileId, FileKind, Program};
use crate::workspace::parent;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "sibling-adapter-clone",
    summary: "Two packages or sibling directories with three or more files that pair by name and share 60% or more of their code",
    help: "move the shared flow into one module and keep only what differs in each adapter",
    profile: None,
    priority: Priority::P2,
    category: Category::Duplication,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

type Groups<'a> = BTreeMap<&'a str, Vec<Adapter<'a>>>;

struct Adapter<'a> {
    file: FileId,
    name: &'a str,
    stripped: String,
}

struct Body {
    elements: usize,
    hashes: BTreeMap<u64, usize>,
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    let bodies: Vec<_> = program
        .files
        .iter()
        .map(|file| {
            let elements = file.functions.iter().flat_map(|f| &f.elements);
            let mut body = Body { elements: 0, hashes: BTreeMap::new() };
            for element in elements {
                body.elements += 1;
                *body.hashes.entry(element.hash).or_default() += 1;
            }
            (file.kind == FileKind::Source && body.elements >= 5).then_some(body)
        })
        .collect();
    let mut packages = Groups::new();
    let mut directories = BTreeMap::<&str, Groups<'_>>::new();
    for (file, facts) in program.files.iter().enumerate().filter(|(i, _)| bodies[*i].is_some()) {
        let name = facts.path.file_name();
        let dir = parent(facts.path.as_str());
        if !dir.is_empty() {
            let group = directories.entry(parent(dir)).or_default().entry(dir).or_default();
            group.push(Adapter { file, name, stripped: strip_token(name, basename(dir)) });
        }
        if let Some(pkg) = program.workspace.package_of(&facts.path).filter(|p| p.member && !p.dir.is_empty()) {
            let token = pkg.name.as_deref().map_or_else(|| basename(&pkg.dir), basename);
            let mut stripped = strip_token(name, token);
            if stripped == name {
                stripped = strip_token(name, basename(&pkg.dir));
            }
            packages.entry(&pkg.dir).or_default().push(Adapter { file, name, stripped });
        }
    }

    let mut seen = BTreeSet::new();
    for groups in std::iter::once(packages).chain(directories.into_values()) {
        let mut groups = groups.iter().filter(|(_, group)| group.len() >= 3);
        while let Some((&left_name, left)) = groups.next() {
            for (&right_name, right) in groups.clone() {
                let pairs = pair_files(left, right, &bodies);
                if pairs.len() < 3 || pairs.iter().all(|&(left, right, _)| seen.contains(&(left.min(right), left.max(right)))) {
                    continue;
                }
                let (first, _, _) = pairs[0];
                let path = &program.files[first].path;
                let message = format!("`{left_name}` and `{right_name}` share at least 60% of their code in {} paired files", pairs.len());
                let mut finding = Finding::at_file(&RULE, path, message);
                finding.content = xxhash_rust::xxh3::xxh3_64(format!("{left_name}\n{right_name}").as_bytes());
                finding.measure = pairs.len() as u32;
                for (left, right, percentage) in pairs {
                    seen.insert((left.min(right), left.max(right)));
                    let left = &program.files[left].path;
                    let right = &program.files[right].path;
                    let note = format!("`{left}` ↔ `{right}`: {percentage}% similar");
                    finding.witness.push(Witness { path: right.clone(), span: finding.span, note });
                }
                out.push(finding);
            }
        }
    }
}

fn basename(dir: &str) -> &str {
    dir.rsplit('/').next().unwrap_or(dir)
}

fn strip_token(name: &str, token: &str) -> String {
    let (base, extension) = name.rsplit_once('.').unwrap_or((name, ""));
    let separator = |c: char| matches!(c, '-' | '_' | '.');
    for (at, _) in base.match_indices(token) {
        let before = &base[..at];
        let after = &base[at + token.len()..];
        if (before.is_empty() || before.ends_with(separator)) && (after.is_empty() || after.starts_with(separator)) {
            let before = before.trim_end_matches(separator);
            let after = after.trim_start_matches(separator);
            let join = if before.is_empty() || after.is_empty() { "" } else { "-" };
            return format!("{before}{join}{after}.{extension}");
        }
    }
    name.to_string()
}

fn pair_files(left: &[Adapter<'_>], right: &[Adapter<'_>], bodies: &[Option<Body>]) -> Vec<(FileId, FileId, usize)> {
    let mut candidates = Vec::new();
    let mut by_name = BTreeMap::<&str, Vec<&Adapter<'_>>>::new();
    for right in right {
        by_name.entry(right.name).or_default().push(right);
        if right.stripped != right.name {
            by_name.entry(&right.stripped).or_default().push(right);
        }
    }
    for a in left {
        let Some(left) = &bodies[a.file] else { continue };
        let names = std::iter::once(a.name).chain((a.stripped != a.name).then_some(a.stripped.as_str()));
        for b in names.filter_map(|name| by_name.get(name)).flatten() {
            let Some(right) = &bodies[b.file] else { continue };
            let shared: usize =
                left.hashes.iter().map(|(hash, count)| (*count).min(right.hashes.get(hash).copied().unwrap_or_default())).sum();
            let similarity = shared * 100 / left.elements.max(right.elements);
            if similarity >= 60 {
                candidates.push((Reverse(similarity), a.file, b.file));
            }
        }
    }
    candidates.sort_unstable();
    let mut left = BTreeSet::new();
    let mut right = BTreeSet::new();
    let mut pairs = Vec::new();
    for (Reverse(similarity), a, b) in candidates {
        if !left.contains(&a) && !right.contains(&b) {
            left.insert(a);
            right.insert(b);
            pairs.push((a, b, similarity));
        }
    }
    pairs.sort_unstable();
    pairs
}
