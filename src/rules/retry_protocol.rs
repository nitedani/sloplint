//! Whole-program prover and rule (`duplicate-retry-protocol`) for duplicated bounded async
//! storage write-commit-push-retry loops across sibling storage backends.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{ExportSource, FileId, FileKind, Program, RetryLoopFact, ReturnContract};
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "duplicate-retry-protocol",
    summary: "Two or more bounded async write-retry loops in the same package duplicate the same transactional commit-push-rollback protocol",
    help: "consolidate the shared retry loop into one private parameterized `writeCycle` helper driven by a discriminated site union, keeping it out of the public package barrel",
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

const MIN_SHARED_TRANSITIONS: u32 = 6;

#[derive(Clone, Debug)]
pub struct RetryProtocolMember {
    pub file: FileId,
    pub loop_index: usize,
}

#[derive(Clone, Debug)]
pub struct SharedCommitHelper {
    pub file: FileId,
    pub name: String,
}

/// One proven group of duplicated storage write-retry protocol loops with a verified private host.
#[derive(Clone, Debug)]
pub struct RetryProtocolGroup {
    pub host_file: FileId,
    pub needs_export: bool,
    pub max_attempts: u32,
    pub shared_transitions: u32,
    pub return_contract: ReturnContract,
    pub shared_commit_helper: Option<SharedCommitHelper>,
    pub members: Vec<RetryProtocolMember>,
}

/// Detect all provably consolidatable duplicated write-retry protocol groups across `program`.
pub fn detect(program: &Program) -> Vec<RetryProtocolGroup> {
    #[derive(PartialEq, Eq, PartialOrd, Ord)]
    struct GroupKey {
        package_dir: String,
        max_attempts: u32,
        has_lock_reentry: bool,
        has_remote: bool,
        has_sync: bool,
        has_before: bool,
        has_ahead: bool,
        rollback_guarded: bool,
        has_rollback: bool,
        ok_field: Option<String>,
        has_changed: bool,
        error_field: String,
        success_keys: Vec<String>,
        failure_keys: Vec<String>,
    }

    let mut buckets: BTreeMap<GroupKey, Vec<RetryProtocolMember>> = BTreeMap::new();

    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source || !facts.parsed {
            continue;
        }
        let pkg_dir = program.workspace.package_of(&facts.path).map_or_else(String::new, |p| p.dir.clone());
        for (loop_index, lp) in facts.retry_protocol.loops.iter().enumerate() {
            if !is_eligible_loop(lp) {
                continue;
            }
            let key = GroupKey {
                package_dir: pkg_dir.clone(),
                max_attempts: lp.max_attempts,
                has_lock_reentry: lp.has_lock_reentry_inside_loop,
                has_remote: lp.remote.is_some(),
                has_sync: lp.sync.is_some(),
                has_before: lp.before.is_some(),
                has_ahead: lp.ahead.is_some(),
                rollback_guarded: lp.push.rollback_guarded_by_changed,
                has_rollback: !lp.push.rollback_exprs.is_empty(),
                ok_field: lp.return_contract.ok_field.clone(),
                has_changed: lp.return_contract.has_changed,
                error_field: lp.return_contract.error_field.clone(),
                success_keys: lp.return_contract.success_keys.clone(),
                failure_keys: lp.return_contract.failure_keys.clone(),
            };
            buckets.entry(key).or_default().push(RetryProtocolMember { file, loop_index });
        }
    }

    let mut groups = Vec::new();
    for mut members in buckets.into_values() {
        if members.len() < 2 {
            continue;
        }
        members.sort_by(|a, b| {
            let pa = program.files[a.file].path.as_str();
            let pb = program.files[b.file].path.as_str();
            let sa = program.files[a.file].retry_protocol.loops[a.loop_index].span.start;
            let sb = program.files[b.file].retry_protocol.loops[b.loop_index].span.start;
            (pa, sa).cmp(&(pb, sb))
        });

        let loops: Vec<&RetryLoopFact> = members.iter().map(|m| &program.files[m.file].retry_protocol.loops[m.loop_index]).collect();
        let shared_transitions = compute_shared_transitions(&loops);
        if shared_transitions < MIN_SHARED_TRANSITIONS {
            continue;
        }

        // Verify all members have identical return object shapes per branch.
        if !branches_compatible(&loops) {
            continue;
        }

        let shared_commit_helper = resolve_shared_commit_helper(program, &members);
        let Some((host_file, needs_export)) = choose_private_host(program, &members, shared_commit_helper.as_ref()) else {
            continue;
        };

        // Order host-file member first for deterministic primary anchor & witness ordering.
        members.sort_by(|a, b| {
            let a_host = usize::from(a.file != host_file);
            let b_host = usize::from(b.file != host_file);
            let pa = program.files[a.file].path.as_str();
            let pb = program.files[b.file].path.as_str();
            let sa = program.files[a.file].retry_protocol.loops[a.loop_index].span.start;
            let sb = program.files[b.file].retry_protocol.loops[b.loop_index].span.start;
            (a_host, pa, sa).cmp(&(b_host, pb, sb))
        });

        let first = &program.files[members[0].file].retry_protocol.loops[members[0].loop_index];
        groups.push(RetryProtocolGroup {
            host_file,
            needs_export,
            max_attempts: first.max_attempts,
            shared_transitions,
            return_contract: first.return_contract.clone(),
            shared_commit_helper,
            members,
        });
    }

    groups.sort_by(|a, b| {
        let pa = program.files[a.members[0].file].path.as_str();
        let pb = program.files[b.members[0].file].path.as_str();
        let sa = program.files[a.members[0].file].retry_protocol.loops[a.members[0].loop_index].span.start;
        let sb = program.files[b.members[0].file].retry_protocol.loops[b.members[0].loop_index].span.start;
        (pa, sa).cmp(&(pb, sb))
    });
    groups
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    for group in detect(program) {
        let primary = &group.members[0];
        let primary_loop = &program.files[primary.file].retry_protocol.loops[primary.loop_index];
        let primary_path = &program.files[primary.file].path;
        let host_path = &program.files[group.host_file].path;
        let count = group.members.len();
        let message = format!(
            "{count} bounded {}-attempt write-retry loops share {} protocol transitions and return contract (`committed` / `pushed`); consolidate into a private `writeCycle` helper in `{}`",
            group.max_attempts,
            group.shared_transitions,
            host_path.as_str()
        );
        let subject = format!("{}::{}::{}", host_path.as_str(), group.max_attempts, group.return_contract.error_field);
        let mut finding = Finding::new(&RULE, primary_path, primary_loop.span, &primary_loop.anchor, &subject, message);
        finding.measure = group.shared_transitions * (count as u32 - 1);
        for m in &group.members[1..] {
            let lp = &program.files[m.file].retry_protocol.loops[m.loop_index];
            finding.witness.push(Witness {
                path: program.files[m.file].path.clone(),
                span: lp.span,
                note: format!(
                    "duplicate {}-attempt write-retry protocol in `{}` ({} transitions)",
                    lp.max_attempts, lp.anchor, lp.transition_count
                ),
            });
        }
        out.push(finding);
    }
}

fn is_eligible_loop(lp: &RetryLoopFact) -> bool {
    lp.synthesizable
        && lp.max_attempts >= 2
        && lp.transition_count >= MIN_SHARED_TRANSITIONS
        && !lp.observes_clock_or_stack
        && !lp.has_dynamic_port_mutation
        && !lp.has_extra_loop_state
        && !lp.has_unrelated_switches
        && lp.return_contract.final_refusal_committed
        && !lp.return_contract.outer_failure_committed
        && lp.return_contract.has_pushed
}

fn compute_shared_transitions(loops: &[&RetryLoopFact]) -> u32 {
    let mut shared = 4u32; // retry loop + commit + push + outer catch
    if loops.iter().all(|l| !l.ensure_exprs.is_empty()) {
        shared += 1;
    }
    if loops.iter().all(|l| l.remote.is_some()) {
        shared += 1;
    }
    if loops.iter().all(|l| l.sync.is_some()) {
        shared += 1;
    }
    if loops.iter().all(|l| l.before.is_some()) {
        shared += 1;
    }
    if loops.iter().all(|l| l.ahead.is_some()) {
        shared += 1;
    }
    if loops.iter().all(|l| !l.push.rollback_exprs.is_empty()) {
        shared += 1;
    }
    shared
}

fn branches_compatible(loops: &[&RetryLoopFact]) -> bool {
    let first = loops[0];
    for other in &loops[1..] {
        if other.push.success_return != first.push.success_return
            || other.push.final_refusal_return != first.push.final_refusal_return
            || other.outer_catch.failure_return != first.outer_catch.failure_return
        {
            return false;
        }
        match (&first.remote, &other.remote) {
            (Some(a), Some(b)) if a.no_remote_return != b.no_remote_return => return false,
            (None, None) | (Some(_), Some(_)) => {}
            _ => return false,
        }
        match (&first.ahead, &other.ahead) {
            (Some(a), Some(b)) if a.not_ahead_return != b.not_ahead_return => return false,
            (None, None) | (Some(_), Some(_)) => {}
            _ => return false,
        }
        if first.ensure_exprs.is_empty() != other.ensure_exprs.is_empty() {
            return false;
        }
        if first.push.rollback_uses_before != other.push.rollback_uses_before {
            return false;
        }
        // Only merge when rollback & before trim semantics can be cleanly preserved.
        if let (Some(a), Some(b)) = (&first.before, &other.before)
            && a.trim != b.trim
        {
            return false;
        }
    }
    true
}

fn resolve_shared_commit_helper(program: &Program, members: &[RetryProtocolMember]) -> Option<SharedCommitHelper> {
    let mut resolved: Option<(FileId, String, usize)> = None;
    for m in members {
        let lp = &program.files[m.file].retry_protocol.loops[m.loop_index];
        if !lp.commit.pre_commit_await_exprs.is_empty() {
            return None;
        }
        let helper = lp.commit.helper.as_ref()?;
        let target = match &helper.import {
            Some((imp_idx, exported)) => resolve_export(program, m.file, *imp_idx, exported)?,
            None => (m.file, helper.local_name.clone()),
        };
        let entry = (target.0, target.1, helper.args.len());
        match &resolved {
            None => resolved = Some(entry),
            Some(prev) if prev == &entry => {}
            Some(_) => return None,
        }
    }
    let (file, name, arity) = resolved?;
    if arity != 4 {
        return None;
    }
    Some(SharedCommitHelper { file, name })
}

fn choose_private_host(
    program: &Program,
    members: &[RetryProtocolMember],
    shared_helper: Option<&SharedCommitHelper>,
) -> Option<(FileId, bool)> {
    let member_files: BTreeSet<FileId> = members.iter().map(|m| m.file).collect();
    if member_files.len() == 1 {
        let only = *member_files.iter().next()?;
        return Some((only, false));
    }

    let barrel_exposed = compute_barrel_exposed(program);
    let can_host = |candidate: FileId| -> bool {
        if barrel_exposed.contains(&candidate) {
            return false;
        }
        member_files.iter().all(|&f| f == candidate || !reaches_file(program, candidate, f))
    };

    // 1. Prefer the file owning the shared commit helper (e.g. `file-branch.ts` owning `commitChange`).
    if let Some(helper) = shared_helper
        && can_host(helper.file)
    {
        return Some((helper.file, true));
    }

    // 2. Prefer a participating file already imported (directly or transitively) by all other participating files.
    for &cand in &member_files {
        if can_host(cand) && member_files.iter().all(|&f| f == cand || reaches_file(program, f, cand)) {
            return Some((cand, true));
        }
    }

    // 3. Prefer any common non-barrel-exposed internal module in the same package already imported by all members.
    let pkg_dir = program.workspace.package_of(&program.files[members[0].file].path).map(|p| p.dir.as_str());
    let mut common_imports: Option<BTreeSet<FileId>> = None;
    for &f in &member_files {
        let direct: BTreeSet<FileId> = (0..program.files[f].imports.len())
            .filter_map(|i| program.imports.target(f, i))
            .filter(|&t| {
                program.files[t].kind == FileKind::Source
                    && program.workspace.package_of(&program.files[t].path).map(|p| p.dir.as_str()) == pkg_dir
            })
            .collect();
        common_imports = Some(match common_imports {
            None => direct,
            Some(prev) => prev.intersection(&direct).copied().collect(),
        });
    }
    if let Some(common) = common_imports {
        for cand in common {
            if can_host(cand) {
                return Some((cand, true));
            }
        }
    }

    // 4. Fallback: any participating file that is private (not barrel-exposed) and cycle-free to import from all others.
    let mut candidates: Vec<FileId> = member_files.iter().copied().filter(|&f| can_host(f)).collect();
    candidates.sort_by(|&a, &b| program.files[a].path.as_str().cmp(program.files[b].path.as_str()));
    candidates.first().copied().map(|f| (f, true))
}

/// Files whose new `export` would leak into a package's public entry surface:
/// every entry root in `program.roots` plus any file reachable from a root via `export * from`.
fn compute_barrel_exposed(program: &Program) -> BTreeSet<FileId> {
    let mut exposed: BTreeSet<FileId> = program.roots.iter().copied().collect();
    let mut stack: Vec<FileId> = exposed.iter().copied().collect();
    while let Some(cur) = stack.pop() {
        for &star_idx in &program.files[cur].stars {
            if let Some(target) = program.imports.target(cur, star_idx)
                && exposed.insert(target)
            {
                stack.push(target);
            }
        }
    }
    exposed
}

/// True if `from` statically reaches `target` in the module import graph.
fn reaches_file(program: &Program, from: FileId, target: FileId) -> bool {
    if from == target {
        return true;
    }
    let mut visited = BTreeSet::new();
    let mut stack = vec![from];
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur) {
            continue;
        }
        for idx in 0..program.files[cur].imports.len() {
            if let Some(next) = program.imports.target(cur, idx) {
                if next == target {
                    return true;
                }
                if !visited.contains(&next) {
                    stack.push(next);
                }
            }
        }
    }
    false
}

fn resolve_export(program: &Program, from_file: FileId, import_idx: usize, export_name: &str) -> Option<(FileId, String)> {
    let mut cur_file = program.imports.target(from_file, import_idx)?;
    let mut cur_name = export_name.to_string();
    let mut visited = BTreeSet::new();

    for _ in 0..8 {
        if !visited.insert((cur_file, cur_name.clone())) {
            return None;
        }
        let facts = &program.files[cur_file];
        if let Some(exp) = facts.exports.iter().find(|e| !e.type_only && e.name == cur_name) {
            match &exp.source {
                ExportSource::Local { .. } => return Some((cur_file, cur_name)),
                ExportSource::Reexport { import, name } => {
                    cur_file = program.imports.target(cur_file, *import)?;
                    cur_name = name.clone();
                    continue;
                }
                ExportSource::Namespace { .. } => return None,
            }
        }
        let mut next = None;
        for &star_import in &facts.stars {
            let Some(target) = program.imports.target(cur_file, star_import) else { continue };
            if program.files[target].exports.iter().any(|e| !e.type_only && e.name == cur_name) || !program.files[target].stars.is_empty() {
                next = Some(target);
                break;
            }
        }
        cur_file = next?;
    }
    None
}
