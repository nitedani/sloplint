//! Proves exact integer sensitivity intervals for numeric threshold constants and default parameters
//! whose existing direct literal tests still pass across a wider band, and synthesizes boundary
//! pinning assertions.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Span, Witness};
use crate::model::{
    DialValue, DirectLiteralAssertion, ExportSource, FileId, FileKind, LinearExpr, Program, ThresholdFunction, ThresholdKind,
};
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "under-tested-threshold-constant",
    summary: "A numeric threshold constant or default parameter can move across a wide integer interval while every direct test still passes",
    help: "add boundary assertions just inside and just outside the threshold so changing the constant fails a test",
    profile: None,
    priority: Priority::P3,
    category: Category::Correctness,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

const MIN_TESTS: usize = 2;
const MIN_INTERVAL_WIDTH: i64 = 2;
const MAX_WITNESS_ASSERTIONS: usize = 8;

struct TestCase<'a> {
    args: Vec<i64>,
    expected: &'a DialValue,
    file: FileId,
    span: Span,
}

struct PinAssertion {
    args: Vec<i64>,
    expected: DialValue,
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    let grouped = group_assertions(program);
    if grouped.is_empty() {
        return;
    }

    for (file_id, file) in program.files.iter().enumerate() {
        if file.kind != FileKind::Source || file.constant_dial.functions.is_empty() {
            continue;
        }
        for tf in &file.constant_dial.functions {
            let Some(raw) = grouped.get(&(file_id, tf.export_name.clone())) else { continue };
            if let Some(finding) = evaluate_threshold(program, file_id, tf, raw) {
                out.push(finding);
            }
        }
    }
}

fn group_assertions(program: &Program) -> BTreeMap<(FileId, String), Vec<(FileId, &DirectLiteralAssertion)>> {
    let mut grouped: BTreeMap<(FileId, String), Vec<(FileId, &DirectLiteralAssertion)>> = BTreeMap::new();
    for (file_id, file) in program.files.iter().enumerate() {
        if file.kind != FileKind::Test || file.constant_dial.assertions.is_empty() {
            continue;
        }
        for assertion in &file.constant_dial.assertions {
            if let Some(target) = resolve_export(program, file_id, assertion.import, &assertion.export_name) {
                grouped.entry(target).or_default().push((file_id, assertion));
            }
        }
    }
    grouped
}

/// Follow static import edges and re-export hops from a test file to the defining source module.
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

fn evaluate_threshold(
    program: &Program,
    src_file: FileId,
    tf: &ThresholdFunction,
    raw: &[(FileId, &DirectLiteralAssertion)],
) -> Option<Finding> {
    let cases = filter_cases(tf, raw);
    if cases.len() < MIN_TESTS {
        return None;
    }

    let c0 = tf.const_value;
    // Verify 100% fidelity against all existing assertions at the declared constant value.
    if !cases_all_pass(tf, &cases, c0) {
        return None;
    }

    let radius = 50_i64.max(c0.abs() / 2).min(500);
    let lo_search = if c0 >= 0 { (c0 - radius).max(0) } else { c0.saturating_sub(radius) };
    let hi_search = c0.saturating_add(radius);

    let mut safe_lo = c0;
    while safe_lo > lo_search && cases_all_pass(tf, &cases, safe_lo - 1) {
        safe_lo -= 1;
    }
    let mut safe_hi = c0;
    while safe_hi < hi_search && cases_all_pass(tf, &cases, safe_hi + 1) {
        safe_hi += 1;
    }

    if (safe_lo == c0 && safe_hi == c0) || safe_hi - safe_lo < MIN_INTERVAL_WIDTH {
        return None;
    }

    let mut diffs = Vec::new();
    tf.body.collect_threshold_diffs(&mut diffs);
    if diffs.is_empty() {
        return None;
    }

    let alt_candidates = preferred_alts(c0, safe_lo, safe_hi);
    let primary_alt = *alt_candidates.first()?;
    let candidates = build_candidates(tf, &cases, &diffs, c0, primary_alt);

    let (sample_args, expected_val, actual_val, c_alt) = find_distinguishing_input(tf, &candidates, c0, &alt_candidates)?;
    let pins = find_pinning_assertions(tf, &cases, &candidates, c0, safe_lo, safe_hi)?;

    let sample_call = format_call(&tf.display_name, &sample_args);
    let pin_clause = format_pins(&tf.display_name, &pins);
    let message = format!(
        "`{} = {}` can move across `{}..={}` and all {} tests still pass (e.g., `{}` changes from `{}` to `{}` at `{} = {}`; pin with {})",
        tf.const_name,
        c0,
        safe_lo,
        safe_hi,
        cases.len(),
        sample_call,
        expected_val,
        actual_val,
        tf.const_name,
        c_alt,
        pin_clause,
    );

    let src_path = &program.files[src_file].path;
    let subject = format!("{}:{}:{}", tf.export_name, tf.const_name, tf.const_value);
    let mut finding = Finding::new(&RULE, src_path, tf.const_span, &tf.const_anchor, &subject, message);
    finding.measure = (safe_hi - safe_lo) as u32;

    finding.witness.push(Witness {
        path: src_path.clone(),
        span: tf.fn_span,
        note: format!("uses `{}` in `{}`", tf.const_name, tf.display_name),
    });
    for case in cases.iter().take(MAX_WITNESS_ASSERTIONS) {
        finding.witness.push(Witness {
            path: program.files[case.file].path.clone(),
            span: case.span,
            note: format!("still passes across `{} = {}..={}`", tf.const_name, safe_lo, safe_hi),
        });
    }
    Some(finding)
}

fn filter_cases<'a>(tf: &ThresholdFunction, raw: &[(FileId, &'a DirectLiteralAssertion)]) -> Vec<TestCase<'a>> {
    let mut out = Vec::new();
    for &(file, assertion) in raw {
        if assertion.args.len() < tf.param_count {
            continue;
        }
        // Ignore calls that explicitly override a default parameter with a non-undefined argument.
        if let ThresholdKind::DefaultParam { param_index } = tf.kind
            && assertion.args.get(param_index).is_some_and(Option::is_some)
        {
            continue;
        }
        if assertion.args.len() > tf.param_count && assertion.args[tf.param_count..].iter().any(Option::is_some) {
            continue;
        }
        let Some(args) = assertion.args[..tf.param_count].iter().copied().collect::<Option<Vec<i64>>>() else {
            continue;
        };
        out.push(TestCase { args, expected: &assertion.expected, file, span: assertion.span });
    }
    out
}

fn cases_all_pass(tf: &ThresholdFunction, cases: &[TestCase<'_>], c: i64) -> bool {
    cases.iter().all(|case| tf.body.eval(&case.args, c) == Some(case.expected))
}

fn preferred_alts(c0: i64, safe_lo: i64, safe_hi: i64) -> Vec<i64> {
    let mut alts = Vec::new();
    for candidate in [safe_lo, safe_hi, c0.saturating_sub(1), c0.saturating_add(1)] {
        if candidate != c0 && candidate >= safe_lo && candidate <= safe_hi && !alts.contains(&candidate) {
            alts.push(candidate);
        }
    }
    alts
}

fn build_candidates(tf: &ThresholdFunction, cases: &[TestCase<'_>], diffs: &[LinearExpr], c0: i64, primary_alt: i64) -> Vec<Vec<i64>> {
    let k = tf.param_count;
    let all_non_neg = cases.iter().all(|case| case.args.iter().all(|&v| v >= 0));

    // Order existing test argument tuples by proximity to any threshold comparison boundary.
    let mut anchors: Vec<Vec<i64>> = cases.iter().map(|c| c.args.clone()).collect();
    anchors.sort_by_key(|args| diffs.iter().filter_map(|d| d.eval(args, c0).map(i64::abs)).min().unwrap_or(i64::MAX));
    for fill in [0_i64, 10, 50, 100] {
        anchors.push(vec![fill; k]);
    }

    let c_targets = [c0, c0.saturating_sub(1), c0.saturating_add(1), primary_alt];
    let mut preferred = Vec::new();
    let mut fallback = Vec::new();
    let mut seen = BTreeSet::new();

    for anchor in &anchors {
        for diff in diffs {
            for param_idx in 0..k {
                let w = diff.params[param_idx];
                if w == 0 {
                    continue;
                }
                let mut rest = diff.offset;
                let mut overflow = false;
                for (j, &val) in anchor.iter().enumerate() {
                    if j == param_idx {
                        continue;
                    }
                    let Some(term) = diff.params[j].checked_mul(val) else {
                        overflow = true;
                        break;
                    };
                    let Some(sum) = rest.checked_add(term) else {
                        overflow = true;
                        break;
                    };
                    rest = sum;
                }
                if overflow {
                    continue;
                }
                for &c in &c_targets {
                    let Some(cw) = diff.constant_coeff.checked_mul(c) else { continue };
                    let Some(base_sum) = rest.checked_add(cw) else { continue };
                    for delta in [-2_i64, -1, 0, 1, 2] {
                        let Some(rhs) = delta.checked_sub(base_sum) else { continue };
                        let base_p = rhs.div_euclid(w);
                        let rem = rhs.rem_euclid(w);
                        let sols = if rem == 0 { [Some(base_p), None] } else { [Some(base_p), base_p.checked_add(1)] };
                        for p in sols.into_iter().flatten() {
                            let mut tuple = anchor.clone();
                            tuple[param_idx] = p;
                            if seen.insert(tuple.clone()) {
                                if all_non_neg && tuple.iter().any(|&v| v < 0) {
                                    fallback.push(tuple);
                                } else {
                                    preferred.push(tuple);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    preferred.extend(fallback);
    preferred
}

fn find_distinguishing_input(
    tf: &ThresholdFunction,
    candidates: &[Vec<i64>],
    c0: i64,
    alts: &[i64],
) -> Option<(Vec<i64>, DialValue, DialValue, i64)> {
    for &c_alt in alts {
        for args in candidates {
            let Some(v0) = tf.body.eval(args, c0) else { continue };
            let Some(valt) = tf.body.eval(args, c_alt) else { continue };
            if v0 != valt {
                return Some((args.clone(), v0.clone(), valt.clone(), c_alt));
            }
        }
    }
    None
}

fn find_pinning_assertions(
    tf: &ThresholdFunction,
    cases: &[TestCase<'_>],
    candidates: &[Vec<i64>],
    c0: i64,
    safe_lo: i64,
    safe_hi: i64,
) -> Option<Vec<PinAssertion>> {
    let mut lo_pins = Vec::new();
    let mut hi_pins = Vec::new();

    for args in candidates {
        let Some(v0) = tf.body.eval(args, c0) else { continue };
        if safe_lo < c0 && (safe_lo..c0).all(|c| tf.body.eval(args, c) != Some(v0)) {
            lo_pins.push(PinAssertion { args: args.clone(), expected: v0.clone() });
        }
        if safe_hi > c0 && ((c0 + 1)..=safe_hi).all(|c| tf.body.eval(args, c) != Some(v0)) {
            hi_pins.push(PinAssertion { args: args.clone(), expected: v0.clone() });
        }
    }

    // Prefer a pair sharing all other parameter coordinates (e.g., (48, 43) and (49, 43)).
    if safe_lo < c0 && safe_hi > c0 {
        for lo in &lo_pins {
            if let Some(hi) = hi_pins.iter().find(|hi| differs_in_one_coord(&lo.args, &hi.args)) {
                let pair = vec![
                    PinAssertion { args: lo.args.clone(), expected: lo.expected.clone() },
                    PinAssertion { args: hi.args.clone(), expected: hi.expected.clone() },
                ];
                if pins_force_unique(tf, cases, &pair, c0, safe_lo, safe_hi) {
                    return Some(pair);
                }
            }
        }
        if let (Some(lo), Some(hi)) = (lo_pins.into_iter().next(), hi_pins.into_iter().next()) {
            let pins = if lo.args == hi.args { vec![lo] } else { vec![lo, hi] };
            if pins_force_unique(tf, cases, &pins, c0, safe_lo, safe_hi) {
                return Some(pins);
            }
        }
        return None;
    }

    let one = if safe_lo < c0 { lo_pins.into_iter().next() } else { hi_pins.into_iter().next() }?;
    let single = vec![one];
    pins_force_unique(tf, cases, &single, c0, safe_lo, safe_hi).then_some(single)
}

fn differs_in_one_coord(a: &[i64], b: &[i64]) -> bool {
    a.len() == b.len() && a.iter().zip(b.iter()).filter(|(x, y)| x != y).count() == 1
}

fn pins_force_unique(tf: &ThresholdFunction, cases: &[TestCase<'_>], pins: &[PinAssertion], c0: i64, safe_lo: i64, safe_hi: i64) -> bool {
    if !pins.iter().all(|p| tf.body.eval(&p.args, c0) == Some(&p.expected)) {
        return false;
    }
    for c in safe_lo..=safe_hi {
        if c == c0 {
            continue;
        }
        let still_passes = cases_all_pass(tf, cases, c) && pins.iter().all(|p| tf.body.eval(&p.args, c) == Some(&p.expected));
        if still_passes {
            return false;
        }
    }
    true
}

fn format_call(name: &str, args: &[i64]) -> String {
    let joined: Vec<String> = args.iter().map(i64::to_string).collect();
    format!("{name}({})", joined.join(", "))
}

fn format_pins(name: &str, pins: &[PinAssertion]) -> String {
    let parts: Vec<String> = pins.iter().map(|p| format!("`expect({}).toBe({})`", format_call(name, &p.args), p.expected)).collect();
    parts.join(" and ")
}
