//! Wire-identity injectivity and binary truncation collision prover (`wire-identity-truncation-collision`).
//!
//! Proves when an integer identifier accepted by an admission check lacks an upper bound `< 2^w`
//! while the binary wire encoder packs it into `w` bits (8 or 16 bits), yielding the minimal
//! colliding distinct pair `(x, y)` with `(y - x) % 2^w == 0` that encodes to identical wire bytes.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Span, Witness};
use crate::model::{
    AdmissionCheck, CallableKey, CheckedTarget, ConstraintExpr, ExportSource, FileId, FileKind, FlowSink, GuardRewriteSite, IntConstraint,
    Program, WireCallRef,
};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_SAFE_INTEGER: i128 = (1i128 << 53) - 1;

pub static RULE: Rule = Rule {
    id: "wire-identity-truncation-collision",
    summary: "An integer identifier is admitted without an upper bound matching its 8-bit or 16-bit binary wire encoding, allowing distinct IDs to collide on the wire",
    help: "reject values above the maximal lossless wire bound (`<= 0xffff` for 16-bit, `<= 0xff` for 8-bit) at admission",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

/// An inclusive integer interval `[lo, hi]` with `lo <= hi`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct IntInterval {
    pub lo: i128,
    pub hi: i128,
}

impl IntInterval {
    pub const fn new(lo: i128, hi: i128) -> Self {
        Self { lo, hi }
    }
}

/// Normalized set of sorted, disjoint, non-adjacent inclusive integer intervals.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct IntDomain {
    intervals: Vec<IntInterval>,
}

impl IntDomain {
    pub fn empty() -> Self {
        Self { intervals: Vec::new() }
    }

    pub fn nonneg_safe() -> Self {
        Self { intervals: vec![IntInterval::new(0, MAX_SAFE_INTEGER)] }
    }

    pub fn single(lo: i128, hi: i128) -> Self {
        if lo <= hi { Self { intervals: vec![IntInterval::new(lo, hi)] } } else { Self::empty() }
    }

    pub fn from_intervals(mut raw: Vec<IntInterval>) -> Self {
        raw.retain(|iv| iv.lo <= iv.hi);
        if raw.is_empty() {
            return Self::empty();
        }
        raw.sort_unstable();
        let mut merged: Vec<IntInterval> = Vec::with_capacity(raw.len());
        for iv in raw {
            if let Some(last) = merged.last_mut()
                && iv.lo <= last.hi.saturating_add(1)
            {
                last.hi = last.hi.max(iv.hi);
                continue;
            }
            merged.push(iv);
        }
        Self { intervals: merged }
    }

    pub fn intervals(&self) -> &[IntInterval] {
        &self.intervals
    }

    pub fn is_empty(&self) -> bool {
        self.intervals.is_empty()
    }

    pub fn intersect(&self, other: &Self) -> Self {
        let mut out = Vec::new();
        let (mut i, mut j) = (0usize, 0usize);
        while i < self.intervals.len() && j < other.intervals.len() {
            let a = self.intervals[i];
            let b = other.intervals[j];
            let lo = a.lo.max(b.lo);
            let hi = a.hi.min(b.hi);
            if lo <= hi {
                out.push(IntInterval::new(lo, hi));
            }
            if a.hi < b.hi {
                i += 1;
            } else {
                j += 1;
            }
        }
        Self { intervals: out }
    }

    pub fn union(&self, other: &Self) -> Self {
        let mut combined = Vec::with_capacity(self.intervals.len() + other.intervals.len());
        combined.extend_from_slice(&self.intervals);
        combined.extend_from_slice(&other.intervals);
        Self::from_intervals(combined)
    }

    pub fn complement(&self, universe: &Self) -> Self {
        let mut out = Vec::new();
        for &u in &universe.intervals {
            let mut cur_lo = u.lo;
            for &iv in &self.intervals {
                if iv.hi < cur_lo {
                    continue;
                }
                if iv.lo > u.hi {
                    break;
                }
                if iv.lo > cur_lo {
                    out.push(IntInterval::new(cur_lo, iv.lo - 1));
                }
                if iv.hi >= u.hi {
                    cur_lo = u.hi.saturating_add(1);
                    break;
                }
                cur_lo = iv.hi.saturating_add(1);
            }
            if cur_lo <= u.hi {
                out.push(IntInterval::new(cur_lo, u.hi));
            }
        }
        Self::from_intervals(out)
    }
}

/// Find the colliding distinct pair `(x, y)` in `domain` with `x < y` and `(y - x) % 2^width_bits == 0`
/// that minimizes `(y, x)`, using checked `i128` interval arithmetic.
pub fn find_min_collision(domain: &IntDomain, width_bits: u8) -> Option<(i128, i128)> {
    if width_bits == 0 || width_bits > 62 {
        return None;
    }
    let m = 1i128 << u32::from(width_bits);
    let ivs = domain.intervals();
    let mut best: Option<(i128, i128)> = None;

    for (i, a_iv) in ivs.iter().enumerate() {
        let (a, b) = (a_iv.lo, a_iv.hi);
        for c_iv in &ivs[i..] {
            let (c, d) = (c_iv.lo, c_iv.hi);
            let Some(diff_cb) = c.checked_sub(b) else { continue };
            let q_min = if diff_cb <= 0 {
                1i128
            } else {
                let Some(q) = (diff_cb - 1).checked_div(m).and_then(|v| v.checked_add(1)) else { continue };
                1i128.max(q)
            };
            let Some(step) = q_min.checked_mul(m) else { continue };
            let Some(span_da) = d.checked_sub(a) else { continue };
            if step > span_da {
                continue;
            }
            let Some(c_minus_step) = c.checked_sub(step) else { continue };
            let x_init = a.max(c_minus_step);
            let Some(y_init) = x_init.checked_add(step) else { continue };
            // When `y_init == c`, a larger multiple `q <= (c - a) / m` can keep `y == c` with a smaller `x >= a`.
            let (x, y) = if y_init == c {
                let Some(c_minus_a) = c.checked_sub(a) else { continue };
                let q_best = c_minus_a / m;
                let Some(best_step) = q_best.checked_mul(m) else { continue };
                let Some(x_small) = c.checked_sub(best_step) else { continue };
                (x_small, c)
            } else {
                (x_init, y_init)
            };
            if best.is_none_or(|(bx, by)| (y, x) < (by, bx)) {
                best = Some((x, y));
            }
        }
    }
    best
}

/// Evaluate an admission `ConstraintExpr` over `universe` after pushing negations to leaves.
/// Returns `None` if an opaque `Unknown` appears in a positive disjunction (preventing sound bounds).
pub fn eval_constraint(expr: &ConstraintExpr, universe: &IntDomain) -> Option<IntDomain> {
    eval_nnf(expr, false, universe)
}

fn eval_nnf(expr: &ConstraintExpr, negated: bool, universe: &IntDomain) -> Option<IntDomain> {
    match expr {
        ConstraintExpr::Unknown => Some(universe.clone()),
        ConstraintExpr::Not(inner) => eval_nnf(inner, !negated, universe),
        ConstraintExpr::And(parts) => {
            if negated {
                eval_or_parts(parts, true, universe)
            } else {
                eval_and_parts(parts, false, universe)
            }
        }
        ConstraintExpr::Or(parts) => {
            if negated {
                eval_and_parts(parts, true, universe)
            } else {
                eval_or_parts(parts, false, universe)
            }
        }
        ConstraintExpr::Atom(atom) => Some(eval_atom(*atom, negated, universe)),
    }
}

fn eval_and_parts(parts: &[ConstraintExpr], negated: bool, universe: &IntDomain) -> Option<IntDomain> {
    let mut acc = universe.clone();
    for p in parts {
        let d = eval_nnf(p, negated, universe)?;
        acc = acc.intersect(&d);
        if acc.is_empty() {
            break;
        }
    }
    Some(acc)
}

fn eval_or_parts(parts: &[ConstraintExpr], negated: bool, universe: &IntDomain) -> Option<IntDomain> {
    let mut acc = IntDomain::empty();
    for p in parts {
        if is_unknown_leaf(p) {
            return None;
        }
        let d = eval_nnf(p, negated, universe)?;
        acc = acc.union(&d);
    }
    Some(acc)
}

fn is_unknown_leaf(expr: &ConstraintExpr) -> bool {
    match expr {
        ConstraintExpr::Unknown => true,
        ConstraintExpr::Not(inner) => is_unknown_leaf(inner),
        _ => false,
    }
}

fn eval_atom(atom: IntConstraint, negated: bool, universe: &IntDomain) -> IntDomain {
    let atom = if negated {
        match atom {
            IntConstraint::IsInteger | IntConstraint::IsSafeInteger | IntConstraint::IsNumber => return IntDomain::empty(),
            IntConstraint::Ge(k) => IntConstraint::Lt(k),
            IntConstraint::Gt(k) => IntConstraint::Le(k),
            IntConstraint::Le(k) => IntConstraint::Gt(k),
            IntConstraint::Lt(k) => IntConstraint::Ge(k),
            IntConstraint::Eq(k) => IntConstraint::Ne(k),
            IntConstraint::Ne(k) => IntConstraint::Eq(k),
        }
    } else {
        atom
    };
    let raw = match atom {
        IntConstraint::IsInteger | IntConstraint::IsSafeInteger | IntConstraint::IsNumber => universe.clone(),
        IntConstraint::Ge(k) => IntDomain::single(k, MAX_SAFE_INTEGER),
        IntConstraint::Gt(k) => IntDomain::single(k.saturating_add(1), MAX_SAFE_INTEGER),
        IntConstraint::Le(k) => IntDomain::single(-MAX_SAFE_INTEGER, k),
        IntConstraint::Lt(k) => IntDomain::single(-MAX_SAFE_INTEGER, k.saturating_sub(1)),
        IntConstraint::Eq(k) => IntDomain::single(k, k),
        IntConstraint::Ne(k) => IntDomain::single(k, k).complement(universe),
    };
    raw.intersect(universe)
}

/// A proven wire-identity truncation collision shared by the lint rule and the planner solver.
#[derive(Clone, Debug)]
pub struct WireCollision {
    pub admission_file: FileId,
    pub admission_span: Span,
    pub admission_anchor: String,
    pub expr_text: String,
    pub width_bits: u8,
    pub witness_pair: (i128, i128),
    pub encoder_file: FileId,
    pub encoder_span: Span,
    pub encoder_anchor: String,
    pub flow_site: Option<(FileId, Span)>,
    pub rewrite: Option<GuardRewriteSite>,
}

#[derive(Clone, Debug)]
struct EncoderTarget {
    width_bits: u8,
    encoder_file: FileId,
    encoder_span: Span,
    encoder_anchor: String,
}

#[derive(Clone, Debug)]
struct ResolvedFlow {
    file: FileId,
    enclosing: CallableKey,
    target: CheckedTarget,
    encoder: EncoderTarget,
    span: Span,
}

#[derive(Clone, Debug)]
struct CombinedAdmission<'a> {
    file: FileId,
    primary: &'a AdmissionCheck,
    domain: IntDomain,
    has_numeric_check: bool,
    scope_span: Span,
    rewrite: Option<GuardRewriteSite>,
}

/// Prove all wire-identity truncation collisions across `program`.
pub fn detect(program: &Program) -> Vec<WireCollision> {
    let encoders = propagate_encoders(program);
    let flows = resolve_flows(program, &encoders);
    if flows.is_empty() {
        return Vec::new();
    }

    let admissions = combine_admissions(program);
    let mut best_by_site: BTreeMap<(FileId, u32, u32, String), WireCollision> = BTreeMap::new();

    for adm in &admissions {
        if is_wraparound_target(&adm.primary.target) {
            continue;
        }
        let matched = find_matching_flows(program, adm, &flows);
        for flow in matched {
            let Some((x, y)) = find_min_collision(&adm.domain, flow.encoder.width_bits) else {
                continue;
            };
            let key = (adm.file, adm.primary.span.start, adm.primary.span.end, adm.primary.expr_text.clone());
            let flow_site =
                (flow.file != flow.encoder.encoder_file || flow.span != flow.encoder.encoder_span).then_some((flow.file, flow.span));
            let candidate = WireCollision {
                admission_file: adm.file,
                admission_span: adm.primary.span,
                admission_anchor: adm.primary.anchor.clone(),
                expr_text: adm.primary.expr_text.clone(),
                width_bits: flow.encoder.width_bits,
                witness_pair: (x, y),
                encoder_file: flow.encoder.encoder_file,
                encoder_span: flow.encoder.encoder_span,
                encoder_anchor: flow.encoder.encoder_anchor.clone(),
                flow_site,
                rewrite: adm.rewrite.clone(),
            };
            match best_by_site.get(&key) {
                Some(prev) if (prev.width_bits, prev.witness_pair.1, prev.witness_pair.0) <= (candidate.width_bits, y, x) => {}
                _ => {
                    best_by_site.insert(key, candidate);
                }
            }
        }
    }

    best_by_site.into_values().collect()
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    for col in detect(program) {
        let max_val = (1i128 << u32::from(col.width_bits)) - 1;
        let (x, y) = col.witness_pair;
        let path = &program.files[col.admission_file].path;
        let message = format!(
            "`{}` is admitted without an upper bound `<= {max_val}` (`<= 0x{max_val:x}`) before {}-bit wire encoding, so distinct IDs {x} and {y} collide to identical wire bytes",
            col.expr_text, col.width_bits
        );
        let subject = format!("{}::{}::{}", col.admission_anchor, col.expr_text, col.width_bits);
        let mut finding = Finding::new(&RULE, path, col.admission_span, &col.admission_anchor, &subject, message);
        finding.measure = u32::from(col.width_bits);
        finding.witness.push(Witness {
            path: program.files[col.encoder_file].path.clone(),
            span: col.encoder_span,
            note: format!("{}-bit wire encoding in `{}` truncates modulo {}", col.width_bits, col.encoder_anchor, 1u32 << col.width_bits),
        });
        if let Some((flow_file, flow_span)) = col.flow_site {
            finding.witness.push(Witness {
                path: program.files[flow_file].path.clone(),
                span: flow_span,
                note: format!("admitted value `{}` flows into wire encoder here", col.expr_text),
            });
        }
        out.push(finding);
    }
}

type ParamKey = (FileId, CallableKey, usize);

fn propagate_encoders(program: &Program) -> BTreeMap<ParamKey, EncoderTarget> {
    let mut encoders: BTreeMap<ParamKey, EncoderTarget> = BTreeMap::new();
    let mut edges: Vec<(ParamKey, ParamKey)> = Vec::new();

    for (file_id, file) in program.files.iter().enumerate() {
        if file.kind != FileKind::Source {
            continue;
        }
        let wi = &file.wire_identity;
        for enc in &wi.encoders {
            if is_wraparound_name(&enc.param_name) {
                continue;
            }
            insert_encoder(
                &mut encoders,
                (file_id, enc.callable.clone(), enc.param_index),
                EncoderTarget {
                    width_bits: enc.width_bits,
                    encoder_file: file_id,
                    encoder_span: enc.span,
                    encoder_anchor: enc.anchor.clone(),
                },
            );
        }
        for edge in &wi.forward_edges {
            if edge.wrapped {
                continue;
            }
            if let Some((callee_file, callee_key)) = resolve_call_target(program, file_id, &edge.callee) {
                edges.push(((file_id, edge.caller.clone(), edge.caller_param), (callee_file, callee_key, edge.callee_arg)));
            }
        }
        // Join constructor `this.<field> = param` assignments with class method uses of `this.<field>`.
        for assign in &wi.class_field_assigns {
            if is_wraparound_name(&assign.param_name) || is_wraparound_name(&assign.field_name) {
                continue;
            }
            let ctor_key = (file_id, CallableKey::ClassCtor(assign.class.clone()), assign.param_index);
            for field_use in &wi.class_field_uses {
                if field_use.wrapped || field_use.class != assign.class || field_use.field_name != assign.field_name {
                    continue;
                }
                match &field_use.sink {
                    FlowSink::DirectEncode { width_bits, anchor } => {
                        insert_encoder(
                            &mut encoders,
                            ctor_key.clone(),
                            EncoderTarget {
                                width_bits: *width_bits,
                                encoder_file: file_id,
                                encoder_span: field_use.span,
                                encoder_anchor: anchor.clone(),
                            },
                        );
                    }
                    FlowSink::CallArg { callee, arg_index } => {
                        if let Some((callee_file, callee_key)) = resolve_call_target(program, file_id, callee) {
                            edges.push((ctor_key.clone(), (callee_file, callee_key, *arg_index)));
                        }
                    }
                }
            }
        }
    }

    for _ in 0..16 {
        let mut changed = false;
        for (caller, callee) in &edges {
            let Some(target) = encoders.get(callee).cloned() else { continue };
            if insert_encoder(&mut encoders, caller.clone(), target) {
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    encoders
}

fn insert_encoder(
    map: &mut BTreeMap<(FileId, CallableKey, usize), EncoderTarget>,
    key: (FileId, CallableKey, usize),
    cand: EncoderTarget,
) -> bool {
    match map.get(&key) {
        Some(prev) if prev.width_bits <= cand.width_bits => false,
        _ => {
            map.insert(key, cand);
            true
        }
    }
}

fn resolve_flows(program: &Program, encoders: &BTreeMap<(FileId, CallableKey, usize), EncoderTarget>) -> Vec<ResolvedFlow> {
    let mut out = Vec::new();
    for (file_id, file) in program.files.iter().enumerate() {
        if file.kind != FileKind::Source {
            continue;
        }
        for flow in &file.wire_identity.value_flows {
            if flow.wrapped || is_wraparound_target(&flow.target) {
                continue;
            }
            let encoder = match &flow.sink {
                FlowSink::DirectEncode { width_bits, anchor } => Some(EncoderTarget {
                    width_bits: *width_bits,
                    encoder_file: file_id,
                    encoder_span: flow.span,
                    encoder_anchor: anchor.clone(),
                }),
                FlowSink::CallArg { callee, arg_index } => resolve_call_target(program, file_id, callee)
                    .and_then(|(callee_file, callee_key)| encoders.get(&(callee_file, callee_key, *arg_index)).cloned()),
            };
            if let Some(encoder) = encoder {
                out.push(ResolvedFlow {
                    file: file_id,
                    enclosing: flow.enclosing.clone(),
                    target: flow.target.clone(),
                    encoder,
                    span: flow.span,
                });
            }
        }
    }
    out
}

fn combine_admissions(program: &Program) -> Vec<CombinedAdmission<'_>> {
    let universe = IntDomain::nonneg_safe();
    let mut out = Vec::new();

    for (file_id, file) in program.files.iter().enumerate() {
        if file.kind != FileKind::Source || file.wire_identity.admissions.is_empty() {
            continue;
        }
        let checks = &file.wire_identity.admissions;
        let mut by_key: BTreeMap<(&CallableKey, &CheckedTarget), Vec<&AdmissionCheck>> = BTreeMap::new();
        for chk in checks {
            by_key.entry((&chk.enclosing, &chk.target)).or_default().push(chk);
        }
        for group in by_key.into_values() {
            let mut clusters: Vec<Vec<&AdmissionCheck>> = Vec::new();
            for chk in group {
                if let Some(cluster) =
                    clusters.iter_mut().find(|c| c.iter().any(|prev| spans_overlap_scope(prev, chk) || spans_overlap_scope(chk, prev)))
                {
                    cluster.push(chk);
                } else {
                    clusters.push(vec![chk]);
                }
            }
            for cluster in clusters {
                let Some(primary) = cluster.iter().copied().find(|c| c.has_numeric_check).or_else(|| cluster.first().copied()) else {
                    continue;
                };
                let mut domain = universe.clone();
                let mut valid = true;
                for chk in &cluster {
                    let Some(d) = eval_constraint(&chk.accepted, &universe) else {
                        valid = false;
                        break;
                    };
                    domain = domain.intersect(&d);
                }
                if !valid || domain.is_empty() {
                    continue;
                }
                let has_numeric_check = cluster.iter().any(|c| c.has_numeric_check);
                let scope_span =
                    cluster.iter().map(|c| c.scope_span).max_by_key(|s| s.end.saturating_sub(s.start)).unwrap_or(primary.scope_span);
                let rewrite = primary.rewrite.clone().or_else(|| cluster.iter().find_map(|c| c.rewrite.clone()));
                out.push(CombinedAdmission { file: file_id, primary, domain, has_numeric_check, scope_span, rewrite });
            }
        }
    }
    out
}

fn spans_overlap_scope(outer: &AdmissionCheck, inner: &AdmissionCheck) -> bool {
    (outer.scope_span.start <= inner.span.start && inner.span.end <= outer.scope_span.end)
        || (outer.is_return_predicate && inner.is_return_predicate)
}

fn find_matching_flows<'a>(program: &Program, adm: &CombinedAdmission<'_>, flows: &'a [ResolvedFlow]) -> Vec<&'a ResolvedFlow> {
    let mut matched = Vec::new();

    // 1. Same-callable flow inside the admission guard's scope.
    for flow in flows {
        if flow.file == adm.file
            && flow.enclosing == adm.primary.enclosing
            && targets_match(&adm.primary.target, &flow.target)
            && flow_within_scope(adm, flow)
        {
            matched.push(flow);
        }
    }
    if !matched.is_empty() {
        return matched;
    }

    // 2. Return predicate called by a guard (`if (!isValidSlot(slotId)) throw; encode(slotId)`).
    if adm.primary.is_return_predicate
        && let CheckedTarget::Local { param_index: Some(param_idx), .. } = &adm.primary.target
    {
        for (g_file, file) in program.files.iter().enumerate() {
            if file.kind != FileKind::Source {
                continue;
            }
            for pg in &file.wire_identity.predicate_guards {
                if pg.arg_index != *param_idx {
                    continue;
                }
                let Some((callee_file, callee_key)) = resolve_call_target(program, g_file, &pg.callee) else {
                    continue;
                };
                if callee_file != adm.file || callee_key != adm.primary.enclosing {
                    continue;
                }
                for flow in flows {
                    if flow.file == g_file
                        && flow.enclosing == pg.enclosing
                        && targets_match(&pg.target, &flow.target)
                        && pg.scope_span.start <= flow.span.start
                        && flow.span.end <= pg.scope_span.end
                    {
                        matched.push(flow);
                    }
                }
            }
        }
        if !matched.is_empty() {
            return matched;
        }
    }

    // 3. Same-file or same-package/directory property flow (`entry.ix` validated in one function/file
    // and passed into an encoder in another function/file).
    if adm.has_numeric_check
        && let CheckedTarget::Property { prop, .. } = &adm.primary.target
        && !is_generic_non_identity_prop(prop)
    {
        for flow in flows {
            if let CheckedTarget::Property { prop: flow_prop, .. } = &flow.target
                && flow_prop == prop
                && (flow.file == adm.file || same_package_or_dir(program, adm.file, flow.file))
            {
                matched.push(flow);
            }
        }
    }

    matched
}

fn flow_within_scope(adm: &CombinedAdmission<'_>, flow: &ResolvedFlow) -> bool {
    adm.scope_span.start <= flow.span.start && flow.span.end <= adm.scope_span.end
}

fn targets_match(a: &CheckedTarget, b: &CheckedTarget) -> bool {
    match (a, b) {
        (CheckedTarget::Local { name: na, .. }, CheckedTarget::Local { name: nb, .. }) => na == nb,
        (CheckedTarget::Property { prop: pa, object_hint: oa }, CheckedTarget::Property { prop: pb, object_hint: ob }) => {
            pa == pb && (oa.is_none() || ob.is_none() || oa == ob)
        }
        _ => false,
    }
}

fn same_package_or_dir(program: &Program, a: FileId, b: FileId) -> bool {
    let pa = &program.files[a].path;
    let pb = &program.files[b].path;
    match (program.workspace.package_of(pa), program.workspace.package_of(pb)) {
        (Some(pkg_a), Some(pkg_b)) => pkg_a.dir == pkg_b.dir,
        (None, None) => {
            let dir_a = pa.as_str().rsplit_once('/').map_or("", |(d, _)| d);
            let dir_b = pb.as_str().rsplit_once('/').map_or("", |(d, _)| d);
            dir_a == dir_b
                || dir_a.is_empty()
                || dir_b.is_empty()
                || dir_a.starts_with(&format!("{dir_b}/"))
                || dir_b.starts_with(&format!("{dir_a}/"))
        }
        _ => false,
    }
}

fn resolve_call_target(program: &Program, from_file: FileId, callee: &WireCallRef) -> Option<(FileId, CallableKey)> {
    match callee {
        WireCallRef::Direct { name, import } => {
            if let Some((imp_idx, exported)) = import {
                let (target_file, real_name) = resolve_export(program, from_file, *imp_idx, exported)?;
                Some((target_file, CallableKey::Function(real_name)))
            } else {
                Some((from_file, CallableKey::Function(name.clone())))
            }
        }
        WireCallRef::Member { object, is_this, method, import } => {
            if *is_this {
                return Some((from_file, CallableKey::ClassMethod { class: object.clone(), method: method.clone() }));
            }
            if let Some((imp_idx, exported)) = import {
                if exported == "*" {
                    let target_file = program.imports.target(from_file, *imp_idx)?;
                    return Some((target_file, CallableKey::Function(method.clone())));
                }
                let (target_file, real_obj) = resolve_export(program, from_file, *imp_idx, exported)?;
                Some((target_file, CallableKey::ObjectMethod { object: real_obj, method: method.clone() }))
            } else {
                Some((from_file, CallableKey::ObjectMethod { object: object.clone(), method: method.clone() }))
            }
        }
        WireCallRef::New { class_name, import } => {
            if let Some((imp_idx, exported)) = import {
                let (target_file, real_class) = resolve_export(program, from_file, *imp_idx, exported)?;
                Some((target_file, CallableKey::ClassCtor(real_class)))
            } else {
                Some((from_file, CallableKey::ClassCtor(class_name.clone())))
            }
        }
    }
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

fn is_wraparound_target(target: &CheckedTarget) -> bool {
    match target {
        CheckedTarget::Local { name, .. } => is_wraparound_name(name),
        CheckedTarget::Property { prop, .. } => is_wraparound_name(prop),
    }
}

/// Intentional wraparound sequence/hash/checksum/color/bitfield identifiers.
pub fn is_wraparound_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    const SUBSTRINGS: &[&str] =
        &["seq", "nonce", "crc", "hash", "checksum", "color", "colour", "rgb", "alpha", "byte", "mask", "flags", "bits", "wrap"];
    if SUBSTRINGS.iter().any(|pat| lower.contains(pat)) {
        return true;
    }
    split_ident_tokens(name).iter().any(|tok| matches!(tok.as_str(), "mod" | "modulo" | "flag" | "bit"))
}

fn split_ident_tokens(name: &str) -> Vec<String> {
    let mut tokens = Vec::new();
    let mut cur = String::new();
    let chars: Vec<char> = name.chars().collect();
    for (i, &ch) in chars.iter().enumerate() {
        if !ch.is_ascii_alphanumeric() {
            if !cur.is_empty() {
                tokens.push(std::mem::take(&mut cur));
            }
            continue;
        }
        let boundary = !cur.is_empty()
            && ((ch.is_ascii_uppercase() && chars[i - 1].is_ascii_lowercase()) || (ch.is_ascii_digit() != chars[i - 1].is_ascii_digit()));
        if boundary {
            tokens.push(std::mem::take(&mut cur));
        }
        cur.push(ch.to_ascii_lowercase());
    }
    if !cur.is_empty() {
        tokens.push(cur);
    }
    tokens
}

fn is_generic_non_identity_prop(prop: &str) -> bool {
    matches!(
        prop,
        "length"
            | "size"
            | "count"
            | "width"
            | "height"
            | "x"
            | "y"
            | "z"
            | "top"
            | "left"
            | "right"
            | "bottom"
            | "offset"
            | "start"
            | "end"
            | "min"
            | "max"
            | "value"
            | "data"
            | "timeout"
            | "delay"
            | "limit"
            | "version"
            | "level"
            | "depth"
            | "weight"
            | "score"
            | "age"
            | "year"
            | "month"
            | "day"
            | "hour"
            | "minute"
            | "second"
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn brute_force_min_collision(domain: &IntDomain, width_bits: u8) -> Option<(i128, i128)> {
        let m = 1i128 << u32::from(width_bits);
        let mut pts = Vec::new();
        for iv in domain.intervals() {
            for v in iv.lo..=iv.hi {
                pts.push(v);
            }
        }
        let mut best: Option<(i128, i128)> = None;
        for (i, &x) in pts.iter().enumerate() {
            for &y in &pts[i + 1..] {
                if (y - x) % m == 0 && best.is_none_or(|(bx, by)| (y, x) < (by, bx)) {
                    best = Some((x, y));
                }
            }
        }
        best
    }

    fn domain_from_bitmask(mask: u32, offset: i128) -> IntDomain {
        let mut ivs = Vec::new();
        for bit in 0..32u32 {
            if (mask & (1 << bit)) != 0 {
                let v = offset + i128::from(bit);
                ivs.push(IntInterval::new(v, v));
            }
        }
        IntDomain::from_intervals(ivs)
    }

    #[test]
    fn interval_solver_matches_brute_force_exhaustively_widths_1_to_8() {
        for width in 1..=8u8 {
            for offset in [0i128, 3] {
                for mask in 0u32..(1u32 << 10) {
                    let dom = domain_from_bitmask(mask, offset);
                    assert_eq!(
                        find_min_collision(&dom, width),
                        brute_force_min_collision(&dom, width),
                        "mismatch at width={width}, offset={offset}, dom={:?}",
                        dom.intervals()
                    );
                }
            }
        }

        let spread_cases: Vec<Vec<(i128, i128)>> = vec![
            vec![(0, 7), (10, 12)],
            vec![(1, 5), (9, 14), (17, 25)],
            vec![(0, 255)],
            vec![(0, 256)],
            vec![(1, 256)],
            vec![(1, 257)],
            vec![(0, 255), (257, 300)],
            vec![(5, 100), (150, 200), (260, 400)],
            vec![(10, 19), (25, 35), (266, 266)],
            vec![(0, 127), (129, 255), (257, 384)],
            vec![(3, 3), (3 + 128, 3 + 128)],
            vec![(3, 3), (3 + 256, 3 + 256)],
            vec![(7, 20), (30, 50), (100, 120), (263, 270)],
        ];
        for width in 1..=8u8 {
            for case in &spread_cases {
                let dom = IntDomain::from_intervals(case.iter().map(|&(a, b)| IntInterval::new(a, b)).collect());
                assert_eq!(
                    find_min_collision(&dom, width),
                    brute_force_min_collision(&dom, width),
                    "spread mismatch at width={width}, dom={:?}",
                    dom.intervals()
                );
            }
        }
    }

    #[test]
    fn interval_solver_handles_telefunc_16bit_and_holes_and_bounds() {
        let nonneg = IntDomain::nonneg_safe();
        assert_eq!(find_min_collision(&nonneg, 16), Some((0, 65_536)));
        assert_eq!(find_min_collision(&nonneg, 8), Some((0, 256)));

        let fixed16 = IntDomain::single(0, 0xffff);
        assert_eq!(find_min_collision(&fixed16, 16), None);

        let fixed8 = IntDomain::single(0, 0xff);
        assert_eq!(find_min_collision(&fixed8, 8), None);

        let pos = IntDomain::single(1, MAX_SAFE_INTEGER);
        assert_eq!(find_min_collision(&pos, 16), Some((1, 65_537)));

        let hole_expr =
            ConstraintExpr::And(vec![ConstraintExpr::Atom(IntConstraint::Ge(0)), ConstraintExpr::Atom(IntConstraint::Ne(65_536))]);
        let dom = eval_constraint(&hole_expr, &nonneg).unwrap();
        assert_eq!(find_min_collision(&dom, 16), Some((1, 65_537)));
    }

    #[test]
    fn wraparound_name_filter_excludes_non_identities_but_keeps_module_id() {
        assert!(is_wraparound_name("seq"));
        assert!(is_wraparound_name("lastSeq"));
        assert!(is_wraparound_name("crc16"));
        assert!(is_wraparound_name("colorChannel"));
        assert!(is_wraparound_name("rgb"));
        assert!(is_wraparound_name("alpha"));
        assert!(is_wraparound_name("byteVal"));
        assert!(is_wraparound_name("bitmask"));
        assert!(is_wraparound_name("flags"));
        assert!(is_wraparound_name("wrapCounter"));
        assert!(is_wraparound_name("indexMod"));

        assert!(!is_wraparound_name("ix"));
        assert!(!is_wraparound_name("index"));
        assert!(!is_wraparound_name("slotId"));
        assert!(!is_wraparound_name("channelId"));
        assert!(!is_wraparound_name("moduleId"));
    }
}
