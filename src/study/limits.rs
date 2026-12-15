//! Pure Rust SQL Cardinality & Dropped-Limit Prover (`--study limits`).
//!
//! Evaluates extracted `LIMIT`/`OFFSET` guard expressions over `{Absent, 0, 1, 2}` and guard
//! breakpoints against the SQL cardinality law `rows = min(n, max(0, input - offset))` across
//! simple `SELECT` queries (`1..=4` rows) and `UNION ALL` compound selects (`1..=3 × 1..=3` rows),
//! plus pagination controls, empty-input controls, inner-subquery propagation, and harmless
//! `OFFSET 0` omission checks.

use super::value_flow;
use crate::model::Program;
use crate::study::{StudyCase, StudySite, StudyStatus};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_NESTED_BLOCKS: usize = 8;
pub const MAX_FRAGMENTS: usize = 32;
pub const MAX_GUARD_PARTITIONS: usize = 64;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum LogicalOp {
    And,
    Or,
    NullishCoalesce,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum CmpOp {
    StrictEq,
    StrictNeq,
    LooseEq,
    LooseNeq,
    Gt,
    Ge,
    Lt,
    Le,
}

/// Parser-free guard expression IR over a clause's numeric/optional argument.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum GuardExpr {
    Param,
    ParamPresent,
    OtherIdent(String),
    Number(i64),
    Str(String),
    Bool(bool),
    Null,
    Undefined,
    TypeOf(Box<GuardExpr>),
    Not(Box<GuardExpr>),
    Logical { op: LogicalOp, left: Box<GuardExpr>, right: Box<GuardExpr> },
    Binary { op: CmpOp, left: Box<GuardExpr>, right: Box<GuardExpr> },
    Conditional { test: Box<GuardExpr>, consequent: Box<GuardExpr>, alternate: Box<GuardExpr> },
    ObjectPredicate,
    IsFiniteNumber(Box<GuardExpr>),
    IsNaN { global: bool, arg: Box<GuardExpr> },
    Opaque(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ClauseKind {
    Limit,
    Offset,
}

impl ClauseKind {
    pub fn keyword(self) -> &'static str {
        match self {
            Self::Limit => "LIMIT",
            Self::Offset => "OFFSET",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum ClauseValue {
    Literal(i64),
    Param {
        name: String,
        root: Option<String>,
        optional: bool,
        default_value: Option<i64>,
        coercion: Option<String>,
        explicit_zero_sentinel: bool,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClauseIr {
    pub kind: ClauseKind,
    pub guard: GuardExpr,
    pub value: ClauseValue,
    pub site: StudySite,
    pub guard_excerpt: String,
    pub fragment_var: Option<String>,
    pub tag_name: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum QueryBlockKind {
    SimpleSelect,
    CompoundUnionAll,
    UnsupportedSetOp(String),
}

impl QueryBlockKind {
    pub fn label(&self) -> String {
        match self {
            Self::SimpleSelect => "simple select".to_string(),
            Self::CompoundUnionAll => "compound select (UNION ALL)".to_string(),
            Self::UnsupportedSetOp(op) => format!("unsupported set operation ({op})"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QueryBlockIr {
    pub kind: QueryBlockKind,
    pub limit: Option<ClauseIr>,
    pub offset: Option<ClauseIr>,
    pub inner: Option<Box<QueryBlockIr>>,
    pub left: Option<Box<QueryBlockIr>>,
    pub right: Option<Box<QueryBlockIr>>,
}

impl QueryBlockIr {
    pub(super) fn depth(&self) -> usize {
        1 + [&self.inner, &self.left, &self.right].into_iter().filter_map(|b| b.as_ref().map(|b| b.depth())).max().unwrap_or(0)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LimitQueryIr {
    pub path: String,
    pub source_digest: String,
    pub fn_name: String,
    pub assembly_site: StudySite,
    pub block: QueryBlockIr,
    pub fragment_count: usize,
    pub nesting_depth: usize,
    pub independent_presence_site: Option<StudySite>,
    pub unknown_reason: Option<String>,
}

const ZERO_LIMIT_HEADLINE: &str = "A page size of zero lets one row through because the query drops its limit.";

const PAGINATION_CONTROLS: [(Option<usize>, usize); 7] =
    [(None, 0), (Some(1), 0), (Some(2), 0), (Some(1), 1), (Some(1), 2), (Some(2), 1), (Some(2), 2)];

// ---------------------------------------------------------------------------
// Pure-Rust ECMAScript Guard Evaluator
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum JsVal {
    Num(i64),
    Str(String),
    Bool(bool),
    Null,
    Undefined,
}

impl JsVal {
    fn to_boolean(&self) -> bool {
        match self {
            Self::Num(n) => *n != 0,
            Self::Str(s) => !s.is_empty(),
            Self::Bool(b) => *b,
            Self::Null | Self::Undefined => false,
        }
    }

    fn typeof_str(&self) -> &'static str {
        match self {
            Self::Num(_) => "number",
            Self::Str(_) => "string",
            Self::Bool(_) => "boolean",
            Self::Null => "object",
            Self::Undefined => "undefined",
        }
    }

    fn is_nullish(&self) -> bool {
        matches!(self, Self::Null | Self::Undefined)
    }
}

fn eval_guard_val(expr: &GuardExpr, param: Option<i64>) -> Result<JsVal, String> {
    match expr {
        GuardExpr::Param => Ok(param.map_or(JsVal::Undefined, JsVal::Num)),
        GuardExpr::ParamPresent => Ok(JsVal::Bool(param.is_some())),
        GuardExpr::OtherIdent(name) => Err(format!("unproven binding: guard references unrelated identifier `{name}`")),
        GuardExpr::Number(n) => Ok(JsVal::Num(*n)),
        GuardExpr::Str(s) => Ok(JsVal::Str(s.clone())),
        GuardExpr::Bool(b) => Ok(JsVal::Bool(*b)),
        GuardExpr::Null => Ok(JsVal::Null),
        GuardExpr::Undefined => Ok(JsVal::Undefined),
        GuardExpr::ObjectPredicate => Ok(JsVal::Bool(false)),
        GuardExpr::TypeOf(inner) => {
            let v = eval_guard_val(inner, param)?;
            Ok(JsVal::Str(v.typeof_str().to_string()))
        }
        GuardExpr::Not(inner) => {
            let v = eval_guard_val(inner, param)?;
            Ok(JsVal::Bool(!v.to_boolean()))
        }
        GuardExpr::IsFiniteNumber(inner) => {
            let v = eval_guard_val(inner, param)?;
            Ok(JsVal::Bool(matches!(v, JsVal::Num(_))))
        }
        GuardExpr::IsNaN { global, arg } => {
            let v = eval_guard_val(arg, param)?;
            let is_nan = match v {
                JsVal::Num(_) | JsVal::Bool(_) | JsVal::Null => false,
                JsVal::Undefined => *global,
                JsVal::Str(ref s) => *global && s.trim().parse::<i64>().is_err() && !s.trim().is_empty(),
            };
            Ok(JsVal::Bool(is_nan))
        }
        GuardExpr::Logical { op, left, right } => {
            let lv = eval_guard_val(left, param)?;
            match op {
                LogicalOp::And => {
                    if !lv.to_boolean() {
                        Ok(lv)
                    } else {
                        eval_guard_val(right, param)
                    }
                }
                LogicalOp::Or => {
                    if lv.to_boolean() {
                        Ok(lv)
                    } else {
                        eval_guard_val(right, param)
                    }
                }
                LogicalOp::NullishCoalesce => {
                    if lv.is_nullish() {
                        eval_guard_val(right, param)
                    } else {
                        Ok(lv)
                    }
                }
            }
        }
        GuardExpr::Binary { op, left, right } => {
            let lv = eval_guard_val(left, param)?;
            let rv = eval_guard_val(right, param)?;
            eval_binary(*op, &lv, &rv).map(JsVal::Bool)
        }
        GuardExpr::Conditional { test, consequent, alternate } => {
            let tv = eval_guard_val(test, param)?;
            if tv.to_boolean() { eval_guard_val(consequent, param) } else { eval_guard_val(alternate, param) }
        }
        GuardExpr::Opaque(reason) => Err(reason.clone()),
    }
}

fn eval_guard(expr: &GuardExpr, param: Option<i64>) -> Result<bool, String> {
    eval_guard_val(expr, param).map(|v| v.to_boolean())
}

fn eval_binary(op: CmpOp, left: &JsVal, right: &JsVal) -> Result<bool, String> {
    match op {
        CmpOp::StrictEq => Ok(strict_eq(left, right)),
        CmpOp::StrictNeq => Ok(!strict_eq(left, right)),
        CmpOp::LooseEq => Ok(loose_eq(left, right)),
        CmpOp::LooseNeq => Ok(!loose_eq(left, right)),
        CmpOp::Gt | CmpOp::Ge | CmpOp::Lt | CmpOp::Le => {
            let Some(a) = to_js_number(left) else { return Ok(false) };
            let Some(b) = to_js_number(right) else { return Ok(false) };
            Ok(match op {
                CmpOp::Gt => a > b,
                CmpOp::Ge => a >= b,
                CmpOp::Lt => a < b,
                CmpOp::Le => a <= b,
                _ => unreachable!(),
            })
        }
    }
}

fn strict_eq(a: &JsVal, b: &JsVal) -> bool {
    match (a, b) {
        (JsVal::Num(x), JsVal::Num(y)) => x == y,
        (JsVal::Str(x), JsVal::Str(y)) => x == y,
        (JsVal::Bool(x), JsVal::Bool(y)) => x == y,
        (JsVal::Null, JsVal::Null) | (JsVal::Undefined, JsVal::Undefined) => true,
        _ => false,
    }
}

fn loose_eq(a: &JsVal, b: &JsVal) -> bool {
    if strict_eq(a, b) {
        return true;
    }
    match (a, b) {
        (JsVal::Null, JsVal::Undefined) | (JsVal::Undefined, JsVal::Null) => true,
        (JsVal::Num(n), JsVal::Bool(flag)) | (JsVal::Bool(flag), JsVal::Num(n)) => *n == i64::from(*flag),
        (JsVal::Num(n), JsVal::Str(s)) | (JsVal::Str(s), JsVal::Num(n)) => {
            let trimmed = s.trim();
            if trimmed.is_empty() { *n == 0 } else { trimmed.parse::<i64>().is_ok_and(|p| p == *n) }
        }
        _ => false,
    }
}

/// Returns `None` for `NaN` (`undefined` or non-numeric string), matching JS `ToNumber`.
fn to_js_number(v: &JsVal) -> Option<i64> {
    match v {
        JsVal::Num(n) => Some(*n),
        JsVal::Bool(b) => Some(i64::from(*b)),
        JsVal::Null => Some(0),
        JsVal::Undefined => None,
        JsVal::Str(s) => {
            let trimmed = s.trim();
            if trimmed.is_empty() { Some(0) } else { trimmed.parse::<i64>().ok() }
        }
    }
}

// ---------------------------------------------------------------------------
// Guard Diagnostics: Partition Counting, Negative Sentinels & Zero Sentinels
// ---------------------------------------------------------------------------

fn collect_guard_constants(expr: &GuardExpr, out: &mut BTreeSet<i64>) {
    match expr {
        GuardExpr::Number(n) => {
            out.insert(*n);
        }
        GuardExpr::TypeOf(inner) | GuardExpr::Not(inner) | GuardExpr::IsFiniteNumber(inner) | GuardExpr::IsNaN { arg: inner, .. } => {
            collect_guard_constants(inner, out);
        }
        GuardExpr::Logical { left, right, .. } | GuardExpr::Binary { left, right, .. } => {
            collect_guard_constants(left, out);
            collect_guard_constants(right, out);
        }
        GuardExpr::Conditional { test, consequent, alternate } => {
            collect_guard_constants(test, out);
            collect_guard_constants(consequent, out);
            collect_guard_constants(alternate, out);
        }
        _ => {}
    }
}

fn guard_partition_count(clause: Option<&ClauseIr>) -> usize {
    let Some(c) = clause else { return 1 };
    let mut consts = BTreeSet::new();
    consts.insert(0);
    collect_guard_constants(&c.guard, &mut consts);
    // Intervals induced by k constants: 2*k + 1 numeric intervals + 1 Absent partition.
    2 * consts.len() + 2
}

fn block_partition_count(block: &QueryBlockIr) -> usize {
    let mut total = guard_partition_count(block.limit.as_ref()).saturating_mul(guard_partition_count(block.offset.as_ref()));
    if let Some(inner) = &block.inner {
        total = total.saturating_mul(block_partition_count(inner));
    }
    if let Some(left) = &block.left {
        total = total.saturating_mul(block_partition_count(left));
    }
    if let Some(right) = &block.right {
        total = total.saturating_mul(block_partition_count(right));
    }
    total
}

fn has_negative_sentinel_comparison(expr: &GuardExpr) -> bool {
    match expr {
        GuardExpr::Binary { left, right, .. } => {
            let direct_neg = (matches!(left.as_ref(), GuardExpr::Param) && matches!(right.as_ref(), GuardExpr::Number(n) if *n < 0))
                || (matches!(right.as_ref(), GuardExpr::Param) && matches!(left.as_ref(), GuardExpr::Number(n) if *n < 0));
            direct_neg || has_negative_sentinel_comparison(left) || has_negative_sentinel_comparison(right)
        }
        GuardExpr::Logical { left, right, .. } => has_negative_sentinel_comparison(left) || has_negative_sentinel_comparison(right),
        GuardExpr::Not(inner) | GuardExpr::TypeOf(inner) | GuardExpr::IsFiniteNumber(inner) | GuardExpr::IsNaN { arg: inner, .. } => {
            has_negative_sentinel_comparison(inner)
        }
        GuardExpr::Conditional { test, consequent, alternate } => {
            has_negative_sentinel_comparison(test)
                || has_negative_sentinel_comparison(consequent)
                || has_negative_sentinel_comparison(alternate)
        }
        _ => false,
    }
}

fn has_explicit_zero_inequality(expr: &GuardExpr) -> bool {
    match expr {
        GuardExpr::Binary { op: CmpOp::StrictNeq | CmpOp::LooseNeq | CmpOp::StrictEq | CmpOp::LooseEq, left, right } => {
            (matches!(left.as_ref(), GuardExpr::Param) && matches!(right.as_ref(), GuardExpr::Number(0)))
                || (matches!(right.as_ref(), GuardExpr::Param) && matches!(left.as_ref(), GuardExpr::Number(0)))
        }
        GuardExpr::Logical { left, right, .. } => has_explicit_zero_inequality(left) || has_explicit_zero_inequality(right),
        GuardExpr::Not(inner) => has_explicit_zero_inequality(inner),
        _ => false,
    }
}

fn validate_clause(clause: &ClauseIr) -> Result<(), String> {
    if let ClauseValue::Param { name, optional, default_value, coercion, explicit_zero_sentinel, .. } = &clause.value {
        if let Some(c) = coercion {
            return Err(format!("unmodeled coercion on {} parameter `{name}`: {c}", clause.kind.keyword()));
        }
        if default_value.is_some_and(|v| v < 0) || has_negative_sentinel_comparison(&clause.guard) {
            return Err(format!(
                "negative sentinel protocol on {} parameter `{name}` without an explicit cap contract",
                clause.kind.keyword()
            ));
        }
        if clause.kind == ClauseKind::Limit {
            if *explicit_zero_sentinel || has_explicit_zero_inequality(&clause.guard) {
                return Err(format!("explicit zero-as-unlimited sentinel on LIMIT parameter `{name}` without an explicit cap contract"));
            }
            if !*optional && eval_guard(&clause.guard, Some(0)) == Ok(false) {
                return Err(format!(
                    "non-optional numeric LIMIT parameter `{name}` treats 0 as unbounded without a separate absence channel"
                ));
            }
        }
    }
    Ok(())
}

fn validate_block(block: &QueryBlockIr) -> Result<(), String> {
    if let QueryBlockKind::UnsupportedSetOp(ref op) = block.kind {
        return Err(format!("unsupported set operation `{op}` (first release models simple SELECT and UNION ALL only)"));
    }
    if let Some(l) = &block.limit {
        validate_clause(l)?;
    }
    if let Some(o) = &block.offset {
        validate_clause(o)?;
    }
    if let Some(inner) = &block.inner {
        validate_block(inner)?;
    }
    if let Some(left) = &block.left {
        validate_block(left)?;
    }
    if let Some(right) = &block.right {
        validate_block(right)?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Cardinality-Law Solver
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
struct MinimalWitness {
    description: String,
    input_summary: String,
    expected_rows: usize,
    actual_rows: usize,
    missing_clause: String,
    is_zero_limit_drop: bool,
}

#[derive(Debug, Clone)]
struct LimitProof {
    query_kind: QueryBlockKind,
    zero_limit_total: usize,
    zero_limit_wrong: usize,
    zero_limit_extra_rows: usize,
    controls_total: usize,
    controls_clean: usize,
    empty_controls_total: usize,
    empty_controls_clean: usize,
    breakpoint_violations: usize,
    inner_zero_limit_violations: usize,
    guard_partitions: usize,
    offset_zero_harmless_omission: bool,
    inner_blocks_capped_to_zero: bool,
    minimal_witness: Option<MinimalWitness>,
}

impl LimitProof {
    fn has_bug(&self) -> bool {
        self.zero_limit_wrong > 0
            || self.controls_clean < self.controls_total
            || self.empty_controls_clean < self.empty_controls_total
            || self.breakpoint_violations > 0
            || self.inner_zero_limit_violations > 0
    }
}

/// Evaluates a static/inner child query block on `raw_rows` (using its literal clauses, or unbounded when parameterized).
fn eval_child_static_rows(child: &QueryBlockIr, raw_rows: usize) -> usize {
    let base_rows = match &child.inner {
        Some(grandchild) => eval_child_static_rows(grandchild, raw_rows),
        None => raw_rows,
    };
    let offset = match child.offset.as_ref().map(|c| &c.value) {
        Some(ClauseValue::Literal(n)) if *n >= 0 => *n as usize,
        _ => 0,
    };
    let limit = match child.limit.as_ref().map(|c| &c.value) {
        Some(ClauseValue::Literal(n)) if *n >= 0 => Some(*n as usize),
        _ => None,
    };
    base_rows.saturating_sub(offset).min(limit.unwrap_or(usize::MAX))
}

#[derive(Debug, Clone, Copy)]
struct EvalResult {
    expected: usize,
    actual: usize,
    limit_emitted_when_absent: bool,
    offset_dropped: bool,
}

fn eval_outer_block(block: &QueryBlockIr, input_rows: usize, limit_arg: Option<usize>, offset_arg: usize) -> Result<EvalResult, String> {
    // Reference cardinality law: `rows = min(n, max(0, input - offset))`.
    let ref_limit = match block.limit.as_ref().map(|c| &c.value) {
        Some(ClauseValue::Literal(n)) if *n >= 0 => Some(*n as usize),
        Some(ClauseValue::Param { .. }) => limit_arg,
        _ => None,
    };
    let ref_offset = match block.offset.as_ref().map(|c| &c.value) {
        Some(ClauseValue::Literal(n)) if *n >= 0 => *n as usize,
        Some(ClauseValue::Param { .. }) => offset_arg,
        _ => 0,
    };
    let expected = input_rows.saturating_sub(ref_offset).min(ref_limit.unwrap_or(usize::MAX));

    // Actual emitted LIMIT clause under extracted guard.
    let mut limit_emitted_when_absent = false;
    let actual_limit = match &block.limit {
        Some(clause) => match &clause.value {
            ClauseValue::Literal(n) if *n >= 0 => {
                if eval_guard(&clause.guard, Some(*n))? {
                    Some(*n as usize)
                } else {
                    None
                }
            }
            ClauseValue::Param { .. } => {
                let param_val = limit_arg.map(|v| v as i64);
                let emitted = eval_guard(&clause.guard, param_val)?;
                match (limit_arg, emitted) {
                    (Some(n), true) => Some(n),
                    (Some(_), false) | (None, false) => None,
                    (None, true) => {
                        limit_emitted_when_absent = true;
                        None
                    }
                }
            }
            _ => None,
        },
        None => None,
    };

    // Actual emitted OFFSET clause under extracted guard.
    let mut offset_dropped = false;
    let actual_offset = match &block.offset {
        Some(clause) => match &clause.value {
            ClauseValue::Literal(n) if *n >= 0 => {
                if eval_guard(&clause.guard, Some(*n))? {
                    *n as usize
                } else {
                    0
                }
            }
            ClauseValue::Param { .. } => {
                let emitted = eval_guard(&clause.guard, Some(offset_arg as i64))?;
                if emitted {
                    offset_arg
                } else {
                    offset_dropped = true;
                    0
                }
            }
            _ => 0,
        },
        None => 0,
    };

    let actual = input_rows.saturating_sub(actual_offset).min(actual_limit.unwrap_or(usize::MAX));
    Ok(EvalResult { expected, actual, limit_emitted_when_absent, offset_dropped })
}

fn prove_query(ir: &LimitQueryIr) -> Result<LimitProof, String> {
    if let Some(reason) = &ir.unknown_reason {
        return Err(reason.clone());
    }
    if ir.fragment_count > MAX_FRAGMENTS {
        return Err(format!("exceeded bounded fragment limit ({} > {MAX_FRAGMENTS})", ir.fragment_count));
    }
    if ir.nesting_depth > MAX_NESTED_BLOCKS {
        return Err(format!("exceeded bounded nested-block limit ({} > {MAX_NESTED_BLOCKS})", ir.nesting_depth));
    }
    let guard_partitions = block_partition_count(&ir.block);
    if guard_partitions > MAX_GUARD_PARTITIONS {
        return Err(format!("exceeded bounded guard partition limit ({guard_partitions} > {MAX_GUARD_PARTITIONS})"));
    }
    validate_block(&ir.block)?;

    let has_param_limit = matches!(ir.block.limit.as_ref().map(|c| &c.value), Some(ClauseValue::Param { .. }));
    let has_param_offset = matches!(ir.block.offset.as_ref().map(|c| &c.value), Some(ClauseValue::Param { .. }));

    // Build effective input bag sizes matching simple SELECT (1..=4) and compound UNION ALL (1..=3 × 1..=3).
    let bags: Vec<usize> = match ir.block.kind {
        QueryBlockKind::SimpleSelect => {
            (1..=4).map(|r| ir.block.inner.as_deref().map_or(r, |child| eval_child_static_rows(child, r))).collect()
        }
        QueryBlockKind::CompoundUnionAll => (1..=3)
            .flat_map(|l| {
                let l_eff = ir.block.left.as_deref().map_or(l, |c| eval_child_static_rows(c, l));
                (1..=3).map(move |r| {
                    let r_eff = ir.block.right.as_deref().map_or(r, |c| eval_child_static_rows(c, r));
                    l_eff + r_eff
                })
            })
            .collect(),
        QueryBlockKind::UnsupportedSetOp(ref op) => {
            return Err(format!("unsupported set operation `{op}`"));
        }
    };

    let inner_blocks_capped_to_zero = bags.iter().all(|&b| b == 0) && ir.block.inner.is_some();

    let mut zero_limit_wrong = 0usize;
    let mut zero_limit_extra_rows = 0usize;
    let mut controls_clean = 0usize;
    let mut first_control_witness: Option<MinimalWitness> = None;

    for &rows in &bags {
        let z = eval_outer_block(&ir.block, rows, Some(0), 0)?;
        if z.actual != z.expected {
            zero_limit_wrong += 1;
            zero_limit_extra_rows += z.actual.saturating_sub(z.expected);
        }
        for &(cap, off) in &PAGINATION_CONTROLS {
            let res = eval_outer_block(&ir.block, rows, cap, off)?;
            if res.actual == res.expected && !res.limit_emitted_when_absent {
                controls_clean += 1;
            } else if first_control_witness.is_none() {
                let desc = if res.limit_emitted_when_absent {
                    "LIMIT clause emitted even when the limit argument is absent".to_string()
                } else if res.offset_dropped {
                    format!("OFFSET {off} dropped, returning {} rows instead of {}", res.actual, res.expected)
                } else {
                    format!("returned {} rows instead of {} for limit={cap:?}, offset={off}", res.actual, res.expected)
                };
                first_control_witness = Some(MinimalWitness {
                    description: desc,
                    input_summary: format!("input_rows = {rows}, limit = {}, offset = {off}", fmt_opt(cap)),
                    expected_rows: res.expected,
                    actual_rows: res.actual,
                    missing_clause: if res.offset_dropped {
                        format!("OFFSET {off}")
                    } else if let Some(n) = cap {
                        format!("LIMIT {n}")
                    } else {
                        "omitted LIMIT".to_string()
                    },
                    is_zero_limit_drop: false,
                });
            }
        }
    }

    // Empty-input control: 0 rows with limit = 0, offset = 0.
    let empty_res = eval_outer_block(&ir.block, 0, Some(0), 0)?;
    let empty_controls_clean = usize::from(empty_res.actual == empty_res.expected && !empty_res.limit_emitted_when_absent);

    // Sweep extra nonnegative guard breakpoints beyond {0, 1, 2}.
    let mut extra_consts = BTreeSet::new();
    if let Some(l) = &ir.block.limit {
        collect_guard_constants(&l.guard, &mut extra_consts);
    }
    if let Some(o) = &ir.block.offset {
        collect_guard_constants(&o.guard, &mut extra_consts);
    }
    let mut breakpoint_violations = 0usize;
    for &c in &extra_consts {
        if c <= 2 || c > 1_000 {
            continue;
        }
        let c_usize = c as usize;
        for probe in [c_usize.saturating_sub(1), c_usize, c_usize + 1] {
            let input_rows = probe + 2;
            if has_param_limit {
                let res = eval_outer_block(&ir.block, input_rows, Some(probe), 0)?;
                if res.actual != res.expected {
                    breakpoint_violations += 1;
                    if first_control_witness.is_none() {
                        first_control_witness = Some(MinimalWitness {
                            description: format!("LIMIT {probe} dropped at guard breakpoint {c}"),
                            input_summary: format!("input_rows = {input_rows}, limit = {probe}, offset = 0"),
                            expected_rows: res.expected,
                            actual_rows: res.actual,
                            missing_clause: format!("LIMIT {probe}"),
                            is_zero_limit_drop: probe == 0,
                        });
                    }
                }
            }
            if has_param_offset {
                let res = eval_outer_block(&ir.block, input_rows, Some(2), probe)?;
                if res.actual != res.expected {
                    breakpoint_violations += 1;
                    if first_control_witness.is_none() {
                        first_control_witness = Some(MinimalWitness {
                            description: format!("OFFSET {probe} dropped at guard breakpoint {c}"),
                            input_summary: format!("input_rows = {input_rows}, limit = 2, offset = {probe}"),
                            expected_rows: res.expected,
                            actual_rows: res.actual,
                            missing_clause: format!("OFFSET {probe}"),
                            is_zero_limit_drop: false,
                        });
                    }
                }
            }
        }
    }

    // Check inner subquery parameterized `LIMIT 0` propagation through outer block.
    let mut inner_zero_limit_violations = 0usize;
    let mut inner_witness: Option<MinimalWitness> = None;
    if let Some(inner) = &ir.block.inner
        && matches!(inner.limit.as_ref().map(|c| &c.value), Some(ClauseValue::Param { .. }))
    {
        for raw in 1..=4usize {
            let inner_eval = eval_outer_block(inner, raw, Some(0), 0)?;
            // Pass inner expected vs inner actual through outer block (with outer limit=1 if parameterized, or outer's literal).
            let outer_cap = if has_param_limit { Some(1) } else { None };
            let exp_out = eval_outer_block(&ir.block, inner_eval.expected, outer_cap, 0)?.expected;
            let act_out = eval_outer_block(&ir.block, inner_eval.actual, outer_cap, 0)?.actual;
            if act_out != exp_out {
                inner_zero_limit_violations += 1;
                if inner_witness.is_none() {
                    inner_witness = Some(MinimalWitness {
                        description: format!(
                            "inner LIMIT 0 dropped, leaking {} row(s) through the outer query (expected {})",
                            act_out, exp_out
                        ),
                        input_summary: format!("input_rows = {raw}, inner_limit = 0, outer_limit = {}", fmt_opt(outer_cap)),
                        expected_rows: exp_out,
                        actual_rows: act_out,
                        missing_clause: "inner LIMIT 0".to_string(),
                        is_zero_limit_drop: true,
                    });
                }
            }
        }
    }

    // Check harmless `OFFSET 0` omission: guard evaluates to false on 0, yet cardinality is preserved.
    let offset_zero_harmless_omission = if let Some(off_clause) = &ir.block.offset {
        matches!(off_clause.value, ClauseValue::Param { .. })
            && eval_guard(&off_clause.guard, Some(0)) == Ok(false)
            && controls_clean == bags.len() * PAGINATION_CONTROLS.len()
    } else {
        false
    };

    // Shrink first zero-limit divergence to the smallest reachable input row count (preferring 1 row).
    let minimal_witness = if zero_limit_wrong > 0 {
        shrink_zero_limit_witness(&ir.block)?
    } else if inner_witness.is_some() {
        inner_witness
    } else {
        first_control_witness
    };

    Ok(LimitProof {
        query_kind: ir.block.kind.clone(),
        zero_limit_total: bags.len(),
        zero_limit_wrong,
        zero_limit_extra_rows,
        controls_total: bags.len() * PAGINATION_CONTROLS.len(),
        controls_clean,
        empty_controls_total: 1,
        empty_controls_clean,
        breakpoint_violations,
        inner_zero_limit_violations,
        guard_partitions,
        offset_zero_harmless_omission,
        inner_blocks_capped_to_zero,
        minimal_witness,
    })
}

fn shrink_zero_limit_witness(block: &QueryBlockIr) -> Result<Option<MinimalWitness>, String> {
    let limit_param_name = match block.limit.as_ref().map(|c| &c.value) {
        Some(ClauseValue::Param { name, .. }) => name.as_str(),
        _ => "limit",
    };
    let has_offset = block.offset.is_some();

    match block.kind {
        QueryBlockKind::SimpleSelect => {
            for raw in 1..=8usize {
                let eff = block.inner.as_deref().map_or(raw, |c| eval_child_static_rows(c, raw));
                let res = eval_outer_block(block, eff, Some(0), 0)?;
                if res.actual > res.expected {
                    let input_summary = if has_offset {
                        format!("input_rows = {raw}, {limit_param_name} = 0, offset = 0")
                    } else {
                        format!("input_rows = {raw}, {limit_param_name} = 0")
                    };
                    return Ok(Some(MinimalWitness {
                        description: format!(
                            "{limit_param_name} = 0 drops `LIMIT 0`, returning {} row(s) instead of {}",
                            res.actual, res.expected
                        ),
                        input_summary,
                        expected_rows: res.expected,
                        actual_rows: res.actual,
                        missing_clause: "LIMIT 0".to_string(),
                        is_zero_limit_drop: true,
                    }));
                }
            }
        }
        QueryBlockKind::CompoundUnionAll => {
            // Try 1 total row first `(left=1, right=0)` so the minimal counterexample is 1 row,
            // then `(left=1, right=1)` and larger pairs.
            for (l, r) in [(1usize, 0usize), (0, 1), (1, 1), (2, 1), (1, 2)] {
                let l_eff = block.left.as_deref().map_or(l, |c| eval_child_static_rows(c, l));
                let r_eff = block.right.as_deref().map_or(r, |c| eval_child_static_rows(c, r));
                let total = l_eff + r_eff;
                let res = eval_outer_block(block, total, Some(0), 0)?;
                if res.actual > res.expected {
                    let input_summary = if has_offset {
                        format!("left_rows = {l}, right_rows = {r} (UNION ALL = {total}), {limit_param_name} = 0, offset = 0")
                    } else {
                        format!("left_rows = {l}, right_rows = {r} (UNION ALL = {total}), {limit_param_name} = 0")
                    };
                    return Ok(Some(MinimalWitness {
                        description: format!(
                            "{limit_param_name} = 0 drops `LIMIT 0` after UNION ALL, returning {} row(s) instead of {}",
                            res.actual, res.expected
                        ),
                        input_summary,
                        expected_rows: res.expected,
                        actual_rows: res.actual,
                        missing_clause: "LIMIT 0".to_string(),
                        is_zero_limit_drop: true,
                    }));
                }
            }
        }
        QueryBlockKind::UnsupportedSetOp(_) => {}
    }
    Ok(None)
}

fn fmt_opt(v: Option<usize>) -> String {
    match v {
        Some(n) => n.to_string(),
        None => "undefined".to_string(),
    }
}

// ---------------------------------------------------------------------------
// Public Study Entrypoint & Case Builder
// ---------------------------------------------------------------------------

type BaseMatch<'a> = (&'a LimitQueryIr, Result<LimitProof, String>);

type ClauseModel = (GuardExpr, ClauseValue);
#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct BlockModel {
    kind: QueryBlockKind,
    limit: Option<ClauseModel>,
    offset: Option<ClauseModel>,
    children: [Option<Box<BlockModel>>; 3],
}

fn model(block: &QueryBlockIr) -> BlockModel {
    let clause = |c: &ClauseIr| (c.guard.clone(), c.value.clone());
    BlockModel {
        kind: block.kind.clone(),
        limit: block.limit.as_ref().map(clause),
        offset: block.offset.as_ref().map(clause),
        children: [&block.inner, &block.left, &block.right].map(|child| child.as_deref().map(model).map(Box::new)),
    }
}

pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let mut cache = BTreeMap::new();
    let mut prove = |q: &LimitQueryIr| {
        let key = (model(&q.block), q.fragment_count, q.nesting_depth, q.unknown_reason.clone());
        cache.entry(key).or_insert_with(|| prove_query(q)).clone()
    };
    let head_ir = value_flow::queries(head);
    if head_ir.is_empty() {
        return Vec::new();
    }

    let base_ir = base.map(value_flow::queries);
    let mut base_by_key: BTreeMap<(String, String, String), BaseMatch<'_>> = BTreeMap::new();
    let mut base_by_path_kind: BTreeMap<(String, String), BaseMatch<'_>> = BTreeMap::new();
    if let Some(ref b_ir) = base_ir {
        for q in b_ir {
            let res = prove(q);
            let kind_key = q.block.kind.label();
            base_by_key.insert((q.path.clone(), q.fn_name.clone(), kind_key.clone()), (q, res.clone()));
            base_by_path_kind.entry((q.path.clone(), kind_key)).or_insert((q, res));
        }
    }

    let mut used_ids = BTreeSet::new();
    let mut cases = Vec::new();
    for q in &head_ir {
        let proof_res = prove(q);
        let kind_key = q.block.kind.label();
        let base_match = base_by_key
            .get(&(q.path.clone(), q.fn_name.clone(), kind_key.clone()))
            .or_else(|| base_by_path_kind.get(&(q.path.clone(), kind_key)));
        cases.push(build_case(q, &proof_res, base.is_some(), base_match, &mut used_ids));
    }
    cases
}

fn build_case(
    q: &LimitQueryIr,
    proof_res: &Result<LimitProof, String>,
    has_base: bool,
    base_match: Option<&(&LimitQueryIr, Result<LimitProof, String>)>,
    used_ids: &mut BTreeSet<String>,
) -> StudyCase {
    let anchor = q.block.limit.as_ref().map(|c| &c.site).unwrap_or(&q.assembly_site);
    let base_id = format!("limits:{}:{:05}:{:04}", q.path, anchor.line, anchor.column);
    let mut id = base_id.clone();
    let mut suffix = 2usize;
    while !used_ids.insert(id.clone()) {
        id = format!("{base_id}-{suffix}");
        suffix += 1;
    }

    let mut sites = Vec::new();
    if let Some(lim) = &q.block.limit
        && !lim.site.path.is_empty()
    {
        sites.push(lim.site.clone());
    }
    if let Some(off) = &q.block.offset
        && !off.site.path.is_empty()
    {
        sites.push(off.site.clone());
    }
    sites.push(q.assembly_site.clone());
    if let Some(inner) = &q.block.inner
        && let Some(il) = &inner.limit
        && !il.site.path.is_empty()
    {
        sites.push(il.site.clone());
    }
    if let Some(pres) = &q.independent_presence_site {
        sites.push(pres.clone());
    }

    let source_digests = vec![(q.path.clone(), q.source_digest.clone())];
    let title = format!("SQL cardinality in {} ({})", q.fn_name, q.block.kind.label());

    match proof_res {
        Err(reason) => build_unknown_case(id, title, q, reason, sites, source_digests),
        Ok(proof) => build_proved_case(id, title, q, proof, has_base, base_match, sites, source_digests),
    }
}

fn build_unknown_case(
    id: String,
    title: String,
    q: &LimitQueryIr,
    reason: &str,
    sites: Vec<StudySite>,
    source_digests: Vec<(String, String)>,
) -> StudyCase {
    StudyCase {
        study: "limits".to_string(),
        id,
        title,
        headline: format!("SQL cardinality could not be proved within the bounded scope: {reason}."),
        status: StudyStatus::Unknown,
        scope: format!(
            "{} · bounded <= {MAX_NESTED_BLOCKS} nested blocks, <= {MAX_FRAGMENTS} fragments, <= {MAX_GUARD_PARTITIONS} guard partitions",
            q.block.kind.label()
        ),
        assumptions: vec![
            "Reference cardinality law: rows = min(n, max(0, input - offset)) for nonnegative integer limits; omission removes the cap."
                .to_string(),
        ],
        source_digests,
        sites,
        summary_metrics: vec![("Query shape".to_string(), q.block.kind.label()), ("Status".to_string(), "unknown".to_string())],
        input: String::new(),
        observations: vec![format!("Stopped without a sound witness: {reason}.")],
        alternatives: Vec::new(),
        interactive: None,
        coverage: "incomplete (unmodeled construct or scope bound reached)".to_string(),
        unknown_reason: Some(reason.to_string()),
    }
}

#[allow(clippy::too_many_arguments)]
fn build_proved_case(
    id: String,
    title: String,
    q: &LimitQueryIr,
    proof: &LimitProof,
    has_base: bool,
    base_match: Option<&(&LimitQueryIr, Result<LimitProof, String>)>,
    sites: Vec<StudySite>,
    source_digests: Vec<(String, String)>,
) -> StudyCase {
    let status = if proof.has_bug() { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope };
    let diff_note = compute_diff_note(has_base, base_match, proof);

    let headline = if proof.has_bug() {
        match &proof.minimal_witness {
            Some(w) if w.is_zero_limit_drop && w.actual_rows == 1 && w.expected_rows == 0 => ZERO_LIMIT_HEADLINE.to_string(),
            Some(w) if w.is_zero_limit_drop => {
                format!("A page size of zero lets {} rows through because the query drops its limit.", w.actual_rows)
            }
            Some(w) => format!("SQL pagination diverges from the cardinality law: {}.", w.description),
            None => ZERO_LIMIT_HEADLINE.to_string(),
        }
    } else {
        format!(
            "All checked pagination inputs satisfy the SQL cardinality law (0/{} zero-limit violations, {}/{} controls clean).",
            proof.zero_limit_total, proof.controls_clean, proof.controls_total,
        )
    };

    let mut summary_metrics = vec![
        ("Zero-limit violations".to_string(), format!("{}/{}", proof.zero_limit_wrong, proof.zero_limit_total)),
        ("Extra rows at limit 0".to_string(), proof.zero_limit_extra_rows.to_string()),
        ("Pagination controls".to_string(), format!("{}/{} clean", proof.controls_clean, proof.controls_total)),
        ("Empty-input control".to_string(), format!("{}/{} clean", proof.empty_controls_clean, proof.empty_controls_total)),
        ("Query shape".to_string(), proof.query_kind.label()),
    ];
    if proof.offset_zero_harmless_omission {
        summary_metrics.push(("OFFSET 0 omission".to_string(), "harmless (preserves cardinality)".to_string()));
    }
    if let Some(note) = &diff_note {
        summary_metrics.push(("Diff contrast".to_string(), note.clone()));
    }

    let input = match &proof.minimal_witness {
        Some(w) => w.input_summary.clone(),
        None => match proof.query_kind {
            QueryBlockKind::SimpleSelect => "input_rows ∈ {0, 1, 2, 3, 4} × (limit ∈ {undefined, 0, 1, 2}, offset ∈ {0, 1, 2})".to_string(),
            QueryBlockKind::CompoundUnionAll => {
                "UNION ALL of left ∈ {1..3}, right ∈ {1..3} (+ empty 0+0) × (limit ∈ {undefined, 0, 1, 2}, offset ∈ {0, 1, 2})".to_string()
            }
            QueryBlockKind::UnsupportedSetOp(_) => String::new(),
        },
    };

    let mut observations = Vec::new();
    if let Some(w) = &proof.minimal_witness {
        observations.push(format!(
            "Minimal counterexample: {} -> expected {} row(s), actual {} row(s) (missing clause: {}).",
            w.input_summary, w.expected_rows, w.actual_rows, w.missing_clause
        ));
    }
    if let Some(lim) = &q.block.limit {
        observations.push(format!("LIMIT guard `{}` at {}:{}.", lim.guard_excerpt, lim.site.path, lim.site.line));
    }
    observations.push(format!(
        "Cardinality matrix ({}): {}/{} zero-limit violations ({} extra rows), {}/{} pagination controls clean, {}/{} empty-input controls clean.",
        proof.query_kind.label(),
        proof.zero_limit_wrong,
        proof.zero_limit_total,
        proof.zero_limit_extra_rows,
        proof.controls_clean,
        proof.controls_total,
        proof.empty_controls_clean,
        proof.empty_controls_total,
    ));
    if proof.offset_zero_harmless_omission {
        observations
            .push("OFFSET 0 truthiness omission preserves `max(0, input - 0)` across all inputs and is not a violation.".to_string());
    }
    if proof.inner_blocks_capped_to_zero {
        observations.push("Inner query block has fixed `LIMIT 0`, so no nonempty bag can reach the outer block.".to_string());
    }
    if let Some(pres) = &q.independent_presence_site {
        observations.push(format!(
            "Independent presence check at {}:{} confirms absence (`undefined`) is distinct from `0`.",
            pres.path, pres.line
        ));
    }
    if let Some(note) = &diff_note {
        observations.push(format!("Diff contrast vs base: {note}."));
    }

    let mut assumptions = vec![
        "Reference SQL cardinality law for explicit nonnegative n: rows = min(n, max(0, input - offset)); omitting LIMIT removes the cap."
            .to_string(),
        "Models PostgreSQL §7.6, MySQL LIMIT 0, and SQLite §5 row-count semantics for simple SELECT and UNION ALL queries.".to_string(),
    ];
    if proof.has_bug() && q.independent_presence_site.is_none() {
        assumptions.push(
            "Conditional on the explicit-cap contract: passing 0 requests zero rows while `undefined` requests an unbounded query."
                .to_string(),
        );
    }

    let coverage = format!(
        "exhaustive across {} zero-limit inputs, {} pagination controls, {} empty-input control, and {} guard partitions (depth {}, {} fragments)",
        proof.zero_limit_total, proof.controls_total, proof.empty_controls_total, proof.guard_partitions, q.nesting_depth, q.fragment_count,
    );

    StudyCase {
        study: "limits".to_string(),
        id,
        title,
        headline,
        status,
        scope: format!(
            "{} · bounded <= {MAX_NESTED_BLOCKS} nested blocks, <= {MAX_FRAGMENTS} fragments, <= {MAX_GUARD_PARTITIONS} guard partitions",
            proof.query_kind.label()
        ),
        assumptions,
        source_digests,
        sites,
        summary_metrics,
        input,
        observations,
        alternatives: Vec::new(),
        interactive: None,
        coverage,
        unknown_reason: None,
    }
}

fn compute_diff_note(
    has_base: bool,
    base_match: Option<&(&LimitQueryIr, Result<LimitProof, String>)>,
    head_proof: &LimitProof,
) -> Option<String> {
    if !has_base {
        return None;
    }
    let Some((_, base_res)) = base_match else {
        return Some(if head_proof.has_bug() {
            format!(
                "new dropped-limit witness in head ({}/{} zero-limit violations, {} extra rows)",
                head_proof.zero_limit_wrong, head_proof.zero_limit_total, head_proof.zero_limit_extra_rows
            )
        } else {
            format!("new verified query builder in head (0/{} zero-limit violations)", head_proof.zero_limit_total)
        });
    };
    let Ok(base_proof) = base_res else {
        return Some("base domain was unknown; head is now within proved scope".to_string());
    };
    if base_proof.query_kind != head_proof.query_kind {
        return Some(format!(
            "query shape changed from {} to {}; domains compared per-revision",
            base_proof.query_kind.label(),
            head_proof.query_kind.label()
        ));
    }
    let b = base_proof.zero_limit_wrong;
    let h = head_proof.zero_limit_wrong;
    let tot = head_proof.zero_limit_total;
    if b > 0 && h == 0 {
        Some(format!("resolved: zero-limit violations dropped from {b}/{tot} ({} extra rows) to 0/{tot}", base_proof.zero_limit_extra_rows))
    } else if b == 0 && h > 0 {
        Some(format!(
            "regression: zero-limit violations increased from 0/{tot} to {h}/{tot} ({} extra rows)",
            head_proof.zero_limit_extra_rows
        ))
    } else if b != h {
        Some(format!("changed: zero-limit violations moved from {b}/{tot} to {h}/{tot}"))
    } else {
        Some(format!("unchanged: {h}/{tot} zero-limit violations in both base and head"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_site(label: &str) -> StudySite {
        StudySite { path: "src/dialect.ts".to_string(), line: 10, column: 4, label: label.to_string(), excerpt: label.to_string() }
    }

    fn mk_param_clause(kind: ClauseKind, guard: GuardExpr, name: &str) -> ClauseIr {
        ClauseIr {
            kind,
            guard,
            value: ClauseValue::Param {
                name: name.to_string(),
                root: Some("config".to_string()),
                optional: true,
                default_value: None,
                coercion: None,
                explicit_zero_sentinel: false,
            },
            site: mk_site("clause"),
            guard_excerpt: name.to_string(),
            fragment_var: None,
            tag_name: Some("sql".to_string()),
        }
    }

    fn mk_query(kind: QueryBlockKind, limit_guard: GuardExpr, offset_guard: GuardExpr) -> LimitQueryIr {
        LimitQueryIr {
            path: "src/dialect.ts".to_string(),
            source_digest: "xxh3:0000000000000000".to_string(),
            fn_name: "buildQuery".to_string(),
            assembly_site: mk_site("assembly"),
            block: QueryBlockIr {
                kind,
                limit: Some(mk_param_clause(ClauseKind::Limit, limit_guard, "limit")),
                offset: Some(mk_param_clause(ClauseKind::Offset, offset_guard, "offset")),
                inner: None,
                left: None,
                right: None,
            },
            fragment_count: 2,
            nesting_depth: 1,
            independent_presence_site: None,
            unknown_reason: None,
        }
    }

    #[test]
    fn truthiness_limit_proves_exact_simple_and_compound_counts() {
        let simple = prove_query(&mk_query(QueryBlockKind::SimpleSelect, GuardExpr::Param, GuardExpr::Param)).unwrap();
        assert_eq!(simple.zero_limit_wrong, 4);
        assert_eq!(simple.zero_limit_total, 4);
        assert_eq!(simple.zero_limit_extra_rows, 10);
        assert_eq!(simple.controls_clean, 28);
        assert_eq!(simple.controls_total, 28);
        assert_eq!(simple.empty_controls_clean, 1);
        assert!(simple.has_bug());
        assert_eq!(simple.minimal_witness.as_ref().unwrap().actual_rows, 1);
        assert_eq!(simple.minimal_witness.as_ref().unwrap().expected_rows, 0);

        let compound = prove_query(&mk_query(QueryBlockKind::CompoundUnionAll, GuardExpr::Param, GuardExpr::Param)).unwrap();
        assert_eq!(compound.zero_limit_wrong, 9);
        assert_eq!(compound.zero_limit_total, 9);
        assert_eq!(compound.zero_limit_extra_rows, 36);
        assert_eq!(compound.controls_clean, 63);
        assert_eq!(compound.controls_total, 63);
        assert_eq!(compound.empty_controls_clean, 1);
        assert!(compound.has_bug());
        assert_eq!(compound.minimal_witness.as_ref().unwrap().actual_rows, 1);

        // Across 3 dialects: 3 * (4 + 9) = 39 violations, 3 * (10 + 36) = 138 extra rows, 3 * (28 + 63) = 273 controls!
        assert_eq!(3 * (simple.zero_limit_wrong + compound.zero_limit_wrong), 39);
        assert_eq!(3 * (simple.zero_limit_extra_rows + compound.zero_limit_extra_rows), 138);
        assert_eq!(3 * (simple.controls_clean + compound.controls_clean), 273);
    }

    #[test]
    fn typeof_number_and_nonnegative_guard_is_clean_even_with_truthy_offset() {
        let fixed_guard = GuardExpr::Logical {
            op: LogicalOp::Or,
            left: Box::new(GuardExpr::Binary {
                op: CmpOp::StrictEq,
                left: Box::new(GuardExpr::TypeOf(Box::new(GuardExpr::Param))),
                right: Box::new(GuardExpr::Str("object".to_string())),
            }),
            right: Box::new(GuardExpr::Logical {
                op: LogicalOp::And,
                left: Box::new(GuardExpr::Binary {
                    op: CmpOp::StrictEq,
                    left: Box::new(GuardExpr::TypeOf(Box::new(GuardExpr::Param))),
                    right: Box::new(GuardExpr::Str("number".to_string())),
                }),
                right: Box::new(GuardExpr::Binary {
                    op: CmpOp::Ge,
                    left: Box::new(GuardExpr::Param),
                    right: Box::new(GuardExpr::Number(0)),
                }),
            }),
        };
        let proof = prove_query(&mk_query(QueryBlockKind::SimpleSelect, fixed_guard, GuardExpr::Param)).unwrap();
        assert!(!proof.has_bug());
        assert_eq!(proof.zero_limit_wrong, 0);
        assert_eq!(proof.controls_clean, 28);
        assert!(proof.offset_zero_harmless_omission);
    }

    #[test]
    fn inner_literal_limit_zero_blocks_outer_witness() {
        let mut q = mk_query(QueryBlockKind::SimpleSelect, GuardExpr::Param, GuardExpr::Param);
        q.block.inner = Some(Box::new(QueryBlockIr {
            kind: QueryBlockKind::SimpleSelect,
            limit: Some(ClauseIr {
                kind: ClauseKind::Limit,
                guard: GuardExpr::Bool(true),
                value: ClauseValue::Literal(0),
                site: mk_site("inner"),
                guard_excerpt: "unconditional".to_string(),
                fragment_var: None,
                tag_name: None,
            }),
            offset: None,
            inner: None,
            left: None,
            right: None,
        }));
        let proof = prove_query(&q).unwrap();
        assert!(!proof.has_bug());
        assert!(proof.inner_blocks_capped_to_zero);
    }
}
