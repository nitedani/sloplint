//! Plain-data IR for pure numeric-threshold functions and direct literal test assertions.

use crate::finding::Span;
use std::fmt;

/// A linear integer expression `offset + constant_coeff * c + sum(params[i] * arg_i)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct LinearExpr {
    pub params: [i64; 3],
    pub constant_coeff: i64,
    pub offset: i64,
}

impl LinearExpr {
    pub const fn constant(value: i64) -> Self {
        Self { params: [0; 3], constant_coeff: 0, offset: value }
    }

    pub const fn threshold() -> Self {
        Self { params: [0; 3], constant_coeff: 1, offset: 0 }
    }

    pub const fn param(index: usize) -> Self {
        let mut params = [0; 3];
        params[index] = 1;
        Self { params, constant_coeff: 0, offset: 0 }
    }

    pub fn is_pure_constant(&self) -> bool {
        self.params == [0; 3] && self.constant_coeff == 0
    }

    pub fn checked_add(self, other: Self) -> Option<Self> {
        Some(Self {
            params: [
                self.params[0].checked_add(other.params[0])?,
                self.params[1].checked_add(other.params[1])?,
                self.params[2].checked_add(other.params[2])?,
            ],
            constant_coeff: self.constant_coeff.checked_add(other.constant_coeff)?,
            offset: self.offset.checked_add(other.offset)?,
        })
    }

    pub fn checked_sub(self, other: Self) -> Option<Self> {
        Some(Self {
            params: [
                self.params[0].checked_sub(other.params[0])?,
                self.params[1].checked_sub(other.params[1])?,
                self.params[2].checked_sub(other.params[2])?,
            ],
            constant_coeff: self.constant_coeff.checked_sub(other.constant_coeff)?,
            offset: self.offset.checked_sub(other.offset)?,
        })
    }

    pub fn checked_neg(self) -> Option<Self> {
        Some(Self {
            params: [self.params[0].checked_neg()?, self.params[1].checked_neg()?, self.params[2].checked_neg()?],
            constant_coeff: self.constant_coeff.checked_neg()?,
            offset: self.offset.checked_neg()?,
        })
    }

    pub fn scale(self, factor: i64) -> Option<Self> {
        Some(Self {
            params: [self.params[0].checked_mul(factor)?, self.params[1].checked_mul(factor)?, self.params[2].checked_mul(factor)?],
            constant_coeff: self.constant_coeff.checked_mul(factor)?,
            offset: self.offset.checked_mul(factor)?,
        })
    }

    pub fn eval(&self, args: &[i64], c: i64) -> Option<i64> {
        let mut acc = self.offset.checked_add(self.constant_coeff.checked_mul(c)?)?;
        for (coeff, &arg) in self.params.iter().zip(args.iter()) {
            if *coeff != 0 {
                acc = acc.checked_add(coeff.checked_mul(arg)?)?;
            }
        }
        Some(acc)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DialCmpOp {
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
}

impl DialCmpOp {
    pub fn eval(self, lhs: i64, rhs: i64) -> bool {
        match self {
            DialCmpOp::Lt => lhs < rhs,
            DialCmpOp::Le => lhs <= rhs,
            DialCmpOp::Gt => lhs > rhs,
            DialCmpOp::Ge => lhs >= rhs,
            DialCmpOp::Eq => lhs == rhs,
            DialCmpOp::Ne => lhs != rhs,
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum DialCond {
    Cmp { lhs: LinearExpr, op: DialCmpOp, rhs: LinearExpr },
    And(Box<DialCond>, Box<DialCond>),
    Or(Box<DialCond>, Box<DialCond>),
    Not(Box<DialCond>),
}

impl DialCond {
    pub fn eval(&self, args: &[i64], c: i64) -> Option<bool> {
        match self {
            DialCond::Cmp { lhs, op, rhs } => Some(op.eval(lhs.eval(args, c)?, rhs.eval(args, c)?)),
            DialCond::And(a, b) => Some(a.eval(args, c)? && b.eval(args, c)?),
            DialCond::Or(a, b) => Some(a.eval(args, c)? || b.eval(args, c)?),
            DialCond::Not(inner) => Some(!inner.eval(args, c)?),
        }
    }

    pub fn references_threshold(&self) -> bool {
        match self {
            DialCond::Cmp { lhs, rhs, .. } => lhs.constant_coeff != 0 || rhs.constant_coeff != 0,
            DialCond::And(a, b) | DialCond::Or(a, b) => a.references_threshold() || b.references_threshold(),
            DialCond::Not(inner) => inner.references_threshold(),
        }
    }

    pub fn collect_threshold_diffs(&self, out: &mut Vec<LinearExpr>) {
        match self {
            DialCond::Cmp { lhs, rhs, .. } => {
                if let Some(diff) = lhs.checked_sub(*rhs)
                    && diff.constant_coeff != 0
                {
                    out.push(diff);
                }
            }
            DialCond::And(a, b) | DialCond::Or(a, b) => {
                a.collect_threshold_diffs(out);
                b.collect_threshold_diffs(out);
            }
            DialCond::Not(inner) => inner.collect_threshold_diffs(out),
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum DialValue {
    Str(String),
    Bool(bool),
    Int(i64),
    Null,
}

impl fmt::Display for DialValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DialValue::Str(s) => {
                f.write_str("'")?;
                for ch in s.chars() {
                    match ch {
                        '\\' => f.write_str("\\\\")?,
                        '\'' => f.write_str("\\'")?,
                        '\n' => f.write_str("\\n")?,
                        '\r' => f.write_str("\\r")?,
                        '\t' => f.write_str("\\t")?,
                        other => write!(f, "{other}")?,
                    }
                }
                f.write_str("'")
            }
            DialValue::Bool(b) => write!(f, "{b}"),
            DialValue::Int(n) => write!(f, "{n}"),
            DialValue::Null => f.write_str("null"),
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum DialExpr {
    Lit(DialValue),
    Branch { cond: DialCond, then_expr: Box<DialExpr>, else_expr: Box<DialExpr> },
}

impl DialExpr {
    pub fn eval(&self, args: &[i64], c: i64) -> Option<&DialValue> {
        match self {
            DialExpr::Lit(v) => Some(v),
            DialExpr::Branch { cond, then_expr, else_expr } => {
                if cond.eval(args, c)? {
                    then_expr.eval(args, c)
                } else {
                    else_expr.eval(args, c)
                }
            }
        }
    }

    pub fn references_threshold(&self) -> bool {
        match self {
            DialExpr::Lit(_) => false,
            DialExpr::Branch { cond, then_expr, else_expr } => {
                cond.references_threshold() || then_expr.references_threshold() || else_expr.references_threshold()
            }
        }
    }

    pub fn collect_threshold_diffs(&self, out: &mut Vec<LinearExpr>) {
        if let DialExpr::Branch { cond, then_expr, else_expr } = self {
            cond.collect_threshold_diffs(out);
            then_expr.collect_threshold_diffs(out);
            else_expr.collect_threshold_diffs(out);
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ThresholdKind {
    TopLevelConst,
    DefaultParam { param_index: usize },
}

#[derive(Clone, Debug)]
pub struct ThresholdFunction {
    pub export_name: String,
    pub display_name: String,
    pub fn_span: Span,
    pub param_count: usize,
    pub const_name: String,
    pub const_value: i64,
    pub const_span: Span,
    pub const_anchor: String,
    pub kind: ThresholdKind,
    pub body: DialExpr,
}

#[derive(Clone, Debug)]
pub struct DirectLiteralAssertion {
    pub import: usize,
    pub export_name: String,
    /// `Some(n)` for an integer literal argument; `None` for explicit `undefined`.
    pub args: Vec<Option<i64>>,
    pub expected: DialValue,
    pub span: Span,
}

#[derive(Clone, Debug, Default)]
pub struct ConstantDialFacts {
    pub functions: Vec<ThresholdFunction>,
    pub assertions: Vec<DirectLiteralAssertion>,
}
