//! Engine 1, numbers: an interval with ±∞, whether the value is an integer, and the op that can make
//! it `NaN`; the platform arguments whose numeric contract a value can break.

use super::platform;
use crate::model::{Cmp, TyTag};

/// No op: the fact has no witness.
pub const NONE: u32 = u32::MAX;

/// What is known about one number. The interval holds only when `known`; an unknown number reports
/// nothing, so a parameter or a callee's result is silent until a test or a constant bounds it.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Num {
    pub lo: f64,
    pub hi: f64,
    pub int: bool,
    pub known: bool,
    /// The op that makes it `NaN` on some path: `Number(text)`, `parseInt(text)`.
    pub nan: u32,
    /// The op whose value is the low end: `xs.length` in `xs.length - 1`.
    pub low_at: u32,
    /// An actual upper-end witness. A theoretical count limit has none.
    pub high_at: u32,
}

impl Num {
    pub const UNKNOWN: Num =
        Num { lo: f64::NEG_INFINITY, hi: f64::INFINITY, int: false, known: false, nan: NONE, low_at: NONE, high_at: NONE };

    pub fn constant(value: f64, at: u32) -> Num {
        if value.is_nan() {
            return Num { nan: at, ..Num::UNKNOWN };
        }
        Num { lo: value, hi: value, int: value.fract() == 0.0, known: true, nan: NONE, low_at: at, high_at: NONE }
    }

    /// `xs.length`, `s.length`, `map.size`: a count, `0` when empty.
    pub fn count(at: u32) -> Num {
        Num { lo: 0.0, hi: f64::from(u32::MAX), int: true, known: true, nan: NONE, low_at: at, high_at: NONE }
    }

    /// `Number(text)` or `parseInt(text)` of text that is not a number literal: `NaN` on `'x'`.
    pub fn parsed(at: u32, int: bool) -> Num {
        Num { int, nan: at, ..Num::UNKNOWN }
    }

    pub fn exact(&self) -> Option<f64> {
        (self.known && self.lo == self.hi && self.nan == NONE).then_some(self.lo)
    }

    pub fn join(self, b: Num) -> Num {
        let known = self.known && b.known;
        let low_at = if self.lo <= b.lo { self.low_at } else { b.low_at };
        Num {
            lo: if known { self.lo.min(b.lo) } else { f64::NEG_INFINITY },
            hi: if known { self.hi.max(b.hi) } else { f64::INFINITY },
            int: self.int && b.int,
            known,
            nan: self.nan.min(b.nan),
            low_at: if known { low_at } else { NONE },
            high_at: if !known {
                NONE
            } else if self.hi == b.hi {
                self.high_at.min(b.high_at)
            } else if self.hi > b.hi {
                self.high_at
            } else {
                b.high_at
            },
        }
    }

    /// Stops an interval that keeps growing round a loop: the end that moved goes to infinity.
    pub fn widen(self, new: Num) -> Num {
        let joined = self.join(new);
        if !joined.known {
            return joined;
        }
        Num {
            lo: if joined.lo < self.lo { f64::NEG_INFINITY } else { joined.lo },
            hi: if joined.hi > self.hi { f64::INFINITY } else { joined.hi },
            high_at: if joined.hi > self.hi { NONE } else { joined.high_at },
            ..joined
        }
    }

    pub fn arith(self, op: Arith, b: Num) -> Num {
        let nan = self.nan.min(b.nan);
        if !self.known || !b.known {
            return Num { nan, ..Num::UNKNOWN };
        }
        let (lo, hi, low_at) = match op {
            Arith::Add => (self.lo + b.lo, self.hi + b.hi, if self.low_at != NONE { self.low_at } else { b.low_at }),
            Arith::Sub => (self.lo - b.hi, self.hi - b.lo, self.low_at),
            Arith::Mul => {
                let products = [self.lo * b.lo, self.lo * b.hi, self.hi * b.lo, self.hi * b.hi];
                let lo = products.iter().copied().fold(f64::INFINITY, f64::min);
                let hi = products.iter().copied().fold(f64::NEG_INFINITY, f64::max);
                (lo, hi, NONE)
            }
        };
        // `0 * ∞` and `∞ - ∞` are NaN only in the interval's arithmetic: nothing is known then.
        if lo.is_nan() || hi.is_nan() {
            return Num { nan, ..Num::UNKNOWN };
        }
        Num { lo, hi, int: self.int && b.int, known: true, nan, low_at, high_at: NONE }
    }

    pub fn negate(self) -> Num {
        if !self.known {
            return Num { nan: self.nan, ..Num::UNKNOWN };
        }
        Num { lo: -self.hi, hi: -self.lo, low_at: self.high_at, high_at: NONE, ..self }
    }

    /// `Math.floor`, `Math.trunc`, `x | 0`: an integer; `| 0` also turns `NaN` into `0`.
    pub fn integer(self, clears_nan: bool) -> Num {
        let nan = if clears_nan { NONE } else { self.nan };
        if !self.known {
            return Num { int: true, nan, ..Num::UNKNOWN };
        }
        Num { lo: self.lo.floor(), hi: self.hi.ceil(), int: true, nan, ..self }
    }

    /// The value on the edge where `value <cmp> bound` holds (`holds`) or fails. `NaN` fails every
    /// comparison, so the edge where one holds carries none.
    pub fn narrow(self, cmp: Cmp, bound: f64, holds: bool) -> Num {
        let cmp = if holds { cmp } else { negate(cmp) };
        let nan = if holds { NONE } else { self.nan };
        if !self.known {
            // One bound from a test: the other end stays unknown, and so does the value.
            return Num { nan, ..self };
        }
        let step = if self.int && bound.fract() == 0.0 { 1.0 } else { 0.0 };
        let (lo, hi) = match cmp {
            Cmp::Lt => (self.lo, self.hi.min(bound - step)),
            Cmp::Le => (self.lo, self.hi.min(bound)),
            Cmp::Gt => (self.lo.max(bound + step), self.hi),
            Cmp::Ge => (self.lo.max(bound), self.hi),
        };
        let low_at = if lo == self.lo { self.low_at } else { NONE };
        Num { lo, hi, nan, low_at, high_at: if hi == self.hi { self.high_at } else { NONE }, ..self }
    }

    /// The edge where `value === bound` holds (`holds`) or fails.
    pub fn equal(self, bound: f64, holds: bool) -> Num {
        if holds {
            return Num::constant(bound, self.low_at);
        }
        let mut out = self;
        if self.known && self.int && self.lo == bound {
            out.lo += 1.0;
            out.low_at = NONE;
        }
        if self.known && self.int && self.hi == bound {
            out.hi -= 1.0;
            out.high_at = NONE;
        }
        out
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arith {
    Add,
    Sub,
    Mul,
}

pub fn negate(cmp: Cmp) -> Cmp {
    match cmp {
        Cmp::Lt => Cmp::Ge,
        Cmp::Le => Cmp::Gt,
        Cmp::Gt => Cmp::Le,
        Cmp::Ge => Cmp::Lt,
    }
}

/// The comparison seen from its right operand: `a < b` is `b > a`.
pub fn mirror(cmp: Cmp) -> Cmp {
    match cmp {
        Cmp::Lt => Cmp::Gt,
        Cmp::Le => Cmp::Ge,
        Cmp::Gt => Cmp::Lt,
        Cmp::Ge => Cmp::Le,
    }
}

/// Range and integral requirements come from the platform. Conversions decide whether NaN becomes zero.
#[derive(Clone, Copy, Debug)]
pub struct Contract {
    pub arg: usize,
    range: platform::Contract,
    nan: bool,
    pub fault: &'static str,
}

const RANGE_ERROR: &str = "throws a `RangeError`";

fn contract(row: &platform::Row) -> Option<Contract> {
    let range = row.contract?;
    let nan = range.integer || range.min > 0.0;
    let fault = match row.member {
        "kill" => "can signal a process group or an unintended process, or throw",
        "setTimeout" | "setInterval" => "uses a different delay",
        _ => RANGE_ERROR,
    };
    Some(Contract { arg: usize::from(range.arg), range, nan, fault })
}

pub fn method_contract(tag: TyTag, member: &str) -> Option<Contract> {
    let tag = match (tag, member) {
        (TyTag::Unknown, "toFixed" | "toPrecision" | "toExponential") => TyTag::Number,
        (TyTag::Unknown, "repeat") => TyTag::String,
        _ => tag,
    };
    contract(platform::method(tag, member)?)
}

pub fn namespace_contract(namespace: &str, member: &str) -> Option<Contract> {
    if (namespace, member) == ("Buffer", "alloc") {
        return Some(Contract {
            arg: 0,
            range: platform::Contract { arg: 0, min: 0.0, max: f64::MAX, integer: false },
            nan: true,
            fault: RANGE_ERROR,
        });
    }
    contract(platform::namespace(namespace, member)?)
}

pub fn constructor_contract(name: &str) -> Option<Contract> {
    contract(platform::constructor(name)?)
}

pub fn violation(contract: Contract, value: Num) -> Option<(u32, String)> {
    if contract.nan && value.nan != NONE {
        return Some((value.nan, "NaN".to_string()));
    }
    if value.known && value.high_at != NONE && value.hi > contract.range.max {
        return Some((value.high_at, format_number(value.hi)));
    }
    if !value.known || value.low_at == NONE {
        return None;
    }
    let c = contract.range;
    let n = if c.integer { value.lo } else { value.lo.trunc() };
    if n < c.min && n.is_finite() || value.exact().is_some() && (n > c.max || c.integer && n.fract() != 0.0) {
        return Some((value.low_at, format_number(value.lo)));
    }
    None
}

pub fn format_number(n: f64) -> String {
    if n.fract() == 0.0 && n.abs() < 1e15 { format!("{}", n as i64) } else { format!("{n}") }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_count_minus_one_can_be_negative() {
        let n = Num::count(7).arith(Arith::Sub, Num::constant(1.0, 8));
        assert_eq!((n.lo, n.low_at), (-1.0, 7));
        let repeat = method_contract(TyTag::String, "repeat").unwrap();
        assert_eq!(violation(repeat, n), Some((7, "-1".to_string())));
    }

    #[test]
    fn a_test_removes_what_it_rules_out() {
        let n = Num::count(7).arith(Arith::Sub, Num::constant(1.0, 8));
        // `if (xs.length - 1 >= 0)`: the edge where it holds has no negative value.
        let checked = n.narrow(Cmp::Ge, 0.0, true);
        assert_eq!(checked.lo, 0.0);
        assert_eq!(violation(method_contract(TyTag::String, "repeat").unwrap(), checked), None);
        // `NaN` takes the edge where a comparison fails.
        let parsed = Num::parsed(3, true);
        assert_eq!(parsed.narrow(Cmp::Gt, 0.0, true).nan, NONE);
        assert_eq!(parsed.narrow(Cmp::Gt, 0.0, false).nan, 3);
    }

    #[test]
    fn widening_stops_a_growing_counter() {
        let i = Num::constant(0.0, 1);
        let next = i.join(i.arith(Arith::Add, Num::constant(1.0, 2)));
        let widened = i.widen(next);
        assert_eq!((widened.lo, widened.hi), (0.0, f64::INFINITY));
    }
}
