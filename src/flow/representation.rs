//! Numeric conversions retain the part of the original text that the parser consumed.

use crate::model::{Const, FlowBody, Op, Term, UnOp};

/// ECMAScript compares numbers differently in expressions, Object.is and keyed collections.
pub fn strict(a: f64, b: f64) -> bool {
    a == b
}
pub fn same_value_zero(a: f64, b: f64) -> bool {
    strict(a, b) || a.is_nan() && b.is_nan()
}
pub fn same_value(a: f64, b: f64) -> bool {
    same_value_zero(a, b) && (a != 0.0 || a.is_sign_negative() == b.is_sign_negative())
}

pub fn property_key(n: f64) -> String {
    if n == 0.0 {
        "0".into()
    } else if n == f64::INFINITY {
        "Infinity".into()
    } else if n == f64::NEG_INFINITY {
        "-Infinity".into()
    } else if n.abs() < 1e-6 || n.abs() >= 1e21 {
        let exponent = format!("{n:e}");
        if exponent.contains("e-") { exponent } else { exponent.replace('e', "e+") }
    } else {
        n.to_string()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Parser {
    Number,
    Float,
    Integer(u32),
}

#[derive(Debug)]
pub struct Parsed<'s> {
    pub raw: &'s str,
    pub consumed: &'s str,
    pub value: f64,
}

impl Parser {
    pub fn primitive(self, value: &Const, atom: impl Fn(u32) -> String) -> f64 {
        match *value {
            Const::String(a) => self.parse(&atom(a)).value,
            Const::BigInt(a) => {
                let text = atom(a).replace('_', "");
                let n = text.trim_end_matches('n');
                self.parse(n).value
            }
            Const::Bool(value) if self == Self::Number => f64::from(u8::from(value)),
            Const::Null if self == Self::Number => 0.0,
            Const::Number(n) if self == Self::Number => n,
            Const::Number(n) => self.parse(&property_key(n)).value,
            _ => f64::NAN,
        }
    }

    /// A known coercion hook only supplies a constant when every reachable return agrees.
    pub fn hook_result(self, body: &FlowBody, atom: impl Fn(u32) -> String) -> Option<f64> {
        let mut result = None;
        for &(block, _) in &body.order {
            let Term::Return(value) = body.blocks[block as usize].term else { continue };
            let local = value?;
            let definition = |local| {
                let mut defs = body.ops.iter().filter(|op| op.defines() == Some(local));
                let op = defs.next()?;
                defs.next().is_none().then_some(op)
            };
            let n = match definition(local)? {
                Op::Const { value, .. } => self.primitive(value, &atom),
                Op::Unary { op: UnOp::Neg, a, .. } => {
                    let Op::Const { value: Const::Number(n), .. } = definition(*a)? else { return None };
                    self.primitive(&Const::Number(-n), &atom)
                }
                _ => return None,
            };
            if result.is_some_and(|prior| !same_value(prior, n)) {
                return None;
            }
            result = Some(n);
        }
        result
    }

    pub fn parse(self, raw: &str) -> Parsed<'_> {
        let whitespace = |c: char| c == '\u{feff}' || c.is_whitespace() && c != '\u{85}';
        let text = raw.trim_start_matches(whitespace);
        let unsigned = text.strip_prefix(['+', '-']).unwrap_or(text);
        let sign = if text.starts_with('-') { -1.0 } else { 1.0 };
        let invalid = Parsed { raw, consumed: "", value: f64::NAN };
        if let Self::Integer(mut radix) = self {
            let mut digits = unsigned;
            if matches!(radix, 0 | 16) && (digits.starts_with("0x") || digits.starts_with("0X")) {
                digits = &digits[2..];
                radix = 16;
            }
            if radix == 0 {
                radix = 10;
            }
            if !(2..=36).contains(&radix) {
                return invalid;
            }
            let len = digits.bytes().take_while(|&b| char::from(b).is_digit(radix)).count();
            if len == 0 {
                return invalid;
            }
            let value = if radix == 10 {
                digits[..len].parse().unwrap_or(f64::NAN)
            } else {
                digits[..len].chars().fold(0.0, |n, c| n * f64::from(radix) + f64::from(c.to_digit(radix).unwrap()))
            };
            return Parsed { raw, consumed: &text[..text.len() - digits.len() + len], value: sign * value };
        }
        if self == Self::Number {
            let token = text.trim_end_matches(whitespace);
            if token.is_empty() {
                return Parsed { raw, consumed: token, value: 0.0 };
            }
            for (prefix, radix) in [("0x", 16), ("0b", 2), ("0o", 8)] {
                if token.get(..2).is_some_and(|p| p.eq_ignore_ascii_case(prefix)) {
                    let parsed = Self::Integer(radix).parse(&token[2..]);
                    if parsed.consumed.len() + 2 != token.len() || !token[2..].chars().all(|c| c.is_digit(radix)) {
                        return invalid;
                    }
                    return Parsed { raw, consumed: token, value: parsed.value };
                }
            }
        }
        let mut tail = unsigned;
        if let Some(rest) = tail.strip_prefix("Infinity") {
            tail = rest;
        } else {
            let digit = |c: char| c.is_ascii_digit();
            tail = tail.trim_start_matches(digit);
            if let Some(rest) = tail.strip_prefix('.') {
                tail = rest.trim_start_matches(digit);
            }
            if let Some(rest) = tail.strip_prefix(['e', 'E']) {
                let digits = rest.strip_prefix(['+', '-']).unwrap_or(rest);
                let rest = digits.trim_start_matches(digit);
                if rest.len() != digits.len() {
                    tail = rest;
                }
            }
        }
        if self == Self::Number && !tail.trim_end_matches(whitespace).is_empty() {
            return invalid;
        }
        let consumed = &text[..text.len() - tail.len()];
        let Ok(value) = consumed.parse::<f64>() else { return invalid };
        Parsed { raw, consumed, value }
    }
}

/// A witness must satisfy the validator and change the value returned to the caller.
pub fn disagreement(raw: &str) -> Option<(f64, f64)> {
    let checked = Parser::Float.parse(raw);
    let used = Parser::Integer(10).parse(checked.raw);
    (checked.value.is_finite()
        && Parser::Number.parse(raw).value.is_finite()
        && used.consumed != checked.consumed
        && !same_value(used.value, checked.value))
    .then_some((checked.value, used.value))
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Validation {
    pub float: Option<u32>,
    pub finite: bool,
    pub digits: bool,
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn conversions_and_key_equality() {
        let coerce = |v| Parser::Number.primitive(&v, |_| String::from("12n"));
        assert_eq!(coerce(Const::Null), 0.);
        assert_eq!(coerce(Const::Bool(false)), 0.);
        assert_eq!(coerce(Const::BigInt(0)), 12.);
        assert!(coerce(Const::Undefined).is_nan());
        assert!(!strict(f64::NAN, f64::NAN));
        assert!(same_value_zero(f64::NAN, f64::NAN));
        assert!(!same_value(-0., 0.));
        assert!(same_value_zero(-0., 0.));
        assert_eq!(property_key(-0.), "0");
        assert_eq!(property_key(1e21), "1e+21");
    }

    #[test]
    fn prefixes_and_signed_zero() {
        assert_eq!(disagreement("1e2"), Some((100., 1.)));
        assert_eq!(disagreement("12"), None);
        assert!(Parser::Float.parse(" ").value.is_nan());
        assert_eq!(Parser::Number.parse(" ").value, 0.);
        assert_eq!(Parser::Integer(10).parse(" -0px").value.to_bits(), (-0.0_f64).to_bits());
        assert_eq!(Parser::Float.parse("+1.2e-3mm").consumed, "+1.2e-3");
        assert_eq!(Parser::Integer(0).parse("0xff").value, 255.);
    }
}
