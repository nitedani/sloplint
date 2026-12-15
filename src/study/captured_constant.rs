//! Pure-Rust lexical-capture prover for generated JS constants (`captured-generated-constant`).
//!
//! Parses each emitted JS primitive expression
//! (`void <e>`, unary `-`/`+`, binary `/`, `*`, `+`, `-`, parens, numeric literals, and
//! identifiers `undefined`/`NaN`/`Infinity`) and evaluates it across all `4 × 27 × 2 = 216`
//! `(constant, local-shadowing environment, observation)` decisions, distinguishing `-0` vs `+0`
//! via IEEE-754 `to_bits()` and comparing `NaN == NaN`.

use super::value_flow;
use crate::model::Program;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SinkKind {
    /// Dependency object storing expression + range, applied via `source.replace(range[0], range[1] - 1, dep.expr)`.
    DependencyRangeReplace,
    /// Direct 3-arg `source.replace(start, end, code)` or `source.overwrite(start, end, code)`.
    DirectRangeReplace,
    /// AST expression source splice (e.g., `path.replaceWithSourceString(code)` or `replaceWith(parseExpression(code))`).
    AstExpressionSplice,
    /// Explicit source-range string splice (`src.slice(0, start) + code + src.slice(end)`).
    SliceSplice,
}

impl SinkKind {
    pub const fn label(self) -> &'static str {
        match self {
            Self::DependencyRangeReplace => "dependency-range-replace",
            Self::DirectRangeReplace => "direct-range-replace",
            Self::AstExpressionSplice => "ast-expression-splice",
            Self::SliceSplice => "slice-splice",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapturedConstantCaseIr {
    pub path: String,
    pub source_digest: String,
    pub extra_digests: Vec<(String, String)>,
    pub fn_name: String,
    /// Emitted JS source expressions for `[undefined, NaN, +Infinity, -Infinity]`.
    pub emitted: Option<[String; 4]>,
    pub sink_kind: Option<SinkKind>,
    pub emitter_site: StudySite,
    pub call_site: Option<StudySite>,
    pub helper_site: Option<StudySite>,
    pub sink_site: Option<StudySite>,
    pub unknown_reasons: Vec<String>,
}

pub const TOTAL_CONSTANTS: usize = 4;
pub const TOTAL_ENVIRONMENTS: usize = 27;
pub const TOTAL_OBSERVATIONS: usize = 2;
pub const TOTAL_DECISIONS: usize = TOTAL_CONSTANTS * TOTAL_ENVIRONMENTS * TOTAL_OBSERVATIONS;

const MAX_EXPR_DEPTH: usize = 32;

// ---------------------------------------------------------------------------
// Pure-Rust JS Primitive Expression Parser & Evaluator
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ShadowName {
    Undefined,
    NaN,
    Infinity,
}

impl ShadowName {
    pub const ALL: [Self; 3] = [Self::Undefined, Self::NaN, Self::Infinity];

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Undefined => "undefined",
            Self::NaN => "NaN",
            Self::Infinity => "Infinity",
        }
    }

    pub const fn index(self) -> usize {
        match self {
            Self::Undefined => 0,
            Self::NaN => 1,
            Self::Infinity => 2,
        }
    }

    pub const fn global_value(self) -> JsVal {
        match self {
            Self::Undefined => JsVal::Undefined,
            Self::NaN => JsVal::Number(f64::NAN),
            Self::Infinity => JsVal::Number(f64::INFINITY),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum LocalBinding {
    Unbound,
    Zero,
    Seven,
}

impl LocalBinding {
    pub const ALL: [Self; 3] = [Self::Unbound, Self::Zero, Self::Seven];

    pub const fn is_bound(self) -> bool {
        !matches!(self, Self::Unbound)
    }

    pub const fn literal(self) -> Option<&'static str> {
        match self {
            Self::Unbound => None,
            Self::Zero => Some("0"),
            Self::Seven => Some("7"),
        }
    }

    pub const fn resolve(self, name: ShadowName) -> JsVal {
        match self {
            Self::Unbound => name.global_value(),
            Self::Zero => JsVal::Number(0.0),
            Self::Seven => JsVal::Number(7.0),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConstantKind {
    Undefined,
    NaN,
    PosInfinity,
    NegInfinity,
}

impl ConstantKind {
    pub const ALL: [Self; 4] = [Self::Undefined, Self::NaN, Self::PosInfinity, Self::NegInfinity];

    pub const fn index(self) -> usize {
        match self {
            Self::Undefined => 0,
            Self::NaN => 1,
            Self::PosInfinity => 2,
            Self::NegInfinity => 3,
        }
    }

    pub const fn label(self) -> &'static str {
        match self {
            Self::Undefined => "undefined",
            Self::NaN => "NaN",
            Self::PosInfinity => "+Infinity",
            Self::NegInfinity => "-Infinity",
        }
    }

    pub const fn expected(self) -> JsVal {
        match self {
            Self::Undefined => JsVal::Undefined,
            Self::NaN => JsVal::Number(f64::NAN),
            Self::PosInfinity => JsVal::Number(f64::INFINITY),
            Self::NegInfinity => JsVal::Number(f64::NEG_INFINITY),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Observation {
    Direct,
    Reciprocal,
}

impl Observation {
    pub const ALL: [Self; 2] = [Self::Direct, Self::Reciprocal];

    pub const fn label(self) -> &'static str {
        match self {
            Self::Direct => "value",
            Self::Reciprocal => "1/value",
        }
    }

    pub fn apply(self, val: JsVal) -> JsVal {
        match self {
            Self::Direct => val,
            Self::Reciprocal => JsVal::Number(1.0 / val.to_number()),
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub enum JsVal {
    Undefined,
    Number(f64),
}

impl JsVal {
    pub const fn to_number(self) -> f64 {
        match self {
            Self::Undefined => f64::NAN,
            Self::Number(x) => x,
        }
    }

    /// Compares two JS values with `NaN == NaN` and strict signed-zero distinction (`-0.0` != `+0.0`).
    pub fn same_value(self, other: Self) -> bool {
        match (self, other) {
            (Self::Undefined, Self::Undefined) => true,
            (Self::Number(a), Self::Number(b)) => a.to_bits() == b.to_bits() || (a.is_nan() && b.is_nan()),
            _ => false,
        }
    }

    pub fn is_signed_zero_pair(self, other: Self) -> bool {
        matches!((self, other), (Self::Number(a), Self::Number(b)) if a == 0.0 && b == 0.0 && a.to_bits() != b.to_bits())
    }

    pub fn display_for(self, obs: Observation) -> String {
        match self {
            Self::Undefined => "undefined".to_string(),
            Self::Number(x) => {
                if x.is_nan() {
                    "NaN".to_string()
                } else if x == f64::INFINITY {
                    "+Infinity".to_string()
                } else if x == f64::NEG_INFINITY {
                    "-Infinity".to_string()
                } else if x == 0.0 {
                    if x.is_sign_negative() {
                        "-0".to_string()
                    } else if matches!(obs, Observation::Reciprocal) {
                        "+0".to_string()
                    } else {
                        "0".to_string()
                    }
                } else if x.fract() == 0.0 && x.abs() < 1e15 {
                    format!("{}", x as i64)
                } else {
                    format!("{x}")
                }
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnaryOp {
    Void,
    Plus,
    Neg,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    Div,
}

#[derive(Debug, Clone, PartialEq)]
pub enum PrimExpr {
    Number(f64),
    Ident(ShadowName),
    Unary(UnaryOp, Box<PrimExpr>),
    Binary(BinaryOp, Box<PrimExpr>, Box<PrimExpr>),
}

#[derive(Debug, Clone, PartialEq)]
enum Token {
    LParen,
    RParen,
    Plus,
    Minus,
    Star,
    Slash,
    Void,
    Number(f64),
    Ident(ShadowName),
}

fn tokenize_primitive_expr(src: &str) -> Result<Vec<Token>, String> {
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut tokens = Vec::new();

    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        match b {
            b'(' => {
                tokens.push(Token::LParen);
                i += 1;
            }
            b')' => {
                tokens.push(Token::RParen);
                i += 1;
            }
            b'+' => {
                tokens.push(Token::Plus);
                i += 1;
            }
            b'-' => {
                tokens.push(Token::Minus);
                i += 1;
            }
            b'*' => {
                tokens.push(Token::Star);
                i += 1;
            }
            b'/' => {
                tokens.push(Token::Slash);
                i += 1;
            }
            b'0'..=b'9' | b'.' => {
                let start = i;
                let mut seen_dot = b == b'.';
                i += 1;
                while i < bytes.len() {
                    let c = bytes[i];
                    if c.is_ascii_digit() {
                        i += 1;
                    } else if c == b'.' && !seen_dot {
                        seen_dot = true;
                        i += 1;
                    } else if matches!(c, b'e' | b'E') {
                        i += 1;
                        if i < bytes.len() && matches!(bytes[i], b'+' | b'-') {
                            i += 1;
                        }
                    } else {
                        break;
                    }
                }
                let slice = &src[start..i];
                let num = slice.parse::<f64>().map_err(|_| format!("invalid numeric literal `{slice}` in `{src}`"))?;
                tokens.push(Token::Number(num));
            }
            b'A'..=b'Z' | b'a'..=b'z' | b'_' | b'$' => {
                let start = i;
                i += 1;
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || matches!(bytes[i], b'_' | b'$')) {
                    i += 1;
                }
                let word = &src[start..i];
                match word {
                    "void" => tokens.push(Token::Void),
                    "undefined" => tokens.push(Token::Ident(ShadowName::Undefined)),
                    "NaN" => tokens.push(Token::Ident(ShadowName::NaN)),
                    "Infinity" => tokens.push(Token::Ident(ShadowName::Infinity)),
                    other => {
                        return Err(format!("unsupported identifier `{other}` in emitted expression `{src}`"));
                    }
                }
            }
            _ => {
                return Err(format!("unsupported token `{}` in emitted expression `{src}`", &src[i..i + 1]));
            }
        }
    }

    if tokens.is_empty() {
        return Err("empty emitted constant expression".to_string());
    }
    Ok(tokens)
}

struct ExprParser<'a> {
    tokens: &'a [Token],
    pos: usize,
    depth: usize,
}

impl<'a> ExprParser<'a> {
    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.pos)
    }

    fn next(&mut self) -> Option<Token> {
        let tok = self.tokens.get(self.pos).cloned()?;
        self.pos += 1;
        Some(tok)
    }

    fn parse_additive(&mut self) -> Result<PrimExpr, String> {
        let mut lhs = self.parse_multiplicative()?;
        while let Some(tok) = self.peek() {
            let op = match tok {
                Token::Plus => BinaryOp::Add,
                Token::Minus => BinaryOp::Sub,
                _ => break,
            };
            self.pos += 1;
            let rhs = self.parse_multiplicative()?;
            lhs = PrimExpr::Binary(op, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_multiplicative(&mut self) -> Result<PrimExpr, String> {
        let mut lhs = self.parse_unary()?;
        while let Some(tok) = self.peek() {
            let op = match tok {
                Token::Star => BinaryOp::Mul,
                Token::Slash => BinaryOp::Div,
                _ => break,
            };
            self.pos += 1;
            let rhs = self.parse_unary()?;
            lhs = PrimExpr::Binary(op, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<PrimExpr, String> {
        if self.depth >= MAX_EXPR_DEPTH {
            return Err("emitted expression nesting exceeded bound".to_string());
        }
        if let Some(op) = self.peek().and_then(|t| match t {
            Token::Void => Some(UnaryOp::Void),
            Token::Plus => Some(UnaryOp::Plus),
            Token::Minus => Some(UnaryOp::Neg),
            _ => None,
        }) {
            self.pos += 1;
            self.depth += 1;
            let operand = self.parse_unary();
            self.depth -= 1;
            return Ok(PrimExpr::Unary(op, Box::new(operand?)));
        }
        self.parse_primary()
    }

    fn parse_primary(&mut self) -> Result<PrimExpr, String> {
        if self.depth >= MAX_EXPR_DEPTH {
            return Err("emitted expression nesting exceeded bound".to_string());
        }
        match self.next() {
            Some(Token::Number(n)) => Ok(PrimExpr::Number(n)),
            Some(Token::Ident(name)) => Ok(PrimExpr::Ident(name)),
            Some(Token::LParen) => {
                self.depth += 1;
                let inner = self.parse_additive();
                self.depth -= 1;
                let inner = inner?;
                match self.next() {
                    Some(Token::RParen) => Ok(inner),
                    _ => Err("unclosed parenthesis in emitted expression".to_string()),
                }
            }
            Some(other) => Err(format!("unexpected token `{other:?}` in emitted expression")),
            None => Err("unexpected end of emitted expression".to_string()),
        }
    }
}

/// Parses a closed JS primitive expression (`void <e>`, unary `-`/`+`, binary `/`, `*`, `+`, `-`,
/// parentheses, numeric literals, and identifiers `undefined`/`NaN`/`Infinity`).
pub fn parse_primitive_expr(src: &str) -> Result<PrimExpr, String> {
    let tokens = tokenize_primitive_expr(src)?;
    let mut parser = ExprParser { tokens: &tokens, pos: 0, depth: 0 };
    let expr = parser.parse_additive()?;
    if parser.pos != parser.tokens.len() {
        return Err(format!("trailing tokens in emitted expression `{src}`"));
    }
    Ok(expr)
}

/// Evaluates `expr` under lexical scope bindings `env` for `[undefined, NaN, Infinity]`.
pub fn eval_primitive_expr(expr: &PrimExpr, env: [LocalBinding; 3]) -> JsVal {
    match expr {
        PrimExpr::Number(n) => JsVal::Number(*n),
        PrimExpr::Ident(name) => env[name.index()].resolve(*name),
        PrimExpr::Unary(op, inner) => {
            let val = eval_primitive_expr(inner, env);
            match op {
                UnaryOp::Void => JsVal::Undefined,
                UnaryOp::Plus => JsVal::Number(val.to_number()),
                UnaryOp::Neg => JsVal::Number(-val.to_number()),
            }
        }
        PrimExpr::Binary(op, lhs, rhs) => {
            let l = eval_primitive_expr(lhs, env).to_number();
            let r = eval_primitive_expr(rhs, env).to_number();
            let out = match op {
                BinaryOp::Add => l + r,
                BinaryOp::Sub => l - r,
                BinaryOp::Mul => l * r,
                BinaryOp::Div => l / r,
            };
            JsVal::Number(out)
        }
    }
}

// ---------------------------------------------------------------------------
// 216-Decision Lexical-Capture Proof Engine
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CaptureWitness {
    pub constant: ConstantKind,
    pub emitted: String,
    pub env: [LocalBinding; 3],
    pub observation: Observation,
    pub actual: String,
    pub expected: String,
    pub snippet: String,
    pub call: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapturedConstantProof {
    pub total_decisions: usize,
    pub failing_decisions: usize,
    pub per_constant_failures: [usize; 4],
    pub signed_zero_mismatches: usize,
    pub emitted: [String; 4],
    pub shortest_witness: Option<CaptureWitness>,
}

impl CapturedConstantProof {
    pub fn has_bug(&self) -> bool {
        self.failing_decisions > 0
    }
}

/// Generates all `3^3 = 27` local-shadowing environments sorted by fewest shadowed names first,
/// then lexicographically so `[Unbound, Unbound, Zero]` (`Infinity = 0`) precedes other 1-name
/// shadowings.
pub fn generate_environments() -> Vec<[LocalBinding; 3]> {
    let mut envs = Vec::with_capacity(TOTAL_ENVIRONMENTS);
    for u in LocalBinding::ALL {
        for nan in LocalBinding::ALL {
            for inf in LocalBinding::ALL {
                envs.push([u, nan, inf]);
            }
        }
    }
    envs.sort_by_key(|row| (row.iter().filter(|b| b.is_bound()).count(), *row));
    envs
}

/// Evaluates the 4 emitted expressions across all `4 × 27 × 2 = 216` decisions.
pub fn prove_emitted(emitted: &[String; 4]) -> Result<CapturedConstantProof, String> {
    let parsed: [PrimExpr; 4] = [
        parse_primitive_expr(&emitted[0])?,
        parse_primitive_expr(&emitted[1])?,
        parse_primitive_expr(&emitted[2])?,
        parse_primitive_expr(&emitted[3])?,
    ];

    let envs = generate_environments();
    let mut per_constant_failures = [0usize; 4];
    let mut failing_decisions = 0usize;
    let mut signed_zero_mismatches = 0usize;
    let mut shortest_witness: Option<CaptureWitness> = None;

    for env in envs {
        for constant in ConstantKind::ALL {
            let idx = constant.index();
            let raw_val = eval_primitive_expr(&parsed[idx], env);
            let exp_raw = constant.expected();

            for obs in Observation::ALL {
                let actual = obs.apply(raw_val);
                let expected = obs.apply(exp_raw);
                if !actual.same_value(expected) {
                    failing_decisions += 1;
                    per_constant_failures[idx] += 1;
                    if actual.is_signed_zero_pair(expected) {
                        signed_zero_mismatches += 1;
                    }
                    if shortest_witness.is_none() {
                        let (snippet, call) = format_witness_snippet(env, obs);
                        shortest_witness = Some(CaptureWitness {
                            constant,
                            emitted: emitted[idx].clone(),
                            env,
                            observation: obs,
                            actual: actual.display_for(obs),
                            expected: expected.display_for(obs),
                            snippet,
                            call,
                        });
                    }
                }
            }
        }
    }

    Ok(CapturedConstantProof {
        total_decisions: TOTAL_DECISIONS,
        failing_decisions,
        per_constant_failures,
        signed_zero_mismatches,
        emitted: emitted.clone(),
        shortest_witness,
    })
}

fn format_witness_snippet(env: [LocalBinding; 3], obs: Observation) -> (String, String) {
    let mut params = Vec::new();
    let mut args = Vec::new();
    for name in ShadowName::ALL {
        if let Some(lit) = env[name.index()].literal() {
            params.push(name.as_str());
            args.push(lit);
        }
    }
    let body = match obs {
        Observation::Direct => "return K",
        Observation::Reciprocal => "return 1 / K",
    };
    let snippet = format!("function f({}) {{ {body} }}", params.join(", "));
    let call = format!("f({})", args.join(", "));
    (snippet, call)
}

type Cache = BTreeMap<[String; 4], Result<CapturedConstantProof, String>>;

fn prove_case(cache: &mut Cache, case: &CapturedConstantCaseIr) -> Result<CapturedConstantProof, String> {
    if !case.unknown_reasons.is_empty() {
        return Err(case.unknown_reasons.join("; "));
    }
    if case.sink_kind.is_none() {
        return Err("constant emitter does not feed a verified expression-replacement sink".to_string());
    }
    let emitted = case
        .emitted
        .as_ref()
        .ok_or_else(|| "emitter did not produce statically known primitive expressions for all 4 constants".to_string())?;
    cache.entry(emitted.clone()).or_insert_with(|| prove_emitted(emitted)).clone()
}

// ---------------------------------------------------------------------------
// StudyCase Construction & `--diff` Contrast
// ---------------------------------------------------------------------------

fn build_case(cache: &mut Cache, case: &CapturedConstantCaseIr, base_case: Option<&CapturedConstantCaseIr>, id: String) -> StudyCase {
    let mut source_digests = vec![(case.path.clone(), case.source_digest.clone())];
    for (p, d) in &case.extra_digests {
        if !source_digests.iter().any(|(ep, _)| ep == p) {
            source_digests.push((p.clone(), d.clone()));
        }
    }

    let mut sites = vec![case.emitter_site.clone()];
    if let Some(s) = &case.call_site {
        sites.push(s.clone());
    }
    if let Some(s) = &case.helper_site {
        sites.push(s.clone());
    }
    if let Some(s) = &case.sink_site {
        sites.push(s.clone());
    }

    let scope = format!(
        "{TOTAL_CONSTANTS} shadowable primitives {{undefined, NaN, +Infinity, -Infinity}} × {TOTAL_ENVIRONMENTS} local-shadowing environments {{unbound, 0, 7}}^3 × {TOTAL_OBSERVATIONS} observations {{value, 1/value}} = {TOTAL_DECISIONS} decisions"
    );
    let assumptions = vec![
        "ECMA-262 GetIdentifierReference lexical resolution in the receiving function scope".to_string(),
        "ordinary non-shadowed intrinsics (Number, Object, String) in the compiler/emitter module".to_string(),
        "expression-position replacement where parameter bindings may shadow global identifiers `undefined`, `NaN`, and `Infinity`"
            .to_string(),
        "SameValue comparison (NaN == NaN, -0 distinct from +0 via IEEE-754 sign bit)".to_string(),
    ];

    match prove_case(cache, case) {
        Err(reason) => StudyCase {
            study: "captured-constant".to_string(),
            id,
            title: format!("{} ({})", case.fn_name, case.path),
            headline: format!("`{}` constant-emission lexical-capture check is Unknown: {reason}", case.fn_name),
            status: StudyStatus::Unknown,
            scope,
            assumptions,
            source_digests,
            sites,
            summary_metrics: vec![
                ("total_decisions".to_string(), TOTAL_DECISIONS.to_string()),
                ("status".to_string(), "unknown".to_string()),
                ("sink_kind".to_string(), case.sink_kind.map_or("none", |k| k.label()).to_string()),
            ],
            input: String::new(),
            observations: vec![format!("Soundness blocker: {reason}")],
            alternatives: Vec::new(),
            interactive: Some(serde_json::json!({
                "status": "unknown",
                "reason": reason,
                "fn_name": case.fn_name,
                "sink_kind": case.sink_kind.map(|k| k.label()),
            })),
            coverage: "stopped at Unknown (soundness blocker)".to_string(),
            unknown_reason: Some(reason),
        },
        Ok(proof) => {
            let mut observations = vec![format!(
                "Evaluated {TOTAL_DECISIONS} decisions across {{undefined -> `{}`, NaN -> `{}`, +Infinity -> `{}`, -Infinity -> `{}`}}: {} / {TOTAL_DECISIONS} wrong ({} undefined, {} NaN, {} +Infinity, {} -Infinity; {} signed-zero mismatches).",
                proof.emitted[0],
                proof.emitted[1],
                proof.emitted[2],
                proof.emitted[3],
                proof.failing_decisions,
                proof.per_constant_failures[0],
                proof.per_constant_failures[1],
                proof.per_constant_failures[2],
                proof.per_constant_failures[3],
                proof.signed_zero_mismatches,
            )];

            let diff_json = if let Some(base) = base_case {
                match prove_case(cache, base) {
                    Ok(base_proof) => {
                        observations.push(format!(
                            "Base-to-head diff: {} -> {} wrong observations (out of {TOTAL_DECISIONS}).",
                            base_proof.failing_decisions, proof.failing_decisions
                        ));
                        Some(serde_json::json!({
                            "base_failing": base_proof.failing_decisions,
                            "head_failing": proof.failing_decisions,
                            "total_decisions": TOTAL_DECISIONS,
                        }))
                    }
                    Err(err) => {
                        observations.push(format!("Base-to-head diff: base was Unknown ({err}); head is now within proved scope."));
                        Some(serde_json::json!({
                            "base_unknown": err,
                            "head_failing": proof.failing_decisions,
                            "total_decisions": TOTAL_DECISIONS,
                        }))
                    }
                }
            } else {
                None
            };

            let summary_metrics = vec![
                ("total_decisions".to_string(), proof.total_decisions.to_string()),
                ("failing_decisions".to_string(), proof.failing_decisions.to_string()),
                ("undefined_failures".to_string(), proof.per_constant_failures[0].to_string()),
                ("nan_failures".to_string(), proof.per_constant_failures[1].to_string()),
                ("pos_infinity_failures".to_string(), proof.per_constant_failures[2].to_string()),
                ("neg_infinity_failures".to_string(), proof.per_constant_failures[3].to_string()),
                ("signed_zero_mismatches".to_string(), proof.signed_zero_mismatches.to_string()),
                ("sink_kind".to_string(), case.sink_kind.map_or("none", |k| k.label()).to_string()),
            ];

            let per_constant_json = serde_json::json!({
                "undefined": proof.per_constant_failures[0],
                "NaN": proof.per_constant_failures[1],
                "+Infinity": proof.per_constant_failures[2],
                "-Infinity": proof.per_constant_failures[3],
            });
            let emitted_json = serde_json::json!({
                "undefined": proof.emitted[0],
                "NaN": proof.emitted[1],
                "+Infinity": proof.emitted[2],
                "-Infinity": proof.emitted[3],
            });

            if let Some(ref w) = proof.shortest_witness {
                let headline = format!(
                    "`{}` emits `{}` for {}, causing {} / {TOTAL_DECISIONS} wrong observations under local identifier shadowing or sign mismatch",
                    case.fn_name,
                    w.emitted,
                    w.constant.label(),
                    proof.failing_decisions,
                );
                let input = format!(
                    "K = {} in `{}`: {} => {} (expected {}; emitted `{}`)",
                    w.constant.label(),
                    w.snippet,
                    w.call,
                    w.actual,
                    w.expected,
                    w.emitted,
                );

                let alternatives = vec![
                    StudyAlternative {
                        id: "current".to_string(),
                        label: format!("Current emitter (`{}`)", case.fn_name),
                        summary: format!(
                            "{} / {TOTAL_DECISIONS} wrong observations ({} undefined, {} NaN, {} +Infinity, {} -Infinity)",
                            proof.failing_decisions,
                            proof.per_constant_failures[0],
                            proof.per_constant_failures[1],
                            proof.per_constant_failures[2],
                            proof.per_constant_failures[3],
                        ),
                        outcome: vec![input.clone()],
                        code: None,
                        highlight: None,
                        breaks: true,
                    },
                    StudyAlternative {
                        id: "capture-free-primitives".to_string(),
                        label: "Emit capture-free primitive expressions (`void 0`, `0/0`, `1/0`, `-1/0`)".to_string(),
                        summary: format!(
                            "0 / {TOTAL_DECISIONS} wrong observations: zero free identifiers in emitted expressions, preserving value and signed-zero reciprocal under every local scope"
                        ),
                        outcome: vec![format!("K = {} in `{}`: {} => {}", w.constant.label(), w.snippet, w.call, w.expected)],
                        code: None,
                        highlight: None,
                        breaks: false,
                    },
                ];

                let interactive = serde_json::json!({
                    "status": "witness",
                    "fn_name": case.fn_name,
                    "sink_kind": case.sink_kind.map(|k| k.label()),
                    "total_decisions": proof.total_decisions,
                    "failing_decisions": proof.failing_decisions,
                    "per_constant_failures": per_constant_json,
                    "signed_zero_mismatches": proof.signed_zero_mismatches,
                    "emitted": emitted_json,
                    "witness": {
                        "constant": w.constant.label(),
                        "emitted": w.emitted,
                        "observation": w.observation.label(),
                        "snippet": w.snippet,
                        "call": w.call,
                        "actual": w.actual,
                        "expected": w.expected,
                    },
                    "diff": diff_json,
                });

                StudyCase {
                    study: "captured-constant".to_string(),
                    id,
                    title: format!("{} ({})", case.fn_name, case.path),
                    headline,
                    status: StudyStatus::Witness,
                    scope,
                    assumptions,
                    source_digests,
                    sites,
                    summary_metrics,
                    input,
                    observations,
                    alternatives,
                    interactive: Some(interactive),
                    coverage: format!(
                        "{} / {TOTAL_DECISIONS} decisions wrong ({} undefined + {} NaN + {} +Infinity + {} -Infinity)",
                        proof.failing_decisions,
                        proof.per_constant_failures[0],
                        proof.per_constant_failures[1],
                        proof.per_constant_failures[2],
                        proof.per_constant_failures[3],
                    ),
                    unknown_reason: None,
                }
            } else {
                let interactive = serde_json::json!({
                    "status": "exhaustive_within_scope",
                    "fn_name": case.fn_name,
                    "sink_kind": case.sink_kind.map(|k| k.label()),
                    "total_decisions": proof.total_decisions,
                    "failing_decisions": 0usize,
                    "per_constant_failures": per_constant_json,
                    "signed_zero_mismatches": 0usize,
                    "emitted": emitted_json,
                    "diff": diff_json,
                });

                StudyCase {
                    study: "captured-constant".to_string(),
                    id,
                    title: format!("{} ({})", case.fn_name, case.path),
                    headline: format!(
                        "`{}` emits capture-free primitive expressions across all {TOTAL_DECISIONS} scope and observation decisions",
                        case.fn_name,
                    ),
                    status: StudyStatus::ExhaustiveWithinScope,
                    scope,
                    assumptions,
                    source_digests,
                    sites,
                    summary_metrics,
                    input: String::new(),
                    observations,
                    alternatives: Vec::new(),
                    interactive: Some(interactive),
                    coverage: format!("0 / {TOTAL_DECISIONS} decisions wrong"),
                    unknown_reason: None,
                }
            }
        }
    }
}

/// Runs the lexical-capture generated-constant prover over `program`
/// (with optional `before` program for `--diff` contrast).
pub fn run(program: &Program, before: Option<&Program>) -> Vec<StudyCase> {
    let head_ir = value_flow::constants(program);
    let base_cases = before.map(value_flow::constants).unwrap_or_default();
    let mut base_by_path_fn: BTreeMap<(String, String), &CapturedConstantCaseIr> = BTreeMap::new();
    let mut base_by_fn: BTreeMap<String, &CapturedConstantCaseIr> = BTreeMap::new();
    for b in &base_cases {
        base_by_path_fn.entry((b.path.clone(), b.fn_name.clone())).or_insert(b);
        base_by_fn.entry(b.fn_name.clone()).or_insert(b);
    }

    let mut id_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut cases = Vec::new();
    let mut cache = Cache::new();
    for case in &head_ir {
        let base_id = format!("captured-constant:{}:{}", case.path, case.fn_name);
        let count = id_counts.entry(base_id.clone()).or_insert(0);
        *count += 1;
        let id = if *count == 1 { base_id } else { format!("{base_id}:L{}", case.emitter_site.line) };
        let base_match = base_by_path_fn.get(&(case.path.clone(), case.fn_name.clone())).or_else(|| base_by_fn.get(&case.fn_name)).copied();
        cases.push(build_case(&mut cache, case, base_match, id));
    }
    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    cases
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_and_evaluates_primitive_expressions() {
        let unbound = [LocalBinding::Unbound; 3];
        let shadowed = [LocalBinding::Zero, LocalBinding::Seven, LocalBinding::Zero];

        assert!(eval_primitive_expr(&parse_primitive_expr("void 0").unwrap(), shadowed).same_value(JsVal::Undefined));
        assert!(eval_primitive_expr(&parse_primitive_expr("(void 1)").unwrap(), shadowed).same_value(JsVal::Undefined));
        assert!(eval_primitive_expr(&parse_primitive_expr("0/0").unwrap(), shadowed).same_value(JsVal::Number(f64::NAN)));
        assert!(eval_primitive_expr(&parse_primitive_expr("(1/0)").unwrap(), shadowed).same_value(JsVal::Number(f64::INFINITY)));
        assert!(eval_primitive_expr(&parse_primitive_expr("(-1/0)").unwrap(), shadowed).same_value(JsVal::Number(f64::NEG_INFINITY)));
        assert!(eval_primitive_expr(&parse_primitive_expr("-(1/0)").unwrap(), shadowed).same_value(JsVal::Number(f64::NEG_INFINITY)));
        assert!(eval_primitive_expr(&parse_primitive_expr("Infinity").unwrap(), unbound).same_value(JsVal::Number(f64::INFINITY)));
        assert!(eval_primitive_expr(&parse_primitive_expr("Infinity").unwrap(), shadowed).same_value(JsVal::Number(0.0)));
        assert!(eval_primitive_expr(&parse_primitive_expr("-Infinity").unwrap(), shadowed).same_value(JsVal::Number(-0.0)));

        // Unsupported identifiers / syntax fail closed (Unknown).
        assert!(parse_primitive_expr("globalThis.Infinity").is_err());
        assert!(parse_primitive_expr("foo()").is_err());
        assert!(parse_primitive_expr("; (1/0)").is_err());
    }

    #[test]
    fn exact_216_counts_for_webpack_parent_fix_void1_and_mutations() {
        // Parent: bare identifiers -> 144 / 216 (36 per constant), shortest witness +Infinity -> 0.
        let parent = prove_emitted(&["undefined".into(), "NaN".into(), "Infinity".into(), "-Infinity".into()]).unwrap();
        assert_eq!(parent.total_decisions, 216);
        assert_eq!(parent.failing_decisions, 144);
        assert_eq!(parent.per_constant_failures, [36, 36, 36, 36]);
        let w = parent.shortest_witness.as_ref().unwrap();
        assert_eq!(w.constant, ConstantKind::PosInfinity);
        assert_eq!(w.snippet, "function f(Infinity) { return K }");
        assert_eq!(w.call, "f(0)");
        assert_eq!(w.actual, "0");
        assert_eq!(w.expected, "+Infinity");

        // Fix: capture-free expressions -> 0 / 216.
        let fix = prove_emitted(&["(void 0)".into(), "(0/0)".into(), "(1/0)".into(), "(-1/0)".into()]).unwrap();
        assert_eq!(fix.total_decisions, 216);
        assert_eq!(fix.failing_decisions, 0);
        assert_eq!(fix.per_constant_failures, [0, 0, 0, 0]);
        assert!(fix.shortest_witness.is_none());

        // Safe `void 1` control -> 0 / 216.
        let void1 = prove_emitted(&["(void 1)".into(), "(0/0)".into(), "(1/0)".into(), "(-1/0)".into()]).unwrap();
        assert_eq!(void1.failing_decisions, 0);
        assert!(void1.shortest_witness.is_none());

        // Bare `NaN` only -> 36 / 216.
        let bare_nan = prove_emitted(&["(void 0)".into(), "(NaN)".into(), "(1/0)".into(), "(-1/0)".into()]).unwrap();
        assert_eq!(bare_nan.failing_decisions, 36);
        assert_eq!(bare_nan.per_constant_failures, [0, 36, 0, 0]);
        let wn = bare_nan.shortest_witness.as_ref().unwrap();
        assert_eq!(wn.constant, ConstantKind::NaN);
        assert_eq!(wn.snippet, "function f(NaN) { return K }");
        assert_eq!(wn.call, "f(0)");
        assert_eq!(wn.actual, "0");
        assert_eq!(wn.expected, "NaN");

        // Swapped `+1/0` for `-Infinity` -> 54 / 216 (27 direct + 27 signed-zero reciprocal mismatches).
        let swapped = prove_emitted(&["(void 0)".into(), "(0/0)".into(), "(1/0)".into(), "(1/0)".into()]).unwrap();
        assert_eq!(swapped.failing_decisions, 54);
        assert_eq!(swapped.per_constant_failures, [0, 0, 0, 54]);
        assert_eq!(swapped.signed_zero_mismatches, 27);
        let ws = swapped.shortest_witness.as_ref().unwrap();
        assert_eq!(ws.constant, ConstantKind::NegInfinity);
        assert_eq!(ws.actual, "+Infinity");
        assert_eq!(ws.expected, "-Infinity");
    }
}
