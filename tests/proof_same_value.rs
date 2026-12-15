//! End-to-end and library-level proof tests for `same-value-zero-folding`
//! (IEEE-754 Binary64 SameValue `-0` Constant-Folding Prover).

mod support;

use serde_json::Value;
use support::{assert_default_cli_proof_rule_roundtrip, commit, default_cli_proof_findings, repo, run_proof_study, write};
use tempfile::TempDir;

const SVELTE_SCOPE_PARENT: &str = r#"
const UNKNOWN = Symbol('unknown');
const NUMBER = Symbol('number');
const STRING = Symbol('string');

const globals = {
  BigInt: [NUMBER],
  'Math.random': [NUMBER],
  'Math.trunc': [NUMBER, Math.trunc],
  'Math.floor': [NUMBER, Math.floor],
  'Math.abs': [NUMBER, Math.abs],
  Number: [NUMBER, Number],
};

const current_evaluations = new Map();

function get_global_keypath(node) {
  if (node.type === 'Identifier') return node.name;
  if (node.type === 'MemberExpression' && node.object.type === 'Identifier' && node.property.type === 'Identifier') {
    return `${node.object.name}.${node.property.name}`;
  }
  return null;
}

class Evaluation {
  values;
  is_known = true;
  is_number = true;
  is_string = true;
  value = undefined;

  constructor(scope, expression, values) {
    current_evaluations.set(expression, this);
    this.values = values;

    switch (expression.type) {
      case 'Literal': {
        this.values.add(expression.value);
        break;
      }

      case 'BinaryExpression': {
        const a = scope.evaluate(expression.left);
        const b = scope.evaluate(expression.right);
        if (a.is_known && b.is_known) {
          this.values.add(binary[expression.operator](a.value, b.value));
          break;
        }
        this.values.add(NUMBER);
        break;
      }

      case 'ConditionalExpression': {
        const test = scope.evaluate(expression.test);
        const consequent = scope.evaluate(expression.consequent);
        const alternate = scope.evaluate(expression.alternate);
        if (test.is_known) {
          for (const value of (test.value ? consequent : alternate).values) {
            this.values.add(value);
          }
        } else {
          for (const value of consequent.values) {
            this.values.add(value);
          }
          for (const value of alternate.values) {
            this.values.add(value);
          }
        }
        break;
      }

      case 'LogicalExpression': {
        const a = scope.evaluate(expression.left);
        const b = scope.evaluate(expression.right);
        if (a.is_known) {
          if (b.is_known) {
            this.values.add(logical[expression.operator](a.value, b.value));
            break;
          }
          if (
            (expression.operator === '&&' && !a.value) ||
            (expression.operator === '||' && a.value) ||
            (expression.operator === '??' && a.value != null)
          ) {
            this.values.add(a.value);
          } else {
            for (const value of b.values) {
              this.values.add(value);
            }
          }
          break;
        }
        for (const value of a.values) this.values.add(value);
        for (const value of b.values) this.values.add(value);
        break;
      }

      case 'UnaryExpression': {
        const argument = scope.evaluate(expression.argument);
        if (argument.is_known) {
          this.values.add(unary[expression.operator](argument.value));
          break;
        }
        this.values.add(NUMBER);
        break;
      }

      case 'CallExpression': {
        const keypath = get_global_keypath(expression.callee);
        if (keypath && Object.hasOwn(globals, keypath)) {
          const [type, fn] = globals[keypath];
          const values = expression.arguments.map((arg) => scope.evaluate(arg));
          if (fn && values.every((e) => e.is_known)) {
            this.values.add(fn(...values.map((e) => e.value)));
          } else {
            this.values.add(type);
          }
          break;
        }
        this.values.add(UNKNOWN);
        break;
      }

      default: {
        this.values.add(UNKNOWN);
      }
    }

    for (const value of this.values) {
      this.value = value;
      if (value !== STRING && typeof value !== 'string') this.is_string = false;
      if (value !== NUMBER && typeof value !== 'number') this.is_number = false;
    }

    if (this.values.size > 1 || typeof this.value === 'symbol') {
      this.is_known = false;
    }

    current_evaluations.delete(expression);
  }
}

export class Scope {
  evaluate(expression, values = new Set()) {
    const current = current_evaluations.get(expression);
    if (current) return current;
    return new Evaluation(this, expression, values);
  }
}

const binary = {
  '*': (left, right) => left * right,
  '/': (left, right) => left / right,
  '%': (left, right) => left % right,
  '+': (left, right) => left + right,
  '-': (left, right) => left - right,
};

const unary = {
  '-': (argument) => -argument,
  '+': (argument) => +argument,
  '!': (argument) => !argument,
};

const logical = {
  '||': (left, right) => left || right,
  '&&': (left, right) => left && right,
  '??': (left, right) => left ?? right,
};
"#;

const SVELTE_SCOPE_FIX: &str = r#"
const NEGATIVE_ZERO = Symbol('negative zero');
const UNKNOWN = Symbol('unknown');
const NUMBER = Symbol('number');
const STRING = Symbol('string');

function normalize(value) {
  return Object.is(value, -0) ? NEGATIVE_ZERO : value;
}

const globals = {
  BigInt: [NUMBER],
  'Math.random': [NUMBER],
  'Math.trunc': [NUMBER, Math.trunc],
  'Math.floor': [NUMBER, Math.floor],
  'Math.abs': [NUMBER, Math.abs],
  Number: [NUMBER, Number],
};

const current_evaluations = new Map();

function get_global_keypath(node) {
  if (node.type === 'Identifier') return node.name;
  if (node.type === 'MemberExpression' && node.object.type === 'Identifier' && node.property.type === 'Identifier') {
    return `${node.object.name}.${node.property.name}`;
  }
  return null;
}

class Evaluation {
  values;
  is_known = true;
  is_number = true;
  is_string = true;
  value = undefined;

  constructor(scope, expression, values) {
    current_evaluations.set(expression, this);
    this.values = values;

    switch (expression.type) {
      case 'Literal': {
        this.values.add(normalize(expression.value));
        break;
      }

      case 'BinaryExpression': {
        const a = scope.evaluate(expression.left);
        const b = scope.evaluate(expression.right);
        if (a.is_known && b.is_known) {
          this.values.add(normalize(binary[expression.operator](a.value, b.value)));
          break;
        }
        this.values.add(NUMBER);
        break;
      }

      case 'ConditionalExpression': {
        const test = scope.evaluate(expression.test);
        const consequent = scope.evaluate(expression.consequent);
        const alternate = scope.evaluate(expression.alternate);
        if (test.is_known) {
          for (const value of (test.value ? consequent : alternate).values) {
            this.values.add(value);
          }
        } else {
          for (const value of consequent.values) {
            this.values.add(value);
          }
          for (const value of alternate.values) {
            this.values.add(value);
          }
        }
        break;
      }

      case 'LogicalExpression': {
        const a = scope.evaluate(expression.left);
        const b = scope.evaluate(expression.right);
        if (a.is_known) {
          if (b.is_known) {
            this.values.add(normalize(logical[expression.operator](a.value, b.value)));
            break;
          }
          if (
            (expression.operator === '&&' && !a.value) ||
            (expression.operator === '||' && a.value) ||
            (expression.operator === '??' && a.value != null)
          ) {
            this.values.add(normalize(a.value));
          } else {
            for (const value of b.values) {
              this.values.add(value);
            }
          }
          break;
        }
        for (const value of a.values) this.values.add(value);
        for (const value of b.values) this.values.add(value);
        break;
      }

      case 'UnaryExpression': {
        const argument = scope.evaluate(expression.argument);
        if (argument.is_known) {
          this.values.add(normalize(unary[expression.operator](argument.value)));
          break;
        }
        this.values.add(NUMBER);
        break;
      }

      case 'CallExpression': {
        const keypath = get_global_keypath(expression.callee);
        if (keypath && Object.hasOwn(globals, keypath)) {
          const [type, fn] = globals[keypath];
          const values = expression.arguments.map((arg) => scope.evaluate(arg));
          if (fn && values.every((e) => e.is_known)) {
            this.values.add(normalize(fn(...values.map((e) => e.value))));
          } else {
            this.values.add(type);
          }
          break;
        }
        this.values.add(UNKNOWN);
        break;
      }

      default: {
        this.values.add(UNKNOWN);
      }
    }

    for (let value of this.values) {
      if (value === NEGATIVE_ZERO) value = -0;
      this.value = value;
      if (value !== STRING && typeof value !== 'string') this.is_string = false;
      if (value !== NUMBER && typeof value !== 'number') this.is_number = false;
    }

    if (this.values.size > 1 || typeof this.value === 'symbol') {
      this.is_known = false;
    }

    current_evaluations.delete(expression);
  }
}

export class Scope {
  evaluate(expression, values = new Set()) {
    const current = current_evaluations.get(expression);
    if (current) return current;
    return new Evaluation(this, expression, values);
  }
}

const binary = {
  '*': (left, right) => left * right,
  '/': (left, right) => left / right,
  '%': (left, right) => left % right,
  '+': (left, right) => left + right,
  '-': (left, right) => left - right,
};

const unary = {
  '-': (argument) => -argument,
  '+': (argument) => +argument,
  '!': (argument) => !argument,
};

const logical = {
  '||': (left, right) => left || right,
  '&&': (left, right) => left && right,
  '??': (left, right) => left ?? right,
};
"#;

fn single_case(report: &Value) -> &Value {
    let cases = report["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1, "expected 1 same-value case, got {cases:?}");
    &cases[0]
}

#[test]
fn svelte_parent_exact_545_failures_and_default_cli_roundtrip() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"const-eval-parent","private":true,"type":"module"}"#);
    write(td.path(), "src/scope.js", SVELTE_SCOPE_PARENT);

    let report = run_proof_study(td.path(), "same-value", None);
    let case = single_case(&report);
    assert_eq!(case["status"], "witness");
    let iv = &case["interactive"];
    assert_eq!(iv["total_decisions"], 17_607);
    assert_eq!(iv["level1_expressions"], 54);
    assert_eq!(iv["level2_expressions"], 14_691);
    assert_eq!(iv["join_decisions"], 2_916);
    assert_eq!(iv["wrong_expressions"], 500);
    assert_eq!(iv["false_singletons"], 44);
    assert_eq!(iv["wrong_constant_pairs"], 1);
    assert_eq!(iv["wrong_decisions"], 545);
    assert_eq!(iv["shortest_expr_witness"]["expr"], "-0");
    assert_eq!(iv["shortest_expr_witness"]["ref_value"], "-0");
    assert_eq!(iv["shortest_expr_witness"]["cand_value"], "+0");
    assert_eq!(iv["shortest_join_witness"]["expr"], "flag ? 0 : -0");
    assert_eq!(iv["shortest_join_witness"]["is_false_singleton"], true);

    let (exit, findings) = default_cli_proof_findings(td.path(), "same-value-zero-folding", None);
    assert_eq!(exit, 1, "P1 same-value-zero-folding must fail default scan");
    assert_eq!(findings.len(), 1, "expected 1 finding: {findings:?}");
    assert_eq!(findings[0]["priority"], "P1");
    assert_eq!(findings[0]["path"], "src/scope.js");
    assert!(findings[0]["message"].as_str().unwrap().contains("-0"), "{}", findings[0]);

    // Roundtrip text, JSON, SARIF, HTML, compact HTML, and 1-vs-4 thread determinism.
    assert_default_cli_proof_rule_roundtrip(td.path(), "same-value-zero-folding", None);
}

#[test]
fn svelte_fix_and_reversed_object_is_control_score_zero() {
    // 1. Canonical fix: Object.is(value, -0)
    let td_fix = TempDir::new().unwrap();
    write(td_fix.path(), "package.json", r#"{"name":"const-eval-fix","private":true,"type":"module"}"#);
    write(td_fix.path(), "src/scope.js", SVELTE_SCOPE_FIX);

    let report = run_proof_study(td_fix.path(), "same-value", None);
    let case = single_case(&report);
    assert_eq!(case["status"], "exhaustive_within_scope");
    assert_eq!(case["interactive"]["total_decisions"], 17_607);
    assert_eq!(case["interactive"]["wrong_decisions"], 0);

    let (_, findings) = default_cli_proof_findings(td_fix.path(), "same-value-zero-folding", None);
    assert!(findings.is_empty(), "fixed evaluator must emit 0 CLI findings: {findings:?}");

    // 2. Reversed operand control: Object.is(-0, value)
    let reversed = SVELTE_SCOPE_FIX.replace("Object.is(value, -0)", "Object.is(-0, value)");
    assert_ne!(reversed, SVELTE_SCOPE_FIX);
    let td_rev = TempDir::new().unwrap();
    write(td_rev.path(), "package.json", r#"{"name":"const-eval-rev","private":true,"type":"module"}"#);
    write(td_rev.path(), "src/scope.js", &reversed);

    let rev_report = run_proof_study(td_rev.path(), "same-value", None);
    let rev_case = single_case(&rev_report);
    assert_eq!(rev_case["status"], "exhaustive_within_scope");
    assert_eq!(rev_case["interactive"]["total_decisions"], 17_607);
    assert_eq!(rev_case["interactive"]["wrong_decisions"], 0);

    let (_, rev_findings) = default_cli_proof_findings(td_rev.path(), "same-value-zero-folding", None);
    assert!(rev_findings.is_empty(), "reversed Object.is(-0, value) must emit 0 CLI findings: {rev_findings:?}");
}

#[test]
fn partial_fix_omitting_binary_tag_reintroduces_315_errors_with_shortest_witness_0_mul_neg0() {
    let broken_partial = SVELTE_SCOPE_FIX.replace(
        "this.values.add(normalize(binary[expression.operator](a.value, b.value)));",
        "this.values.add(binary[expression.operator](a.value, b.value));",
    );
    assert_ne!(broken_partial, SVELTE_SCOPE_FIX);

    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"const-eval-partial","private":true,"type":"module"}"#);
    write(td.path(), "src/scope.js", &broken_partial);

    let report = run_proof_study(td.path(), "same-value", None);
    let case = single_case(&report);
    assert_eq!(case["status"], "witness");
    let iv = &case["interactive"];
    assert_eq!(iv["total_decisions"], 17_607);
    assert_eq!(iv["wrong_decisions"], 315);
    assert_eq!(iv["wrong_expressions"], 315);
    assert_eq!(iv["false_singletons"], 0);
    assert_eq!(iv["wrong_constant_pairs"], 0);
    assert_eq!(iv["shortest_expr_witness"]["expr"], "0 * (-0)");

    let (exit, findings) = default_cli_proof_findings(td.path(), "same-value-zero-folding", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1, "{findings:?}");
    assert!(findings[0]["message"].as_str().unwrap().contains("0 * (-0)"), "{}", findings[0]);
}

#[test]
fn renamed_file_and_identifiers_preserve_exact_counts() {
    let rename = |src: &str| {
        src.replace("NEGATIVE_ZERO", "SIGNED_ZERO_TOKEN")
            .replace("normalize", "tagZero")
            .replace("Evaluation", "FoldState")
            .replace("Scope", "EnvCtx")
            .replace("evaluate", "foldNode")
            .replace("current_evaluations", "activeFolds")
            .replace("expression", "astNode")
            .replace("values", "candidates")
            .replace("is_known", "isConst")
            .replace("binary", "binOps")
            .replace("unary", "unOps")
            .replace("logical", "logOps")
            .replace("globals", "pureBuiltins")
    };

    // Renamed parent -> still exact 545 / 17,607
    let td_p = TempDir::new().unwrap();
    write(td_p.path(), "package.json", r#"{"name":"renamed-parent","private":true,"type":"module"}"#);
    write(td_p.path(), "src/compiler/fold_const.js", &rename(SVELTE_SCOPE_PARENT));
    let rp = run_proof_study(td_p.path(), "same-value", None);
    let cp = single_case(&rp);
    assert_eq!(cp["status"], "witness");
    assert_eq!(cp["interactive"]["wrong_decisions"], 545);
    assert_eq!(cp["interactive"]["wrong_expressions"], 500);
    assert_eq!(cp["interactive"]["false_singletons"], 44);
    assert_eq!(cp["interactive"]["wrong_constant_pairs"], 1);
    assert_eq!(cp["interactive"]["shortest_expr_witness"]["expr"], "-0");

    // Renamed fix -> still exact 0 / 17,607
    let td_f = TempDir::new().unwrap();
    write(td_f.path(), "package.json", r#"{"name":"renamed-fix","private":true,"type":"module"}"#);
    write(td_f.path(), "src/compiler/fold_const.js", &rename(SVELTE_SCOPE_FIX));
    let rf = run_proof_study(td_f.path(), "same-value", None);
    let cf = single_case(&rf);
    assert_eq!(cf["status"], "exhaustive_within_scope");
    assert_eq!(cf["interactive"]["wrong_decisions"], 0);
}

#[test]
fn diff_contrast_tracks_parent_to_fix_resolution() {
    let td =
        repo(&[("package.json", r#"{"name":"diff-same-value","private":true,"type":"module"}"#), ("src/scope.js", SVELTE_SCOPE_PARENT)]);
    write(td.path(), "src/scope.js", SVELTE_SCOPE_FIX);
    commit(td.path(), "tag negative zero sentinel");

    let report = run_proof_study(td.path(), "same-value", Some("main..HEAD"));
    let case = single_case(&report);
    assert_eq!(case["status"], "exhaustive_within_scope");
    let obs = case["observations"].as_array().unwrap();
    assert!(
        obs.iter().any(|o| o.as_str().unwrap_or("").contains("545 -> 0")),
        "expected diff contrast `545 -> 0` in observations: {obs:?}"
    );
}

#[test]
fn ordinary_set_deduplication_is_never_flagged() {
    let ordinary = r#"
export function uniqueNumbers(items) {
  const seen = new Set();
  for (const n of items) {
    seen.add(n);
  }
  if (seen.size === 1) {
    return [...seen][0];
  }
  return Array.from(seen);
}

export function collectTags(nodes) {
  const tags = new Set();
  for (const node of nodes) {
    switch (node.type) {
      case 'Literal':
        tags.add('lit');
        break;
      case 'Identifier':
        tags.add(node.name);
        break;
    }
  }
  return tags.size;
}
"#;
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"ordinary-set","private":true,"type":"module"}"#);
    write(td.path(), "src/dedup.js", ordinary);

    let report = run_proof_study(td.path(), "same-value", None);
    assert!(report["cases"].as_array().unwrap().is_empty(), "ordinary Set must produce 0 cases: {report}");

    let (_, findings) = default_cli_proof_findings(td.path(), "same-value-zero-folding", None);
    assert!(findings.is_empty(), "ordinary Set must produce 0 CLI findings: {findings:?}");
}

#[test]
fn unknown_blockers_emit_zero_cli_findings() {
    // 1. Parameterized collection (external constructor parameter)
    let parameterized = r#"
export function foldExpr(expr, SetCtor) {
  const values = new SetCtor();
  switch (expr.type) {
    case 'Literal':
      values.add(expr.value);
      break;
    case 'UnaryExpression':
      if (expr.operator === '-') values.add(-expr.argument.value);
      break;
    case 'BinaryExpression':
      if (expr.operator === '*') values.add(expr.left.value * expr.right.value);
      break;
  }
  if (values.size === 1) {
    const [only] = values;
    return only;
  }
  return undefined;
}
"#;
    let td_param = TempDir::new().unwrap();
    write(td_param.path(), "package.json", r#"{"name":"unk-param","private":true,"type":"module"}"#);
    write(td_param.path(), "src/eval.js", parameterized);
    let rp = run_proof_study(td_param.path(), "same-value", None);
    assert_eq!(single_case(&rp)["status"], "unknown");
    let (_, fp) = default_cli_proof_findings(td_param.path(), "same-value-zero-folding", None);
    assert!(fp.is_empty(), "Unknown parameterized collection must emit 0 CLI findings: {fp:?}");

    // 2. Impure global method (Math.random in executable globals table)
    let impure = SVELTE_SCOPE_PARENT.replace("'Math.random': [NUMBER],", "'Math.random': [NUMBER, Math.random],");
    let td_impure = TempDir::new().unwrap();
    write(td_impure.path(), "package.json", r#"{"name":"unk-impure","private":true,"type":"module"}"#);
    write(td_impure.path(), "src/eval.js", &impure);
    let ri = run_proof_study(td_impure.path(), "same-value", None);
    assert_eq!(single_case(&ri)["status"], "unknown");
    let (_, fi) = default_cli_proof_findings(td_impure.path(), "same-value-zero-folding", None);
    assert!(fi.is_empty(), "Unknown impure call must emit 0 CLI findings: {fi:?}");

    // 3. BigInt arithmetic in operator table
    let bigint_src =
        SVELTE_SCOPE_PARENT.replace("'*': (left, right) => left * right,", "'*': (left, right) => BigInt(left) * BigInt(right),");
    let td_bi = TempDir::new().unwrap();
    write(td_bi.path(), "package.json", r#"{"name":"unk-bigint","private":true,"type":"module"}"#);
    write(td_bi.path(), "src/eval.js", &bigint_src);
    let rbi = run_proof_study(td_bi.path(), "same-value", None);
    assert_eq!(single_case(&rbi)["status"], "unknown");
    let (_, fbi) = default_cli_proof_findings(td_bi.path(), "same-value-zero-folding", None);
    assert!(fbi.is_empty(), "Unknown BigInt operator must emit 0 CLI findings: {fbi:?}");

    // 4. Symbolic boxed user values
    let symbolic = r#"
class SymNum { constructor(v) { this.v = v; } }
export function evalSym(expr) {
  const values = new Set();
  switch (expr.type) {
    case 'Literal':
      values.add(new SymNum(expr.value));
      break;
    case 'UnaryExpression':
      if (expr.operator === '-') values.add(-expr.argument.value);
      break;
  }
  if (values.size === 1) return [...values][0];
  return null;
}
"#;
    let td_sym = TempDir::new().unwrap();
    write(td_sym.path(), "package.json", r#"{"name":"unk-sym","private":true,"type":"module"}"#);
    write(td_sym.path(), "src/eval.js", symbolic);
    let rsym = run_proof_study(td_sym.path(), "same-value", None);
    assert_eq!(single_case(&rsym)["status"], "unknown");
    let (_, fsym) = default_cli_proof_findings(td_sym.path(), "same-value-zero-folding", None);
    assert!(fsym.is_empty(), "Unknown symbolic value must emit 0 CLI findings: {fsym:?}");
}

#[test]
fn missing_readback_restore_and_broken_eq_zero_are_caught() {
    // Missing sentinel restore on readback
    let no_restore = SVELTE_SCOPE_FIX.replace("if (value === NEGATIVE_ZERO) value = -0;", "");
    let td_nr = TempDir::new().unwrap();
    write(td_nr.path(), "package.json", r#"{"name":"no-restore","private":true,"type":"module"}"#);
    write(td_nr.path(), "src/scope.js", &no_restore);
    let rnr = run_proof_study(td_nr.path(), "same-value", None);
    assert_eq!(single_case(&rnr)["status"], "witness");
    let (exit_nr, fnr) = default_cli_proof_findings(td_nr.path(), "same-value-zero-folding", None);
    assert_eq!(exit_nr, 1);
    assert_eq!(fnr.len(), 1);

    // Broken `value === -0` tagger (tags +0 too!)
    let broken_eq = SVELTE_SCOPE_FIX.replace("Object.is(value, -0)", "value === -0");
    let td_eq = TempDir::new().unwrap();
    write(td_eq.path(), "package.json", r#"{"name":"broken-eq","private":true,"type":"module"}"#);
    write(td_eq.path(), "src/scope.js", &broken_eq);
    let req = run_proof_study(td_eq.path(), "same-value", None);
    assert_eq!(single_case(&req)["status"], "witness");
    assert!(single_case(&req)["interactive"]["false_singletons"].as_u64().unwrap() > 0);
    let (exit_eq, feq) = default_cli_proof_findings(td_eq.path(), "same-value-zero-folding", None);
    assert_eq!(exit_eq, 1);
    assert_eq!(feq.len(), 1);
}
