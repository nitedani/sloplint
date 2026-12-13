//! The lowering of function bodies to `FlowBody`s, read through `--dump-flow`: each construct's
//! shape. The debug build also checks, on every file it lowers, that each statement `oxc_cfg` places
//! in a reachable basic block produced an op or a terminator inside its span; so every run here, and
//! every corpus run, is that property test over the constructs it contains, and a run whose check
//! fails exits non-zero.

mod support;

use std::collections::HashMap;
use support::{slopzero, write};
use tempfile::TempDir;

/// Per function name, its dumped body.
fn lower(path: &str, text: &str) -> HashMap<String, String> {
    let td = TempDir::new().unwrap();
    write(td.path(), path, text);
    let out = slopzero(td.path(), &["--dump-flow", path]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    let dump = String::from_utf8(out.stdout).unwrap();
    let mut bodies = HashMap::new();
    for section in dump.split("\nfn ").skip(1) {
        let name = section.split_whitespace().next().unwrap().to_string();
        bodies.insert(name, format!("fn {section}"));
    }
    bodies
}

fn body(path: &str, text: &str, name: &str) -> String {
    let bodies = lower(path, text);
    bodies.get(name).cloned().unwrap_or_else(|| panic!("no body for {name} in {bodies:?}"))
}

/// The ops and terminator of block `b<id>`.
fn block(body: &str, id: &str) -> String {
    let header = format!("\n  {id}");
    let start =
        body.find(&format!("{header}\n")).or_else(|| body.find(&format!("{header} "))).unwrap_or_else(|| panic!("no {id} in {body}"));
    let rest = &body[start + 1..];
    let end = rest[1..].find("\n  b").map_or(rest.len(), |e| e + 1);
    rest[..end].to_string()
}

/// The block that a block containing `needle` unwinds to.
fn unwind_of(body: &str, needle: &str) -> String {
    let at = body.find(needle).unwrap_or_else(|| panic!("no {needle} in {body}"));
    let header = body[..at].rfind("\n  b").unwrap();
    let line = body[header + 1..].lines().next().unwrap();
    let target = line.split(" unwind ").nth(1).unwrap_or_else(|| panic!("{line} has no unwind edge in {body}"));
    block(body, target.trim())
}

fn heads(body: &str) -> usize {
    body.lines().find(|l| l.trim_start().starts_with("order")).unwrap().matches('*').count()
}

#[test]
fn branches_keep_what_they_test() {
    let text = "export function f(a: number, o: { k?: string } | null, xs: unknown) {\n  if (a > 1) a = 2\n  else a = 3\n\
        \x20 if (o == null) return 0\n  if (typeof xs === 'string') return 1\n  if (Array.isArray(xs)) return 2\n\
        \x20 if (xs instanceof Map) return 3\n  if ('k' in (o as object)) return 4\n  return 5\n}\n";
    let f = body("src/a.ts", text, "f");
    for test in ["branch %0 Gt %", "branch %1 nullish", "typeof \"string\"", "instanceof %", " has %"] {
        assert!(f.contains(test), "{test} missing from {f}");
    }
    // `Array.isArray(xs)` narrows `xs`, the call's argument, by the call's result.
    assert!(f.contains("call site isArray") && f.contains("branch %2 call @"), "{f}");
}

#[test]
fn logical_operators_and_optional_chains_short_circuit() {
    let f = body("src/a.ts", "export function f(a: number | null, o?: { k?: number }) {\n  return (a ?? o?.k ?? (a && 5)) || 6\n}\n", "f");
    assert!(f.contains("branch %0 nullish"), "{f}");
    assert!(f.contains("branch %1 nullish"), "{f}");
    assert!(f.contains("branch %0 truthy"), "{f}");
    // The member read runs only on the edge where `o` is not nullish.
    let read = f.find("%1.k").unwrap();
    let test = f.find("branch %1 nullish").unwrap();
    assert!(test < read, "{f}");
    assert!(f.contains("const undefined"), "the short-circuit edge yields undefined: {f}");
}

#[test]
fn every_loop_marks_its_head() {
    let text = "export function f(xs: number[], o: Record<string, number>) {\n  let n = 0\n  while (n < 3) n++\n\
        \x20 do { n-- } while (n > 0)\n  for (let i = 0; i < xs.length; i++) { if (i === 2) break }\n\
        \x20 for (const k in o) n += o[k]\n  for (const x of xs) n += x\n  return n\n}\n";
    let f = body("src/a.ts", text, "f");
    assert_eq!(heads(&f), 5, "{f}");
    assert!(f.contains("key of %1"), "{f}");
    assert!(f.contains("next of %0"), "{f}");
    assert!(f.contains("branch %0 more") && f.contains("branch %1 more"), "{f}");
}

#[test]
fn labeled_break_and_continue_leave_the_inner_loop() {
    let text = "export function f(xs: number[]) {\n  outer: for (const x of xs) {\n    for (const y of xs) {\n\
        \x20     if (x === y) continue outer\n      if (y > 9) break outer\n    }\n  }\n  return 1\n}\n";
    let f = body("src/a.ts", text, "f");
    assert_eq!(heads(&f), 2, "{f}");
    // `continue outer` jumps to the outer head, `break outer` to the block after the outer loop.
    let order: Vec<&str> = f.lines().find(|l| l.trim_start().starts_with("order")).unwrap().split_whitespace().skip(1).collect();
    let outer = order.iter().find(|b| b.ends_with('*')).unwrap().trim_end_matches('*');
    let exit = f.split("\n  b").find(|b| b.contains("return %")).unwrap().split_whitespace().next().unwrap();
    let taken = |test: &str| {
        let line = f.lines().find(|l| l.contains(test)).unwrap();
        block(&f, line.split(" ? ").nth(1).unwrap().split(" : ").next().unwrap())
    };
    assert!(taken("=== %").contains(&format!("goto {outer}")), "{f}");
    let after = taken("Gt %");
    let exit_target = format!("goto b{exit}");
    assert!(after.contains(&exit_target), "{after} does not leave to b{exit}: {f}");
}

#[test]
fn switch_tests_each_case_in_order_and_falls_through() {
    let text = "export function f(k: string) {\n  switch (k) {\n    case 'a':\n    case 'b': return 1\n\
        \x20   case 'c': { const z = 2; return z }\n    default: return 0\n  }\n}\n";
    let f = body("src/a.ts", text, "f");
    assert_eq!(f.matches("branch %0 === %").count(), 3, "{f}");
    // `case 'a'` has no body: its edge goes on to `case 'b'`'s.
    let a = f.lines().find(|l| l.contains("branch %0 === %")).unwrap();
    let then = block(&f, a.split(" ? ").nth(1).unwrap().split(" : ").next().unwrap());
    assert!(then.contains("goto b"), "{f}");
    assert!(f.contains("const 0\n    return"), "default is lowered: {f}");
}

#[test]
fn finally_runs_on_every_way_out() {
    let f = body("src/a.ts", "export function f(g: () => number) {\n  try {\n    return g()\n  } finally {\n    g()\n  }\n}\n", "f");
    // The call in `try` unwinds to the rethrowing copy of `finally`.
    let rethrow = unwind_of(&f, "%2 = call value %0()");
    assert!(rethrow.contains("= catch") && rethrow.contains("call value %0()") && rethrow.contains("throw %"), "{f}");
    // The `return` runs the finally first: a copy of its call between the try's call and the return.
    let at = f.find("%2 = call value %0()").unwrap();
    let ret = f.find("return %2").unwrap();
    assert!(f[at + 1..ret].contains("call value %0()"), "{f}");
}

#[test]
fn a_throwing_await_unwinds_to_the_catch() {
    let text = "export async function f(o: { failed?: boolean }, p: Promise<void>) {\n  try {\n    await p\n  } catch (e) {\n\
        \x20   o.failed = true\n  }\n}\n";
    let f = body("src/a.ts", text, "f");
    let handler = unwind_of(&f, "= await %1");
    assert!(handler.contains("= catch") && handler.contains("%0.failed = %"), "{f}");
}

#[test]
fn a_throw_ends_its_block() {
    let f = body("src/a.ts", "export function f(x: unknown) {\n  if (!x) throw new Error('no')\n  return x\n}\n", "f");
    assert!(f.contains("new call global Error(") || f.contains("new call value %"), "{f}");
    assert!(f.contains("throw %"), "{f}");
}

#[test]
fn patterns_defaults_spreads_and_rest() {
    let text = "export function f(o: { a: number; b?: number[] }, ...rest: number[]) {\n\
        \x20 const { a, b: [first = 1, ...others] = [], ...remaining } = o\n  const copy = { ...o, c: a }\n\
        \x20 return [first, ...others, ...rest, remaining, copy]\n}\n";
    let f = body("src/a.ts", text, "f");
    assert!(f.contains("= %0.a") && f.contains("= %0.b"), "{f}");
    assert!(f.contains("branch %12 undefined") || f.matches(" undefined ?").count() == 2, "defaults test for undefined: {f}");
    assert!(f.contains("spread shallow %0"), "{f}");
    assert!(f.contains("= spread %1"), "the rest parameter spreads: {f}");
    assert!(f.contains("[0] = %"), "{f}");
}

#[test]
fn a_statement_that_only_reads_its_own_variable_keeps_an_op() {
    let f = body("src/a.ts", "export function f(x: number, y: object) {\n  x = x;\n  const {} = y;\n  x;\n  return x\n}\n", "f");
    assert_eq!(f.matches(" = %0\n").count(), 2, "{f}");
    assert_eq!(f.matches(" = %1\n").count(), 1, "{f}");
}

#[test]
fn templates_and_string_concatenation() {
    let f = body(
        "src/a.ts",
        "export function f(a: number, xs: string[]) {\n  let s = `${a}-${xs.length}`\n  s += 'x'\n  return 'n=' + a + s\n}\n",
        "f",
    );
    assert!(f.contains("concat %0 \"-\" %"), "{f}");
    assert!(f.contains("concat \"n=\" %0 %"), "a `+` chain on a string is a concat: {f}");
    assert!(f.contains("Add %"), "`+=` stays an add: {f}");
}

#[test]
fn delete_regex_comma_and_type_assertions() {
    let text = "export function f(o: { c?: number }, v: number | null) {\n  delete (o as any).c\n  const r = /a+b/g\n\
        \x20 return [r, (0, o), v!, v satisfies number | null, 'x' as const]\n}\n";
    let f = body("src/a.ts", text, "f");
    assert!(f.contains("= delete %"), "{f}");
    assert!(f.contains("alloc regex /a+b/"), "{f}");
    assert!(f.contains("= %1 !"), "{f}");
    assert!(f.contains("satisfies") && f.contains("as const"), "{f}");
}

#[test]
fn methods_read_this_and_private_fields() {
    let text = "export class Box {\n  #v = 0\n  get(): number { return this.#v }\n  set(v: number) { this.#v = v }\n}\n\
        export function make() { return new Box().get() }\n";
    let bodies = lower("src/a.ts", text);
    assert!(bodies["get"].contains("= %0.#v"), "{:?}", bodies["get"]);
    assert!(bodies["set"].contains("%1.#v = %0"), "{:?}", bodies["set"]);
    assert!(bodies["make"].contains("new call value %") && bodies["make"].contains("call site get this %"), "{:?}", bodies["make"]);
}

#[test]
fn generators_yield_and_delegate() {
    let f = body("src/a.ts", "export function* f(xs: number[]) {\n  yield 1\n  yield* xs\n}\n", "f");
    assert!(f.contains("= yield %") && f.contains("= yield* %0"), "{f}");
}

#[test]
fn jsx_allocates_and_closures_capture() {
    let text = "export function View(props: { n: number }) {\n  return <div onClick={() => props.n}>{props.n}<span /></div>\n}\n";
    let bodies = lower("src/a.tsx", text);
    let view = &bodies["View"];
    assert!(view.contains("alloc jsx") && view.contains(".onClick = %") && view.contains("closure #"), "{view}");
    let arrow = bodies.iter().find(|(name, _)| name.as_str() == "<anonymous>").unwrap().1;
    assert!(arrow.contains("load captured #0 %0"), "{arrow}");
}

#[test]
fn with_makes_the_body_opaque() {
    let bodies = lower("src/a.cjs", "function f(o) {\n  with (o) {\n    return x\n  }\n}\nmodule.exports = f\n");
    assert!(bodies["f"].lines().next().unwrap().ends_with(" opaque"), "{:?}", bodies["f"]);
}

#[test]
fn long_bodies_keep_the_last_statement_and_return() {
    let mut text = String::from("export function f(n: number) {\n");
    for _ in 0..7_000 {
        text.push_str("  n = n * 2 + 1\n");
    }
    text.push_str("  return n\n}\nexport function g(n: number) {\n  return n + 1\n}\n");
    let bodies = lower("src/a.ts", &text);
    assert!(!bodies["f"].lines().next().unwrap().ends_with(" opaque"));
    assert!(bodies["f"].lines().count() > 20_000);
    assert!(bodies["f"].contains("return %"));
    assert!(!bodies["g"].lines().next().unwrap().ends_with(" opaque"), "g is opaque");
}
