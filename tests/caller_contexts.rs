//! Caller evidence is instantiated at the call that supplied it. An open caller or a safe
//! sibling never proves or disproves a different call.

mod support;

use serde_json::Value;
use support::{json, rules, write};
use tempfile::TempDir;

const NULL: &str = "null-deref-on-feasible-path";
const GET: &str = "export function get(x: any) { return x.user }\n";
const READ: &str = "import { get } from './get'\nexport function read(x: any) { return get(x)!.name }\n";

fn scan(files: &[(&str, &str)], only: &str) -> Value {
    let dir = TempDir::new().unwrap();
    for (path, text) in files {
        write(dir.path(), path, text);
    }
    let (status, report) = json(dir.path(), &["--only", only, "--fail-on", "none"]);
    assert_eq!(status, 0, "{report}");
    report
}

fn read(main: &str, body: &str) -> Value {
    let main = format!("import {{ read }} from './read'\n{main}\n");
    scan(&[("main.ts", &main), ("read.ts", body), ("get.ts", GET)], NULL)
}

#[test]
fn the_demand_for_a_receiver_reaches_the_actual_across_three_files() {
    let report = read("read({user:{name:'ok'}})\nread({})", READ);
    assert_eq!(rules(&report), [NULL], "{report}");
    let finding = &report["findings"][0];
    assert_eq!(finding["path"], "read.ts");
    let trace = finding["trace"].as_array().unwrap();
    assert_eq!(trace[0]["path"], "main.ts");
    assert_eq!(trace[0]["span"]["line"], 3);
    assert!(trace.iter().any(|step| step["path"] == "get.ts"), "{trace:?}");
    assert_eq!(trace.last().unwrap()["path"], "read.ts");
    assert!(rules(&read("read({user:{name:'ok'}})", READ)).is_empty());
    let guarded =
        "import { get } from './get'\nexport function read(x: any) { const user = get(x); if (!user) return; return user.name }\n";
    assert!(rules(&read("read({})", guarded)).is_empty());
}

#[test]
fn fallthrough_of_an_imported_getter_returns_undefined_only_on_its_open_path() {
    let reader = "import { account } from './account'\nexport function read() { return account.user!.name }\nread()\n";
    let run = |ready| {
        let source = format!("export const account = {{ ready: {ready}, get user() {{ if (this.ready) return {{name:'Jo'}} }} }}\n");
        scan(&[("main.ts", reader), ("account.ts", &source)], NULL)
    };
    assert_eq!(rules(&run(false)), [NULL]);
    assert!(rules(&run(true)).is_empty());
}

#[test]
fn only_a_synchronous_callback_can_repair_a_captured_object_before_use() {
    let run = |register: &str| {
        let source = format!("export function run(x: any) {{ {register}; return x.user.name }}\nrun({{}})\n");
        scan(&[("index.ts", &source)], NULL)
    };
    assert_eq!(rules(&run("setTimeout(() => { x.user = {name:'later'} }, 1)")), [NULL]);
    assert!(rules(&run("[1].forEach(() => { x.user = {name:'now'} })")).is_empty());
    assert!(rules(&run("const fill = () => { x.user = {name:'now'} }; [1].forEach(fill)")).is_empty());
}

#[test]
fn a_rebinding_and_a_write_have_different_effects_on_the_caller() {
    let run = |action| {
        let source = format!(
            "export function run(x: any) {{ function clear() {{ {action} }} clear(); return x.user.name }}\nrun({{user:{{name:'ok'}}}})\n"
        );
        scan(&[("index.ts", &source)], NULL)
    };
    assert_eq!(rules(&run("delete x.user")), [NULL]);
    assert!(rules(&run("x = {user:{name:'ok'}}")).is_empty());
}

#[test]
fn the_reaching_callback_definition_decides_whether_a_call_is_pure() {
    let run = |last| {
        let source = format!("export function run() {{ let f = () => console.log(0); f = {last}; f() }}\n");
        scan(&[("index.ts", &source)], "ignored-pure-return")
    };
    assert_eq!(rules(&run("() => 1")), ["ignored-pure-return"]);
    assert!(rules(&run("() => console.log(1)")).is_empty());
}

#[test]
fn the_linked_callee_must_justify_both_deferred_rules() {
    let run = |body: &str| {
        let helper = format!("export function leaf() {{ {body} }}\nexport function wrap() {{ return leaf() }}\n");
        let caller = "import { wrap } from './helper'\nexport function run() {\n  try { wrap() } catch { return 0 }\n}\n";
        scan(&[("main.ts", caller), ("helper.ts", &helper)], "ignored-pure-return,unthrowing-try")
    };
    let mut found = rules(&run("return 1"));
    found.sort();
    assert_eq!(found, ["ignored-pure-return", "unthrowing-try"]);
    assert!(rules(&run("throw new Error('x')")).is_empty());
    assert!(rules(&run("return unknownCall()")).is_empty());
    let impure = "export function run(xs: number[]) { xs.filter(x => { console.log(x); return true }) }\n";
    assert!(rules(&scan(&[("main.ts", impure)], "ignored-pure-return")).is_empty());
}

#[test]
fn recursion_and_a_late_argument_do_not_erase_the_only_bad_call() {
    let params = (0..37).map(|i| format!("p{i}: any")).collect::<Vec<_>>().join(", ");
    let args = "0, ".repeat(36);
    let source = format!(
        "function again(x: any, go: boolean): any {{ return go ? again(x, false) : x.user }}\n\
        export function read({params}) {{ return again(p36, true)!.name }}\nread({args}{{}})\n"
    );
    assert_eq!(rules(&scan(&[("main.ts", &source)], NULL)), [NULL]);
}

#[test]
fn a_hundred_forwarders_preserve_the_missing_field() {
    let mut source = String::new();
    for i in 0..100 {
        source.push_str(&format!("function f{i}(x: any) {{ return f{}(x) }}\n", i + 1));
    }
    source.push_str("function f100(x: any) { return x.user }\nexport function read(x: any) { return f0(x)!.name }\nread({})\n");
    let report = scan(&[("main.ts", &source)], NULL);
    assert_eq!(rules(&report), [NULL]);
    assert!(report["findings"][0]["trace"].as_array().unwrap().len() >= 103);
}

#[test]
fn an_unknown_key_does_not_invalidate_an_unrelated_object() {
    let run = |base| {
        let code = format!(
            "export function run(x: any, key: string) {{ const y: any = {{}}; {base}[key] = {{name: 1}}; return x.user.name }}\nrun({{}}, externalKey())\n"
        );
        scan(&[("main.ts", &code)], NULL)
    };
    assert!(rules(&run("x")).is_empty());
    assert_eq!(rules(&run("y")), [NULL]);
}

#[test]
fn the_pure_method_can_be_in_a_distant_base_class() {
    let mut code = String::from("class Base { value() { return 1 } }\n");
    for i in 0..32 {
        let parent = if i == 0 { String::from("Base") } else { format!("Level{}", i - 1) };
        code.push_str(&format!("class Level{i} extends {parent} {{}}\n"));
    }
    code.push_str("export function read() { new Level31().value() }\n");
    assert_eq!(rules(&scan(&[("index.ts", &code)], "ignored-pure-return")), ["ignored-pure-return"]);
}

#[test]
fn destructuring_a_rest_argument_keeps_its_position() {
    let source = "export function read(...[a, {user}]: any[]) { return user!.name }\nread('first', {})\n";
    assert_eq!(rules(&scan(&[("main.ts", source)], NULL)), [NULL]);
    let safe = source.replace("{}", "{user:{name:'ok'}}");
    assert!(rules(&scan(&[("main.ts", &safe)], NULL)).is_empty());
}

#[test]
fn the_module_body_can_consume_a_result_and_expand_an_actual() {
    let run = |arg| {
        let main = format!("import {{ get }} from './get'\nconst value = get(...{arg})!.name\n");
        scan(&[("main.ts", &main), ("get.ts", GET)], NULL)
    };
    assert_eq!(rules(&run("[{}]")), [NULL]);
    assert!(rules(&run("[{user:{name:'ok'}}]")).is_empty());
    assert!(rules(&run("externalArguments()")).is_empty());
}

#[test]
fn a_concrete_throw_in_a_helper_keeps_the_handler_live() {
    let code = "function get(x: any) { return x.user!.name }\nexport function read() { try { return get({}) } catch { return '' } }";
    assert!(rules(&scan(&[("main.ts", code)], "unthrowing-try")).is_empty());
}

#[test]
fn the_handler_sees_the_last_write_before_an_exception() {
    let source = "function fail(x: any) { delete x.user; throw new Error('failed') }\nexport function read(x: any) { try { fail(x) } catch { return x.user.name } }\nread({user:{name:'ok'}})\n";
    assert_eq!(rules(&scan(&[("main.ts", source)], NULL)), [NULL]);
    let safe = source.replace("delete x.user; ", "");
    assert!(rules(&scan(&[("main.ts", &safe)], NULL)).is_empty());
}

#[test]
fn an_export_alias_sees_mutations_made_through_the_local_name() {
    let source = "const state: any = {user:{name:'ok'}}; export { state as account }; export function clear() { delete state.user }";
    let main = "import { account, clear } from './state'; export function read() { clear(); return account.user.name }\nread()";
    assert_eq!(rules(&scan(&[("main.ts", main), ("state.ts", source)], NULL)), [NULL]);
    let safe = main.replace("clear();", "");
    assert!(rules(&scan(&[("main.ts", &safe), ("state.ts", source)], NULL)).is_empty());
}

#[test]
fn two_returned_closures_keep_their_own_environment() {
    let run = |which| {
        let source = format!(
            "function make(x: any) {{ return () => x.user.name }}\nconst first = make({{}}); const second = make({{user:{{name:'ok'}}}}); {which}()\n"
        );
        scan(&[("main.ts", &source)], NULL)
    };
    assert_eq!(rules(&run("first")), [NULL]);
    assert!(rules(&run("second")).is_empty());
}

#[test]
fn short_circuiting_and_a_platform_write_change_the_answer() {
    let source = "export function read(x: any) { return x === null || x.user.name }\nread(null)";
    assert!(rules(&scan(&[("main.ts", source)], NULL)).is_empty());
    let source = "export function read(x: any) { Object.assign(x, {user:{name:'ok'}}); return x.user.name }\nread({})";
    assert!(rules(&scan(&[("main.ts", source)], NULL)).is_empty());
}

#[test]
fn a_linked_predicate_controls_whether_the_sink_is_reached() {
    let source = "function present(x: any) { return x?.y !== undefined }\nfunction use(x: any) { return x.y }\nexport function run(x: any) { if (present(x)) return use(x) }\nrun(undefined)";
    assert!(rules(&scan(&[("main.ts", source)], NULL)).is_empty());
    let bad = source.replace("if (present(x))", "if (!present(x))");
    assert_eq!(rules(&scan(&[("main.ts", &bad)], NULL)), [NULL]);
}

#[test]
fn only_a_reached_registration_can_run_a_nested_callback() {
    let source = "function read(x: any) { return x.user.name }\nhost(() => { if (true as boolean) return; host(() => read({})) })";
    assert!(rules(&scan(&[("main.ts", source)], NULL)).is_empty());
    let bad = source.replace("true as boolean", "false as boolean");
    assert_eq!(rules(&scan(&[("main.ts", &bad)], NULL)), [NULL]);
}

#[test]
fn a_recursive_placeholder_never_proves_a_pure_return() {
    let source = "function loop(): number { return loop() }\nexport function run() { try { loop() } catch { return 0 } }";
    assert!(rules(&scan(&[("main.ts", source)], "unthrowing-try,ignored-pure-return")).is_empty());
}

#[test]
fn one_descriptor_can_both_read_and_write_the_receiver() {
    let source = "export const account = { value: {name:'ok'}, get user() { return this.value }, set user(v: any) { this.value = v } }";
    let main = "import { account } from './state'; export function read() { account.user = undefined; return account.user!.name }\nread()";
    assert_eq!(rules(&scan(&[("main.ts", main), ("state.ts", source)], NULL)), [NULL]);
    let twice = main.replace("\nread()", "\ntry { read() } catch {}\nread()");
    let cases = scan(&[("main.ts", &twice), ("state.ts", source)], NULL);
    assert_eq!(rules(&cases), [NULL, NULL]);
    for finding in cases["findings"].as_array().unwrap() {
        assert_eq!(finding["traceInput"], "read()");
    }
    let safe = main.replace("undefined", "{name:'safe'}");
    assert!(rules(&scan(&[("main.ts", &safe), ("state.ts", source)], NULL)).is_empty());
}

#[test]
fn an_escaping_writer_can_rebind_only_its_own_captures() {
    let source = "let user: any; register(() => { user = make() }); export function read() { return user.name } read()";
    assert!(rules(&scan(&[("main.ts", source)], NULL)).is_empty());
    let source =
        "async function run() { let user: any; let other: any; register(v => { user = v }); await tick(); return user.name } run()";
    assert!(rules(&scan(&[("main.ts", source)], NULL)).is_empty());
    let bad = source.replace("return user", "return other");
    assert_eq!(rules(&scan(&[("main.ts", &bad)], NULL)), [NULL]);
}

#[test]
fn a_scheduled_write_can_change_the_heap_only_after_suspension() {
    let source = "async function run(x: any) { setTimeout(() => { x.user = make() }, 1); await tick(); return x.user.name } run({})";
    assert!(rules(&scan(&[("main.ts", source)], NULL)).is_empty());
    let bad = source.replace("await tick();", "");
    assert_eq!(rules(&scan(&[("main.ts", &bad)], NULL)), [NULL]);
}

#[test]
fn the_scheduled_reader_observes_the_last_write_before_the_turn_ends() {
    let source = "function run(x: any) { setTimeout(() => x.user.name, 1); x.user = {name:'ok'} } run({})";
    assert!(rules(&scan(&[("main.ts", source)], NULL)).is_empty());
    let bad = source.replace("x.user = {name:'ok'}", "delete x.user").replace("run({})", "run({user:{name:'ok'}})");
    assert_eq!(rules(&scan(&[("main.ts", &bad)], NULL)), [NULL]);
}

#[test]
fn an_await_consumes_the_selected_call_and_does_not_fall_through_a_rejection() {
    let main = "import { get } from './get'; async function read(x: any) { const result = get(x); return (await result)!.name } read({})";
    let run = |body: &str| {
        let getter = format!("export async function get(x: any) {{ {body} }}");
        scan(&[("main.ts", main), ("get.ts", &getter)], NULL)
    };
    assert_eq!(rules(&run("return x.user")), [NULL]);
    assert!(rules(&run("return {name:'ok'}")).is_empty());
    assert!(rules(&run("throw new Error('x')")).is_empty());
}

#[test]
fn only_waiting_for_a_writer_can_observe_its_effects_after_suspension() {
    let source = "async function fill(x: any) { await tick(); x.user = {name:'ok'} } async function run(x: any) { await fill(x); return x.user.name } run({})";
    assert!(rules(&scan(&[("main.ts", source)], NULL)).is_empty());
    let bad = source.replace("await fill(x)", "fill(x)");
    assert_eq!(rules(&scan(&[("main.ts", &bad)], NULL)), [NULL]);
}

#[test]
fn an_imported_class_getter_observes_the_constructed_receiver() {
    let source = "export class Account { value: any; constructor(x: any) { this.value = x } get user() { if (this.value) return this.value } static get user() { return {name:'other'} } }";
    let main = "import {Account} from './state'; function read(x: Account) { return x.user!.name } read(new Account(null))";
    let run = |main: &str| scan(&[("main.ts", main), ("state.ts", source)], NULL);
    assert_eq!(rules(&run(main)), [NULL]);
    assert!(rules(&run(&main.replace("null", "{name:'ok'}"))).is_empty());
    assert!(rules(&run("import {Account} from './state'; export const name = Account.user.name")).is_empty());
}

#[test]
fn type_and_presence_guards_follow_the_value_supplied_by_the_caller() {
    let source = "function use(x: any) { if (typeof x !== 'object' || x === null) return; return x.name } use(undefined); use(null)";
    assert!(rules(&scan(&[("main.ts", source)], NULL)).is_empty());
    assert_eq!(rules(&scan(&[("main.ts", &source.replace(" || x === null", ""))], NULL)), [NULL]);
    let array = "function read(x: any) { if (!Array.isArray(x)) return; return x.length } read(undefined)";
    assert!(rules(&scan(&[("main.ts", array)], NULL)).is_empty());
    let cache = "function read(file: any, cached: any) { if (!file) return; if (cached?.file === file) return cached.found } read(input(), undefined)";
    assert!(rules(&scan(&[("main.ts", cache)], NULL)).is_empty());
    let bad = cache.replace("input()", "undefined").replace("if (!file) return;", "");
    assert_eq!(rules(&scan(&[("main.ts", &bad)], NULL)), [NULL]);
}

#[test]
fn an_escaping_method_can_update_a_capture_and_its_aliases() {
    let source = "async function run() { const lines: any[] = []; const alias = lines; const other: any[] = []; await host({save: (v:any) => lines.push(v)}); return alias[0].name } run()";
    assert!(rules(&scan(&[("main.ts", source)], NULL)).is_empty());
    assert_eq!(rules(&scan(&[("main.ts", &source.replace("return alias", "return other"))], NULL)), [NULL]);
    let source = "function run() { let out: any; host({save: (v:any) => {out = v}}); return out.name } run()";
    assert!(rules(&scan(&[("main.ts", source)], NULL)).is_empty());
}

#[test]
fn a_linked_host_passes_the_environment_of_a_callback_in_an_object() {
    let host = "export function host(io: any) { io.save({name:'ok'}) }";
    let main = "import {host} from './host'; function run() { let out:any; host({save: (v:any) => {out = v}}); return out.name } run()";
    assert!(rules(&scan(&[("main.ts", main), ("host.ts", host)], NULL)).is_empty());
    let ignored = "export function host(io: any) { return 1 }";
    assert_eq!(rules(&scan(&[("main.ts", main), ("host.ts", ignored)], NULL)), [NULL]);
}

#[test]
fn a_wrapped_callback_can_still_write_the_original_cell() {
    let run = |register: &str| {
        let source = format!(
            "function wrap(save: any) {{ return () => save({{name:'ok'}}) }}
             function run() {{ let user: any; const wrapped = wrap((v:any) => {{user = v}}); {register}; return user.name }}
             run()"
        );
        scan(&[("main.ts", &source)], NULL)
    };
    assert!(rules(&run("wrapped()")).is_empty());
    assert!(rules(&run("host({wrapped})")).is_empty());
    assert!(rules(&run("host({wrapped, ...options()})")).is_empty());
    assert_eq!(rules(&run("const io = {wrapped, ...options()}; io.wrapped = () => {}; host(io)")), [NULL]);
    assert_eq!(rules(&run("void wrapped")), [NULL]);
    assert_eq!(rules(&run("host(() => typeof wrapped)")), [NULL]);
}

#[test]
fn a_concrete_field_after_a_spread_survives_the_return_edge() {
    let source = "function options() { return {...input(), user: undefined} } function read() { return options().user.name } read()";
    assert_eq!(rules(&scan(&[("main.ts", source)], NULL)), [NULL]);
    let safe = source.replace("...input(), user: undefined", "user: undefined, ...input()");
    assert!(rules(&scan(&[("main.ts", &safe)], NULL)).is_empty());
}

#[test]
fn instanceof_narrows_out_nullish_and_generators_always_return_objects() {
    let instanceof_src = "function msg(v: unknown): string { if (v instanceof Error) return v.message; return 'fallback' }\nexport function run() { return msg(undefined) }\nrun()\n";
    assert!(rules(&scan(&[("main.ts", instanceof_src)], NULL)).is_empty());
    let gen_src = "function* items(xs: number[]) { for (const x of xs) yield x }\nfunction consume(it: Iterable<number>) { return it[Symbol.iterator]() }\nexport function run(xs: number[]) { return consume(items(xs)) }\nrun([1, 2])\n";
    assert!(rules(&scan(&[("main.ts", gen_src)], NULL)).is_empty());
}
