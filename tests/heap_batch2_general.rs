#[path = "support/mod.rs"]
mod cli;
#[path = "support/variant.rs"]
mod variant;

use variant::{Variants, assert_variant_survival};

// Run every layout in the shared variant gate with both worker counts.
mod support {
    pub use crate::cli::write;

    // The full scheduler and trie also exercise unrelated complexity and module-state rules.
    pub fn rules(report: &serde_json::Value) -> Vec<String> {
        crate::cli::rules(report)
            .into_iter()
            .filter(|id| matches!(id.as_str(), super::GRAPH | super::SCHEDULER | super::BUFFER | super::TRIE))
            .collect()
    }

    pub fn json(dir: &std::path::Path, args: &[&str]) -> (i32, serde_json::Value) {
        let run = |threads: &str| {
            let out = std::process::Command::new(env!("CARGO_BIN_EXE_slopzero"))
                .current_dir(dir)
                .env("RAYON_NUM_THREADS", threads)
                .args(args)
                .args(["--format", "json"])
                .output()
                .unwrap();
            assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
            (crate::cli::code(&out), serde_json::from_slice::<serde_json::Value>(&out.stdout).unwrap())
        };
        let (exit, one) = run("1");
        let (parallel_exit, four) = run("4");
        assert_eq!(exit, parallel_exit);
        assert_eq!(one["findings"], four["findings"]);
        (exit, one)
    }
}

const GRAPH: &str = "cyclic-next-hop-reconstruction";
const SCHEDULER: &str = "post-flush-cursor-skip";
const BUFFER: &str = "backing-buffer-retention";
const TRIE: &str = "valued-branch-pruning";

const ROUTES: &str = r#"
export function routes(n: number, edges: [number,number,number][], src: number, dst: number) {
  const cost = new Float64Array(n*n).fill(Infinity)
  const hop = new Int32Array(n*n).fill(-1)
  for (let i=0; i<n; i++) cost[i*n+i] = 0
  for (const [a,b,w] of edges) {
    if (w < cost[a*n+b]) { cost[a*n+b] = w; hop[a*n+b] = b }
  }
  for (let k=0; k<n; k++) for (let i=0; i<n; i++) for (let j=0; j<n; j++) {
    const sum = cost[i*n+k] + cost[k*n+j]
    if (sum < cost[i*n+j] && hop[i*n+k] !== -1) {
      cost[i*n+j] = sum
      hop[i*n+j] = hop[i*n+k]
    }
  }
  for (let i=0; i<n; i++) if (cost[i*n+i] < 0) throw new Error("cycle")
  const path = [src]
  let at = src
  while (at !== dst) {
    const step = hop[at*n+dst]
    if (step === -1) return null
    path.push(step)
    at = step
  }
  return path
}
"#;

#[test]
fn relaxation_and_reconstruction_use_the_same_table() {
    let renamed = ROUTES.replace("routes", "solve").replace("cost", "distance").replace("hop", "via").replace("step", "nextVertex");
    let fixed = ROUTES.replace("step === -1", "step === -1 || path.includes(step)");
    for (helper, caller) in [
        (
            "function select(a: number, b: number) { return a+b }",
            ROUTES.replace("cost[i*n+k] + cost[k*n+j]", "select(cost[i*n+k],cost[k*n+j])"),
        ),
        (
            "function select(table: Int32Array, offset: number) { return table[offset] }",
            ROUTES.replace("hop[at*n+dst]", "select(hop,at*n+dst)"),
        ),
    ] {
        assert_variant_survival(
            GRAPH,
            Variants { inline: ROUTES, alpha_renamed: &renamed, helper_name: "select", helper, caller: &caller, hardened: &fixed },
        );
    }
}

const BATCH: &str = r#"
type Job = {():void; rank:number; early:boolean}
const jobs: Job[] = []
let busy = false
let cursor = 0
const after: Job[] = []
function position(rank:number) {
  let lo = busy ? cursor+1 : 0
  let hi = jobs.length
  while(lo < hi) {
    const mid = (lo + hi) >>> 1
    if (jobs[mid].rank < rank) lo = mid + 1
    else hi = mid
  }
  return lo
}
export function enqueue(job: Job) {
  const last = jobs[jobs.length-1]
  if (!last || (!job.early && job.rank >= last.rank)) jobs.push(job)
  else jobs.splice(position(job.rank),0,job)
}
export function drain(i = busy ? cursor+1 : 0) {
  for (;i<jobs.length;i++) {
    const fn = jobs[i]
    if (fn.early) { jobs.splice(i,1); i--; fn() }
  }
}
function notify() {
  const callbacks = after.slice()
  after.length = 0
  for(let i=0;i<callbacks.length;i++) callbacks[i]()
}
export function flush() {
  busy = true
  try {
    for(cursor=0;cursor<jobs.length;cursor++) jobs[cursor]()
  } finally {
    cursor = 0
    jobs.length = 0
    notify()
    busy = false
    if (jobs.length || after.length) flush()
  }
}
"#;

#[test]
fn cursor_start_and_queue_clear_cross_calls() {
    let renamed = BATCH.replace("jobs", "tasks").replace("cursor", "slot").replace("busy", "running").replace("flush", "execute");
    let fixed = BATCH.replace("cursor = 0\n    jobs.length", "cursor = -1\n    jobs.length");
    for (helper, caller) in [
        (
            "function adjust(active:boolean,index:number){return active ? index+1 : 0}",
            BATCH.replace("busy ? cursor+1 : 0", "adjust(busy,cursor)"),
        ),
        ("function adjust(q:unknown[]){q.length=0}", BATCH.replace("jobs.length = 0", "adjust(jobs)")),
    ] {
        assert_variant_survival(
            SCHEDULER,
            Variants { inline: BATCH, alpha_renamed: &renamed, helper_name: "adjust", helper, caller: &caller, hardened: &fixed },
        );
    }
}

const FRAMES: &str = r#"
export class Reader {
  private readonly queue: Uint8Array[] = []
  accept(chunk: Uint8Array) {
    const payload = chunk.subarray(5,6)
    this.queue.push(payload)
  }
}
"#;

#[test]
fn views_and_persistent_sinks_cross_calls() {
    let renamed = FRAMES.replace("Reader", "Stream").replace("queue", "waiting").replace("chunk", "packet").replace("payload", "body");
    let fixed = FRAMES.replace("push(payload)", "push(new Uint8Array(payload))");
    for (helper, caller) in [
        ("function handle(data:Uint8Array){return data.subarray(5,6)}", FRAMES.replace("chunk.subarray(5,6)", "handle(chunk)")),
        (
            "function handle(q:Uint8Array[],data:Uint8Array){q.push(data)}",
            FRAMES.replace("this.queue.push(payload)", "handle(this.queue,payload)"),
        ),
    ] {
        assert_variant_survival(
            BUFFER,
            Variants { inline: FRAMES, alpha_renamed: &renamed, helper_name: "handle", helper, caller: &caller, hardened: &fixed },
        );
    }
}
const TREE: &str = r#"
interface Branch { c:string; size:number; entry?:{data:number}; a?:Branch; m?:Branch; b?:Branch }
interface Tree {root?:Branch}
const wrap = (root:Branch) => ({root})
export function put(tree:Tree, key:string, data:number) {
  if (!key.length) return tree
  const path: Branch[] = [], dirs: number[] = []
  let n: Branch = tree.root ?? {c:key[0], size:0}
  let size = n.size + 1
  let i = 0
  while(i < key.length) {
    const ch = key[i]
    path.push(n)
    if(ch < n.c) { dirs.push(-1); n = n.a ?? {c:ch,size} }
    else if(ch > n.c) { dirs.push(1); n = n.b ?? {c:ch,size} }
    else {
      if(i === key.length-1) {
        if(n.entry !== undefined) size--
        path[path.length-1] = {c:n.c,size,entry:{data},a:n.a,m:n.m,b:n.b}
      } else { dirs.push(0); n = n.m ?? {c:key[i+1],size} }
      i++
    }
  }
  for(let j=path.length-2;j>=0;j--) {
    const p = path[j]!, d = dirs[j], link = path[j+1]
    if(d === -1) path[j] = {c:p.c,size,entry:p.entry,a:link,m:p.m,b:p.b}
    else if(d === 1) path[j] = {c:p.c,size,entry:p.entry,a:p.a,m:p.m,b:link}
    else path[j] = {c:p.c,size,entry:p.entry,a:p.a,m:link,b:p.b}
  }
  path[0].size = size
  return wrap(path[0])
}
export function read(tree:Tree, key:string) {
  let n = tree.root, i = 0
  while(i < key.length) {
    if (n === undefined) return undefined
    const ch = key[i]
    if(ch < n.c) n = n.a
    else if(ch > n.c) n = n.b
    else {
      if(i === key.length-1) return n.entry === undefined ? undefined : n.entry.data
      n = n.m
      i++
    }
  }
}
export function erase(tree:Tree, key:string) {
  let n = tree.root
  if(n === undefined || !key.length) return tree
  const size = n.size - 1
  const path: Branch[] = [], dirs: number[] = []
  let i = 0
  while(i < key.length) {
    const ch = key[i]
    if(ch < n.c) { if(n.a === undefined) return tree; path.push(n); dirs.push(-1); n = n.a }
    else if(ch > n.c) { if(n.b === undefined) return tree; path.push(n); dirs.push(1); n = n.b }
    else if(i === key.length-1) {
      if(n.entry === undefined) return tree
      path.push(n); dirs.push(0); i++
    } else { if(n.m === undefined) return tree; path.push(n); dirs.push(0); n = n.m; i++ }
  }
  const leaf = path[path.length-1]!
  path[path.length-1] = {c:leaf.c,size,a:leaf.a,m:leaf.m,b:leaf.b}
  for(let j=path.length-2;j>=0;j--) {
    const p = path[j]!, d = dirs[j], child = path[j+1]!
    const link = child.a === undefined && child.m === undefined && child.b === undefined ? undefined : child
    if(d === -1) path[j] = {c:p.c,size,entry:p.entry,a:link,m:p.m,b:p.b}
    else if(d === 1) path[j] = {c:p.c,size,entry:p.entry,a:p.a,m:p.m,b:link}
    else path[j] = {c:p.c,size,entry:p.entry,a:p.a,m:link,b:p.b}
  }
  path[0].size = size
  return wrap(path[0])
}
"#;

#[test]
fn pruning_follows_the_reconstructed_child() {
    let check = "child.a === undefined && child.m === undefined && child.b === undefined";
    let fixed = TREE.replace(check, &format!("child.entry === undefined && {check}"));
    let renamed = TREE.replace("child", "branch").replace("entry", "payload").replace("erase", "dropKey").replace("root", "top");
    for test in [check.to_string(), format!("{check} ? undefined : child")] {
        let helper = format!("function prune<T extends {{a?:unknown, m?:unknown, b?:unknown}}>(child:T) {{return {test}}}");
        let caller = TREE.replace(&test, "prune(child)");
        assert_variant_survival(
            TRIE,
            Variants { inline: TREE, alpha_renamed: &renamed, helper_name: "prune", helper: &helper, caller: &caller, hardened: &fixed },
        );
    }
}

#[test]
fn every_site_survives_proof_reuse() {
    let dir = tempfile::tempdir().unwrap();
    let source = format!("{ROUTES}\n{BATCH}\n{FRAMES}\n{TREE}");
    for i in 0..67 {
        support::write(dir.path(), &format!("src/unit{i}.ts"), &source);
    }
    let (_, report) = support::json(dir.path(), &["--fail-on", "none", "--budget", "1s"]);
    for rule in [GRAPH, SCHEDULER, BUFFER, TRIE] {
        let paths: Vec<_> =
            report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == rule).map(|f| f["path"].as_str().unwrap()).collect();
        assert_eq!(paths.len(), 67, "{rule}");
        assert_eq!(paths.into_iter().collect::<std::collections::BTreeSet<_>>().len(), 67, "{rule}");
    }
}

#[test]
fn replacing_only_barrel_implementations_removes_each_witness() {
    let dir = tempfile::tempdir().unwrap();
    let graph = ROUTES.replace("step === -1", "stop(path,step)");
    let scheduler = BATCH.replace("cursor = 0\n    jobs.length", "cursor = reset()\n    jobs.length");
    let reader = FRAMES.replace("push(payload)", "push(own(payload))");
    let tree = TREE.replace("child.a === undefined && child.m === undefined && child.b === undefined", "empty(child)");
    support::write(
        dir.path(),
        "src/main.ts",
        &format!("import {{stop,reset,own,empty}} from './barrel.js'\n{graph}\n{scheduler}\n{reader}\n{tree}"),
    );
    support::write(dir.path(), "src/barrel.ts", "export {end as stop, start as reset, keep as own, vacant as empty} from './impl.js'");
    let helpers = r#"
export function end(path:number[], step:number) { return step === -1 }
export function start() { return 0 }
export function keep(data:Uint8Array) { return data }
export function vacant(child:{a?:unknown,m?:unknown,b?:unknown,entry?:unknown}) {
  return child.a === undefined && child.m === undefined && child.b === undefined
}
"#;
    let scan = |source| {
        support::write(dir.path(), "src/impl.ts", source);
        let (_, report) = support::json(dir.path(), &["--fail-on", "none"]);
        let mut rules = support::rules(&report);
        rules.sort();
        rules
    };
    assert_eq!(scan(helpers), [BUFFER, GRAPH, SCHEDULER, TRIE]);
    let fixed = helpers
        .replace("step === -1", "step === -1 || path.includes(step)")
        .replace("return 0", "return -1")
        .replace("return data", "return new Uint8Array(data)")
        .replace("return child.a", "return child.entry === undefined && child.a");
    assert_eq!(scan(&fixed), Vec::<String>::new());
}

#[test]
fn guarded_walks_and_non_persistent_helpers_are_silent() {
    let dir = tempfile::tempdir().unwrap();
    let bounded = ROUTES.replace("path.push(step)", "if (path.length >= n) return null; path.push(step)");
    let marked = ROUTES
        .replace("const path =", "const seen = new Uint8Array(n); const path =")
        .replace("path.push(step)", "if (seen[step]) return null; seen[step] = 1; path.push(step)");
    support::write(dir.path(), "bounded.ts", &bounded);
    support::write(dir.path(), "marked.ts", &marked);
    support::write(
        dir.path(),
        "local.ts",
        r#"
function push(queue:Uint8Array[], data:Uint8Array) { queue.push(data.subarray(5)) }
export function length(data:Uint8Array) {
  const local:Uint8Array[] = []
  push(local,data)
  return local[0].length
}
interface Source { subarray(start:number):Uint8Array }
export class Log {
  private readonly queue:Uint8Array[] = []
  record(source:Source) { this.queue.push(source.subarray(1)) }
}
"#,
    );
    let (_, report) = support::json(dir.path(), &["--fail-on", "none"]);
    assert!(support::rules(&report).is_empty(), "unexpected rules {:?}", support::rules(&report));
}

#[test]
fn main_job_can_run_in_an_imported_helper() {
    let dir = tempfile::tempdir().unwrap();
    let caller = BATCH.replace("jobs[cursor]()", "run(jobs,cursor)");
    support::write(dir.path(), "src/scheduler.ts", &format!("import {{run}} from './invoke.js'\n{caller}"));
    support::write(dir.path(), "src/invoke.ts", "export function run(q:(()=>void)[],i:number) { q[i]() }");
    let (_, report) = support::json(dir.path(), &["--fail-on", "none"]);
    assert_eq!(support::rules(&report), [SCHEDULER]);
}
