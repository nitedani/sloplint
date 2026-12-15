//! End-to-end and library-level proof tests for `cyclic-next-hop-reconstruction`
//! (IEEE-754 Binary64 Floyd-Warshall + Path Reconstruction Prover).

mod support;

use support::{assert_default_cli_proof_rule_roundtrip, commit, default_cli_proof_findings, repo, run_proof_study, write};
use tempfile::TempDir;

const EFFECT_GRAPH_PARENT: &str = r#"
declare function dual<F>(arity: number, body: F): F

export interface Graph<N, E> {
  readonly nodes: Map<number, N>
  readonly edges: Map<number, { readonly source: number; readonly target: number; readonly data: E }>
}

export interface AllPairsResult {
  readonly distances: Map<number, Map<number, number>>
  readonly paths: Map<number, Map<number, Array<number>>>
}

export const floydWarshall = dual(
  2,
  <N, E>(graph: Graph<N, E>, edgeCost: (edgeData: E) => number): AllPairsResult => {
    const nodeIndices = Array.from(graph.nodes.keys())
    const size = nodeIndices.length
    const indexMap = new Map<number, number>()
    for (let i = 0; i < size; i++) {
      indexMap.set(nodeIndices[i], i)
    }

    const distancesMatrix = new Float64Array(size * size)
    distancesMatrix.fill(Infinity)
    const nextMatrix = new Int32Array(size * size)
    nextMatrix.fill(-1)

    for (let i = 0; i < size; i++) {
      distancesMatrix[i * size + i] = 0
    }

    for (const edge of graph.edges.values()) {
      const sourceIndex = indexMap.get(edge.source)
      const targetIndex = indexMap.get(edge.target)
      if (sourceIndex === undefined || targetIndex === undefined) {
        continue
      }
      const weight = edgeCost(edge.data)
      if (!Number.isFinite(weight)) {
        continue
      }
      const pos = sourceIndex * size + targetIndex
      if (weight < distancesMatrix[pos]) {
        distancesMatrix[pos] = weight
        nextMatrix[pos] = targetIndex
      }
    }

    for (let k = 0; k < size; k++) {
      const kOffset = k * size
      for (let i = 0; i < size; i++) {
        const iOffset = i * size
        const distanceIK = distancesMatrix[iOffset + k]
        if (distanceIK === Infinity) {
          continue
        }
        const nextIK = nextMatrix[iOffset + k]
        for (let j = 0; j < size; j++) {
          const distanceKJ = distancesMatrix[kOffset + j]
          if (distanceKJ === Infinity) {
            continue
          }
          const candidate = distanceIK + distanceKJ
          if (candidate < distancesMatrix[iOffset + j] && nextIK !== -1) {
            distancesMatrix[iOffset + j] = candidate
            nextMatrix[iOffset + j] = nextIK
          }
        }
      }
    }

    for (let i = 0; i < size; i++) {
      if (distancesMatrix[i * size + i] < 0) {
        throw new Error("Negative cycle detected")
      }
    }

    const distances = new Map<number, Map<number, number>>()
    const paths = new Map<number, Map<number, Array<number>>>()

    for (let i = 0; i < size; i++) {
      const sourceId = nodeIndices[i]
      const rowDist = new Map<number, number>()
      const rowPaths = new Map<number, Array<number>>()
      for (let j = 0; j < size; j++) {
        const targetId = nodeIndices[j]
        const dist = distancesMatrix[i * size + j]
        rowDist.set(targetId, dist)
        if (dist !== Infinity) {
          const path = [sourceId]
          let current = i
          while (current !== j) {
            const next = nextMatrix[current * size + j]
            if (next === -1) {
              break
            }
            path.push(nodeIndices[next])
            current = next
          }
          rowPaths.set(targetId, path)
        }
      }
      distances.set(sourceId, rowDist)
      paths.set(sourceId, rowPaths)
    }

    return { distances, paths }
  },
)
"#;

const EFFECT_GRAPH_IMMUTABLE_TREE_FIX: &str = r#"
declare function dual<F>(arity: number, body: F): F

export interface Graph<N, E> {
  readonly nodes: Map<number, N>
  readonly edges: Map<number, { readonly source: number; readonly target: number; readonly data: E }>
}

interface PathWitness {
  readonly target: number
  readonly left?: PathWitness
  readonly right?: PathWitness
}

export interface AllPairsResult {
  readonly distances: Map<number, Map<number, number>>
  readonly paths: Map<number, Map<number, Array<number>>>
}

export const floydWarshall = dual(
  2,
  <N, E>(graph: Graph<N, E>, edgeCost: (edgeData: E) => number): AllPairsResult => {
    const nodeIndices = Array.from(graph.nodes.keys())
    const size = nodeIndices.length
    const indexMap = new Map<number, number>()
    for (let i = 0; i < size; i++) {
      indexMap.set(nodeIndices[i], i)
    }

    const distancesMatrix = new Float64Array(size * size)
    distancesMatrix.fill(Infinity)
    const witnesses: Array<PathWitness | undefined> = new Array(size * size)

    for (let i = 0; i < size; i++) {
      distancesMatrix[i * size + i] = 0
    }

    for (const edge of graph.edges.values()) {
      const sourceIndex = indexMap.get(edge.source)
      const targetIndex = indexMap.get(edge.target)
      if (sourceIndex === undefined || targetIndex === undefined) {
        continue
      }
      const weight = edgeCost(edge.data)
      if (!Number.isFinite(weight)) {
        continue
      }
      const pos = sourceIndex * size + targetIndex
      if (weight < distancesMatrix[pos]) {
        distancesMatrix[pos] = weight
        witnesses[pos] = { target: targetIndex }
      }
    }

    for (let k = 0; k < size; k++) {
      const kOffset = k * size
      for (let i = 0; i < size; i++) {
        const iOffset = i * size
        const distanceIK = distancesMatrix[iOffset + k]
        if (distanceIK === Infinity) {
          continue
        }
        const left = witnesses[iOffset + k]
        for (let j = 0; j < size; j++) {
          const distanceKJ = distancesMatrix[kOffset + j]
          if (distanceKJ === Infinity) {
            continue
          }
          const candidate = distanceIK + distanceKJ
          if (candidate < distancesMatrix[iOffset + j]) {
            distancesMatrix[iOffset + j] = candidate
            const right = witnesses[kOffset + j]
            witnesses[iOffset + j] =
              left === undefined ? right : right === undefined ? left : { target: j, left, right }
          }
        }
      }
    }

    for (let i = 0; i < size; i++) {
      if (distancesMatrix[i * size + i] < 0) {
        throw new Error("Negative cycle detected")
      }
    }

    const distances = new Map<number, Map<number, number>>()
    const paths = new Map<number, Map<number, Array<number>>>()
    const positions = new Int32Array(size).fill(-1)

    for (let i = 0; i < size; i++) {
      const sourceId = nodeIndices[i]
      const rowDist = new Map<number, number>()
      const rowPaths = new Map<number, Array<number>>()
      for (let j = 0; j < size; j++) {
        const targetId = nodeIndices[j]
        const dist = distancesMatrix[i * size + j]
        rowDist.set(targetId, dist)
        if (dist !== Infinity) {
          const path = [sourceId]
          if (i !== j) {
            positions.fill(-1)
            positions[i] = 0
            const stack: Array<PathWitness> = [witnesses[i * size + j]!]
            while (stack.length > 0) {
              const witness = stack.pop()!
              const position = positions[witness.target]
              if (position !== -1) {
                while (path.length > position + 1) {
                  positions[path.pop()!] = -1
                }
                continue
              }
              if (witness.left !== undefined && witness.right !== undefined) {
                stack.push(witness.right, witness.left)
              } else {
                positions[witness.target] = path.length
                path.push(nodeIndices[witness.target])
              }
            }
          }
          rowPaths.set(targetId, path)
        }
      }
      distances.set(sourceId, rowDist)
      paths.set(sourceId, rowPaths)
    }

    return { distances, paths }
  },
)
"#;

fn fixture_dir(path: &str, src: &str) -> TempDir {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{ "name": "graph-fixture", "private": true }"#);
    write(td.path(), path, src);
    td
}

#[test]
fn effect_parent_reproduces_45_of_1105_cycles_and_emits_default_cli_finding() {
    let td = fixture_dir("src/Graph.ts", EFFECT_GRAPH_PARENT);
    let study = run_proof_study(td.path(), "cyclic-next-hop", None);
    let cases = study["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1, "study: {study}");

    let case = &cases[0];
    assert_eq!(case["status"].as_str(), Some("witness"));
    let inter = &case["interactive"];
    assert_eq!(inter["total_graphs"].as_u64(), Some(1_105));
    assert_eq!(inter["failing_graphs"].as_u64(), Some(45));
    assert_eq!(inter["by_edge_count"]["0"].as_u64(), Some(0));
    assert_eq!(inter["by_edge_count"]["1"].as_u64(), Some(0));
    assert_eq!(inter["by_edge_count"]["2"].as_u64(), Some(0));
    assert_eq!(inter["by_edge_count"]["3"].as_u64(), Some(45));
    assert_eq!(inter["cycle_defects"].as_u64(), Some(45));
    assert_eq!(inter["witness"]["kind"].as_str(), Some("recurrent_cycle"));
    assert_eq!(inter["witness"]["edges"].as_str(), Some("0->1: 0.1, 1->0: -0.1, 0->2: 0.01"));
    assert_eq!(inter["witness"]["cycle_text"].as_str(), Some("0 -> 1 -> 0"));

    assert_default_cli_proof_rule_roundtrip(td.path(), "cyclic-next-hop-reconstruction", None);
}

#[test]
fn immutable_tree_left_first_fix_and_commuted_control_score_zero() {
    let td_fix = fixture_dir("src/Graph.ts", EFFECT_GRAPH_IMMUTABLE_TREE_FIX);
    let study = run_proof_study(td_fix.path(), "cyclic-next-hop", None);
    let cases = study["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1, "study: {study}");
    assert_eq!(cases[0]["status"].as_str(), Some("exhaustive_within_scope"));
    assert_eq!(cases[0]["interactive"]["total_graphs"].as_u64(), Some(1_105));
    assert_eq!(cases[0]["interactive"]["failing_graphs"].as_u64(), Some(0));

    let (_exit, findings) = default_cli_proof_findings(td_fix.path(), "cyclic-next-hop-reconstruction", None);
    assert!(findings.is_empty(), "fixed tree traversal must emit 0 findings: {findings:?}");

    // Commuted operand order (`distanceKJ + distanceIK`) on the fix also scores 0/1,105.
    let commuted_fix =
        EFFECT_GRAPH_IMMUTABLE_TREE_FIX.replace("const candidate = distanceIK + distanceKJ", "const candidate = distanceKJ + distanceIK");
    let td_comm = fixture_dir("src/Graph.ts", &commuted_fix);
    let comm_study = run_proof_study(td_comm.path(), "cyclic-next-hop", None);
    let comm_cases = comm_study["cases"].as_array().expect("cases array");
    assert_eq!(comm_cases.len(), 1);
    assert_eq!(comm_cases[0]["status"].as_str(), Some("exhaustive_within_scope"));
    assert_eq!(comm_cases[0]["interactive"]["addition_order"].as_str(), Some("dist[k][j] + dist[i][k]"));
    assert_eq!(comm_cases[0]["interactive"]["failing_graphs"].as_u64(), Some(0));

    let (_exit, comm_findings) = default_cli_proof_findings(td_comm.path(), "cyclic-next-hop-reconstruction", None);
    assert!(comm_findings.is_empty(), "commuted fix must emit 0 findings: {comm_findings:?}");

    // Commuted operand order on the parent still catches all 45/1,105 cycles.
    let commuted_parent =
        EFFECT_GRAPH_PARENT.replace("const candidate = distanceIK + distanceKJ", "const candidate = distanceKJ + distanceIK");
    let td_comm_parent = fixture_dir("src/Graph.ts", &commuted_parent);
    let comm_parent_study = run_proof_study(td_comm_parent.path(), "cyclic-next-hop", None);
    let cp_cases = comm_parent_study["cases"].as_array().expect("cases array");
    assert_eq!(cp_cases.len(), 1);
    assert_eq!(cp_cases[0]["status"].as_str(), Some("witness"));
    assert_eq!(cp_cases[0]["interactive"]["failing_graphs"].as_u64(), Some(45));
}

#[test]
fn reversed_stack_push_mutation_breaks_768_graphs_with_disconnected_edge() {
    for (label, mutated) in [
        (
            "single-call-reversed",
            EFFECT_GRAPH_IMMUTABLE_TREE_FIX.replace("stack.push(witness.right, witness.left)", "stack.push(witness.left, witness.right)"),
        ),
        (
            "two-call-reversed",
            EFFECT_GRAPH_IMMUTABLE_TREE_FIX
                .replace("stack.push(witness.right, witness.left)", "stack.push(witness.left)\n                stack.push(witness.right)"),
        ),
    ] {
        let td = fixture_dir("src/Graph.ts", &mutated);
        let study = run_proof_study(td.path(), "cyclic-next-hop", None);
        let cases = study["cases"].as_array().expect("cases array");
        assert_eq!(cases.len(), 1, "{label}: {study}");

        let case = &cases[0];
        assert_eq!(case["status"].as_str(), Some("witness"), "{label}");
        let inter = &case["interactive"];
        assert_eq!(inter["total_graphs"].as_u64(), Some(1_105), "{label}");
        assert_eq!(inter["failing_graphs"].as_u64(), Some(768), "{label}");
        assert_eq!(inter["by_edge_count"]["0"].as_u64(), Some(0), "{label}");
        assert_eq!(inter["by_edge_count"]["1"].as_u64(), Some(0), "{label}");
        assert_eq!(inter["by_edge_count"]["2"].as_u64(), Some(384), "{label}");
        assert_eq!(inter["by_edge_count"]["3"].as_u64(), Some(384), "{label}");
        assert_eq!(inter["disconnected_defects"].as_u64(), Some(723), "{label}");
        assert_eq!(inter["truncated_defects"].as_u64(), Some(45), "{label}");
        assert_eq!(inter["witness"]["kind"].as_str(), Some("disconnected_edge"), "{label}");
        assert_eq!(inter["witness"]["source"].as_u64(), Some(1), "{label}");
        assert_eq!(inter["witness"]["target"].as_u64(), Some(2), "{label}");
        assert_eq!(inter["witness"]["edge_from"].as_u64(), Some(0), "{label}");
        assert_eq!(inter["witness"]["edge_to"].as_u64(), Some(2), "{label}");

        let (_exit, findings) = default_cli_proof_findings(td.path(), "cyclic-next-hop-reconstruction", None);
        assert_eq!(findings.len(), 1, "{label}: expected 1 finding, got {findings:?}");
    }
}

#[test]
fn diff_contrast_shows_45_to_0_reduction() {
    let td = repo(&[("package.json", r#"{ "name": "graph-diff", "private": true }"#), ("src/Graph.ts", EFFECT_GRAPH_PARENT)]);
    write(td.path(), "src/Graph.ts", EFFECT_GRAPH_IMMUTABLE_TREE_FIX);
    commit(td.path(), "fix: immutable path-witness tree reconstruction");

    let study = run_proof_study(td.path(), "cyclic-next-hop", Some("main..HEAD"));
    let cases = study["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1);
    assert_eq!(cases[0]["status"].as_str(), Some("exhaustive_within_scope"));
    let diff = &cases[0]["interactive"]["diff"];
    assert_eq!(diff["base_failing_graphs"].as_u64(), Some(45));
    assert_eq!(diff["head_failing_graphs"].as_u64(), Some(0));
    assert_eq!(diff["delta"].as_i64(), Some(-45));

    let (_exit, findings) = default_cli_proof_findings(td.path(), "cyclic-next-hop-reconstruction", Some("main..HEAD"));
    assert!(findings.is_empty(), "fixed head should emit 0 findings: {findings:?}");
}

#[test]
fn renamed_files_and_identifiers_preserve_exact_counts() {
    let renamed_parent = EFFECT_GRAPH_PARENT
        .replace("floydWarshall", "computeAllPairs")
        .replace("distancesMatrix", "costBuf")
        .replace("nextMatrix", "hopTable")
        .replace("distanceIK", "legA")
        .replace("distanceKJ", "legB")
        .replace("nextIK", "firstStep")
        .replace("candidate", "proposed")
        .replace("kOffset", "pivotStride")
        .replace("iOffset", "rowStride")
        .replace("current", "cursor")
        .replace("next", "advance");

    let td_p = fixture_dir("src/routing/apsp_matrix.ts", &renamed_parent);
    let study_p = run_proof_study(td_p.path(), "cyclic-next-hop", None);
    let cases_p = study_p["cases"].as_array().expect("cases");
    assert_eq!(cases_p.len(), 1);
    assert_eq!(cases_p[0]["status"].as_str(), Some("witness"));
    assert_eq!(cases_p[0]["interactive"]["failing_graphs"].as_u64(), Some(45));
    assert_eq!(cases_p[0]["interactive"]["witness"]["cycle_text"].as_str(), Some("0 -> 1 -> 0"));

    // Rename EVERY identifier AND object property (`target`/`left`/`right`) on the reversed mutation too!
    let renamed_reversed = EFFECT_GRAPH_IMMUTABLE_TREE_FIX
        .replace("floydWarshall", "solveRoutes")
        .replace("distancesMatrix", "costGrid")
        .replace("witnesses", "walkTree")
        .replace("witness", "nodeItem")
        .replace("stack", "agenda")
        .replace("positions", "seenAt")
        .replace("position", "prevSlot")
        .replace("target", "endpoint")
        .replace("left", "prefixBranch")
        .replace("right", "suffixBranch")
        .replace("agenda.push(nodeItem.suffixBranch, nodeItem.prefixBranch)", "agenda.push(nodeItem.prefixBranch, nodeItem.suffixBranch)");

    let td_r = fixture_dir("src/routing/tree_routes.ts", &renamed_reversed);
    let study_r = run_proof_study(td_r.path(), "cyclic-next-hop", None);
    let cases_r = study_r["cases"].as_array().expect("cases");
    assert_eq!(cases_r.len(), 1, "study: {study_r}");
    assert_eq!(cases_r[0]["status"].as_str(), Some("witness"));
    assert_eq!(cases_r[0]["interactive"]["failing_graphs"].as_u64(), Some(768));
}

#[test]
fn bounded_and_visited_guarded_next_hop_loops_emit_zero_findings() {
    let visited_guarded = EFFECT_GRAPH_PARENT.replace(
        "let current = i\n          while (current !== j) {\n            const next = nextMatrix[current * size + j]\n            if (next === -1) {\n              break\n            }\n            path.push(nodeIndices[next])\n            current = next\n          }",
        "const visited = new Set<number>([i])\n          let current = i\n          while (current !== j) {\n            const next = nextMatrix[current * size + j]\n            if (next === -1 || visited.has(next)) {\n              break\n            }\n            visited.add(next)\n            path.push(nodeIndices[next])\n            current = next\n          }",
    );

    let hop_bounded = EFFECT_GRAPH_PARENT.replace(
        "let current = i\n          while (current !== j) {\n            const next = nextMatrix[current * size + j]\n            if (next === -1) {\n              break\n            }\n            path.push(nodeIndices[next])\n            current = next\n          }",
        "let current = i\n          let steps = 0\n          while (current !== j && steps < size) {\n            const next = nextMatrix[current * size + j]\n            if (next === -1) {\n              break\n            }\n            path.push(nodeIndices[next])\n            current = next\n            steps++\n          }",
    );

    for (name, src) in [("visited-guarded", visited_guarded), ("hop-bounded", hop_bounded)] {
        let td = fixture_dir(&format!("src/{name}.ts"), &src);
        let study = run_proof_study(td.path(), "cyclic-next-hop", None);
        let cases = study["cases"].as_array().expect("cases");
        assert_eq!(cases.len(), 1, "{name}: {study}");
        assert_eq!(cases[0]["status"].as_str(), Some("unknown"), "{name}: {cases:?}");

        let (_exit, findings) = default_cli_proof_findings(td.path(), "cyclic-next-hop-reconstruction", None);
        assert!(findings.is_empty(), "{name}: expected 0 findings, got {findings:?}");
    }
}

#[test]
fn nested_2d_floyd_warshall_stateless_vs_visited() {
    let nested_stateless = r#"
export function allPairs2D(n: number, edges: Array<[number, number, number]>) {
  const dist = Array.from({ length: n }, () => new Float64Array(n).fill(Infinity))
  const next = Array.from({ length: n }, () => new Int32Array(n).fill(-1))
  for (let i = 0; i < n; i++) {
    dist[i][i] = 0
  }
  for (const [u, v, w] of edges) {
    if (w < dist[u][v]) {
      dist[u][v] = w
      next[u][v] = v
    }
  }
  for (let k = 0; k < n; k++) {
    for (let i = 0; i < n; i++) {
      if (dist[i][k] === Infinity) continue
      for (let j = 0; j < n; j++) {
        if (dist[k][j] === Infinity) continue
        const cand = dist[i][k] + dist[k][j]
        if (cand < dist[i][j]) {
          dist[i][j] = cand
          next[i][j] = next[i][k]
        }
      }
    }
  }
  for (let i = 0; i < n; i++) {
    if (dist[i][i] < 0) {
      throw new Error("negative cycle")
    }
  }
  return {
    dist,
    reconstruct(src: number, dst: number): Array<number> | null {
      if (next[src][dst] === -1) return null
      const route = [src]
      let curr = src
      while (curr !== dst) {
        curr = next[curr][dst]
        if (curr === -1) return null
        route.push(curr)
      }
      return route
    },
  }
}
"#;
    let td = fixture_dir("src/apsp2d.ts", nested_stateless);
    let study = run_proof_study(td.path(), "cyclic-next-hop", None);
    let cases = study["cases"].as_array().expect("cases");
    assert_eq!(cases.len(), 1, "study: {study}");
    assert_eq!(cases[0]["status"].as_str(), Some("witness"), "case: {}", cases[0]);
    assert_eq!(cases[0]["interactive"]["failing_graphs"].as_u64(), Some(45));
    assert_eq!(cases[0]["interactive"]["layout"].as_str(), Some("nested 2D (mat[i][j])"));

    let (_exit, findings) = default_cli_proof_findings(td.path(), "cyclic-next-hop-reconstruction", None);
    assert_eq!(findings.len(), 1);

    let nested_visited = nested_stateless.replace(
        "const route = [src]\n      let curr = src\n      while (curr !== dst) {\n        curr = next[curr][dst]\n        if (curr === -1) return null\n        route.push(curr)\n      }",
        "const route = [src]\n      let curr = src\n      while (curr !== dst) {\n        curr = next[curr][dst]\n        if (curr === -1 || route.includes(curr)) return null\n        route.push(curr)\n      }",
    );
    let td_vis = fixture_dir("src/apsp2d_visited.ts", &nested_visited);
    let (_exit_v, findings_v) = default_cli_proof_findings(td_vis.path(), "cyclic-next-hop-reconstruction", None);
    assert!(findings_v.is_empty(), "visited-guarded 2D walker must emit 0 findings: {findings_v:?}");
}

#[test]
fn unknown_blockers_emit_zero_cli_findings() {
    let integer_domain = EFFECT_GRAPH_PARENT.replace("new Float64Array(size * size)", "new Int32Array(size * size)");
    let bigint_domain = r#"
export function bigintApsp(n: number, edges: Array<[number, number, bigint]>) {
  const INF = 1_000_000_000_000n
  const dist = new BigInt64Array(n * n).fill(INF)
  const next = new Int32Array(n * n).fill(-1)
  for (let i = 0; i < n; i++) {
    dist[i * n + i] = 0n
  }
  for (const [u, v, w] of edges) {
    dist[u * n + v] = w
    next[u * n + v] = v
  }
  for (let k = 0; k < n; k++) {
    const kOff = k * n
    for (let i = 0; i < n; i++) {
      const iOff = i * n
      const dIK = dist[iOff + k]
      const nIK = next[iOff + k]
      for (let j = 0; j < n; j++) {
        const dKJ = dist[kOff + j]
        const cand = dIK + dKJ
        if (cand < dist[iOff + j] && nIK !== -1) {
          dist[iOff + j] = cand
          next[iOff + j] = nIK
        }
      }
    }
  }
  for (let i = 0; i < n; i++) {
    if (dist[i * n + i] < 0n) throw new Error("neg")
  }
  return (src: number, dst: number) => {
    const out = [src]
    let curr = src
    while (curr !== dst) {
      const nxt = next[curr * n + dst]
      if (nxt === -1) break
      out.push(nxt)
      curr = nxt
    }
    return out
  }
}
"#;
    let mutable_callback = EFFECT_GRAPH_PARENT
        .replace(
            "<N, E>(graph: Graph<N, E>, edgeCost: (edgeData: E) => number): AllPairsResult => {",
            "<N, E>(graph: Graph<N, E>, edgeCost: (edgeData: E) => number, onStep: (node: number) => void): AllPairsResult => {",
        )
        .replace("path.push(nodeIndices[next])", "onStep(next)\n            path.push(nodeIndices[next])");

    let non_negative_guard =
        EFFECT_GRAPH_PARENT.replace("if (!Number.isFinite(weight)) {", "if (!Number.isFinite(weight) || weight < 0) {");

    let non_all_pairs_dijkstra = r#"
export function singleSourcePath(n: number, edges: Array<[number, number, number]>, start: number, goal: number) {
  const dist = new Float64Array(n).fill(Infinity)
  const prev = new Int32Array(n).fill(-1)
  dist[start] = 0
  for (let iter = 0; iter < n - 1; iter++) {
    for (const [u, v, w] of edges) {
      if (dist[u] + w < dist[v]) {
        dist[v] = dist[u] + w
        prev[v] = u
      }
    }
  }
  const path = [goal]
  let curr = goal
  while (curr !== start) {
    const p = prev[curr]
    if (p === -1) break
    path.push(p)
    curr = p
  }
  return path
}
"#;

    let cases_src: &[(&str, &str)] = &[
        ("integer_domain", &integer_domain),
        ("bigint_domain", bigint_domain),
        ("mutable_callback", &mutable_callback),
        ("non_negative_guard", &non_negative_guard),
        ("non_all_pairs_dijkstra", non_all_pairs_dijkstra),
    ];

    for &(name, src) in cases_src {
        let td = fixture_dir(&format!("src/{name}.ts"), src);
        let study = run_proof_study(td.path(), "cyclic-next-hop", None);
        let cases = study["cases"].as_array().expect("cases array");
        assert_eq!(cases.len(), 1, "{name}: expected 1 Unknown case, got {study}");
        assert_eq!(cases[0]["status"].as_str(), Some("unknown"), "{name}: {cases:?}");
        assert!(cases[0]["unknown_reason"].as_str().is_some_and(|r| !r.is_empty()), "{name}");

        let (_exit, findings) = default_cli_proof_findings(td.path(), "cyclic-next-hop-reconstruction", None);
        assert!(findings.is_empty(), "{name}: Unknown must emit 0 CLI findings, got {findings:?}");
    }
}
