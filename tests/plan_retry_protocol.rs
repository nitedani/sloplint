mod support;

use serde_json::Value;
use std::process::Command;
use support::{json, write};
use tempfile::tempdir;

const APP_PKG: (&str, &str) = ("package.json", r#"{ "name": "agent-data", "private": true, "type": "module", "main": "src/index.ts" }"#);

const STRICT_TSCONFIG: (&str, &str) = (
    "tsconfig.json",
    r#"{
  "compilerOptions": {
    "strict": true,
    "exactOptionalPropertyTypes": true,
    "verbatimModuleSyntax": true,
    "module": "esnext",
    "moduleResolution": "bundler",
    "target": "es2022"
  }
}"#,
);

const GIT_TS: &str = r#"export type GitRunner = (args: readonly string[], cwd: string) => Promise<string>;

export function errorMessage(err: unknown): string {
  return err instanceof Error ? err.message : String(err);
}

export function plainReason(err: unknown): string {
  return errorMessage(err).replace(/^(fatal|error): /, '');
}

export function isGitLocked(err: unknown): boolean {
  return /\.lock['"]?: File exists/.test(errorMessage(err));
}

export class NoRemoteAccountError extends Error {
  constructor() {
    super('no remote account configured');
    this.name = 'NoRemoteAccountError';
  }
}

export async function withLock<T>(_key: string, task: () => Promise<T>): Promise<T> {
  return task();
}
"#;

const FILE_BRANCH_TS: &str = r#"import { errorMessage, isGitLocked, withLock, type GitRunner } from './git.ts';

export type FileBranchWrite =
  | { ok: true; changed: boolean; pushed: boolean }
  | { ok: false; committed: boolean; error: string };

export type CommitMessage = string | (() => string);

export interface BranchEnv {
  git: GitRunner;
  ensure: (repo: string, branch: string) => Promise<void>;
  hasOrigin: (repo: string) => Promise<boolean>;
  sync: (repo: string, branch: string) => Promise<void>;
  refExists: (repo: string, ref: string) => Promise<boolean>;
}

const LOCK_RETRIES = 2;

export async function commitChange(
  dir: string,
  message: CommitMessage,
  op: () => Promise<void>,
  git: GitRunner,
): Promise<boolean> {
  await op();
  await git(['add', '-A'], dir);
  if (!(await git(['status', '--porcelain'], dir)).trim()) return false;
  await git(['commit', '-m', typeof message === 'function' ? message() : message], dir);
  return true;
}

export async function withFileBranch(
  repo: string,
  branch: string,
  path: string,
  message: CommitMessage,
  op: (dir: string) => Promise<void>,
  r: BranchEnv,
): Promise<FileBranchWrite> {
  return withLock(`${repo}:${branch}`, async (): Promise<FileBranchWrite> => {
    for (let locked = 0; ; locked++) {
      const outcome = await cycle(repo, branch, path, message, op, r);
      if (outcome.ok || !isGitLocked(outcome.error) || locked >= LOCK_RETRIES) return outcome;
    }
  }).catch((err: unknown) => ({ ok: false, committed: false, error: errorMessage(err) }));
}

async function cycle(
  repo: string,
  branch: string,
  path: string,
  message: CommitMessage,
  op: (dir: string) => Promise<void>,
  r: BranchEnv,
): Promise<FileBranchWrite> {
  try {
    await r.ensure(repo, branch);
    const remote = await r.hasOrigin(repo);
    for (let attempt = 0; ; attempt++) {
      await r.sync(repo, branch);
      const before = (await r.git(['rev-parse', 'HEAD'], path)).trim();
      const changed = await commitChange(path, message, () => op(path), r.git);
      if (!remote) return { ok: true, changed, pushed: false };
      const ahead = (await r.refExists(repo, `refs/remotes/origin/${branch}`))
        ? (await r.git(['rev-list', '--count', `origin/${branch}..${branch}`], repo)).trim() !== '0'
        : true;
      if (!ahead) return { ok: true, changed: false, pushed: false };
      try {
        await r.git(['push', 'origin', `${branch}:${branch}`], path);
        return { ok: true, changed, pushed: true };
      } catch (err) {
        if (attempt >= 1) return { ok: false, committed: true, error: `the ${branch} branch could not be pushed: ${errorMessage(err)}` };
        if (changed) await r.git(['reset', '--hard', before], path);
      }
    }
  } catch (err) {
    // Discard any partial write before reporting failure so later writes stay clean.
    await r.git(['reset', '--hard'], path).catch(() => {});
    // Remove untracked leftovers produced by the aborted operation.
    await r.git(['clean', '-fd'], path).catch(() => {});
    return { ok: false, committed: false, error: errorMessage(err) };
  }
}
"#;

const PERSONAL_FOLDER_TS: &str = r#"import { errorMessage, NoRemoteAccountError, plainReason, withLock, type GitRunner } from './git.ts';
import { commitChange, type CommitMessage, type FileBranchWrite } from './file-branch.ts';

const FOLDER_BRANCH = 'main';

export interface FolderEnv {
  git: GitRunner;
  ensure: (folder: string) => Promise<void>;
  originUrl: (folder: string) => Promise<string | undefined>;
  takeRemote: (folder: string) => Promise<void>;
}

export async function withPersonalFolder(
  folder: string,
  message: CommitMessage,
  op: () => Promise<void>,
  env: FolderEnv,
): Promise<FileBranchWrite> {
  const git = env.git;
  return withLock(folder, async (): Promise<FileBranchWrite> => {
    try {
      await env.ensure(folder);
      const remote = (await env.originUrl(folder)) !== undefined;
      for (let attempt = 0; ; attempt++) {
        if (remote) await env.takeRemote(folder);
        const before = (await git(['rev-parse', 'HEAD'], folder)).trim();
        const changed = await commitChange(folder, message, op, git);
        if (!remote) return { ok: true, changed, pushed: false };
        const ahead = await git(['rev-list', '--count', `refs/remotes/origin/${FOLDER_BRANCH}..HEAD`], folder).then(
          out => out.trim() !== '0',
          () => true,
        );
        if (!ahead) return { ok: true, changed: false, pushed: false };
        try {
          await git(['push', '-q', 'origin', `HEAD:refs/heads/${FOLDER_BRANCH}`], folder);
          return { ok: true, changed, pushed: true };
        } catch (err) {
          if (err instanceof NoRemoteAccountError) return { ok: true, changed, pushed: false };
          if (attempt >= 1) {
            return { ok: false, committed: true, error: `the personal folder could not be sent to its remote: ${plainReason(err)}` };
          }
          if (changed) await git(['reset', '-q', '--hard', before], folder);
        }
      }
    } catch (err) {
      // Abort any interrupted merge before resetting the working tree.
      await git(['merge', '--abort'], folder).catch(() => {});
      // Restore the last committed tree so partial edits do not leak.
      await git(['reset', '-q', '--hard'], folder).catch(() => {});
      // Remove untracked files left behind by the failed operation.
      await git(['clean', '-q', '-fd'], folder).catch(() => {});
      return { ok: false, committed: false, error: errorMessage(err) };
    }
  }).catch((err: unknown) => ({ ok: false, committed: false, error: errorMessage(err) }));
}
"#;

const BARREL_INDEX_TS: &str = r#"export { NoRemoteAccountError, type GitRunner } from './git.ts';
export { withFileBranch, type BranchEnv, type CommitMessage, type FileBranchWrite } from './file-branch.ts';
export { withPersonalFolder, type FolderEnv } from './personal-folder.ts';
"#;

fn scan(files: &[(&str, &str)], extra_args: &[&str]) -> (tempfile::TempDir, Value) {
    let dir = tempdir().unwrap();
    for (path, text) in files {
        write(dir.path(), path, text);
    }
    let mut args = vec!["--fail-on", "none"];
    args.extend_from_slice(extra_args);
    let (code, report) = json(dir.path(), &args);
    assert_eq!(code, 0, "slopzero failed: {report}");
    (dir, report)
}

fn rule_findings<'a>(report: &'a Value, rule: &str) -> Vec<&'a Value> {
    report["findings"].as_array().into_iter().flatten().filter(|f| f["rule"].as_str() == Some(rule)).collect()
}

fn verified_patch_files(report: &Value) -> Vec<(String, String)> {
    let patches = report["plan"]["patches"].as_array().cloned().unwrap_or_default();
    let mut out = Vec::new();
    for mv in report["moves"].as_array().unwrap_or(&Vec::new()) {
        let Some(pid) = mv["patchId"].as_str() else { continue };
        for patch in &patches {
            if patch["id"].as_str() == Some(pid) {
                for f in patch["files"].as_array().unwrap_or(&Vec::new()) {
                    let path = f["path"].as_str().unwrap_or_default().to_string();
                    let mut diff = String::new();
                    if let Some(h) = f["header"].as_str() {
                        diff.push_str(h);
                    }
                    for hunk in f["hunks"].as_array().unwrap_or(&Vec::new()) {
                        if let Some(u) = hunk.as_str() {
                            diff.push_str(u);
                            diff.push('\n');
                        }
                    }
                    out.push((path, diff));
                }
            }
        }
    }
    out
}

#[test]
fn openagent_shaped_two_file_storage_retry_consolidates_and_matches_node_differential_probe() {
    let files = [
        APP_PKG,
        STRICT_TSCONFIG,
        ("src/git.ts", GIT_TS),
        ("src/file-branch.ts", FILE_BRANCH_TS),
        ("src/personal-folder.ts", PERSONAL_FOLDER_TS),
        ("src/index.ts", BARREL_INDEX_TS),
    ];

    let (dir, report) = scan(&files, &[]);
    let findings = rule_findings(&report, "duplicate-retry-protocol");
    assert_eq!(findings.len(), 1, "expected 1 duplicate-retry-protocol finding: {report:#}");
    assert_eq!(findings[0]["path"].as_str(), Some("src/file-branch.ts"));

    let patched = verified_patch_files(&report);
    assert!(
        patched.iter().any(|(p, d)| p == "src/file-branch.ts" && d.contains("export async function writeCycle")),
        "expected private writeCycle in src/file-branch.ts: {patched:#?}"
    );
    assert!(
        patched.iter().any(|(p, d)| p == "src/personal-folder.ts" && d.contains("() => writeCycle(")),
        "expected direct non-async arrow returning writeCycle in src/personal-folder.ts: {patched:#?}"
    );
    assert!(
        !patched.iter().any(|(p, _)| p == "src/index.ts"),
        "writeCycle must never leak into the public package barrel src/index.ts: {patched:#?}"
    );

    // Keep an untouched `before/` copy beside the `--fix`ed `after/` tree for differential Node.js execution.
    let diff_dir = tempdir().unwrap();
    for (path, text) in &files {
        write(diff_dir.path(), &format!("before/{path}"), text);
    }

    let fix_out = Command::new(env!("CARGO_BIN_EXE_slopzero"))
        .current_dir(dir.path())
        .args(["--fix", "--only", "duplicate-retry-protocol", "--fail-on", "none"])
        .output()
        .unwrap();
    assert_eq!(fix_out.status.code(), Some(0), "{}", String::from_utf8_lossy(&fix_out.stderr));

    // Re-scan after `--fix` across ALL rules: duplicate-retry-protocol must clear with 0 regressions.
    let (post_code, post_report) = json(dir.path(), &["--fail-on", "none"]);
    assert_eq!(post_code, 0, "{post_report:#}");
    assert_eq!(
        rule_findings(&post_report, "duplicate-retry-protocol").len(),
        0,
        "duplicate-retry-protocol must clear after --fix: {post_report:#}"
    );
    let post_index = std::fs::read_to_string(dir.path().join("src/index.ts")).unwrap();
    assert_eq!(post_index, BARREL_INDEX_TS, "public barrel src/index.ts must stay byte-identical");
    let post_personal = std::fs::read_to_string(dir.path().join("src/personal-folder.ts")).unwrap();
    assert!(
        !post_personal.contains("async () => await writeCycle"),
        "must not emit extra async wrapper around writeCycle:\n{post_personal}"
    );
    let post_branch = std::fs::read_to_string(dir.path().join("src/file-branch.ts")).unwrap();
    assert!(
        post_branch.contains("() => r.git(['rev-parse', 'HEAD'], path)"),
        "must preserve `r.git` receiver binding at branch method sites:\n{post_branch}"
    );

    // Copy fixed files to `after/` and run Node.js differential probe across full behavioral matrix.
    for (path, _) in &files {
        let fixed_text = std::fs::read_to_string(dir.path().join(path)).unwrap();
        write(diff_dir.path(), &format!("after/{path}"), &fixed_text);
    }
    write(diff_dir.path(), "package.json", r#"{ "type": "module" }"#);

    let probe = r#"
import assert from 'node:assert/strict';
import * as beforePkg from './before/src/index.ts';
import * as afterPkg from './after/src/index.ts';

async function measureWithMicrotasks(fn) {
  let turns = 0;
  let done = false;
  const ticker = (async () => {
    while (!done && turns < 120) {
      turns++;
      await Promise.resolve();
    }
  })();
  const result = await fn();
  done = true;
  await ticker;
  return { result, turns };
}

function makeHarness(pkg, cfg) {
  const trace = [];
  let opCalls = 0;
  let msgCalls = 0;
  let pushAttempt = 0;
  let headSeq = 0;
  let resetCount = 0;

  const gitImpl = async function (args, cwd) {
    const cmd = args.join(' ');
    const recvTag = this === branchEnv ? 'r' : this === undefined ? 'bare' : 'other';
    trace.push({ recv: recvTag, cmd, cwd });

    if (args[0] === 'rev-parse') {
      if (cfg.fault === 'before') throw new Error('rev-parse boom');
      headSeq++;
      return `tip-${headSeq}\n`;
    }
    if (args[0] === 'add') return '';
    if (args[0] === 'status') {
      const changedNow = cfg.changeMask[opCalls - 1] ?? false;
      return changedNow ? ' M data.json\n' : '';
    }
    if (args[0] === 'commit') {
      if (cfg.fault === 'commit') throw new Error('commit boom');
      return '';
    }
    if (args[0] === 'rev-list') {
      if (cfg.aheadState === 'refused') throw new Error('unknown revision');
      return cfg.aheadState === 'ahead' ? '2\n' : '0\n';
    }
    if (args[0] === 'push') {
      const mode = cfg.pushScript[pushAttempt++] ?? 'ok';
      if (mode === 'ok') return '';
      if (mode === 'no-account') throw new pkg.NoRemoteAccountError();
      if (mode === 'refuse') throw new Error('fatal: non-fast-forward');
      throw new Error('push unknown');
    }
    if (args[0] === 'reset') {
      if (args.includes('--hard') && args.length >= 3 && !args[args.length - 1].startsWith('-')) {
        resetCount++;
        if (cfg.fault === 'rollback') throw new Error('rollback boom');
      }
      return '';
    }
    if (args[0] === 'clean' || args[0] === 'merge') return '';
    throw new Error(`unexpected git: ${cmd}`);
  };

  const branchEnv = {
    git: gitImpl,
    async ensure(repo, branch) {
      trace.push({ recv: 'env', cmd: `ensure:${repo}:${branch}`, cwd: repo });
      if (cfg.fault === 'ensure') throw new Error('ensure boom');
    },
    async hasOrigin(repo) {
      trace.push({ recv: 'env', cmd: `hasOrigin:${repo}`, cwd: repo });
      return cfg.hasRemote;
    },
    async sync(repo, branch) {
      trace.push({ recv: 'env', cmd: `sync:${repo}:${branch}`, cwd: repo });
      if (cfg.fault === 'sync') throw new Error('sync boom');
    },
    async refExists(repo, ref) {
      trace.push({ recv: 'env', cmd: `refExists:${ref}`, cwd: repo });
      return cfg.aheadState !== 'missing-ref';
    },
  };

  const folderEnv = {
    git: gitImpl,
    async ensure(folder) {
      trace.push({ recv: 'env', cmd: `ensure:${folder}`, cwd: folder });
      if (cfg.fault === 'ensure') throw new Error('ensure boom');
    },
    async originUrl(folder) {
      trace.push({ recv: 'env', cmd: `originUrl:${folder}`, cwd: folder });
      return cfg.hasRemote ? 'https://example.invalid/personal.git' : undefined;
    },
    async takeRemote(folder) {
      trace.push({ recv: 'env', cmd: `takeRemote:${folder}`, cwd: folder });
      if (cfg.fault === 'sync') throw new Error('sync boom');
    },
  };

  const op = async (dir) => {
    opCalls++;
    trace.push({ recv: 'op', cmd: `op:${opCalls}`, cwd: dir ?? '/folder' });
    if (cfg.fault === 'op') throw new Error('op boom');
  };

  const message = () => {
    msgCalls++;
    return `msg-${msgCalls}`;
  };

  return {
    run: () =>
      cfg.backend === 'branch'
        ? pkg.withFileBranch('/repo', 'data', '/repo/work', message, op, branchEnv)
        : pkg.withPersonalFolder('/folder', message, op, folderEnv),
    snapshot: () => ({ trace, opCalls, msgCalls, resetCount }),
  };
}

const scenarios = [
  // Owed push with 0 new files (changed: false, ahead: true):
  { backend: 'branch', hasRemote: true, aheadState: 'ahead', changeMask: [false, false], pushScript: ['ok'], fault: 'none' },
  { backend: 'branch', hasRemote: true, aheadState: 'ahead', changeMask: [false, false], pushScript: ['refuse', 'ok'], fault: 'none' },
  { backend: 'branch', hasRemote: true, aheadState: 'ahead', changeMask: [false, false], pushScript: ['refuse', 'refuse'], fault: 'none' },
  { backend: 'folder', hasRemote: true, aheadState: 'ahead', changeMask: [false, false], pushScript: ['refuse', 'refuse'], fault: 'none' },
  // Changed files with retry + rollback vs final refusal:
  { backend: 'branch', hasRemote: true, aheadState: 'ahead', changeMask: [true, true], pushScript: ['refuse', 'ok'], fault: 'none' },
  { backend: 'branch', hasRemote: true, aheadState: 'ahead', changeMask: [true, true], pushScript: ['refuse', 'refuse'], fault: 'none' },
  { backend: 'folder', hasRemote: true, aheadState: 'ahead', changeMask: [true, true], pushScript: ['refuse', 'ok'], fault: 'none' },
  { backend: 'folder', hasRemote: true, aheadState: 'ahead', changeMask: [true, true], pushScript: ['refuse', 'refuse'], fault: 'none' },
  // Missing account: folder stops immediately on attempt 0; branch retries!
  { backend: 'folder', hasRemote: true, aheadState: 'ahead', changeMask: [true, true], pushScript: ['no-account', 'ok'], fault: 'none' },
  { backend: 'folder', hasRemote: true, aheadState: 'ahead', changeMask: [false, false], pushScript: ['no-account', 'ok'], fault: 'none' },
  { backend: 'branch', hasRemote: true, aheadState: 'ahead', changeMask: [true, true], pushScript: ['no-account', 'ok'], fault: 'none' },
  // No remote (branch still syncs, folder skips sync):
  { backend: 'branch', hasRemote: false, aheadState: 'ahead', changeMask: [true], pushScript: ['ok'], fault: 'none' },
  { backend: 'folder', hasRemote: false, aheadState: 'ahead', changeMask: [true], pushScript: ['ok'], fault: 'none' },
  // Not ahead (clean no-op without push):
  { backend: 'branch', hasRemote: true, aheadState: 'zero', changeMask: [false], pushScript: ['ok'], fault: 'none' },
  { backend: 'folder', hasRemote: true, aheadState: 'zero', changeMask: [false], pushScript: ['ok'], fault: 'none' },
  // Missing remote ref / refused rev-list -> treated as ahead:
  { backend: 'branch', hasRemote: true, aheadState: 'missing-ref', changeMask: [false], pushScript: ['ok'], fault: 'none' },
  { backend: 'folder', hasRemote: true, aheadState: 'refused', changeMask: [false], pushScript: ['ok'], fault: 'none' },
  // Non-push failure cleanup (committed: false):
  { backend: 'branch', hasRemote: true, aheadState: 'ahead', changeMask: [true], pushScript: ['ok'], fault: 'ensure' },
  { backend: 'branch', hasRemote: true, aheadState: 'ahead', changeMask: [true], pushScript: ['ok'], fault: 'sync' },
  { backend: 'branch', hasRemote: true, aheadState: 'ahead', changeMask: [true], pushScript: ['ok'], fault: 'op' },
  { backend: 'branch', hasRemote: true, aheadState: 'ahead', changeMask: [true], pushScript: ['ok'], fault: 'commit' },
  { backend: 'branch', hasRemote: true, aheadState: 'ahead', changeMask: [true], pushScript: ['refuse', 'ok'], fault: 'rollback' },
  { backend: 'folder', hasRemote: true, aheadState: 'ahead', changeMask: [true], pushScript: ['ok'], fault: 'op' },
  { backend: 'folder', hasRemote: true, aheadState: 'ahead', changeMask: [true], pushScript: ['refuse', 'ok'], fault: 'rollback' },
];

for (const cfg of scenarios) {
  const b = makeHarness(beforePkg, cfg);
  const a = makeHarness(afterPkg, cfg);
  const bRun = await measureWithMicrotasks(b.run);
  const aRun = await measureWithMicrotasks(a.run);
  const bSnap = b.snapshot();
  const aSnap = a.snapshot();

  assert.deepEqual(aRun.result, bRun.result, `result mismatch for ${JSON.stringify(cfg)}`);
  assert.deepEqual(aSnap, bSnap, `trace/receiver/reset mismatch for ${JSON.stringify(cfg)}`);
  assert.equal(aRun.turns, bRun.turns, `microtask turn mismatch for ${JSON.stringify(cfg)}: before=${bRun.turns} after=${aRun.turns}`);
}

// Explicit semantic assertions on critical invariants:
const owedNoChange = makeHarness(afterPkg, {
  backend: 'branch',
  hasRemote: true,
  aheadState: 'ahead',
  changeMask: [false, false],
  pushScript: ['refuse', 'refuse'],
  fault: 'none',
});
const owedRes = await owedNoChange.run();
assert.deepEqual(owedRes, { ok: false, committed: true, error: 'the data branch could not be pushed: fatal: non-fast-forward' });
assert.equal(owedNoChange.snapshot().opCalls, 2);
assert.equal(owedNoChange.snapshot().resetCount, 0);

const folderNoAcct = makeHarness(afterPkg, {
  backend: 'folder',
  hasRemote: true,
  aheadState: 'ahead',
  changeMask: [true, true],
  pushScript: ['no-account', 'ok'],
  fault: 'none',
});
const acctRes = await folderNoAcct.run();
assert.deepEqual(acctRes, { ok: true, changed: true, pushed: false });
assert.equal(folderNoAcct.snapshot().opCalls, 1);
assert.equal(folderNoAcct.snapshot().resetCount, 0);

console.log(`DIFF-PROBE-OK:${scenarios.length}`);
"#;

    write(diff_dir.path(), "probe.mjs", probe);
    let node_out = Command::new("node").current_dir(diff_dir.path()).arg("probe.mjs").output().unwrap();
    assert_eq!(
        node_out.status.code(),
        Some(0),
        "Node differential probe failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&node_out.stdout),
        String::from_utf8_lossy(&node_out.stderr)
    );
    assert!(
        String::from_utf8_lossy(&node_out.stdout).contains("DIFF-PROBE-OK:24"),
        "unexpected probe stdout: {}",
        String::from_utf8_lossy(&node_out.stdout)
    );
}

#[test]
fn generic_non_git_storage_backends_consolidate_with_three_attempts_and_reason_field() {
    let common_ts = r#"export type StoreOutcome =
  | { ok: true; changed: boolean; pushed: boolean }
  | { ok: false; committed: boolean; reason: string };

export class AuthDeniedError extends Error {
  constructor(msg: string) {
    super(msg);
  }
}

export function fmtErr(err: unknown): string {
  return err instanceof Error ? err.message : String(err);
}
"#;

    let blob_store_ts = r#"import { fmtErr, type StoreOutcome } from './common.ts';

export interface BlobClient {
  prepare: () => Promise<void>;
  hasRemote: () => Promise<boolean>;
  pull: () => Promise<void>;
  headToken: () => Promise<string>;
  stageAndSave: (op: () => Promise<void>) => Promise<boolean>;
  hasPending: () => Promise<boolean>;
  publish: () => Promise<void>;
  rewind: (token: string) => Promise<void>;
  purgeTemp: () => Promise<void>;
}

export async function writeBlobStore(client: BlobClient, op: () => Promise<void>): Promise<StoreOutcome> {
  try {
    await client.prepare();
    const remote = await client.hasRemote();
    for (let attempt = 0; attempt < 3; attempt++) {
      await client.pull();
      const before = (await client.headToken()).trim();
      const changed = await client.stageAndSave(op);
      if (!remote) return { ok: true, changed, pushed: false };
      const ahead = await client.hasPending();
      if (!ahead) return { ok: true, changed: false, pushed: false };
      try {
        await client.publish();
        return { ok: true, changed, pushed: true };
      } catch (err) {
        if (attempt >= 2) return { ok: false, committed: true, reason: `blob publish failed: ${fmtErr(err)}` };
        if (changed) await client.rewind(before);
      }
    }
  } catch (err) {
    // Clean temporary files after a non-publish failure.
    await client.purgeTemp().catch(() => {});
    return { ok: false, committed: false, reason: fmtErr(err) };
  }
  return { ok: false, committed: false, reason: 'unreachable' };
}
"#;

    let kv_store_ts = r#"import { AuthDeniedError, fmtErr, type StoreOutcome } from './common.ts';

export interface KvClient {
  init: () => Promise<void>;
  endpoint: () => Promise<string | undefined>;
  fetchLatest: () => Promise<void>;
  snapshotId: () => Promise<string>;
  applyAndFlush: (op: () => Promise<void>) => Promise<boolean>;
  needsUpload: () => Promise<boolean>;
  upload: () => Promise<void>;
  revertTo: (id: string) => Promise<void>;
  clearStaging: () => Promise<void>;
}

export async function writeKvStore(kv: KvClient, op: () => Promise<void>): Promise<StoreOutcome> {
  try {
    await kv.init();
    const remote = (await kv.endpoint()) !== undefined;
    for (let attempt = 0; attempt < 3; attempt++) {
      if (remote) await kv.fetchLatest();
      const before = (await kv.snapshotId()).trim();
      const changed = await kv.applyAndFlush(op);
      if (!remote) return { ok: true, changed, pushed: false };
      const ahead = await kv.needsUpload();
      if (!ahead) return { ok: true, changed: false, pushed: false };
      try {
        await kv.upload();
        return { ok: true, changed, pushed: true };
      } catch (err) {
        if (err instanceof AuthDeniedError) return { ok: false, committed: true, reason: `auth denied: ${fmtErr(err)}` };
        if (attempt >= 2) return { ok: false, committed: true, reason: `kv upload failed: ${fmtErr(err)}` };
        if (changed) await kv.revertTo(before);
      }
    }
  } catch (err) {
    // Discard uncommitted KV staging data after a failure.
    await kv.clearStaging().catch(() => {});
    return { ok: false, committed: false, reason: fmtErr(err) };
  }
  return { ok: false, committed: false, reason: 'unreachable' };
}
"#;

    let index_ts = r#"export { writeBlobStore, type BlobClient } from './blob-store.ts';
export { writeKvStore, type KvClient } from './kv-store.ts';
export { AuthDeniedError, type StoreOutcome } from './common.ts';
"#;

    // Wait: both functions above have a trailing `return ...` after `try/catch`; let's keep `try/catch`
    // as the sole statement (with `for (let attempt = 0; ; attempt++)` or `for (let attempt = 0; attempt < 3; attempt++)`
    // returning inside `try`), matching TypeScript's exhaustive return flow.
    let blob_clean = blob_store_ts
        .replace("for (let attempt = 0; attempt < 3; attempt++)", "for (let attempt = 0; ; attempt++)")
        .replace("  return { ok: false, committed: false, reason: 'unreachable' };\n", "");
    let kv_clean = kv_store_ts
        .replace("for (let attempt = 0; attempt < 3; attempt++)", "for (let attempt = 0; ; attempt++)")
        .replace("  return { ok: false, committed: false, reason: 'unreachable' };\n", "");

    let (dir, report) = scan(
        &[
            APP_PKG,
            STRICT_TSCONFIG,
            ("src/common.ts", common_ts),
            ("src/blob-store.ts", &blob_clean),
            ("src/kv-store.ts", &kv_clean),
            ("src/index.ts", index_ts),
        ],
        &["--only", "duplicate-retry-protocol"],
    );
    assert_eq!(rule_findings(&report, "duplicate-retry-protocol").len(), 1, "{report:#}");
    let patched = verified_patch_files(&report);
    assert!(
        patched.iter().any(|(p, d)| p == "src/common.ts" && d.contains("export async function writeCycle")),
        "expected common internal host src/common.ts: {patched:#?}"
    );
    assert!(!patched.iter().any(|(p, _)| p == "src/index.ts"), "must not leak into public barrel");

    let fix_out = Command::new(env!("CARGO_BIN_EXE_slopzero"))
        .current_dir(dir.path())
        .args(["--fix", "--only", "duplicate-retry-protocol", "--fail-on", "none"])
        .output()
        .unwrap();
    assert_eq!(fix_out.status.code(), Some(0));

    let (post_code, post_report) = json(dir.path(), &["--only", "duplicate-retry-protocol", "--fail-on", "none"]);
    assert_eq!(post_code, 0);
    assert_eq!(rule_findings(&post_report, "duplicate-retry-protocol").len(), 0);
}

#[test]
fn negative_controls_produce_zero_findings() {
    // 1. Different retry bounds (2 attempts vs 3 attempts).
    let folder_3_attempts = PERSONAL_FOLDER_TS.replace("if (attempt >= 1)", "if (attempt >= 2)");
    let (_, report_bounds) = scan(
        &[
            APP_PKG,
            STRICT_TSCONFIG,
            ("src/git.ts", GIT_TS),
            ("src/file-branch.ts", FILE_BRANCH_TS),
            ("src/personal-folder.ts", &folder_3_attempts),
            ("src/index.ts", BARREL_INDEX_TS),
        ],
        &["--only", "duplicate-retry-protocol"],
    );
    assert_eq!(rule_findings(&report_bounds, "duplicate-retry-protocol").len(), 0, "different retry bounds must not consolidate");

    // 2. Different return contracts (`error` vs `reason`).
    let folder_diff_contract = PERSONAL_FOLDER_TS
        .replace("type FileBranchWrite", "")
        .replace(
            ": Promise<FileBranchWrite>",
            ": Promise<{ ok: true; changed: boolean; pushed: boolean } | { ok: false; committed: boolean; reason: string }>",
        )
        .replace("error: `the personal folder", "reason: `the personal folder")
        .replace("error: errorMessage(err)", "reason: errorMessage(err)");
    let (_, report_contract) = scan(
        &[
            APP_PKG,
            STRICT_TSCONFIG,
            ("src/git.ts", GIT_TS),
            ("src/file-branch.ts", FILE_BRANCH_TS),
            ("src/personal-folder.ts", &folder_diff_contract),
            ("src/index.ts", BARREL_INDEX_TS),
        ],
        &["--only", "duplicate-retry-protocol"],
    );
    assert_eq!(rule_findings(&report_contract, "duplicate-retry-protocol").len(), 0, "incompatible return contracts must not consolidate");

    // 3. Single retry loop alone in the package.
    let single_index = "export { withFileBranch, type BranchEnv, type CommitMessage, type FileBranchWrite } from './file-branch.ts';\n";
    let (_, report_single) = scan(
        &[APP_PKG, STRICT_TSCONFIG, ("src/git.ts", GIT_TS), ("src/file-branch.ts", FILE_BRANCH_TS), ("src/index.ts", single_index)],
        &["--only", "duplicate-retry-protocol"],
    );
    assert_eq!(rule_findings(&report_single, "duplicate-retry-protocol").len(), 0, "single loop must not fire");

    // 4. Star re-export barrel exposes every internal module -> no private non-barrel placement exists.
    let star_index = "export * from './git.ts';\nexport * from './file-branch.ts';\nexport * from './personal-folder.ts';\n";
    let (_, report_star) = scan(
        &[
            APP_PKG,
            STRICT_TSCONFIG,
            ("src/git.ts", GIT_TS),
            ("src/file-branch.ts", FILE_BRANCH_TS),
            ("src/personal-folder.ts", PERSONAL_FOLDER_TS),
            ("src/index.ts", star_index),
        ],
        &["--only", "duplicate-retry-protocol"],
    );
    assert_eq!(
        rule_findings(&report_star, "duplicate-retry-protocol").len(),
        0,
        "barrel star-re-exported modules must not leak writeCycle"
    );

    // 5. Different lock-reentry boundary (one acquires lock inside each retry attempt).
    let folder_inner_lock = PERSONAL_FOLDER_TS.replace(
        "if (remote) await env.takeRemote(folder);",
        "await withLock(folder, async () => { if (remote) await env.takeRemote(folder); });",
    );
    let (_, report_lock) = scan(
        &[
            APP_PKG,
            STRICT_TSCONFIG,
            ("src/git.ts", GIT_TS),
            ("src/file-branch.ts", FILE_BRANCH_TS),
            ("src/personal-folder.ts", &folder_inner_lock),
            ("src/index.ts", BARREL_INDEX_TS),
        ],
        &["--only", "duplicate-retry-protocol"],
    );
    assert_eq!(rule_findings(&report_lock, "duplicate-retry-protocol").len(), 0, "different lock-reentry boundaries must not consolidate");
}
