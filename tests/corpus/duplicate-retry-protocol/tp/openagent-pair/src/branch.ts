import { errorText, withLock, type Runner } from './runner.ts';

export type WriteResult =
  | { ok: true; changed: boolean; pushed: boolean }
  | { ok: false; committed: boolean; error: string };

export interface BranchEnv {
  run: Runner;
  ensure: () => Promise<void>;
  hasOrigin: () => Promise<boolean>;
  sync: () => Promise<void>;
  refExists: () => Promise<boolean>;
}

export async function commitChange(dir: string, message: string, op: () => Promise<void>, run: Runner): Promise<boolean> {
  await op();
  await run(['add', '-A'], dir);
  if (!(await run(['status', '--porcelain'], dir)).trim()) return false;
  await run(['commit', '-m', message], dir);
  return true;
}

export async function writeBranch(dir: string, message: string, op: () => Promise<void>, r: BranchEnv): Promise<WriteResult> {
  return withLock(dir, () => runCycle(dir, message, op, r));
}

async function runCycle(dir: string, message: string, op: () => Promise<void>, r: BranchEnv): Promise<WriteResult> {
// ^ duplicate-retry-protocol
  try {
    await r.ensure();
    const remote = await r.hasOrigin();
    for (let attempt = 0; ; attempt++) {
      await r.sync();
      const before = (await r.run(['rev-parse', 'HEAD'], dir)).trim();
      const changed = await commitChange(dir, message, op, r.run);
      if (!remote) return { ok: true, changed, pushed: false };
      const ahead = (await r.refExists())
        ? (await r.run(['rev-list', '--count', 'origin/main..main'], dir)).trim() !== '0'
        : true;
      if (!ahead) return { ok: true, changed: false, pushed: false };
      try {
        await r.run(['push', 'origin', 'main'], dir);
        return { ok: true, changed, pushed: true };
      } catch (err) {
        // Retry once after a transient push refusal; final refusal reports the error.
        if (attempt >= 1) return { ok: false, committed: true, error: `branch push failed: ${errorText(err)}` };
        if (changed) await r.run(['reset', '--hard', before], dir);
      }
    }
  } catch (err) {
    // Discard partial write before reporting a failed cycle.
    await r.run(['reset', '--hard'], dir).catch(() => {});
    return { ok: false, committed: false, error: errorText(err) };
  }
}
