import { errorText, MissingAccountError, withLock, type Runner } from './runner.ts';
import { commitChange, type WriteResult } from './branch.ts';

export interface FolderEnv {
  run: Runner;
  ensure: () => Promise<void>;
  originUrl: () => Promise<string | undefined>;
  takeRemote: () => Promise<void>;
}

export async function writeFolder(folder: string, message: string, op: () => Promise<void>, env: FolderEnv): Promise<WriteResult> {
  const run = env.run;
  return withLock(folder, async (): Promise<WriteResult> => {
    try {
      await env.ensure();
      const remote = (await env.originUrl()) !== undefined;
      for (let attempt = 0; ; attempt++) {
        if (remote) await env.takeRemote();
        const before = (await run(['rev-parse', 'HEAD'], folder)).trim();
        const changed = await commitChange(folder, message, op, run);
        if (!remote) return { ok: true, changed, pushed: false };
        const ahead = await run(['rev-list', '--count', 'origin/main..HEAD'], folder).then(
          out => out.trim() !== '0',
          () => true,
        );
        if (!ahead) return { ok: true, changed: false, pushed: false };
        try {
          await run(['push', '-q', 'origin', 'HEAD:refs/heads/main'], folder);
          return { ok: true, changed, pushed: true };
        } catch (err) {
          if (err instanceof MissingAccountError) return { ok: true, changed, pushed: false };
          if (attempt >= 1) return { ok: false, committed: true, error: `folder push failed: ${errorText(err)}` };
          if (changed) await run(['reset', '-q', '--hard', before], folder);
        }
      }
    } catch (err) {
      // Abort merge and reset working tree on failure.
      await run(['merge', '--abort'], folder).catch(() => {});
      // Restore committed tree after an aborted write.
      await run(['reset', '-q', '--hard'], folder).catch(() => {});
      return { ok: false, committed: false, error: errorText(err) };
    }
  });
}
