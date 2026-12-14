import { fmtErr, type StoreWrite } from './common.ts';

export interface BlobApi {
  prepare: () => Promise<void>;
  hasRemote: () => Promise<boolean>;
  pull: () => Promise<void>;
  headToken: () => Promise<string>;
  commitOp: (op: () => Promise<void>) => Promise<boolean>;
  hasPending: () => Promise<boolean>;
  publish: () => Promise<void>;
  rewind: (token: string) => Promise<void>;
  purgeTemp: () => Promise<void>;
}

export async function writeBlob(api: BlobApi, op: () => Promise<void>): Promise<StoreWrite> {
// ^ duplicate-retry-protocol
  try {
    await api.prepare();
    const remote = await api.hasRemote();
    for (let attempt = 0; ; attempt++) {
      await api.pull();
      const before = (await api.headToken()).trim();
      const changed = await api.commitOp(op);
      if (!remote) return { ok: true, changed, pushed: false };
      const ahead = await api.hasPending();
      if (!ahead) return { ok: true, changed: false, pushed: false };
      try {
        await api.publish();
        return { ok: true, changed, pushed: true };
      } catch (err) {
        // Retry transient publish refusals up to the final attempt.
        if (attempt >= 2) return { ok: false, committed: true, reason: `blob publish failed: ${fmtErr(err)}` };
        if (changed) await api.rewind(before);
      }
    }
  } catch (err) {
    // Purge temporary files after an aborted write.
    await api.purgeTemp().catch(() => {});
    return { ok: false, committed: false, reason: fmtErr(err) };
  }
}
