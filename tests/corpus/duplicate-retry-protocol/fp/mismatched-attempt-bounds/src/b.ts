import { fmtErr, type StoreWrite } from './common.ts';

export interface StoreB {
  prepare: () => Promise<void>;
  hasEndpoint: () => Promise<boolean>;
  pull: () => Promise<void>;
  snapshot: () => Promise<string>;
  applyOp: (op: () => Promise<void>) => Promise<boolean>;
  pending: () => Promise<boolean>;
  upload: () => Promise<void>;
  revert: (tip: string) => Promise<void>;
  purge: () => Promise<void>;
}

export async function writeFourAttempts(store: StoreB, op: () => Promise<void>): Promise<StoreWrite> {
  try {
    await store.prepare();
    const remote = await store.hasEndpoint();
    for (let attempt = 0; ; attempt++) {
      await store.pull();
      const before = (await store.snapshot()).trim();
      const changed = await store.applyOp(op);
      if (!remote) return { ok: true, changed, pushed: false };
      const ahead = await store.pending();
      if (!ahead) return { ok: true, changed: false, pushed: false };
      try {
        await store.upload();
        return { ok: true, changed, pushed: true };
      } catch (err) {
        // Retry transient upload refusals up to four total attempts.
        if (attempt >= 3) return { ok: false, committed: true, error: `upload failed: ${fmtErr(err)}` };
        if (changed) await store.revert(before);
      }
    }
  } catch (err) {
    // Discard partial edits when an outer error occurs.
    await store.purge().catch(() => {});
    return { ok: false, committed: false, error: fmtErr(err) };
  }
}
