import { fmtErr } from './common.ts';

export type WriteB =
  | { ok: true; changed: boolean; pushed: boolean }
  | { ok: false; committed: boolean; reason: string };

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

export async function writeStoreB(store: StoreB, op: () => Promise<void>): Promise<WriteB> {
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
        // Retry once after a transient upload refusal.
        if (attempt >= 1) return { ok: false, committed: true, reason: `upload failed: ${fmtErr(err)}` };
        if (changed) await store.revert(before);
      }
    }
  } catch (err) {
    // Discard partial edits when an outer error occurs.
    await store.purge().catch(() => {});
    return { ok: false, committed: false, reason: fmtErr(err) };
  }
}
