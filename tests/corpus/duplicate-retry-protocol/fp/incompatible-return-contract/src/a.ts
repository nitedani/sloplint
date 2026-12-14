import { fmtErr } from './common.ts';

export type WriteA =
  | { ok: true; changed: boolean; pushed: boolean }
  | { ok: false; committed: boolean; error: string };

export interface StoreA {
  ensure: () => Promise<void>;
  hasRemote: () => Promise<boolean>;
  sync: () => Promise<void>;
  head: () => Promise<string>;
  commit: (op: () => Promise<void>) => Promise<boolean>;
  ahead: () => Promise<boolean>;
  push: () => Promise<void>;
  reset: (tip: string) => Promise<void>;
  clean: () => Promise<void>;
}

export async function writeStoreA(store: StoreA, op: () => Promise<void>): Promise<WriteA> {
  try {
    await store.ensure();
    const remote = await store.hasRemote();
    for (let attempt = 0; ; attempt++) {
      await store.sync();
      const before = (await store.head()).trim();
      const changed = await store.commit(op);
      if (!remote) return { ok: true, changed, pushed: false };
      const ahead = await store.ahead();
      if (!ahead) return { ok: true, changed: false, pushed: false };
      try {
        await store.push();
        return { ok: true, changed, pushed: true };
      } catch (err) {
        // Retry once after a transient push refusal.
        if (attempt >= 1) return { ok: false, committed: true, error: `push failed: ${fmtErr(err)}` };
        if (changed) await store.reset(before);
      }
    }
  } catch (err) {
    // Discard partial edits when an outer error occurs.
    await store.clean().catch(() => {});
    return { ok: false, committed: false, error: fmtErr(err) };
  }
}
