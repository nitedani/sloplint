import { fmtErr, type StoreWrite } from './common.ts';

export interface KvApi {
  init: () => Promise<void>;
  endpoint: () => Promise<string | undefined>;
  fetchLatest: () => Promise<void>;
  snapshotId: () => Promise<string>;
  applyOp: (op: () => Promise<void>) => Promise<boolean>;
  needsUpload: () => Promise<boolean>;
  upload: () => Promise<void>;
  revertTo: (id: string) => Promise<void>;
  clearStaging: () => Promise<void>;
}

export async function writeKv(api: KvApi, op: () => Promise<void>): Promise<StoreWrite> {
  try {
    await api.init();
    const remote = (await api.endpoint()) !== undefined;
    for (let attempt = 0; ; attempt++) {
      if (remote) await api.fetchLatest();
      const before = (await api.snapshotId()).trim();
      const changed = await api.applyOp(op);
      if (!remote) return { ok: true, changed, pushed: false };
      const ahead = await api.needsUpload();
      if (!ahead) return { ok: true, changed: false, pushed: false };
      try {
        await api.upload();
        return { ok: true, changed, pushed: true };
      } catch (err) {
        // Retry transient upload refusals up to the final attempt.
        if (attempt >= 2) return { ok: false, committed: true, reason: `kv upload failed: ${fmtErr(err)}` };
        if (changed) await api.revertTo(before);
      }
    }
  } catch (err) {
    // Discard uncommitted KV staging records on failure.
    await api.clearStaging().catch(() => {});
    return { ok: false, committed: false, reason: fmtErr(err) };
  }
}
