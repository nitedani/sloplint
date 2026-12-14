export type StoreWrite =
  | { ok: true; changed: boolean; pushed: boolean }
  | { ok: false; committed: boolean; reason: string };

export function fmtErr(err: unknown): string {
  return err instanceof Error ? err.message : String(err);
}
