export function fmtErr(err: unknown): string {
  return err instanceof Error ? err.message : String(err);
}
