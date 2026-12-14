export type Runner = (args: readonly string[], cwd: string) => Promise<string>;

export function errorText(err: unknown): string {
  return err instanceof Error ? err.message : String(err);
}

export class MissingAccountError extends Error {}

export async function withLock<T>(_key: string, task: () => Promise<T>): Promise<T> {
  return task();
}
