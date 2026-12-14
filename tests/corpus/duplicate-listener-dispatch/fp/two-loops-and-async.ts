export function emitTextOnly(
  list: readonly ((data: string) => unknown)[],
  data: string,
  fail: (err: unknown) => boolean,
  record: (len: number) => void,
): void {
  const trimmed = data.trim();
  for (const cb of list) {
    try {
      cb(trimmed);
    } catch (err) {
      if (fail(err)) return;
    }
  }
  record(trimmed.length);
}

export function emitNumberOnly(
  list: readonly ((code: number) => unknown)[],
  code: number,
  fail: (err: unknown) => boolean,
): boolean {
  if (code < 0) return false;
  for (const cb of list) {
    try {
      cb(code * 2);
    } catch (err) {
      if (fail(err)) return false;
    }
  }
  return true;
}

export async function emitAsync(
  list: readonly ((data: string) => Promise<void>)[],
  data: string,
  fail: (err: unknown) => boolean,
): Promise<void> {
  for (const cb of list) {
    try {
      await cb(data);
    } catch (err) {
      if (fail(err)) return;
    }
  }
}
