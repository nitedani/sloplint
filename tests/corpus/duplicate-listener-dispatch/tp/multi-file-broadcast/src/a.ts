import { isPromise } from './isPromise.ts';

export function dispatchChannel(
  list: readonly ((msg: string) => unknown)[],
  msg: string,
  fail: (err: unknown) => boolean,
  onConsumed: () => void,
): void {
  const pending: Promise<unknown>[] = [];
  for (const cb of list) {
  // ^ duplicate-listener-dispatch
    try {
      const result = cb(msg);
      if (isPromise(result)) {
        pending.push(result.catch((err: unknown) => fail(err)));
      }
    } catch (err) {
      if (fail(err)) return;
    }
  }
  if (pending.length > 0) {
    void Promise.all(pending).finally(() => onConsumed());
  } else {
    onConsumed();
  }
}
