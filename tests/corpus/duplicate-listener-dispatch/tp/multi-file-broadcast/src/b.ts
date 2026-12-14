import { isPromise } from './isPromise.ts';

export function dispatchBinaryBroadcast(
  list: readonly ((bytes: Uint8Array) => unknown)[],
  bytes: Uint8Array,
  fail: (err: unknown) => boolean,
  onPublishConsumed: (len: number) => void,
): void {
  for (const cb of list) {
    try {
      const result = cb(new Uint8Array(bytes));
      if (isPromise(result)) {
        void result.catch((err: unknown) => fail(err));
      }
    } catch (err) {
      if (fail(err)) return;
    }
  }
  onPublishConsumed(bytes.byteLength);
}
