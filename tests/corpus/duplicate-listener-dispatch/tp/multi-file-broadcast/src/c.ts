import { isPromise } from './isPromise.ts';

export function dispatchServerForward(
  list: readonly ((code: number) => unknown)[],
  code: number,
  fail: (err: unknown) => boolean,
  peer: { subscribed: boolean; forward(wire: string): void },
): void {
  for (const cb of list) {
    try {
      const result = cb(code);
      if (isPromise(result)) {
        void result.catch((err: unknown) => fail(err));
      }
    } catch (err) {
      if (fail(err)) return;
    }
  }
  if (!peer.subscribed) return;
  peer.forward(String(code));
}
