export function deliverWithCredit(
  list: readonly ((data: string) => unknown)[],
  data: string,
  fail: (err: unknown) => boolean,
  onConsumed: () => void,
): void {
  const pending: Promise<unknown>[] = [];
  for (const cb of list) {
  // ^ duplicate-listener-dispatch
    try {
      const result = cb(data);
      if (result instanceof Promise) {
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

export function publishBinaryCopy(
  list: readonly ((data: Uint8Array) => unknown)[],
  data: Uint8Array,
  fail: (err: unknown) => boolean,
  recordBytes: (n: number) => void,
): void {
  for (const cb of list) {
    try {
      const result = cb(new Uint8Array(data));
      if (result instanceof Promise) {
        void result.catch((err: unknown) => fail(err));
      }
    } catch (err) {
      if (fail(err)) return;
    }
  }
  recordBytes(data.byteLength);
}

export function forwardIfSubscribed(
  list: readonly ((code: number) => unknown)[],
  code: number,
  fail: (err: unknown) => boolean,
  peer: { subscribed: boolean; forward(wire: string): void },
): void {
  for (const cb of list) {
    try {
      const result = cb(code);
      if (result instanceof Promise) {
        void result.catch((err: unknown) => fail(err));
      }
    } catch (err) {
      if (fail(err)) return;
    }
  }
  if (!peer.subscribed) return;
  peer.forward(String(code));
}
