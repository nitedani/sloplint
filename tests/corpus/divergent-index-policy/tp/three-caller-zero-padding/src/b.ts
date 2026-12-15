const unpadded = /^(0|[1-9][0-9]*)$/;

export function readMaxIndex(keys: ReadonlyArray<string>): number {
  if (keys.length === 0 || !keys.every((k) => unpadded.test(k))) {
    return -1;
  }
  return Math.max(...keys.map((k) => parseInt(k, 10)));
}
