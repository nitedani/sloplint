export function findFirstMatch(
  list: readonly ((x: string) => boolean)[],
  x: string,
  fail: (err: unknown) => void,
): number {
  let hits = 0;
  for (const cb of list) {
    try {
      if (cb(x.trim())) {
        hits += 1;
        break;
      }
    } catch (err) {
      fail(err);
    }
  }
  return hits;
}

export function sumMatchedScores(
  list: readonly ((x: number) => number)[],
  x: number,
  fail: (err: unknown) => void,
): number {
  let total = 0;
  for (const cb of list) {
    try {
      const score = cb(x);
      if (score > 0) {
        total += score;
      }
    } catch (err) {
      fail(err);
    }
  }
  return total;
}

export function collectLabels(
  list: readonly ((x: boolean) => string | null)[],
  x: boolean,
  fail: (err: unknown) => void,
): string[] {
  const labels: string[] = [];
  for (const cb of list) {
    try {
      const label = cb(x);
      if (label !== null) {
        labels.push(label);
      }
    } catch (err) {
      fail(err);
    }
  }
  return labels;
}
