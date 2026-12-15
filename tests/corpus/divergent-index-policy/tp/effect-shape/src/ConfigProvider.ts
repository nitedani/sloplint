const indexRegex = /^(0|[1-9][0-9]*)$/;

export function inferArrayLength(keys: ReadonlyArray<string>): number | undefined {
  if (keys.length === 0 || !keys.every((k) => indexRegex.test(k))) {
    // ^ divergent-index-policy
    return undefined;
  }
  const maxIndex = Math.max(...keys.map((k) => parseInt(k, 10)));
  return maxIndex + 1;
}
