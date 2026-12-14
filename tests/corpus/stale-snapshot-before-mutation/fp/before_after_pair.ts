export function captureTransition(entries: Map<string, number>, key: string, nextValue: number) {
  const before = new Map(entries)
  entries.set(key, nextValue)
  return { before, after: entries }
}
