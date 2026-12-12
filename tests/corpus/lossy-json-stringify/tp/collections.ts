export function save(names: string[]) {
  const seen = new Set(names)
  return JSON.stringify(seen)
  // ^ lossy-json-stringify collection-misuse
}

export function snapshot(counts: Map<string, number>) {
  const state = { counts, at: Date.now() }
  return JSON.stringify(state)
  // ^ lossy-json-stringify
}
