export function save(names: string[]) {
  const seen = new Set(names)
  return JSON.stringify([...seen])
}

export function snapshot(counts: Map<string, number>) {
  const state = { counts: Object.fromEntries(counts), at: Date.now() }
  return JSON.stringify(state)
}

export function replaced(counts: Map<string, number>) {
  return JSON.stringify(counts, (_key, value: unknown): unknown => (value instanceof Map ? Object.fromEntries(value) : value))
}
