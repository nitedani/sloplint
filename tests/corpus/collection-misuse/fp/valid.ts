export function lookup(key: string, values: string[]): unknown[] {
  const cache = new Map<string, number>()
  cache.set(key, 1)
  return [cache.get(key), cache.size, Object.keys({ key }), values.includes(key)]
}
