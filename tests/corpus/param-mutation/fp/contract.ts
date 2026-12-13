interface PageConfig {
  values: Record<string, unknown>
}
export function loadPageEntry(pageConfig: PageConfig, loaded: Record<string, unknown>): PageConfig {
  Object.assign(pageConfig.values, loaded)
  return pageConfig
}
export function getOrCreate<K, V>(map: Map<K, V>, key: K, create: () => V): V {
  const found = map.get(key)
  if (found !== undefined) return found
  const created = create()
  map.set(key, created)
  return created
}
export function captureClient(client: { query?: () => void }) {
  client.query = () => {}
}
export function dropPrefix(cells: Map<string, number>, prefix: string) {
  for (const key of [...cells.keys()]) if (key.startsWith(prefix)) cells.delete(key)
}
