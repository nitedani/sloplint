type Commit = { kind: 'save'; then?: { goto: string } } | { kind: 'action' }
export function commit(request: Commit, entries: string[], items: Array<{ then?: string }>) {
  if (request.kind === 'save' && !request.then && entries.length === 0) return null
  return items.filter((item) => item.then && item.then.length > 0)
  // ^ boolean-coercion-trap boolean-coercion-trap
}
