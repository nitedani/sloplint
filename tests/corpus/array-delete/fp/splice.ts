export function withoutFirst(source: readonly string[]) {
  const items = [...source]
  items.splice(0, 1)
  return items
}
