export function withoutFirst(source: readonly string[]) {
  const items = [...source]
  delete items[0]
  // ^ array-delete
  return items
}
