export function first(items: string[]) {
  const [item] = items
  if (item === undefined) throw new Error('first() needs at least one item')
  return item.trim()
}
