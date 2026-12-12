export function greet(name: string | undefined) {
  return name ?? 'stranger'
}
export function first(items: string[]) {
  const item = items[0]
  return item === undefined ? 'none' : item.trim()
}
