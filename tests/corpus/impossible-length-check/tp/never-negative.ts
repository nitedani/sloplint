export function hasItems(items: string[]): boolean {
  if (items.length < 0) {
  // ^ impossible-length-check
    return false
  }
  return items.length >= 0
  // ^ impossible-length-check
}
