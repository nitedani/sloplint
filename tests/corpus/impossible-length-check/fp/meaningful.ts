export function hasItems(items: string[], seen: Set<string>): boolean {
  return items.length > 0 && seen.size === 0
}
