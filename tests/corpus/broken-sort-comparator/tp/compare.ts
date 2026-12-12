export function ascending(values: number[]) {
  return [...values].sort((a, b) => a > b)
  // ^ broken-sort-comparator
}

export function byName(items: { name: string }[]) {
  return items.toSorted((a, b) => (a.name > b.name ? 1 : 0))
  // ^ broken-sort-comparator
}
