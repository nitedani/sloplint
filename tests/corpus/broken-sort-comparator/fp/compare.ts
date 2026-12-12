export function ascending(values: number[]) {
  return [...values].sort((a, b) => a - b)
}

export function byName(items: { name: string }[]) {
  return items.toSorted((a, b) => a.name.localeCompare(b.name))
}

export function shuffle(values: number[]) {
  return [...values].sort(() => Math.random() - 0.5)
}
