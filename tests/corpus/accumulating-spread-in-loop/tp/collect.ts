export function byId(items: { id: string }[]): Record<string, { id: string }> {
  return items.reduce((acc, item) => ({ ...acc, [item.id]: item }), {})
  // ^ accumulating-spread-in-loop
}

export function flatten(groups: string[][]): string[] {
  let out: string[] = []
  for (const group of groups) {
    out = [...out, ...group]
    // ^ accumulating-spread-in-loop
  }
  return out
}
