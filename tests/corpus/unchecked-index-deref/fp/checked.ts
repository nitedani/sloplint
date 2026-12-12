interface Item {
  id: string
  active: boolean
}

export function firstActive(items: Item[]) {
  const active = items.filter((item) => item.active)
  if (active.length === 0) return undefined
  return active[0].id
}

export function optional(items: Item[]) {
  const active = items.filter((item) => item.active)
  return active[0]?.id
}

export function each(items: Item[]) {
  const active = items.filter((item) => item.active)
  const ids: string[] = []
  for (let i = 0; i < active.length; i++) {
    ids.push(active[i].id)
  }
  return ids
}

export function head(items: Item[], text: string) {
  return items[0].id + text.split(',')[0].trim()
}

export function last(items: Item[]) {
  const active = items.filter((item) => item.active)
  if (!active.length) return undefined
  return active[active.length - 1].id
}
