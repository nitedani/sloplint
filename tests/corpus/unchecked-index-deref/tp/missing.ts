interface Item {
  id: string
  active: boolean
}

export function firstActive(items: Item[]) {
  const active = items.filter((item) => item.active)
  return active[0].id
  // ^ unchecked-index-deref
}

export function firstKey(table: Record<string, number>) {
  return Object.keys(table)[0].length
  // ^ unchecked-index-deref
}

export function collected(items: Item[]) {
  const ids = []
  for (const item of items) {
    if (item.active) ids.push(item.id)
  }
  return ids[0].trim()
  // ^ unchecked-index-deref
}

const VERSION = /v(\d+)/

export function version(text: string) {
  return text.match(VERSION)[1]
  // ^ unchecked-index-deref
}
