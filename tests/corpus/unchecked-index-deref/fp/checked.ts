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

type Ev = { kind: 'prompt'; prompt: string } | { kind: 'other' }

function isPrompt(e: Ev | undefined): e is Extract<Ev, { kind: 'prompt' }> {
  return e?.kind === 'prompt'
}

export function guarded(events: Ev[], at: number) {
  const next = events.slice(at + 1).find(isPrompt)
  return isPrompt(next) && next.prompt.length > 0
}
