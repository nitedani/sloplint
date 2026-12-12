export function byId(items: { id: string }[]): Record<string, { id: string }> {
  return items.reduce<Record<string, { id: string }>>((acc, item) => {
    acc[item.id] = { ...item }
    return acc
  }, {})
}

export function drain(queue: string[], take: () => string[]): string[] {
  let waiting = queue
  const done: string[] = []
  while (waiting.length > 0) {
    const [first, ...after] = waiting
    done.push(first)
    waiting = after
    waiting = [...waiting, ...take()]
  }
  return done
}

export function withDefaults(base: { a: number }, layers: { a: number }[]): { a: number }[] {
  const out = []
  for (const layer of layers) {
    out.push({ ...base, ...layer })
  }
  return out
}
