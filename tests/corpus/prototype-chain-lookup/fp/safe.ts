export function run(handlers: Map<string, () => string>, name: string) {
  return handlers.get(name)?.()
}

export function owned(handlers: Record<string, () => string>, name: string) {
  if (!Object.hasOwn(handlers, name)) return undefined
  return handlers[name]()
}

export function bare(name: string) {
  const table: Record<string, number> = Object.create(null)
  // ^ unsafe-any-leak
  table.a = 1
  return table[name] ?? 0
}

export function keys(values: Record<string, number>) {
  let total = 0
  for (const key of Object.keys(values)) {
    total += values[key] ?? 0
  }
  return total
}

export function fixed(handlers: Record<string, () => string>) {
  const name = 'start'
  return handlers[name]()
}

const LABELS = { draft: 'Draft', done: 'Done' }

export function label(status: keyof typeof LABELS) {
  return LABELS[status]
}

export function given(handlers: Record<string, () => string>, name: string) {
  return handlers[name]?.()
}
