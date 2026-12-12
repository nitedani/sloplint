export function render(config: { dsn?: string }, send: (dsn: string) => void) {
  if (!config.dsn) return
  // ^ silent-guard boolean-coercion-trap
  send(config.dsn)
}
export function sizes(items: Array<string | null>) {
  const out: number[] = []
  for (const item of items) {
    if (item === null) continue
    // ^ silent-guard
    out.push(item.length)
  }
  return out
}
export function label(value: string | undefined) {
  if (typeof value !== 'string') return undefined
  // ^ silent-guard
  return value.trim()
}
