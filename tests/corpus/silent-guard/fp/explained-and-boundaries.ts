export function render(config: { dsn?: string }, send: (dsn: string) => void) {
  // Sentry stays off in local dev, where no DSN is set.
  if (!config.dsn) return
  // ^ boolean-coercion-trap
  send(config.dsn)
}
export function parsePort(raw: string | undefined) {
  if (raw === undefined) return null
  return Number(raw)
}
export function trimmed(input: unknown) {
  if (typeof input !== 'string') return
  return input.trim()
  // ^ inconsistent-return
}
export function pick(flag: boolean, run: () => void) {
  if (flag) return
  run()
}
