export function head(message: unknown) {
// ^ cast-and-probe
  const m = message as Record<string, unknown>
  // ^ unsafe-type-assertion
  return [m.role, m.content, m.name, m.id]
}

export function tail(message: unknown) {
  const m = message as { [key: string]: unknown }
  // ^ unsafe-type-assertion
  return [m.stop, m.usage, m.model]
}

export function meta(message: unknown) {
  const m = message as Record<string, unknown>
  // ^ unsafe-type-assertion
  return m.created
}
