const PERSONAL_PARTS = ['memory', 'connectors', 'skills'] as const

export function parsePersonal(value: Record<string, unknown>) {
  const setup: Record<string, unknown> = { memory: true, connectors: true, skills: true }
  for (const [part, on] of Object.entries(value)) {
    if (!(PERSONAL_PARTS as readonly string[]).includes(part)) {
      continue
    } else {
      setup[part] = on
    }
  }
  return setup
}
