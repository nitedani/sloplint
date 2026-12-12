const DEFAULTS = { color: 'red', size: 1 }

export function withDefaults(target: Record<string, unknown>, source: Record<string, unknown>): Record<string, unknown> {
  const copy: Record<string, unknown> = {}
  for (const key in source) {
    copy[key] = source[key]
  }
  for (const key in DEFAULTS) {
    target[key] = copy[key]
  }
  return target
}
