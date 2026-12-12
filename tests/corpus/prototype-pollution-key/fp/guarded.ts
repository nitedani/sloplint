export function merge(target: Record<string, unknown>, source: Record<string, unknown>): Record<string, unknown> {
  for (const key in source) {
    if (key === '__proto__' || key === 'constructor') {
      continue
    }
    target[key] = source[key]
  }
  return target
}
