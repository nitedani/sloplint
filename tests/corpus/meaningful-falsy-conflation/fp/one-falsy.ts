function find(names: string[], prefix: string): string | null {
  for (const name of names) {
    if (name.startsWith(prefix)) return name
  }
  return null
}

export function pick(names: string[], prefix: string) {
  const name = find(names, prefix)
  if (!name) {
    return 'none'
  }
  return name
}

export function flag(enabled: boolean | undefined) {
  const on = enabled ?? false
  if (!on) {
    return 'off'
  }
  return 'on'
}
