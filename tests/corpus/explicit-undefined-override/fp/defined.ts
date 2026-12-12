interface Settings {
  theme: string
  size: number
}

export function apply(stored: Settings, theme: { name: string }) {
  const patch = { theme: theme.name }
  return { ...stored, ...patch }
}

export function fresh(theme?: { name: string }) {
  const base = { theme: 'light', size: 1 }
  const patch = { theme: theme?.name }
  return { ...base, ...patch }
}
