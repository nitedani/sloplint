interface Settings {
  theme: string
  size: number
}

export function apply(stored: Settings, theme?: { name: string }) {
  const patch = { theme: theme?.name }
  return { ...stored, ...patch }
  // ^ explicit-undefined-override
}
