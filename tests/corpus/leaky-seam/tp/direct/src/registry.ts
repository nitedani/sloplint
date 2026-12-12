const plugins: string[] = []
const settings = { theme: 'dark' }

export function listPlugins() {
  return plugins
  // ^ leaky-seam
}

export function getSettings() {
  return settings
  // ^ leaky-seam
}
