export function assign(target: Record<string, Record<string, unknown>>, patch: Record<string, unknown>, group: string): void {
  for (const [key, value] of Object.entries(patch)) {
    target[group][key] = value
    // ^ prototype-pollution-key
  }
}
