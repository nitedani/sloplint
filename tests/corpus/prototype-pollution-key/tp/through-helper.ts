function enable(target: Record<string, unknown>, key: string, value: unknown): void {
  target[key] = value
}

export function enableAll(target: Record<string, Record<string, unknown>>, patch: Record<string, unknown>): void {
  for (const group of Object.keys(patch)) {
    enable(target[group], 'enabled', patch[group])
    // ^ prototype-pollution-key
  }
}
