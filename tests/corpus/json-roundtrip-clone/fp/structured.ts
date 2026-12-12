export function copy<T>(value: T): T {
  return structuredClone(value)
}

export function normalize(text: string): string {
  return JSON.stringify(JSON.parse(text))
}
