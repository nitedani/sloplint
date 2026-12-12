export function missing(key: string, table: Record<string, number>): boolean {
  return !(key in table)
}

export function notError(value: unknown): boolean {
  return !(value instanceof Error)
}
