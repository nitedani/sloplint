export function isText(value: unknown, items: unknown): boolean {
  return typeof value === 'string' || Array.isArray(items)
}
