export function attributes(tagAttributes: Record<string, unknown>): string {
  return Object.entries(tagAttributes)
    .map(([key, value]) => `${key}=${JSON.stringify(String(value))}`)
    // ^ unescaped-template-context
    .join(' ')
}
