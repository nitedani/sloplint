function escapeRegExp(text: string): string {
  return text.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')
}

export function matchPrefixSafe(route: string, prefix: string): boolean {
  const matcher = new RegExp(`^${escapeRegExp(prefix)}/items$`)
  return matcher.test(route)
}
