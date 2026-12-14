export function matchPrefix(route: string, prefix: string): boolean {
  const matcher = new RegExp(`^${prefix}/items$`)
  // ^ regexp-unescaped-dynamic-input
  return matcher.test(route)
}
