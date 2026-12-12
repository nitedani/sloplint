export function show(isNotReady: boolean, items: string[]) {
  // ^ boolean-naming
  const hasNoItems = items.length === 0
  // ^ boolean-naming
  if (!isNotReady && !hasNoItems) return items
  return []
}
export function cached(noCache: boolean) {
  return !noCache
  // ^ boolean-naming
}
