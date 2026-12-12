export function title(doc?: { head?: { title: string } }): string {
  return doc?.head?.title!
  // ^ non-null-asserted-chain-or-coalesce non-null-assertion
}

export function size(cache: Map<string, number>, key: string): number {
  return cache.get(key)! ?? 0
  // ^ non-null-asserted-chain-or-coalesce non-null-assertion unnecessary-condition
}

export function label(names: Map<string, string>, fallback?: { name: string }): string {
  return (names.get('x') ?? fallback?.name)!
  // ^ non-null-asserted-chain-or-coalesce non-null-assertion
}
