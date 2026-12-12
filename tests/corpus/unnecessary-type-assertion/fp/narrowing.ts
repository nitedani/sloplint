export const sizes = ['s', 'm', 'l'] as const
export function lookup(prices: Map<string, number>, key: string) {
  return prices.get(key)!
  // ^ non-null-assertion
}
