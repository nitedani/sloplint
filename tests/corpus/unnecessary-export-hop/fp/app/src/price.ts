export type Price = { amount: number }

export function total(prices: Price[]) {
  return prices.reduce((sum, p) => sum + p.amount, 0)
}
