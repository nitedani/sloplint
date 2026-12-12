function total(prices: number[]): number {
  return prices.reduce((a, b) => a + b, 0)
}
export async function checkout(prices: number[]) {
  const sum = await total(prices)
  // ^ await-non-promise single-use-alias
  return sum
}
