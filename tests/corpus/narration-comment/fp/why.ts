export function total(prices: number[]) {
  // Prices arrive in cents, so the sum stays an integer.
  let sum = 0
  for (const price of prices) sum += price
  // readonly > ok
  return sum
}
export const readonly = 1
export const ok = 2
