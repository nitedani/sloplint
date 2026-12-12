export type { Price } from './price'
import { total as sum } from './price'

export function total(prices: { amount: number }[]) {
  return sum(prices) * 1.2
}
