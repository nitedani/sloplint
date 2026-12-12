import { money } from '../ui/format'
// ^ layer-inversion

export function price(cents: number): string {
  return money(cents / 100)
}
