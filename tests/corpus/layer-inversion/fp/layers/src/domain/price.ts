import type { money } from '../ui/format'

export function price(cents: number, show: typeof money): string {
  return show(cents / 100)
}
