import { price } from '../domain/price'
import { money } from './format'

export function label(cents: number): string {
  return price(cents, money)
}
