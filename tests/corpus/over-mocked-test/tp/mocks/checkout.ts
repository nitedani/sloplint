import { send } from './mailer'
import { charge } from './payments'
import { reserve } from './inventory'

export function checkout(cart: string): string {
  reserve(cart)
  return charge(cart) ? send(cart) : 'declined'
}
