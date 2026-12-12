import { lock, open } from './db'

export function importUsers() {
  return lock(open('users'))
}

export function importOrders() {
  return lock(open('orders'))
}

export function importPrices() {
  return lock(open('prices'))
}
