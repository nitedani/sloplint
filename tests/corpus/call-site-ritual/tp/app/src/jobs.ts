import { lock, open } from './db'

export function importUsers() {
  const db = open('users')
  // ^ call-site-ritual
  lock('users')
  return db
}

export function importOrders() {
  const db = open('orders')
  lock('orders')
  return db
}

export function importPrices() {
  const db = open('prices')
  lock('prices')
  return db
}
