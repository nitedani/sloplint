import { retries } from './config.mjs'

export function retry() {
  retries = retries - 1
  // ^ immutable-binding-reassignment
  return retries
}
