import { frozenQueue, getQueue, getSessions, getSettings, readQueue, readSessions } from './store'

export function use() {
  getSessions().set('a', 1)
  getQueue().push('a')
  getSettings().theme = 'light'
  const frozen = frozenQueue()
  const read = readQueue()
  const sessions = readSessions()
  return [frozen, read, sessions]
}

export function drain() {
  const queue = readQueue()
  queue.splice(0)
  // ^ unsafe-any-leak
  readSessions().clear()
  // ^ unsafe-any-leak
}
