import { getSessions } from './store'

export function login(user: string) {
  const sessions = getSessions()
  sessions.set(user, Date.now())
}
