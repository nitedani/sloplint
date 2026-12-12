const sessions = new Map<string, number>()
const queue: string[] = []
const settings = { theme: 'dark' }

export function getSessions() {
  return new Map(sessions)
}

export function getQueue() {
  return [...queue]
}

export function getSettings() {
  return structuredClone(settings)
}

export function frozenQueue() {
  return Object.freeze(queue)
}

export function readQueue(): readonly string[] {
  return queue
}

export function readSessions(): ReadonlyMap<string, number> {
  return sessions
}
