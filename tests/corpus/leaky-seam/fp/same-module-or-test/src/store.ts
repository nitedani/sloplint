const sessions = new Map<string, number>()
const queue: string[] = []

export function getSessions() {
  return sessions
}

export const getQueue = () => queue

export function enqueue(item: string) {
  getQueue().push(item)
}
