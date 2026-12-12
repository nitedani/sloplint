const sessions = new Map<string, number>()
const queue: string[] = []

export function getSessions() {
  return sessions
  // ^ leaky-seam
}

export const getQueue = () => queue
