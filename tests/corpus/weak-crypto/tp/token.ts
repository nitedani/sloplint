import type { ServerResponse } from 'node:http'

export function startSession(res: ServerResponse): void {
  const token = Math.random().toString(36).slice(2)
  res.setHeader('Set-Cookie', `session=${token}; HttpOnly`)
  // ^ weak-crypto
}

export function verifyOptions() {
  return { algorithms: ['HS256', 'none'] }
  // ^ weak-crypto
}
