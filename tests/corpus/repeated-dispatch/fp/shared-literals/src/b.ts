import type { Reply } from './reply'

export function bText(reply: Reply): string {
  return reply.kind === 'ok' ? reply.body : reply.kind === 'error' ? 'failed' : reply.kind === 'timeout' ? 'late' : ''
}

export function bDone(reply: Reply): boolean {
  return reply.kind === 'ok' || reply.kind === 'error' || reply.kind === 'timeout'
}
