import type { Reply } from './reply'

export function aText(reply: Reply): string {
  return reply.kind === 'ok' ? reply.body : reply.kind === 'error' ? 'failed' : reply.kind === 'timeout' ? 'late' : ''
}

export function aDone(reply: Reply): boolean {
  return reply.kind === 'ok' || reply.kind === 'error' || reply.kind === 'timeout'
}
