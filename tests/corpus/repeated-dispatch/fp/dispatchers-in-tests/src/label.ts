import type { Status } from './status'

export function label(status: Status): string {
  return status === 'queued' ? 'waits' : status === 'running' ? 'works' : 'ended'
}

export function isOver(status: Status): boolean {
  return status === 'done' || status === 'failed'
}
