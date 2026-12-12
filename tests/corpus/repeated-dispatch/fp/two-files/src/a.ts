import type { Status } from './status'

export function aLabel(status: Status): string {
  return status === 'queued' ? 'waits' : status === 'running' ? 'works' : 'ended'
}

export function aOver(status: Status): boolean {
  return status === 'done' || status === 'failed'
}
