import type { Status } from './status'

export function bLabel(status: Status): string {
  return status === 'queued' ? 'waits' : status === 'running' ? 'works' : 'ended'
}

export function bOver(status: Status): boolean {
  return status === 'done' || status === 'failed'
}
