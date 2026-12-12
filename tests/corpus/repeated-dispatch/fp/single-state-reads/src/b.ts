import type { Run } from './status'

export function bDone(run: Run): boolean {
  return run.status === 'done'
}

export function bMoved(before: Run, after: Run): boolean {
  return before.status === 'queued' && after.status === 'running'
}
