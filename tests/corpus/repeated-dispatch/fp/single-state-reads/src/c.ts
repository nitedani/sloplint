import type { Run } from './status'

export function cDone(run: Run): boolean {
  return run.status === 'done'
}

export function cMoved(before: Run, after: Run): boolean {
  return before.status === 'queued' && after.status === 'running'
}
