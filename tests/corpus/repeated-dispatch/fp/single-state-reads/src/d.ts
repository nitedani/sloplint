import type { Run } from './status'

export function dDone(run: Run): boolean {
  return run.status === 'done'
}

export function dMoved(before: Run, after: Run): boolean {
  return before.status === 'queued' && after.status === 'running'
}
