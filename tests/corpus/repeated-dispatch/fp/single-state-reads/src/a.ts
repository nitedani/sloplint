import type { Run } from './status'

export function aDone(run: Run): boolean {
  return run.status === 'done'
}

export function aMoved(before: Run, after: Run): boolean {
  return before.status === 'queued' && after.status === 'running'
}
