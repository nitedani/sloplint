import type { Status } from './status'

interface Run {
  id: string
  status: Status
}

export function live(runs: Run[]): string[] {
  return runs.filter(run => run.status === 'queued' || run.status === 'running').map(run => run.id)
}
