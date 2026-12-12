export type Status = 'queued' | 'running' | 'done' | 'failed'

export interface Run {
  status: Status
}
