export type RunStatus = 'running' | 'done' | 'stopped' | 'failed'

export function isEnded(status: RunStatus): boolean {
  return status !== 'running'
}
