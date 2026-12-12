import type { Status } from './status'

export function tone(status: Status): string {
  return status === 'failed' ? 'red' : status === 'done' ? 'green' : 'blue'
}
