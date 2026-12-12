import type { Status } from './status'

export function tone(status: Status, muted: boolean): string {
  if (status === 'failed') return muted ? 'grey' : 'red'
  if (status === 'done') return muted ? 'grey' : 'green'
  return 'blue'
}
