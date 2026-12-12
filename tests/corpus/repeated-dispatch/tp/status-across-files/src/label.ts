import type { Status } from './status'

export function label(status: Status, name: string): string {
  switch (status) {
    case 'queued':
      return `${name} waits`
    case 'running':
      return `${name} works`
    case 'done':
    case 'failed':
      return `${name} ended`
  }
}

export function isOver(status: Status): boolean {
  return ['done', 'failed'].includes(status)
}
