export function icon(status: string, retries: number): string {
  switch (status) {
    case 'queued':
      return 'clock'
    case 'running':
      return retries > 0 ? 'loop' : 'spinner'
    case 'passed':
      return 'check'
    case 'failed':
      return 'cross'
    case 'cancelled':
      return 'stop'
    case 'skipped':
      return 'skip'
    default:
      return 'unknown'
  }
}
