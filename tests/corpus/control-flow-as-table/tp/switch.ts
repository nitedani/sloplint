export function icon(status: string): string {
  switch (status) {
  // ^ control-flow-as-table
    case 'queued':
      return 'clock'
    case 'running':
      return 'spinner'
    case 'passed':
    case 'skipped':
      return 'check'
    case 'failed':
      return 'cross'
    case 'cancelled':
      return 'stop'
    case 'retrying':
      return 'loop'
    default:
      throw new Error(`unknown status ${status}`)
  }
}
