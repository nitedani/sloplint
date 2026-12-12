export function label(status: string): string {
  switch (status) {
    case 'open':
      return 'Open'
    case 'closed':
      return 'Closed'
    case 'open':
    // ^ duplicate-case
      return 'Reopened'
    default:
      return 'Unknown'
  }
}
