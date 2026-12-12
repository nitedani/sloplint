export type Status = 'idle' | 'busy'
export function label(status: Status): string {
  switch (status) {
    case 'idle':
      return 'Idle'
    case 'busy':
      return 'Busy'
  }
}
