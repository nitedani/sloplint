export type Status = 'idle' | 'busy'
export function label(status: Status): string {
  switch (status) {
    case 'idle':
      return 'Idle'
    case 'busy':
      return 'Busy'
  }
}
export function find(items: string[], wanted: string) {
  for (const item of items) {
    if (item === wanted) return item
  }
  return undefined
}
declare function fail(message: string): never
export function pick(items: string[]) {
  if (items.length > 1) return items
  fail('no items')
}
