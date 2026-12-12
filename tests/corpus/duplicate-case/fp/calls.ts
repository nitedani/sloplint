export function pick(next: () => number, value: number): string {
  switch (value) {
    case next():
      return 'first'
    case next():
      return 'second'
    default:
      return 'none'
  }
}
