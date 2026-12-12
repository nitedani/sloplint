export function label(kind: number): number {
  switch (kind) {
    case 1:
      const size = 10
      return size
    case 2:
      return size + 1
      // ^ temporal-dead-zone-read
    default:
      return 0
  }
}
