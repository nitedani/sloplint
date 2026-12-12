export function price(kind: string): number {
  let total = 0
  switch (kind) {
    case 'adult':
      total += 10
    // falls through
    case 'child':
      total += 5
      break
    default:
      total = 0
  }
  return total
}
