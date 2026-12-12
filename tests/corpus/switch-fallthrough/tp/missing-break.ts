export function price(kind: string): number {
  let total = 0
  switch (kind) {
    case 'adult':
    // ^ switch-fallthrough
      total += 10
    case 'child':
      total += 5
      break
    default:
      total = 0
  }
  return total
}
