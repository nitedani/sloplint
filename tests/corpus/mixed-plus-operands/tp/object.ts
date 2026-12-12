class Money {
  constructor(readonly cents: number) {}
  toString() {
    return String(this.cents / 100)
  }
}
export const label = (price: Money) => 'price: ' + price
// ^ mixed-plus-operands
export function describe(price: Money) {
  const lines: string[] = []
  if (1 + 1 === 2) lines.push('price: ' + price)
  // ^ mixed-plus-operands
  return lines
}
