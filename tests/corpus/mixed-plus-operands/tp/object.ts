class Money {
  constructor(readonly cents: number) {}
  toString() {
    return String(this.cents / 100)
  }
}
export const label = (price: Money) => 'price: ' + price
// ^ mixed-plus-operands
