class Money {
  constructor(readonly cents: number) {}
  toString() {
    return `${this.cents / 100}`
  }
}
export function label(price: Money, count: number) {
  return `${price} x ${count}`
  // ^ unsafe-template-value
}
