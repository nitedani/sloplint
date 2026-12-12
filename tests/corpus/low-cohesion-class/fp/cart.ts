export class Cart {
  private readonly items: string[] = []
  private readonly prices: number[] = []
  add(item: string, price: number) {
    this.items.push(item)
    this.prices.push(price)
  }
  count() {
    return this.items.length
  }
  total() {
    return this.prices.reduce((a, b) => a + b, 0)
  }
  summary() {
    return `${this.count()} items, ${this.total()}`
  }
}
