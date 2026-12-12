export class Store {
// ^ low-cohesion-class
  private readonly users: string[] = []
  private readonly prices: number[] = []
  addUser(name: string) {
    this.users.push(name)
  }
  countUsers() {
    return this.users.length
  }
  addPrice(price: number) {
    this.prices.push(price)
  }
  total() {
    return this.prices.reduce((a, b) => a + b, 0)
  }
}
