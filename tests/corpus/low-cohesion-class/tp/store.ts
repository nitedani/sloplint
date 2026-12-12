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
  removeUser(name: string) {
    this.users.splice(this.users.indexOf(name), 1)
  }
  addPrice(price: number) {
    this.prices.push(price)
  }
  total() {
    return this.prices.reduce((a, b) => a + b, 0)
  }
  average() {
    return this.total() / this.prices.length
  }
}
