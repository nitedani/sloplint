export class Counter {
  private count = 0
  increment() {
    this.count++
    return this.count
  }
}
