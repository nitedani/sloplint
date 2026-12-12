export class Counter {
  private start = 0
  // ^ mutable-private-field
  get value() {
    return this.start
  }
}
