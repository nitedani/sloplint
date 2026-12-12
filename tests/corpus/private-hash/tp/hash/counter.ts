export class Counter {
  #count = 0
  // ^ private-hash
  #bump() {
  // ^ private-hash
    this.#count++
  }
  increment() {
    this.#bump()
    return this.#count
  }
}
