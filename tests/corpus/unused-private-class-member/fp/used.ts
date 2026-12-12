export class Counter {
  readonly #step = 1
  private readonly label = 'counter'
  private readonly start = 0
  private readonly limit = 10

  increment(other: Counter): number {
    return this.#step + other.label.length
  }

  bounds(): number {
    const { start } = this
    return start + this['limit']
  }
}
