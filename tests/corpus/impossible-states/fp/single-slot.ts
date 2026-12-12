export class Counter {
  #running = false
  #count = 0

  start(): void {
    this.#running = true
    this.#count = 0
  }

  tick(): void {
    if (this.#running) this.#count += 1
  }

  stop(): number {
    this.#running = false
    return this.#count
  }
}
