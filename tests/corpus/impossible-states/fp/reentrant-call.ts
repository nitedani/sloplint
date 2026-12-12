export class Job {
  #busy = false
  #error: string | null = null
  #result: string | null = null
  readonly #listeners: Array<() => void> = []

  async run(url: string): Promise<void> {
    this.#busy = true
    try {
      this.#emit()
      this.#error = null
      this.#result = null
      this.#result = await (await fetch(url)).text()
    } catch (error) {
      this.#error = error instanceof Error ? error.message : 'request failed'
    }
    this.#busy = false
  }

  listen(listener: () => void): void {
    this.#listeners.push(listener)
  }

  #emit(): void {
    for (const listener of this.#listeners) listener()
  }

  describe(): string {
    return `${this.#busy} ${this.#error} ${this.#result}`
  }
}
