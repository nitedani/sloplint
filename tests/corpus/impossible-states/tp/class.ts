export class Upload {
  // ^ impossible-states
  #sending = false
  #failure: string | null = null
  #receipt: string | null = null

  async send(url: string, body: string): Promise<void> {
    this.#sending = true
    this.#failure = null
    this.#receipt = null
    try {
      const response = await fetch(url, { method: 'POST', body })
      this.#receipt = await response.text()
    } catch (error) {
      this.#failure = String(error)
    }
    this.#sending = false
  }

  status(): string {
    if (this.#sending) return 'sending'
    return this.#failure ?? this.#receipt ?? 'idle'
  }
}
