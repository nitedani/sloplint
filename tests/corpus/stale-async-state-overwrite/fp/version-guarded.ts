export class Counter {
  count = 0
  version = 0

  async incrementGuarded(fetchDelta: () => Promise<number>, signal: AbortSignal): Promise<number> {
    const prev = this.count
    const seq = this.version
    const delta = await fetchDelta()
    if (signal.aborted || this.version !== seq) {
      return this.count
    }
    this.count = prev + delta
    return this.count
  }
}
