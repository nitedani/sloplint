export class Counter {
  count = 0

  async increment(fetchDelta: () => Promise<number>): Promise<number> {
    const prev = this.count
    const delta = await fetchDelta()
    this.count = prev + delta
    // ^ stale-async-state-overwrite
    return this.count
  }
}
