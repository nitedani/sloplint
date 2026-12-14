export class Counter {
  count = 0

  async incrementSafe(fetchDelta: () => Promise<number>): Promise<number> {
    const delta = await fetchDelta()
    this.count = this.count + delta
    return this.count
  }
}
