export class Feed {
  private busy = false

  async refresh(load: () => Promise<void>) {
    if (this.busy) return
    this.busy = true
    try {
      await load()
    } finally {
      this.busy = false
    }
  }
}
