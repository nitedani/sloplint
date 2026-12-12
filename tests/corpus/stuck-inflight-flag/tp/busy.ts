export class Feed {
  private busy = false

  async refresh(load: () => Promise<void>) {
    if (this.busy) return
    this.busy = true
    // ^ stuck-inflight-flag
    await load()
    this.busy = false
  }
}
