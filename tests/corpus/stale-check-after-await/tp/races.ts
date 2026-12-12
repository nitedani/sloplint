export class Session {
  private socket: WebSocket | undefined
  // ^ mutable-private-field
  private ready = false

  async start(connect: () => Promise<WebSocket>, load: () => Promise<void>) {
    if (!this.ready) {
    // ^ stale-check-after-await
      await load()
      this.ready = true
    }
    if (this.socket) {
    // ^ stale-check-after-await
      await load()
      this.socket.send('hello')
    }
    return connect
  }
}
