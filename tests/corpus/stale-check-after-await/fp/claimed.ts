export class Session {
  private socket: WebSocket | undefined
  private loading = false

  async start(load: () => Promise<void>) {
    if (!this.loading) {
      this.loading = true
      await load()
      this.loading = false
    }
    if (this.socket) {
      await load()
      if (this.socket) this.socket.send('hello')
    }
    if (this.socket) {
      await load()
      this.socket = undefined
    }
  }
}

export async function local(load: () => Promise<string>) {
  let value: string | undefined
  if (!value) {
    value = await load()
    value.trim()
    // ^ ignored-pure-return
  }
  return value
}
