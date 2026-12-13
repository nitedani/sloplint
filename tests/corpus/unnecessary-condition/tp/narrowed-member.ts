class Channel {
  ended = false
  sent = 0
  finish(): number {
    if (this.ended) return 0
    const total = this.sent + 1
    if (this.ended) return total
    // ^ unnecessary-condition
    return 2
  }
}
export function close(channel: Channel) {
  return channel.finish()
}
