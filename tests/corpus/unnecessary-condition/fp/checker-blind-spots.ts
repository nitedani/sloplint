class Channel {
  ended = false
  send(): void {}
  finish(): number {
    if (this.ended) return 0
    this.send()
    if (this.ended) return 1
    return 2
  }
}
export function watch(items: string[], onEach: (f: () => void) => void) {
  let seen = false
  onEach(() => {
    seen = true
  })
  if (seen) return items
  return []
}
export function copy(text: string, accounts: Record<string, string[]>, id: string) {
  globalThis.localStorage?.setItem('copied', text)
  globalThis.addEventListener?.('pagehide', onHide)
  const ids = accounts[id] ?? []
  if (navigator.clipboard && typeof navigator?.userAgent === 'string') return navigator.clipboard.writeText(text)
  // ^ boolean-coercion-trap
  return ids
}
function onHide() {
  return 'hidden'
}
export function spin(channel: Channel) {
  while (true) {
    if (channel.finish() > 0) break
  }
}
