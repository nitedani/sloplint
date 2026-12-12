declare const socket: { close(): void; send(data: string): Promise<void> }
declare function detail(error: unknown): string

export function describe(error: unknown) {
  let text = String(error)
  try {
    text += `: ${detail(error)}`
  } catch {
    // the detail is optional, and a failing formatter must not hide the original error
  }
  return text
}

export function shutdown(reader: ReadableStreamDefaultReader) {
  try {
    socket.close()
  } catch {}
  reader.cancel().catch(() => {})
  // A keepalive that fails is retried by the next tick, so its rejection does not matter
  socket.send('ping').catch(() => {})
}
