export function broadcast(listeners: Array<(buf: Uint8Array) => void>, payload: Uint8Array): void {
  for (const listener of listeners) {
    listener(payload)
    // ^ fanout-shared-mutable-payload
  }
}
