export function connect(
  socket: { onclose: (() => void) | null; send(data: string): void },
  reader: { onBytes?: (bytes: Uint8Array) => void },
  done: () => void,
) {
  socket.onclose = () => done()
  // ^ param-mutation
  reader.onBytes = (bytes) => socket.send(String(bytes.length))
  // ^ param-mutation
}
export function assign(target: Record<string, unknown>, key: string, value: unknown) {
  Object.defineProperty(target, key, { value, enumerable: true, writable: true, configurable: true })
  return target
}
