export function open(value: object, signal: AbortSignal, onClose: (v: object) => void) {
  signal.addEventListener('abort', () => onClose(value), { once: true })
  return value
}
