declare const gcRegistry: FinalizationRegistry<() => void>
export function open(value: object, closeHandlers: Array<() => void>, signal: AbortSignal) {
  // ^ overlapping-cleanup
  const close = () => {}
  gcRegistry.register(value, close)
  closeHandlers.push(close)
  // ^ param-mutation
  signal.addEventListener('abort', close)
}
