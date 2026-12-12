const listeners = new Set<() => void>()
let snapshot = 0

export function subscribe(listener: () => void) {
  listeners.add(listener)
  return () => { listeners.delete(listener) }
}
export function getSnapshot() {
  return snapshot
}
export function increment() {
  snapshot++
  for (const listener of listeners) listener()
}
