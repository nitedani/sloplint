const listeners = new Set<() => void>()
// ^ module-state

export function subscribe(listener: () => void) {
  listeners.add(listener)
  return () => {
    listeners.delete(listener)
  }
}

export function watch(onChange: () => void) {
  subscribe(onChange)
  // ^ dropped-disposer
}
