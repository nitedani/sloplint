const listeners = new Set<() => void>()
// ^ module-state

export function subscribe(listener: () => void, options?: { signal?: AbortSignal }) {
  listeners.add(listener)
  options?.signal?.addEventListener('abort', () => listeners.delete(listener))
  return () => {
    listeners.delete(listener)
  }
}

export function watch(onChange: () => void) {
  return subscribe(onChange)
}

export function watchUntil(onChange: () => void, signal: AbortSignal) {
  subscribe(onChange, { signal })
}
