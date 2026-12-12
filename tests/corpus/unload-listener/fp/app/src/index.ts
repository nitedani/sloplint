export function watch(flush: () => void) {
  globalThis.addEventListener('pagehide', flush)
  globalThis.addEventListener('visibilitychange', flush)
}
