export function watch(flush: () => void) {
  globalThis.addEventListener('pagehide', flush)
  // ^ unload-listener
}
