export function install(request: { json(): Promise<unknown>; once(): void }) {
  Object.defineProperty(request, 'json', { value: () => Promise.resolve({}), writable: true, enumerable: true, configurable: true })
  // ^ monkey-patch
  Object.defineProperty(request, 'patched', { value: true })
  // ^ monkey-patch
  request.once = () => {}
  // ^ monkey-patch
  globalThis.onerror = () => true
  // ^ monkey-patch
}
